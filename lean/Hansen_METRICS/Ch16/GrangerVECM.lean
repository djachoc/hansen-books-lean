import Hansen_METRICS.Ch16.GrangerVECMRecurrence
import Hansen_METRICS.Ch16.GrangerMoments

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped Topology ENNReal Matrix Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch16

private theorem granger_one_inverse {m : ℕ} {C H : ℕ → Matrix (Fin m) (Fin m) ℝ}
    (hC : Summable C) (hH : Summable H) (hU : IsUnit (∑' n, H n))
    (hInv : grangerEval C 1 = (grangerEval H 1)⁻¹) :
    (∑' n, H n) * (∑' n, C n) = 1 := by
  rw [granger_eval_one hC, granger_eval_one hH] at hInv
  apply Matrix.map_injective Complex.ofReal_injective
  change (((∑' n, H n) * (∑' n, C n))).map Complex.ofReal =
    (1 : Matrix (Fin m) (Fin m) ℝ).map Complex.ofReal
  rw [granger_complex_mul, hInv, granger_complex_one]
  apply Matrix.mul_nonsing_inv
  change IsUnit (Complex.ofRealHom.mapMatrix (∑' n, H n)).det
  rw [← RingHom.map_det]
  exact IsUnit.map Complex.ofRealHom ((Matrix.isUnit_iff_isUnit_det _).mp hU)

private theorem granger_complementary_inverse {m r : ℕ}
    (A B : Matrix (Fin m) (Fin r) ℝ) (Ap Bp : Matrix (Fin m) (Fin (m-r)) ℝ)
    (M C : Matrix (Fin m) (Fin m) ℝ) (hOrth : Apᵀ * A = 0)
    (hInv : IsUnit (Apᵀ * M * Bp)) (hC : (M * grangerProjection Bp - A*Bᵀ) * C = 1) :
    grangerProjection Bp * C = Bp * (Apᵀ * M * Bp)⁻¹ * Apᵀ := by
  let D := Apᵀ * M * Bp
  have hd : D * (grangerDual Bp * C) = Apᵀ := by
    have h := congrArg (fun S : Matrix (Fin m) (Fin m) ℝ => Apᵀ * S) hC
    simp only [← Matrix.mul_assoc, Matrix.mul_sub, hOrth, Matrix.zero_mul, sub_zero,
      Matrix.mul_one, grangerProjection] at h
    simpa only [D, Matrix.mul_assoc] using h
  have hU : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det _).mp hInv
  have hD : grangerDual Bp * C = D⁻¹ * Apᵀ := by
    calc
      _ = (D⁻¹ * D) * (grangerDual Bp * C) := by
        rw [Matrix.nonsing_inv_mul _ hU, Matrix.one_mul]
      _ = _ := by rw [Matrix.mul_assoc, hd]
  rw [grangerProjection, Matrix.mul_assoc, hD, ← Matrix.mul_assoc]

private theorem granger_abs_left {m : ℕ} {C : ℕ → Matrix (Fin m) (Fin m) ℝ}
    (F : Matrix (Fin m) (Fin m) ℝ) (hC : Summable (fun n => ‖C n‖)) :
    Summable (fun n => ‖F * C n‖) :=
  (hC.mul_left ‖F‖).of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_mul_le _ _)

set_option maxHeartbeats 4000000 in
/-- ECON Theorem 16.18. A non-I(2) stable VECM has full-rank stationary
cointegrating blocks and the stated complementary long-run multiplier. -/
theorem theorem_16_18 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m r : ℕ} (hr : r ≤ m)
    (Y e : ℤ → TimeSeriesL2 P m) (A B : Matrix (Fin m) (Fin r) ℝ)
    (Ap Bp : Matrix (Fin m) (Fin (m-r)) ℝ)
    (Gamma : ℕ → Matrix (Fin m) (Fin m) ℝ) (a : EuclideanSpace ℝ (Fin m))
    (hR : satisfiesVECM P Y e A B Gamma a)
    (hA : A.rank = r) (hB : B.rank = r)
    (hBp : Bp.rank = m-r)
    (hOrthA : Apᵀ * A = 0) (hOrthB : Bᵀ * Bp = 0)
    (hRoots : vecmRootsSeparated (vecmLevelPolynomial A B Gamma))
    (hSum : Summable (fun k => ‖Gamma k‖))
    (hWhite : ∀ t s, innovationCrossMoment (e t) (e s) =
      if t = s then innovationCrossMoment (e 0) (e 0) else 0)
    (hCenter : ∀ t, ∫ ω, e t ω ∂P = 0) (hStationary : StrictStationaryL2 e)
    (hCov : (innovationCrossMoment (e 0) (e 0)).PosDef)
    (hBound : ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ t : ℤ,
      eLpNorm (cointegrationBlocks hr B Bp (fun s ω => Y s ω) t) 2 P ≤ C)
    (hComplement : IsUnit (Apᵀ * (1 - ∑' k, Gamma k) * Bp)) :
    fullRankShortMemory P (cointegrationBlocks hr B Bp (fun t ω => Y t ω)) ∧
      ∃ (theta : ℕ → Matrix (Fin m) (Fin m) ℝ) (drift : EuclideanSpace ℝ (Fin m)),
        Summable (fun j => ‖theta j‖) ∧
        (∀ t : ℤ, HasSum (fun j : ℕ => woldApply (theta j) (e (t-j)))
          (Y t - Y (t-1) - constantTimeSeriesL2 P drift)) ∧
        (∑' j, theta j) = Bp * (Apᵀ * (1 - ∑' k, Gamma k) * Bp)⁻¹ * Apᵀ := by
  let J := grangerProjection B
  let Jp := grangerProjection Bp
  let M := 1 - ∑' n, Gamma n
  let H := grangerRotatedCoefficients J (A*Bᵀ) Gamma
  let Hr := M * Jp - A*Bᵀ
  let V := grangerRotatedState J Jp Y
  have hJ : J + Jp = 1 := granger_complement_resolution hr B Bp hB hBp hOrthB
  have hH := granger_rotated_abs hSum J (A*Bᵀ)
  have hHone : (∑' n, H n) = Hr := granger_rotated_sum hSum J Jp _ hJ
  have hHr : IsUnit Hr := granger_rotated_at_one hr A B Ap Bp M hA hB hBp hOrthA hOrthB hComplement
  have hDisk : ∀ z : ℂ, ‖z‖ ≤ 1 → IsUnit (grangerEval H z).det :=
    granger_rotated_invertible hr A B Ap Bp hA hB hBp hOrthA hOrthB hSum hRoots hComplement
  have hVbound : ∃ C : ℝ, ∀ t, ‖V t‖ ≤ C :=
    granger_rotated_state_bounded hr B Bp hB hBp hOrthB Y hBound
  have hV : ∀ t : ℤ, HasSum (fun n : ℕ => woldApply (H n) (V (t-n)))
      (constantTimeSeriesL2 P a + e t) :=
    granger_rotated_recurrence hr A B Bp hB hBp hOrthB Y e a hSum hR hVbound
  let b := (Matrix.toEuclideanCLM (𝕜 := ℝ) Hr⁻¹) a
  let I := constantTimeSeriesL2 P b
  let U := fun t => V t - I
  have hI : HasSum (fun n : ℕ => woldApply (H n) I) (constantTimeSeriesL2 P a) := by
    have h := hH.of_norm.hasSum.mapL (grangerWoldCoefficientCLM I)
    have hLast : woldApply (∑' n, H n) I = constantTimeSeriesL2 P a := by
      rw [hHone]
      have hbt : woldApply Hr⁻¹ (constantTimeSeriesL2 P a) = I :=
        granger_wold_constant Hr⁻¹ a
      rw [← hbt, ← granger_wold_mul, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hHr),
        granger_wold_one]
    change HasSum (fun n : ℕ => woldApply (H n) I) (woldApply (∑' n, H n) I) at h
    rwa [hLast] at h
  have hU (t : ℤ) : HasSum (fun n : ℕ => woldApply (H n) (U (t-n))) (e t) := by
    simpa only [U, granger_wold_map_sub, add_sub_cancel_left] using (hV t).sub hI
  have hUbound : ∃ C : ℝ, ∀ t, ‖U t‖ ≤ C := by
    obtain ⟨C, hC⟩ := hVbound
    exact ⟨C + ‖I‖, fun t => (norm_sub_le _ _).trans (add_le_add_left (hC t) _)⟩
  obtain ⟨C, hC, hInv, hRep, hStat⟩ := granger_stable_filter H hH hDisk U e hUbound hStationary hU
  let S := ∑' n, C n
  have hHS : Hr * S = 1 := by
    have h0 : IsUnit (∑' n, H n) := by rw [hHone]; exact hHr
    have h := granger_one_inverse hC.of_norm hH.of_norm h0 (hInv 1 (by simp))
    rwa [hHone] at h
  have hS : IsUnit S := isUnit_of_mul_isUnit_right (hHS ▸ isUnit_one)
  have hMultiplier : Jp * S = Bp * (Apᵀ * M * Bp)⁻¹ * Apᵀ :=
    granger_complementary_inverse A B Ap Bp M S hOrthA hComplement hHS
  let F := grangerRowStack hr B Bp
  let Z := cointegrationBlocks hr B Bp (fun t ω => Y t ω)
  let W := fun t => woldApply F (U t)
  let d := (Matrix.toEuclideanCLM (𝕜 := ℝ) F) b
  let C' := fun n => F * C n
  have hL (t : ℤ) : HasSum (fun n : ℕ => woldApply (C' n) (e (t-n))) (W t) := by
    have h := (hRep t).mapL (grangerWoldCLM (P := P) F)
    change HasSum (fun n : ℕ => woldApply F (woldApply (C n) (e (t-n)))) (W t) at h
    simpa only [C', granger_wold_mul] using h
  have hWcenter := granger_filter_mean_zero hCenter hL
  have hZeq (t : ℤ) : Z t =ᵐ[P] fun ω => (Matrix.toEuclideanCLM (𝕜 := ℝ) F) (U t ω) + d := by
    have hFV : woldApply F (V t) = W t + constantTimeSeriesL2 P d := by
      have hv : V t = U t + I := by dsimp only [U]; abel
      rw [hv, granger_wold_map_add]
      exact congrArg (W t + ·) (granger_wold_constant F b)
    have hs := (granger_rotated_state_ae hr B Bp hB hBp hOrthB Y t).symm
    change Z t =ᵐ[P] woldApply F (V t) at hs
    rw [hFV] at hs
    filter_upwards [hs, Lp.coeFn_add (W t) (constantTimeSeriesL2 P d),
      (memLp_const (μ := P) (p := 2) d).coeFn_toLp,
      (Matrix.toEuclideanCLM (𝕜 := ℝ) F).coeFn_compLp (U t)] with ω h₁ h₂ h₃ h₄
    change Z t ω = _ at h₁
    change (W t) ω = _ at h₄
    rw [h₁, h₂]
    change _ + (constantTimeSeriesL2 P d) ω = _
    exact congrArg₂ (·+·) h₄ h₃
  have hZnear (t : ℤ) : Z t =ᵐ[P] fun ω => W t ω + d := by
    have hw := (Matrix.toEuclideanCLM (𝕜 := ℝ) F).coeFn_compLp (U t)
    filter_upwards [hZeq t, hw] with ω hz h
    change W t ω = _ at h
    rw [hz, h]
  have hZM (t : ℤ) : MemLp (Z t) 2 P :=
    ((Lp.memLp (W t)).add (memLp_const d)).ae_eq (hZnear t).symm
  have hZmean (t : ℤ) : (∫ ω, Z t ω ∂P) = d := by
    rw [integral_congr_ae (hZnear t), integral_add ((Lp.memLp (W t)).integrable (by norm_num))
      (integrable_const _), hWcenter t, integral_const, probReal_univ, one_smul, zero_add]
  have hZzero (t : ℤ) : W t =ᵐ[P] (fun ω => Z t ω - ∫ w, Z t w ∂P) := by
    filter_upwards [hZnear t] with ω hω
    rw [hω, hZmean, add_sub_cancel_right]
  have hC' := granger_abs_left F hC
  have hFLR := movingAverage_longRunCovariance (fun t ω => Z t ω - ∫ w, Z t w ∂P) W e C'
    hZzero hWhite hC' hL
  have hFLRA : (∑' n, C' n) = F * S := by
    simpa only [C', S] using (hC.of_norm.tsum_mul_left F)
  have hF : IsUnit F := granger_rowStack_isUnit hr B Bp hB hBp hOrthB
  have hPos : ((F*S) * innovationCrossMoment (e 0) (e 0) * (F*S)ᵀ).PosDef := by
    have hFS := hF.mul hS
    exact (Matrix.IsUnit.posDef_star_right_conjugate_iff hFS).mpr hCov
  have hShort : fullRankShortMemory P Z := by
    refine ⟨hZM, granger_affine_path_stationary U hStat Z F d hZeq, hFLR.1, ?_⟩
    rw [hFLR.2, hFLRA]
    exact hPos
  refine ⟨hShort, ?_⟩
  let K := fun n => J * C n
  let theta := fun n => C n - grangerDelay K n
  let drift := b - (Matrix.toEuclideanCLM (𝕜 := ℝ) J) b
  have hKa := granger_abs_left J hC
  have hθ : Summable (fun n => ‖theta n‖) :=
    (hC.add (granger_summable_delay_norm hKa)).of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun _ => norm_sub_le _ _)
  refine ⟨theta, drift, hθ, ?_, ?_⟩
  · intro t
    have hK : HasSum (fun n : ℕ => woldApply (K n) (e (t-1-n)))
        (woldApply J (U (t-1))) := by
      have h := (hRep (t-1)).mapL (grangerWoldCLM (P := P) J)
      change HasSum (fun n : ℕ => woldApply J (woldApply (C n) (e (t-1-n))))
        (woldApply J (U (t-1))) at h
      simpa only [K, granger_wold_mul] using h
    have hD := (hRep t).sub (granger_sum_filter_delay hK)
    have hEq : U t - woldApply J (U (t-1)) =
        Y t - Y (t-1) - constantTimeSeriesL2 P drift := by
      have hDiff : V t - woldApply J (V (t-1)) = Y t - Y (t-1) :=
        granger_rotated_difference hr B Bp hB hBp hOrthB Y t
      have hB : woldApply J I = constantTimeSeriesL2 P ((Matrix.toEuclideanCLM (𝕜 := ℝ) J) b) :=
        granger_wold_constant J b
      rw [← hDiff]
      simp only [drift, ← granger_wold_constant_sub, ← hB, U, I, granger_wold_map_sub]
      abel
    simpa only [theta, woldApply_sub, hEq] using hD
  · have hLag := (granger_sum_delay hKa.of_norm.hasSum).tsum_eq
    change (∑' n : ℕ, (C n - grangerDelay K n)) = _
    rw [hC.of_norm.tsum_sub (granger_summable_delay_norm hKa).of_norm, hLag]
    have hKsum : (∑' n, K n) = J * S := by
      simpa only [K, S] using (hC.of_norm.tsum_mul_left J)
    rw [hKsum]
    change S - J * S = _
    have hQ : 1 - J = Jp := by rw [← hJ]; abel
    calc
      _ = (1 - J) * S := by rw [Matrix.sub_mul, Matrix.one_mul]
      _ = _ := by rw [hQ, hMultiplier]

end Hansen_METRICS.Ch16
