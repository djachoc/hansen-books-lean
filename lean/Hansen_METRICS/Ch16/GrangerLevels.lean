import Hansen_METRICS.Ch16.GrangerLevelsRecurrence
import Hansen_METRICS.Ch16.GrangerLevelsTransfer
import Hansen_METRICS.Ch16.GrangerLevelsState
import Hansen_METRICS.Ch16.GrangerAnalyticInverse

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped Topology ENNReal Matrix Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch16

private theorem granger_left_inverse_sum {m : ℕ} {C H : ℕ → Matrix (Fin m) (Fin m) ℝ}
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

private theorem granger_rectangular_surj_rank {m r : ℕ}
    (A : Matrix (Fin m) (Fin r) ℝ) (hA : Function.Surjective Aᵀ.mulVec) :
    A.rank = r := by
  rw [← Matrix.rank_transpose, Matrix.rank, LinearMap.range_eq_top.mpr hA, finrank_top]
  simp

private theorem granger_radial_left_mul {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    {M : ℕ → Matrix (Fin m) (Fin m) ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hM : Summable (fun n => ρ^n * ‖M n‖)) :
    Summable (fun n => ρ^n * ‖A * M n‖) := by
  refine (hM.mul_left ‖A‖).of_nonneg_of_le (fun _ => by positivity) fun n => ?_
  exact (mul_le_mul_of_nonneg_left (norm_mul_le A (M n)) (pow_nonneg hρ _)).trans_eq (by ring)

private theorem granger_radial_right_mul {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    {M : ℕ → Matrix (Fin m) (Fin m) ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hM : Summable (fun n => ρ^n * ‖M n‖)) :
    Summable (fun n => ρ^n * ‖M n * A‖) :=
  (hM.mul_right ‖A‖).of_nonneg_of_le (fun _ => by positivity) fun n =>
    (mul_le_mul_of_nonneg_left (norm_mul_le (M n) A) (pow_nonneg hρ _)).trans_eq (by ring)

set_option maxHeartbeats 7000000 in
/-- ECON Theorem 16.17. Granger representation of cointegrated levels,
including the common trends and signed levels-to-VECM coefficient conversion. -/
theorem theorem_16_17 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m r : ℕ} (hr : r ≤ m)
    (Y D e : ℤ → TimeSeriesL2 P m) (drift : EuclideanSpace ℝ (Fin m))
    (B : Matrix (Fin m) (Fin r) ℝ) (Bp : Matrix (Fin m) (Fin (m-r)) ℝ)
    (hB : B.rank = r) (hBp : Bp.rank = m-r) (hBBp : Bᵀ * Bp = 0)
    (hCoint : fullRankShortMemory P (cointegrationBlocks hr B Bp (fun t ω => Y t ω)))
    (theta : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (hW : Assumption16_1 D e theta) (hS : (innovationCrossMoment (e 0) (e 0)).PosDef)
    (hDiff : ∀ t, Y t - Y (t-1) = constantTimeSeriesL2 P drift + D t) :
    let T := ∑' j, theta j
    let Tstar := ∑' j, beveridgeNelsonCoefficient theta j
    ∃ (eta : Matrix (Fin m) (Fin (m-r)) ℝ) (gamma : Fin (m-r) → ℝ)
      (U : ℤ → TimeSeriesL2 P m),
      eta.rank = m-r ∧ T = Bp * etaᵀ ∧ drift.ofLp = Bp *ᵥ gamma ∧
      StrictStationaryL2 U ∧
      (∀ t : ℤ, HasSum (fun j : ℕ => woldApply (beveridgeNelsonCoefficient theta j) (e (t-j))) (U t)) ∧
      (∀ n : ℕ, Y n = (n : ℝ) • constantTimeSeriesL2 P drift +
        (∑ i : Fin n, woldApply (Bp * etaᵀ) (e ((i.val : ℤ)+1))) + U n + (Y 0 - U 0)) ∧
      (vecmRootsSeparated (fun z => ∑' j : ℕ, z^j • (theta j).map Complex.ofReal) →
        ∀ etap : Matrix (Fin m) (Fin r) ℝ, etap.rank = r → etaᵀ * etap = 0 →
          IsUnit (Bᵀ * Tstar * etap) →
          ∃ (Alev : ℕ → Matrix (Fin m) (Fin m) ℝ) (a : EuclideanSpace ℝ (Fin m)),
            Summable (fun j : ℕ => ‖Alev (j+1)‖) ∧
            (∀ t : ℤ, HasSum (fun j : ℕ => woldApply (Alev (j+1)) (Y (t-j-1)))
              (Y t - constantTimeSeriesL2 P a - e t)) ∧
            (1 - ∑' j : ℕ, Alev (j+1)) = etap * (Bᵀ * Tstar * etap)⁻¹ * Bᵀ ∧
            vecmRootsSeparated (fun z => 1 - ∑' j : ℕ, z^(j+1) • (Alev (j+1)).map Complex.ofReal) ∧
            (Summable (fun j : ℕ => (j : ℝ)^2 * ‖theta j‖) →
              let Alpha := -(etap * (Bᵀ * Tstar * etap)⁻¹)
              let Gamma := vecmGammaFromLevels Alev
              Summable (fun j => ‖Gamma j‖) ∧ satisfiesVECM P Y e Alpha B Gamma a ∧
                (drift = 0 → gamma = 0 ∧ a.ofLp =
                  -(Alpha *ᵥ (fun j => ∫ ω, (Bᵀ *ᵥ (Y 0 ω).ofLp) j ∂P))))) := by
  intro T Tstar
  let J := grangerProjection B
  let Q := grangerProjection Bp
  let K := fun n => J * beveridgeNelsonCoefficient theta n + Q * theta n
  let V := grangerRotatedState J Q Y
  have hJQ : J+Q=1 := granger_complement_resolution hr B Bp hB hBp hBBp
  have hJJ : J*J=J := granger_proj_idem B hB
  have hQQ : Q*Q=Q := granger_proj_idem Bp hBp
  have hPQ : J*Q=0 := granger_proj_orthogonal B Bp hBBp
  have hQP : Q*J=0 := granger_proj_orthogonal Bp B (granger_transpose_orthogonal B Bp hBBp)
  have heBound (t : ℤ) : ‖e t‖ ≤ ‖e 0‖ :=
    (granger_stationary_norm e hW.innovations_stationary t).le
  obtain ⟨U,hUrep,hBN⟩ := beveridgeNelson_transitory_L2 D e hW heBound
  have hBs := beveridgeNelson_coefficient_summable hW.tail_norm_series
  have hUs : StrictStationaryL2 U :=
    strictlyStationary_wold_filter _ e U hBs hW.innovations_stationary hUrep
  obtain ⟨hJT,hJdrift,hUnit,b,hVrep,hVmean⟩ :=
    granger_levels_stationary_state hr Y D e U drift B Bp hB hBp hBBp hCoint theta hW hS
      hDiff hUs hUrep hBN
  let η := (grangerDual Bp * T)ᵀ
  let γ := grangerDual Bp *ᵥ drift.ofLp
  have hT : T = Bp * ηᵀ := by
    calc
      _ = (J+Q) * T := by rw [hJQ, Matrix.one_mul]
      _ = _ := by
        rw [Matrix.add_mul, hJT, zero_add]
        simp [Q, η, grangerProjection, Matrix.mul_assoc]
  have hDrift : drift.ofLp = Bp *ᵥ γ := by
    have hJd : J *ᵥ drift.ofLp = 0 := by
      have h := congrArg (fun v : EuclideanSpace ℝ (Fin m) => v.ofLp) hJdrift
      simpa only [Matrix.ofLp_toEuclideanCLM, WithLp.ofLp_zero] using h
    have h := congrArg (fun X : Matrix (Fin m) (Fin m) ℝ => X *ᵥ drift.ofLp) hJQ
    rw [Matrix.add_mulVec, hJd, zero_add, Matrix.one_mulVec] at h
    simpa only [Q, grangerProjection, ← Matrix.mulVec_mulVec, γ] using h.symm
  let H := ∑' n, K n
  have hH : H = J*Tstar + Q*T := by
    have h1 := hBs.of_norm.mul_left J
    have h2 := hW.coefficient_series.mul_left Q
    dsimp only [H, K]
    rw [h1.tsum_add h2, hBs.of_norm.tsum_mul_left J, hW.coefficient_series.tsum_mul_left Q]
  have hηmat : ηᵀ = grangerDual Bp * H := by
    have hp : grangerDual Bp * J = 0 := by
      dsimp only [J,grangerProjection]
      rw [← Matrix.mul_assoc, granger_dual_orthogonal Bp B (granger_transpose_orthogonal B Bp hBBp),
        Matrix.zero_mul]
    have hq : grangerDual Bp * Q = grangerDual Bp := by
      dsimp only [Q,grangerProjection]
      rw [← Matrix.mul_assoc, granger_dual_mul Bp hBp, Matrix.one_mul]
    rw [hH, Matrix.mul_add, ← Matrix.mul_assoc, hp, Matrix.zero_mul, zero_add,
      ← Matrix.mul_assoc, hq]
    simp [η]
  have hη : η.rank = m-r := by
    apply granger_rectangular_surj_rank
    rw [hηmat]
    have hD : Function.Surjective (grangerDual Bp).mulVec := by
      intro y
      refine ⟨Bp *ᵥ y, ?_⟩
      rw [Matrix.mulVec_mulVec, granger_dual_mul Bp hBp, Matrix.one_mulVec]
    intro y
    obtain ⟨x,hx⟩ := hD y
    obtain ⟨w,hw⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr hUnit) x
    exact ⟨w, by rw [← Matrix.mulVec_mulVec, hw, hx]⟩
  have hPath (n : ℕ) :
      Y n = (n : ℝ) • constantTimeSeriesL2 P drift +
        (∑ i : Fin n, woldApply T (e ((i.val : ℤ)+1))) + U n + (Y 0 - U 0) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hi := hDiff ((n : ℤ)+1)
      rw [add_sub_cancel_right, hBN] at hi
      rw [show (n : ℤ)+1-1=(n : ℤ) by omega] at hi
      change Y ((n : ℤ)+1) - Y n =
        constantTimeSeriesL2 P drift + (woldApply T (e ((n : ℤ)+1)) + U ((n : ℤ)+1) - U n) at hi
      simp only [Nat.cast_succ, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, add_smul, one_smul]
      rw [sub_eq_iff_eq_add.mp hi, ih]
      abel
  refine ⟨η,γ,U,hη,hT,hDrift,hUs,hUrep,?_,?_⟩
  · intro n
    rw [← hT]
    exact hPath n
  intro hRoots etap _ hηorth hDet
  obtain ⟨δ,hδ,hRoots⟩ := hRoots
  obtain ⟨β,C,hβ,hβδ,_,hGrowth⟩ := granger_root_radius_bound theta hδ hRoots
  let ρ := (1+β)/2
  have hρ : 1 < ρ := by dsimp [ρ]; linarith
  have hρβ : ρ < β := by dsimp [ρ]; linarith
  have hρ₀ : 0 ≤ ρ := (zero_lt_one.trans hρ).le
  have hTheta := granger_geometric_abs hβ hρ₀ hρβ hGrowth
  have hBNabs := granger_geometric_abs hβ hρ₀ hρβ (granger_geometric_tail hβ hGrowth)
  have hKρ : Summable (fun n => ρ^n * ‖K n‖) := by
    refine ((granger_radial_left_mul J hρ₀ hBNabs).add
      (granger_radial_left_mul Q hρ₀ hTheta)).of_nonneg_of_le (fun _ => by positivity) ?_
    intro n
    exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg hρ₀ _)).trans_eq (by ring)
  have hK0 := granger_radial_unweighted hρ hKρ
  have hKzero : K 0 = 1 := granger_rotated_theta_zero theta hW.coefficient_series
    hW.contemporaneous_coefficient J Q hJQ hJT
  have hKdisk : ∀ z : ℂ, ‖z‖ ≤ ρ → IsUnit (grangerEval K z).det := by
    intro z hz
    by_cases hZ : z=1
    · subst z
      rw [granger_eval_one hK0.of_norm]
      change IsUnit (Complex.ofRealHom.mapMatrix H).det
      rw [← RingHom.map_det]
      exact IsUnit.map Complex.ofRealHom ((Matrix.isUnit_iff_isUnit_det _).mp hUnit)
    · have hAt : IsUnit (grangerEval theta z).det := by
        rw [isUnit_iff_ne_zero]
        intro h0
        rcases hRoots z h0 with heq | hge
        · exact hZ heq
        · linarith
      have hFac := granger_levels_rotation_factor theta hW.coefficient_series J Q hJQ hJJ hQQ hPQ hQP hJT
        (granger_power_on_radius hρ₀ hTheta hz) (granger_power_on_radius hρ₀ hBNabs hz)
      rw [← hFac, Matrix.det_mul] at hAt
      exact isUnit_of_mul_isUnit_right hAt
  obtain ⟨L,hLρ,hLC,hLdisk⟩ := granger_wiener_on_radius ρ hρ K hKρ hKdisk
  have hL := granger_radial_unweighted hρ hLρ
  have hLfirst := granger_radial_first_moment hρ hLρ
  let S := ∑' n, L n
  have h1ρ : ‖(1 : ℂ)‖ ≤ ρ := by simpa using hρ.le
  have hHS : H*S=1 := granger_left_inverse_sum hL.of_norm hK0.of_norm hUnit (hLdisk 1 h1ρ)
  have hL0 : L 0 = 1 := by simpa [hKzero] using hLC 0
  let M := fun n => L n * Q
  let Phi := fun n => L n - grangerDelay M n
  let Alev := fun n => -Phi n
  let a := (Matrix.toEuclideanCLM (𝕜 := ℝ) S) b
  have hM := granger_radial_right_mul Q hρ₀ hLρ
  have hPhiρ : Summable (fun n => ρ^n * ‖Phi n‖) := by
    refine (hLρ.add (granger_radial_delay hM)).of_nonneg_of_le (fun _ => by positivity) fun n => ?_
    exact (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (pow_nonneg hρ₀ _)).trans_eq (by ring)
  have hPhi := granger_radial_unweighted hρ hPhiρ
  have hPhi0 : Phi 0 = 1 := by simp [Phi,grangerDelay,hL0]
  have hAlev0 : Summable (fun j : ℕ => ‖Alev (j+1)‖) := by
    simp only [Alev,norm_neg]
    exact (summable_nat_add_iff 1).mpr hPhi
  obtain ⟨_,_,hYgrow⟩ := granger_lag_level_growth Y D drift hW.differences_stationary hDiff
  have hM0 := granger_radial_unweighted hρ hM
  have hMfirst := granger_radial_first_moment hρ hM
  have hA (t : ℤ) : HasSum (fun n : ℕ => woldApply (Alev (n+1)) (Y (t-n-1)))
      (Y t - constantTimeSeriesL2 P a - e t) := by
    let W := fun s => V s - constantTimeSeriesL2 P b
    have hW := granger_apply_convolution_inverse hL hK0 hLC e W (norm_nonneg _) heBound hVrep t
    have hbSum : HasSum (fun n : ℕ => woldApply (L n) (constantTimeSeriesL2 P b))
        (constantTimeSeriesL2 P a) := by
      have h := hL.of_norm.hasSum.mapL (grangerWoldCoefficientCLM (constantTimeSeriesL2 P b))
      change HasSum (fun n : ℕ => woldApply (L n) (constantTimeSeriesL2 P b))
        (woldApply S (constantTimeSeriesL2 P b)) at h
      rwa [granger_wold_constant] at h
    have hFull : HasSum (fun n : ℕ => woldApply (L n) (V (t-n)))
        (e t + constantTimeSeriesL2 P a) := by
      refine (hW.add hbSum).congr_fun fun n => ?_
      rw [← granger_wold_map_add]
      congr 1
      dsimp [W]
      abel
    have hVdiff (s : ℤ) : V s = Y s - woldApply Q (Y (s-1)) := by
      have hs := woldApply_add J Q (Y s)
      rw [hJQ, granger_wold_one] at hs
      dsimp only [V, grangerRotatedState]
      rw [granger_wold_map_sub]
      calc
        _ = (woldApply J (Y s) + woldApply Q (Y s)) - woldApply Q (Y (s-1)) := by abel
        _ = _ := by rw [← hs]
    have hLsum := (granger_filter_growth_summable Y hYgrow hL hLfirst t).of_norm.hasSum
    have hQsum := (granger_filter_growth_summable Y hYgrow hM0 hMfirst (t-1)).of_norm.hasSum
    have hPhiHasSum := hLsum.sub (granger_sum_filter_delay (t := t) hQsum)
    have hΦ : HasSum (fun n : ℕ => woldApply (Phi n) (Y (t-n)))
        (e t + constantTimeSeriesL2 P a) := by
      have hEq (n : ℕ) : woldApply (L n) (V (t-n)) =
          woldApply (L n) (Y (t-n)) - woldApply (M n) (Y (t-1-n)) := by
        dsimp only [M]
        rw [hVdiff, granger_wold_map_sub, granger_wold_mul,
          show t - (n : ℤ) - 1 = t-1-(n : ℤ) by omega]
      have hTerm : (fun n : ℕ => woldApply (L n) (V (t-n))) =
          fun n : ℕ => woldApply (L n) (Y (t-n)) - woldApply (M n) (Y (t-1-n)) :=
        funext hEq
      have hAlt := hLsum.sub hQsum
      have hValue := hFull.tsum_eq
      rw [hTerm, hAlt.tsum_eq] at hValue
      simpa only [Phi, woldApply_sub, hValue] using hPhiHasSum
    have hTail := (hasSum_nat_add_iff' 1).mpr hΦ
    have hTail' : HasSum (fun n : ℕ => woldApply (Phi (n+1)) (Y (t-n-1)))
        (e t + constantTimeSeriesL2 P a - Y t) := by
      simp only [Finset.sum_range_one, hPhi0, Nat.cast_zero, sub_zero, granger_wold_one] at hTail
      refine hTail.congr_fun fun n => ?_
      rw [show t - (n : ℤ) - 1 = t - ((n+1 : ℕ) : ℤ) by omega]
    have hx : -(e t + constantTimeSeriesL2 P a - Y t) =
        Y t - constantTimeSeriesL2 P a - e t := by abel
    simpa only [Alev, granger_wold_neg, hx] using hTail'.neg
  have hPhiSum : (∑' n, Phi n) = S*J := by
    have hDelay := (granger_sum_delay hM0.of_norm.hasSum).tsum_eq
    dsimp only [Phi]
    rw [hL.of_norm.tsum_sub (granger_summable_delay_norm hM0).of_norm, hDelay, hL.of_norm.tsum_mul_right Q]
    change S - S*Q = S*J
    have hPQ' : 1 - Q = J := by rw [← hJQ]; abel
    rw [← hPQ', Matrix.mul_sub, Matrix.mul_one]
  have hLevelSum : 1 - (∑' n : ℕ, Alev (n+1)) = S*J := by
    rw [← hPhiSum, hPhi.of_norm.tsum_eq_zero_add]
    simp only [Alev, tsum_neg, sub_neg_eq_add, hPhi0]
  let N := Bᵀ * Tstar * etap
  let L1 := etap * N⁻¹ * Bᵀ
  have hN : IsUnit N.det := (Matrix.isUnit_iff_isUnit_det _).mp hDet
  have hTN : T*etap=0 := by rw [hT, Matrix.mul_assoc, hηorth, Matrix.mul_zero]
  have hHL1 : H * L1 = J := by
    dsimp only [L1]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hH, Matrix.add_mul,
      Matrix.mul_assoc Q, hTN, Matrix.mul_zero, add_zero]
    dsimp only [J, grangerProjection, grangerDual, N]
    rw [show ((((B * ((Bᵀ * B)⁻¹ * Bᵀ)) * Tstar) * etap) *
        (Bᵀ * Tstar * etap)⁻¹) * Bᵀ =
        (B * (Bᵀ*B)⁻¹) * ((Bᵀ*Tstar*etap)*(Bᵀ*Tstar*etap)⁻¹) * Bᵀ by
      simp only [Matrix.mul_assoc]]
    rw [Matrix.mul_nonsing_inv _ hN, Matrix.mul_one, Matrix.mul_assoc]
  have hSL1 : S*J = L1 := by
    have hSH : S*H=1 := mul_eq_one_comm.mp hHS
    calc
      _ = S*(H*L1) := by rw [hHL1]
      _ = _ := by rw [← Matrix.mul_assoc,hSH,Matrix.one_mul]
  have hLevel1 : 1 - (∑' n : ℕ, Alev (n+1)) = L1 := hLevelSum.trans hSL1
  have hRoot : vecmRootsSeparated (fun z => 1 -
      ∑' j : ℕ, z^(j+1) • (Alev (j+1)).map Complex.ofReal) := by
    refine ⟨ρ-1, by linarith, ?_⟩
    intro z hz
    by_cases hZ : z = 1
    · exact Or.inl hZ
    · refine Or.inr ?_
      by_contra hAt
      have hzρ : ‖z‖ ≤ ρ := by linarith [lt_of_not_ge hAt]
      have hLz := granger_power_on_radius hρ₀ hLρ hzρ
      have hMz := granger_power_on_radius hρ₀ hM hzρ
      have hLφ : grangerEval Phi z = grangerEval L z * (1-z • Q.map Complex.ofReal) := by
        dsimp only [Phi]
        rw [granger_eval_sub hLz (granger_eval_delay_summable hMz),
          granger_eval_delay hMz, granger_eval_mul_right hLz, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul]
      have hLevelEval : grangerEval Phi z =
          1 - ∑' j : ℕ, z^(j+1) • (Alev (j+1)).map Complex.ofReal := by
        unfold grangerEval
        rw [(granger_power_on_radius hρ₀ hPhiρ hzρ).tsum_eq_zero_add,
          pow_zero,one_smul,hPhi0,granger_complex_one]
        simp only [Alev, Matrix.map_neg _ Complex.ofReal_neg, smul_neg, tsum_neg, sub_neg_eq_add]
      let j := J.map Complex.ofReal
      let q := Q.map Complex.ofReal
      have hpq : j+q=1 := by
        dsimp only [j,q]; rw [← granger_complex_add,hJQ,granger_complex_one]
      have hj : j*j=j := by dsimp only [j]; rw [← granger_complex_mul,hJJ]
      have hq : q*q=q := by dsimp only [q]; rw [← granger_complex_mul,hQQ]
      have hjq : j*q=0 := by dsimp only [j,q]; rw [← granger_complex_mul,hPQ]; rfl
      have hqj : q*j=0 := by dsimp only [j,q]; rw [← granger_complex_mul,hQP]; rfl
      have hProj : IsUnit (1 - z • q) := by
        have hl : 1 - z • q = j + (1-z) • q := by
          rw [← hpq, sub_smul,one_smul]
          abel
        rw [hl]
        exact granger_projection_unit j q hpq hj hq hjq hqj
          (sub_ne_zero.mpr (fun h => hZ h.symm))
      have hLunit : IsUnit (grangerEval L z) := by
        rw [hLdisk z hzρ]
        apply isUnit_of_mul_isUnit_right (x := grangerEval K z)
        rw [Matrix.mul_nonsing_inv _ (hKdisk z hzρ)]
        exact isUnit_one
      change (1 - (∑' i : ℕ, z^(i+1) • (Alev (i+1)).map Complex.ofReal)).det = 0 at hz
      rw [← hLevelEval,hLφ] at hz
      exact ((isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (hLunit.mul hProj))) hz)
  refine ⟨Alev,a,hAlev0,hA,hLevel1,hRoot,?_⟩
  intro _
  let Alpha := -(etap * N⁻¹)
  let Gamma := vecmGammaFromLevels Alev
  have hA1 : 1 - (∑' j : ℕ, Alev (j+1)) = -(Alpha * Bᵀ) := by
    rw [hLevel1]
    simp [L1, Alpha, Matrix.neg_mul]
  obtain ⟨Cφ,hCφ⟩ := granger_radial_coeff_bound hρ hPhiρ
  have hAlevBound (n : ℕ) : ‖Alev (n+1)‖ ≤ (Cφ*ρ⁻¹)*(ρ⁻¹)^n := by
    calc
      _ ≤ Cφ * (ρ⁻¹)^(n+1) := by simpa only [Alev,norm_neg] using hCφ (n+1)
      _ = _ := by rw [pow_succ]; ring
  have hΓeq (n : ℕ) : Gamma n =
      beveridgeNelsonCoefficient (fun j : ℕ => Alev (j+1)) n := by
    unfold Gamma vecmGammaFromLevels beveridgeNelsonCoefficient woldTail
    congr 1
    exact tsum_congr fun j => congrArg Alev (by omega)
  let q := (ρ+1)/2
  have hq : 1 < q := by dsimp [q]; linarith
  have hqρ : q < ρ := by dsimp [q]; linarith
  have hΓρ : Summable (fun j => q^j * ‖Gamma j‖) := by
    simp_rw [hΓeq]
    exact granger_geometric_abs hρ (zero_lt_one.trans hq).le hqρ (granger_geometric_tail hρ hAlevBound)
  have hΓ := granger_radial_unweighted hq hΓρ
  have hΓfirst := granger_radial_first_moment hq hΓρ
  refine ⟨hΓ,granger_levels_to_vecm Y e Alpha B a Alev hAlev0.of_norm hA1 hA
    (fun t => (granger_filter_growth_summable Y hYgrow hΓ hΓfirst t).of_norm),?_⟩
  intro h0
  have hγ : γ = 0 := by simp [γ,h0]
  refine ⟨hγ,?_⟩
  have hAread : S*J = -(Alpha*Bᵀ) := hLevelSum.symm.trans hA1
  have ha : a.ofLp = (S*J) *ᵥ (∫ ω, Y 0 ω ∂P).ofLp := by
    rw [show a = (Matrix.toEuclideanCLM (𝕜 := ℝ) S) b from rfl,hVmean h0,
      Matrix.ofLp_toEuclideanCLM,Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_mulVec]
  rw [ha,hAread,Matrix.neg_mulVec,← Matrix.mulVec_mulVec]
  congr 2
  ext i
  let f : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
    ∑ k : Fin m, B k i • PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin m => ℝ) k
  have hf (x : EuclideanSpace ℝ (Fin m)) : f x = (Bᵀ *ᵥ x.ofLp) i := by
    simp [f, Matrix.mulVec, dotProduct]
  have hi : Integrable (fun ω => Y 0 ω) P := (Lp.memLp (Y 0)).integrable (by norm_num)
  rw [← hf, ← f.integral_comp_comm hi]
  apply integral_congr_ae
  exact Eventually.of_forall fun ω => hf _

end Hansen_METRICS.Ch16
