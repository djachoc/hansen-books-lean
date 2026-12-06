import Hansen_METRICS.Ch16.VARLagGram
import Hansen_METRICS.Ch16.ADFLevelPath
import Hansen_METRICS.Ch16.BrownianSpatialTransform
import Hansen_METRICS.Ch16.VARStationaryDifferences

noncomputable section

open Filter Function Set MeasureTheory ProbabilityTheory Hansen_METRICS.Ch14 Matrix
open scoped Topology ENNReal NNReal Matrix Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.16. Stability makes the difference VAR polynomial at one invertible. -/
theorem vectorVAR_longRun_isUnit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m p : ℕ} {Y e : VectorSeries Ω m} {D : Fin p → Matrix (Fin m) (Fin m) ℝ}
    (hAR : stableVectorDifferenceAR P Y e D) : IsUnit (1 - ∑ j, D j) := by
  let A : Matrix (Fin m) (Fin m) ℝ := 1 - ∑ j, D j
  have hC := hAR.1 1 (by simp)
  have h : A.map Complex.ofReal = 1 - ∑ j, (D j).map Complex.ofReal := by
    exact map_sub (Complex.ofRealHom.mapMatrix : Matrix (Fin m) (Fin m) ℝ →+*
      Matrix (Fin m) (Fin m) ℂ) _ _ |>.trans (by rw [map_one,map_sum]; rfl)
  simp only [one_pow,one_smul,← h] at hC
  apply (Matrix.isUnit_iff_isUnit_det A).mpr
  apply isUnit_iff_ne_zero.mpr
  intro hz
  have hCdet := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hC)
  apply hCdet
  change ((Complex.ofRealHom.mapMatrix A)).det = 0
  rw [← RingHom.map_det, hz, map_zero]

private def vectorVARLagProjection {m p : ℕ} (l : Fin p) :
    EuclideanSpace ℝ (Fin p × Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => EuclideanSpace.proj (𝕜 := ℝ) (l,i))

/-- ECON Theorem 16.16. The finite level correction as a linear function
of the next observation's stationary lag vector. -/
def vectorVARCorrectionCLM {m p : ℕ} (D : Fin p → Matrix (Fin m) (Fin m) ℝ) :
    EuclideanSpace ℝ (Fin p × Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  ∑ j, (Matrix.toEuclideanCLM (𝕜 := ℝ) (D j)).comp
    (∑ l : Fin (j.val+1), vectorVARLagProjection (⟨l.val, l.isLt.trans_le (Nat.succ_le_of_lt j.isLt)⟩ : Fin p))

/-- ECON Theorem 16.16. The level correction equals the indicated linear readout of the lag vector. -/
theorem vectorVAR_level_correction_eq_lag {Ω : Type*} {m p : ℕ} (Y : VectorSeries Ω m)
    (D : Fin p → Matrix (Fin m) (Fin m) ℝ) (t : ℤ) (ω : Ω) :
    vectorVARLevelCorrection Y D t ω = vectorVARCorrectionCLM D (vectorVARLag p Y (t+1) ω) := by
  unfold vectorVARLevelCorrection vectorVARCorrectionCLM
  simp only [_root_.sum_apply, ContinuousLinearMap.comp_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun l : ℕ => Y (t-l) ω - Y (t-l-1) ω)]
  refine Finset.sum_congr rfl fun l _ => ?_
  apply PiLp.ext
  intro i
  change (Y (t-l.val) ω - Y (t-l.val-1) ω).ofLp i =
    (Y (t+1-l.val-1) ω-Y (t+1-l.val-2) ω).ofLp i
  rw [show t+1-(l.val:ℤ)-1 = t-l.val by omega,show t+1-(l.val:ℤ)-2 = t-l.val-1 by omega]

/-- ECON Theorem 16.16. The correction has a stationary square-integrable norm. -/
theorem vectorVAR_level_correction_norm_moments {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m p : ℕ} {Y e : VectorSeries Ω m}
    {D : Fin p → Matrix (Fin m) (Fin m) ℝ} {F : Filtration ℤ mΩ}
    (hM : StationaryErgodicMDS P e F) (hY : ∀ t, Measurable (Y t))
    (hFourth : MemLp (e 0) 4 P) (hAR : stableVectorDifferenceAR P Y e D)
    (hBound : ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ t : ℤ,
      eLpNorm (fun ω => Y t ω - Y (t-1) ω) 2 P ≤ C) :
    ∀ t, Measurable (fun ω => ‖vectorVARLevelCorrection Y D t ω‖) ∧
      MemLp (fun ω => ‖vectorVARLevelCorrection Y D t ω‖) 2 P ∧
      IdentDistrib (fun ω => ‖vectorVARLevelCorrection Y D t ω‖)
        (fun ω => ‖vectorVARLevelCorrection Y D 0 ω‖) P P := by
  let Z := vectorVARLag p Y
  let C := vectorVARCorrectionCLM D
  obtain ⟨_,hZ⟩ := vectorVAR_lag_moment_predictability hM hAR hBound hFourth
  have hm (t : ℤ) : Measurable (Z t) := measurable_vectorVARLag hY p t
  have hErg := vectorVAR_lag_ergodic hM hY hAR hBound hFourth
  intro t
  simp_rw [vectorVAR_level_correction_eq_lag]
  refine ⟨(C.continuous.measurable.comp (hm (t+1))).norm,?_,?_⟩
  · exact (C.comp_memLp' ((hZ (t+1)).1.mono_exponent (by norm_num))).norm
  · exact (((strictlyStationary_identDistrib hm hErg.toMeasurePreserving (t+1)).trans
      (strictlyStationary_identDistrib hm hErg.toMeasurePreserving 1).symm).comp
      C.continuous.measurable.norm)

private theorem vectorVAR_transformed_partialSum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m p : ℕ} {Y e : VectorSeries Ω m} {D : Fin p → Matrix (Fin m) (Fin m) ℝ}
    (hAR : stableVectorDifferenceAR P Y e D) (s : ℤ) :
    let A := Matrix.toEuclideanCLM (𝕜 := ℝ) (1-∑ j, D j)
    let V := vectorVARLevelCorrection Y D
    let J (t : ℤ) (ω : Ω) := A (Y t ω) + V t ω
    ∀ᵐ ω ∂P, ∀ n : ℕ,
      vectorPartialSum (fun t => e (t+s)) n ω = J ((n:ℤ)+s) ω - J s ω := by
  intro A V J
  filter_upwards [ae_all_iff.mpr (vectorVARLevelCorrection_increment hAR)] with ω hw
  intro n
  induction n with
  | zero => simp [vectorPartialSum]
  | succ n ih =>
    have hs := hw ((↑(n+1):ℤ)+s)
    change J ((↑(n+1):ℤ)+s) ω - J ((↑(n+1):ℤ)+s-1) ω = e ((↑(n+1):ℤ)+s) ω at hs
    rw [show (↑(n+1):ℤ)+s-1 = (n:ℤ)+s by push_cast; omega] at hs
    unfold vectorPartialSum at ih ⊢
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    push_cast at hs ⊢
    rw [ih,← hs]
    abel

/-- ECON Theorem 16.16. The exact shifted level identity after undoing
the difference polynomial at one. -/
theorem vectorVAR_level_identity_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m p : ℕ} {Y e : VectorSeries Ω m} {D : Fin p → Matrix (Fin m) (Fin m) ℝ}
    (hAR : stableVectorDifferenceAR P Y e D) (s : ℤ) :
    let T := Matrix.toEuclideanCLM (𝕜 := ℝ) (1-∑ j, D j)⁻¹
    let K (ω : Ω) := Y s ω + T (vectorVARLevelCorrection Y D s ω)
    ∀ᵐ ω ∂P, ∀ n : ℕ, Y ((n:ℤ)+s) ω =
      T (vectorPartialSum (fun t => e (t+s)) n ω) -
        T (vectorVARLevelCorrection Y D ((n:ℤ)+s) ω) + K ω := by
  intro T K
  let D1 : Matrix (Fin m) (Fin m) ℝ := 1-∑ j, D j
  let A := Matrix.toEuclideanCLM (𝕜 := ℝ) D1
  have hd : IsUnit D1.det := (Matrix.isUnit_iff_isUnit_det D1).mp (vectorVAR_longRun_isUnit hAR)
  have hTA (x : EuclideanSpace ℝ (Fin m)) : T (A x) = x := by
    apply PiLp.ext
    intro i
    change (D1⁻¹ *ᵥ (D1 *ᵥ x.ofLp)) i = x.ofLp i
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hd,Matrix.one_mulVec]
  filter_upwards [vectorVAR_transformed_partialSum hAR s] with ω hw
  intro n
  have h := congrArg T (hw n)
  change T _ = T (A (Y ((n:ℤ)+s) ω) + vectorVARLevelCorrection Y D ((n:ℤ)+s) ω -
    (A (Y s ω) + vectorVARLevelCorrection Y D s ω)) at h
  rw [map_sub,map_add,map_add,hTA,hTA] at h
  dsimp only [K]
  rw [h]
  abel

/-- ECON Theorem 16.16. The shifted normalized levels are close in
probability to the innovation partial sums multiplied by the long-run VAR multiplier. -/
theorem vectorVAR_level_paths_close {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m p : ℕ} {Y e : VectorSeries Ω m}
    {D : Fin p → Matrix (Fin m) (Fin m) ℝ} {F : Filtration ℤ mΩ}
    (hM : StationaryErgodicMDS P e F) (hY : ∀ t, Measurable (Y t))
    (hFourth : MemLp (e 0) 4 P) (hAR : stableVectorDifferenceAR P Y e D)
    (hBound : ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ t : ℤ,
      eLpNorm (fun ω => Y t ω - Y (t-1) ω) 2 P ≤ C)
    (s : ℤ) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => P.real {ω | ε ≤ dist
      (brownianSpatialMap (1-∑ j, D j)⁻¹ (normalizedPartialSumPath (fun t => e (t+s)) n ω))
      (normalizedLevelPath (fun t => Y (t+s)) n ω)}) atTop (𝓝 0) := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) (1-∑ j, D j)⁻¹
  let V := vectorVARLevelCorrection Y D
  let R (ω : Ω) := ‖T‖ * ‖V s ω‖ + ‖Y s ω + T (V s ω)‖
  have hV (t : ℤ) : Measurable (V t) := by
    change Measurable (fun ω => vectorVARLevelCorrection Y D t ω)
    simp_rw [vectorVAR_level_correction_eq_lag]
    exact (vectorVARCorrectionCLM D).continuous.measurable.comp (measurable_vectorVARLag hY p (t+1))
  have hR : Measurable R := ((hV s).norm.const_mul _).add
    (((hY s).add (T.continuous.measurable.comp (hV s))).norm)
  let base (n : ℕ) (ω : Ω) := (Real.sqrt n)⁻¹ * R ω
  have hBase : TendstoInMeasure P base atTop 0 := adf_fixed_div_sqrt_tendstoInMeasure hR
  let M (n : ℕ) (ω : Ω) :=
    (Real.sqrt n)⁻¹ * (((Finset.range n).sup (fun j => ‖V (s+j+1) ω‖₊) : ℝ≥0) : ℝ)
  have hMax : TendstoInMeasure P M atTop 0 := by
    have hNN (x : EuclideanSpace ℝ (Fin m)) : ‖‖x‖‖₊ = ‖x‖₊ := by apply NNReal.eq; simp
    simpa only [M,V,hNN] using adf_correction_max_tendstoInMeasure
      (fun t ω => ‖V t ω‖) (vectorVAR_level_correction_norm_moments hM hY hFourth hAR hBound) s
  have hBoundDist (n : ℕ) : ∀ᵐ ω ∂P, dist
      (brownianSpatialMap (1-∑ j, D j)⁻¹ (normalizedPartialSumPath (fun t => e (t+s)) n ω))
      (normalizedLevelPath (fun t => Y (t+s)) n ω) ≤ ‖T‖ * M n ω + base n ω := by
    filter_upwards [vectorVAR_level_identity_ae hAR s] with ω hw
    rw [dist_comm,dist_eq_norm]
    apply lp.norm_le_of_forall_le (by unfold M base R; positivity)
    rintro ⟨t,i⟩
    let j := (seriesGridIndex n t).val
    let a := (Real.sqrt n)⁻¹
    have ha : 0 ≤ a := by positivity
    change ‖(a • Y ((j:ℤ)+s) ω).ofLp i -
      (T (a • vectorPartialSum (fun t => e (t+s)) j ω)).ofLp i‖ ≤ _
    rw [map_smul]
    have hs : (a • Y ((j:ℤ)+s) ω).ofLp i - (a • T (vectorPartialSum (fun t => e (t+s)) j ω)).ofLp i =
        (a • (Y ((j:ℤ)+s) ω - T (vectorPartialSum (fun t => e (t+s)) j ω))).ofLp i := by
      change a * _ - a * _ = a * (_ - _)
      ring
    rw [hs]
    refine (PiLp.norm_apply_le _ i).trans ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha,hw]
    let K := Y s ω + T (V s ω)
    have he : T (vectorPartialSum (fun t => e (t+s)) j ω) - T (V ((j:ℤ)+s) ω) + K -
        T (vectorPartialSum (fun t => e (t+s)) j ω) = -T (V ((j:ℤ)+s) ω)+K := by abel
    rw [he]
    have hv : ‖V ((j:ℤ)+s) ω‖ ≤
        (((Finset.range n).sup (fun l => ‖V (s+l+1) ω‖₊) : ℝ≥0) : ℝ) + ‖V s ω‖ := by
      have hj : j ≤ n := Nat.le_of_lt_succ (seriesGridIndex n t).isLt
      by_cases hj0 : j = 0
      · rw [hj0,Nat.cast_zero,zero_add]
        exact le_add_of_nonneg_left NNReal.zero_le_coe
      · let l := j-1
        have hl : l ∈ Finset.range n := Finset.mem_range.mpr (by dsimp [l]; omega)
        have hN : ‖V (s+l+1) ω‖₊ ≤ (Finset.range n).sup (fun l => ‖V (s+l+1) ω‖₊) :=
          Finset.le_sup (f := fun l : ℕ => ‖V (s+l+1) ω‖₊) hl
        have he : ((j:ℤ)+s) = s+l+1 := by
          have hl' : l+1 = j := by dsimp [l]; omega
          exact_mod_cast (by omega : (j:ℤ)+s = s+(l:ℤ)+1)
        rw [he]
        exact (NNReal.coe_le_coe.mpr hN).trans (le_add_of_nonneg_right (norm_nonneg _))
    calc
      _ ≤ a * (‖T (V ((j:ℤ)+s) ω)‖+‖K‖) := by
        simpa only [norm_neg] using mul_le_mul_of_nonneg_left (norm_add_le (-T (V ((j:ℤ)+s) ω)) K) ha
      _ ≤ a * (‖T‖ * ((((Finset.range n).sup (fun l => ‖V (s+l+1) ω‖₊) : ℝ≥0) : ℝ)+‖V s ω‖)+‖K‖) :=
        mul_le_mul_of_nonneg_left (add_le_add
          ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _))) le_rfl) ha
      _ = _ := by dsimp [a,M,base,R,K]; ring
  have hB := (tendstoInMeasure_iff_measureReal_norm.mp hBase) (ε/2) (by positivity)
  have hM' := (tendstoInMeasure_iff_measureReal_norm.mp hMax) (ε/(2*(‖T‖+1))) (by positivity)
  simp only [Pi.zero_apply,sub_zero] at hB hM'
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    (by simpa only [add_zero] using hB.add hM')
  apply Eventually.of_forall
  intro n
  let E := {ω | ε/2 ≤ ‖base n ω‖}
  let B := {ω | ε/(2*(‖T‖+1)) ≤ ‖M n ω‖}
  have hSub : {ω | ε ≤ dist
      (brownianSpatialMap (1-∑ j, D j)⁻¹ (normalizedPartialSumPath (fun t => e (t+s)) n ω))
      (normalizedLevelPath (fun t => Y (t+s)) n ω)} ≤ᵐ[P] E ∪ B := by
    filter_upwards [hBoundDist n] with ω hw hDist
    by_contra hn
    have hEn : base n ω < ε/2 :=
      (le_abs_self _).trans_lt (lt_of_not_ge fun hbad => hn (Or.inl hbad))
    have hBn : M n ω < ε/(2*(‖T‖+1)) :=
      (le_abs_self _).trans_lt (lt_of_not_ge fun hbad => hn (Or.inr hbad))
    have hBn0 : 0 ≤ M n ω := by unfold M; positivity
    have hProd : ‖T‖ * M n ω < ε/2 := by
      have hx := (lt_div_iff₀ (show 0 < 2*(‖T‖+1) by positivity)).mp hBn
      nlinarith only [hx,hBn0]
    change ε ≤ _ at hDist
    linarith only [hDist,hw,hEn,hProd]
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hSub)).trans (measureReal_union_le _ _)



/-- ECON Theorem 16.16. A stable vector VAR in differences with centered
innovations has centered stationary difference lags. -/
theorem vectorVAR_lag_centered {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m p : ℕ} {Y e : VectorSeries Ω m}
    {D : Fin p → Matrix (Fin m) (Fin m) ℝ} {F : Filtration ℤ mΩ}
    (hM : StationaryErgodicMDS P e F) (hY : ∀ t, Measurable (Y t))
    (hFourth : MemLp (e 0) 4 P) (hAR : stableVectorDifferenceAR P Y e D)
    (hBound : ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ t : ℤ,
      eLpNorm (fun ω => Y t ω - Y (t-1) ω) 2 P ≤ C) (t : ℤ) :
    ∫ ω, vectorVARLag p Y t ω ∂P = 0 := by
  by_cases hp : 0 < p
  · let d (t : ℤ) (ω : Ω) := Y t ω - Y (t-1) ω
    let I (t : ℤ) := ∫ ω, d t ω ∂P
    let Z := vectorVARLag p Y
    let l : Fin p := ⟨0,hp⟩
    let R := vectorVARLagProjection (m := m) l
    have hDproj (t : ℤ) (ω : Ω) : R (Z (t+1) ω) = d t ω := by
      apply PiLp.ext
      intro i
      change (Y (t+1-(l.val:ℤ)-1) ω-Y (t+1-(l.val:ℤ)-2) ω).ofLp i =
        (Y t ω-Y (t-1) ω).ofLp i
      rw [show t+1-(l.val:ℤ)-1 = t by simp [l],show t+1-(l.val:ℤ)-2 = t-1 by simp [l]; omega]
    have hZ (t : ℤ) : Measurable (Z t) := measurable_vectorVARLag hY p t
    have hE := vectorVAR_lag_ergodic hM hY hAR hBound hFourth
    have hMean (t : ℤ) : I t = I 0 := by
      have h := (((strictlyStationary_identDistrib hZ hE.toMeasurePreserving (t+1)).trans
        (strictlyStationary_identDistrib hZ hE.toMeasurePreserving 1).symm).comp R.continuous.measurable).integral_eq
      have h0 (ω : Ω) : R (Z 1 ω) = d 0 ω := by simpa only [zero_add] using hDproj 0 ω
      simpa only [I,Function.comp_def,hDproj,h0] using h
    obtain ⟨_,hMom⟩ := vectorVAR_lag_moment_predictability hM hAR hBound hFourth
    obtain ⟨C,hC,hBound'⟩ := hBound
    have hDI (t : ℤ) : Integrable (d t) P := by
      have hMlp : MemLp (d t) 2 P :=
        memLp_iff.mpr ((hBound' t).trans_lt hC)
      exact hMlp.integrable (by norm_num)
    let A (j : Fin p) := Matrix.toEuclideanCLM (𝕜 := ℝ) (D j)
    have hRec : d 0 =ᵐ[P] fun ω => e 0 ω + ∑ j, A j (d (-(j.val:ℤ)-1) ω) := by
      filter_upwards [hAR.2 0] with ω hw
      change _ = e 0 ω + ∑ j, WithLp.toLp 2 (D j *ᵥ (Y (-(j.val:ℤ)-1) ω -
        Y (-(j.val:ℤ)-1-1) ω).ofLp)
      simpa only [d,zero_sub,show ∀ j : Fin p, -(j.val:ℤ)-1-1 = -j.val-2 by intro j; omega] using hw
    have heI := (hM.square_integrable 0).integrable (by norm_num)
    have he0 : (∫ ω, e 0 ω ∂P) = 0 := by
      rw [← integral_condExp (F.le ((0:ℤ)-1))]
      exact integral_eq_zero_of_ae (hM.zero_conditional_mean 0)
    have hInt (j : Fin p) : Integrable (fun ω => A j (d (-(j.val:ℤ)-1) ω)) P :=
      (A j).integrable_comp (hDI _)
    have hSame := integral_congr_ae hRec
    rw [integral_add heI (integrable_finsetSum _ fun j _ => hInt j),he0,zero_add,
      integral_finsetSum _ fun j _ => hInt j] at hSame
    have hAmean (j : Fin p) : (∫ ω, A j (d (-(j.val:ℤ)-1) ω) ∂P) = A j (I 0) := by
      rw [(A j).integral_comp_comm (hDI _)]
      change A j (I (-(j.val:ℤ)-1)) = A j (I 0)
      rw [hMean]
    simp_rw [hAmean] at hSame
    change I 0 = ∑ j, A j (I 0) at hSame
    have hZero : Matrix.toEuclideanCLM (𝕜 := ℝ) (1-∑ j, D j) (I 0) = 0 := by
      rw [show Matrix.toEuclideanCLM (𝕜 := ℝ) (1-∑ j, D j) = 1-∑ j, A j by
        simp only [A,map_sub,map_one,map_sum]]
      simp only [_root_.sub_apply,one_apply_eq_self,_root_.sum_apply]
      exact sub_eq_zero.mpr hSame
    have hUnit := (Matrix.isUnit_iff_isUnit_det _).mp (vectorVAR_longRun_isUnit hAR)
    have h0 : I 0 = 0 := by
      have h := congrArg (fun x : EuclideanSpace ℝ (Fin m) => x.ofLp) hZero
      change (1-∑ j, D j) *ᵥ (I 0).ofLp = 0 at h
      have h' := congrArg (fun x : Fin m → ℝ => (1-∑ j, D j)⁻¹ *ᵥ x) h
      rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hUnit,Matrix.one_mulVec,Matrix.mulVec_zero] at h'
      exact PiLp.ext (fun i => congrFun h' i)
    have hZI : Integrable (Z t) P := (hMom t).1.integrable (by norm_num)
    apply PiLp.ext
    intro ji
    let L := EuclideanSpace.proj (𝕜 := ℝ) ji.2
    change (EuclideanSpace.proj (𝕜 := ℝ) ji) (∫ ω, Z t ω ∂P) = 0
    rw [← (EuclideanSpace.proj (𝕜 := ℝ) ji).integral_comp_comm hZI]
    change (∫ ω, (Y (t-ji.1.val-1) ω - Y (t-ji.1.val-2) ω).ofLp ji.2 ∂P) = 0
    rw [show t-(ji.1.val:ℤ)-2 = t-ji.1.val-1-1 by omega]
    change (∫ ω, L (d (t-ji.1.val-1) ω) ∂P) = 0
    rw [L.integral_comp_comm (hDI _)]
    change L (I (t-ji.1.val-1)) = 0
    rw [hMean,h0,map_zero]
  · apply PiLp.ext
    intro j
    exact (hp (Nat.zero_le j.1.val |>.trans_lt j.1.isLt)).elim

end Hansen_METRICS.Ch16
