import Hansen_METRICS.Ch16.BrownianSpatialTransform
import Hansen_METRICS.Ch16.BeveridgeNelsonDecomposition
import Hansen_METRICS.Ch06.AsymptoticReview
import StatLean.AsymptoticStatistics.ForMathlib.WeakConvergence.OuterSlutsky
import StatLean.AsymptoticStatistics.ForMathlib.WeakConvergence.OuterFiniteProduct

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped Topology ENNReal NNReal Matrix Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch16

private theorem beveridgeNelson_level_identity_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m : ℕ} (Y e : VectorSeries Ω m) (D E U : ℤ → TimeSeriesL2 P m)
    (T : Matrix (Fin m) (Fin m) ℝ)
    (hE : ∀ t, E t =ᵐ[P] e t)
    (hDiff : ∀ t, D t =ᵐ[P] fun ω => Y t ω - Y (t-1) ω)
    (hBN : ∀ t : ℤ, D t = woldApply T (E t) + U t - U (t-1)) :
    ∀ᵐ ω ∂P, ∀ n : ℕ,
      Y n ω = Matrix.toEuclideanCLM (𝕜 := ℝ) T (vectorPartialSum e n ω) +
        U n ω + (Y 0 ω - U 0 ω) := by
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) T
  have hstep (t : ℤ) : ∀ᵐ ω ∂P, Y t ω - Y (t-1) ω =
      L (e t ω) + U t ω - U (t-1) ω := by
    have h1 := Lp.coeFn_sub (woldApply T (E t) + U t) (U (t-1))
    have h2 := Lp.coeFn_add (woldApply T (E t)) (U t)
    have h3 : woldApply T (E t) =ᵐ[P] fun ω => L (E t ω) := L.coeFn_compLp (E t)
    filter_upwards [hDiff t, h1, h2, h3, hE t] with ω hb h1 h2 h3 he
    change D t ω = _ at hb
    rw [← hb, hBN t]
    rw [h1]
    change (woldApply T (E t) + U t) ω - U (t-1) ω = _
    change (woldApply T (E t) + U t) ω = woldApply T (E t) ω + U t ω at h2
    rw [h2, h3, he]
  filter_upwards [ae_all_iff.mpr hstep] with ω hω
  intro n
  induction n with
  | zero => simp [vectorPartialSum]
  | succ n ih =>
    have hc : (↑(n + 1) : ℤ) - 1 = ↑n := by omega
    have h := hω (↑(n + 1) : ℤ)
    rw [hc] at h
    have hs : vectorPartialSum e (n+1) ω = vectorPartialSum e n ω + e (↑(n+1) : ℤ) ω := by
      simp only [vectorPartialSum, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, Nat.cast_add,
        Nat.cast_one]
    rw [hs, map_add]
    change Y (↑(n+1)) ω = L (vectorPartialSum e n ω) + L (e (↑(n+1)) ω) +
      U (↑(n+1)) ω + (Y 0 ω - U 0 ω)
    rw [ih] at h
    exact (sub_eq_iff_eq_add.mp h).trans (by abel)

private def transitoryMaximum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}
    (U : ℤ → TimeSeriesL2 P m) (n : ℕ) (ω : Ω) : ℝ :=
  (Real.sqrt n)⁻¹ *
    (((Finset.range n).sup (fun i => ‖U (↑(i+1) : ℤ) ω‖₊) : ℝ≥0) : ℝ)

private theorem transitoryMaximum_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ}
    (U : ℤ → TimeSeriesL2 P m) (hU : StrictStationaryL2 U) :
    TendstoInMeasure P (transitoryMaximum U) atTop 0 := by
  have ident (i : ℕ) : IdentDistrib (⇑(U (↑(i+1) : ℤ))) (⇑(U 1)) P P :=
    (stationary_L2_identDistrib U hU _).trans (stationary_L2_identDistrib U hU 1).symm
  have hInt : MemLp (fun ω => ‖U 1 ω‖ ^ (2 : ℝ)) 1 P := by
    simpa using (Lp.memLp (U 1)).norm_rpow (by norm_num) (by norm_num)
  have hUI : UniformIntegrable (fun (i : ℕ) ω => ‖U (↑(i+1) : ℤ) ω‖ ^ (2 : ℝ)) 1 P := by
    exact MemLp.uniformIntegrable_of_identDistrib (j := 0) le_rfl ENNReal.one_ne_top hInt
      (fun i => (ident i).comp (measurable_norm.pow_const _))
  have h := Ch06.theorem_6_15_uniformIntegrable (Y := fun i ω => ‖U (↑(i+1) : ℤ) ω‖)
    (by norm_num : (0 : ℝ) < 2) (by simpa only [abs_norm] using hUI)
  have hn (x : EuclideanSpace ℝ (Fin m)) : ‖‖x‖‖₊ = ‖x‖₊ := by
    apply NNReal.eq
    simp
  have hs (n : ℕ) : (Real.sqrt n)⁻¹ = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg (Nat.cast_nonneg n)]
  have hfun : transitoryMaximum U = fun (n : ℕ) (ω : Ω) =>
      (n : ℝ) ^ (-(1 / 2 : ℝ)) *
        (((Finset.range n).sup fun i => ‖U (↑(i+1) : ℤ) ω‖₊ : ℝ≥0) : ℝ) := by
    funext n ω
    unfold transitoryMaximum
    rw [hs]
  rw [hfun, show (0 : Ω → ℝ) = (fun _ => (0 : ℝ)) by
    funext ω
    exact Pi.zero_apply ω]
  simpa only [hn] using h

private theorem path_step_difference_le {m : ℕ} (n : ℕ)
    (A : Matrix (Fin m) (Fin m) ℝ)
    (x y : ℕ → EuclideanSpace ℝ (Fin m)) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ j ≤ n, ‖y j - Matrix.toEuclideanCLM (𝕜 := ℝ) A (x j)‖ ≤ c) :
    dist (brownianSpatialMap A (seriesStepPath n x)) (seriesStepPath n y) ≤ c := by
  rw [dist_comm, dist_eq_norm]
  apply lp.norm_le_of_forall_le hc
  rintro ⟨t, i⟩
  let j := seriesGridIndex n t
  change ‖(y j.val).ofLp i - ∑ l : Fin m, A i l * (x j.val).ofLp l‖ ≤ c
  have he : (Matrix.toEuclideanCLM (𝕜 := ℝ) A (x j.val)).ofLp i =
      ∑ l : Fin m, A i l * (x j.val).ofLp l := rfl
  rw [← he]
  exact (PiLp.norm_apply_le (y j.val - Matrix.toEuclideanCLM (𝕜 := ℝ) A (x j.val)) i).trans
    (h j.val (Nat.le_of_lt_succ j.isLt))

set_option maxHeartbeats 1000000 in
private theorem beveridgeNelson_normalized_paths_close {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} (Y e : VectorSeries Ω m)
    (D E : ℤ → TimeSeriesL2 P m) (θ : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (hA : Assumption16_1 D E θ) (hE : ∀ t, E t =ᵐ[P] e t)
    (hY : ∀ t, Measurable (Y t))
    (hDiff : ∀ t, D t =ᵐ[P] fun ω => Y t ω - Y (t-1) ω) (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun n => P.real {ω | δ ≤
      dist (brownianSpatialMap (∑' j, θ j) (normalizedPartialSumPath e n ω))
        (normalizedLevelPath Y n ω)}) atTop (𝓝 0) := by
  let T := ∑' j, θ j
  have hEbounded (t : ℤ) : ‖E t‖ ≤ ‖E 0‖ := by
    simp only [Lp.norm_def, (stationary_L2_identDistrib E hA.innovations_stationary t).eLpNorm_eq,
      le_refl]
  obtain ⟨U, hUsum, hBN⟩ := beveridgeNelson_transitory_L2 D E hA hEbounded
  have hU : StrictStationaryL2 U := strictlyStationary_wold_filter (beveridgeNelsonCoefficient θ) E U
    (beveridgeNelson_coefficient_summable hA.tail_norm_series) hA.innovations_stationary hUsum
  have hId := beveridgeNelson_level_identity_ae Y e D E U T hE hDiff hBN
  let R (ω : Ω) := ‖U 0 ω‖ + ‖Y 0 ω - U 0 ω‖
  let base (n : ℕ) (ω : Ω) := (Real.sqrt n)⁻¹ * R ω
  have htbase : TendstoInMeasure P base atTop 0 := by
    apply tendstoInMeasure_of_tendsto_ae
    · intro n
      exact (aestronglyMeasurable_const.mul ((Lp.aestronglyMeasurable (U 0)).norm.add
        (((hY 0).aestronglyMeasurable.sub (Lp.aestronglyMeasurable (U 0))).norm)))
    · refine ae_of_all _ fun ω => ?_
      have ht : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      simpa only [base, zero_mul, Pi.zero_apply] using ht.mul_const (R ω)
  have htmax := transitoryMaximum_tendstoInMeasure U hU
  have hdist (n : ℕ) : ∀ᵐ ω ∂P,
      dist (brownianSpatialMap T (normalizedPartialSumPath e n ω))
        (normalizedLevelPath Y n ω) ≤ transitoryMaximum U n ω + base n ω := by
    filter_upwards [hId] with ω hω
    let a := (Real.sqrt n)⁻¹
    apply path_step_difference_le n T
      (fun j => a • vectorPartialSum e j ω) (fun j => a • Y j ω)
      (transitoryMaximum U n ω + base n ω) (by dsimp [base, R, transitoryMaximum]; positivity)
    intro j hj
    rw [map_smul, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by dsimp [a]; positivity),
      hω j]
    have hEq : Matrix.toEuclideanCLM (𝕜 := ℝ) T (vectorPartialSum e j ω) +
        U j ω + (Y 0 ω - U 0 ω) -
        Matrix.toEuclideanCLM (𝕜 := ℝ) T (vectorPartialSum e j ω) =
        U j ω + (Y 0 ω - U 0 ω) := by abel
    rw [hEq]
    have hUb : ‖U j ω‖ ≤ (((Finset.range n).sup (fun i => ‖U (↑(i+1) : ℤ) ω‖₊) : ℝ≥0) : ℝ) +
        ‖U 0 ω‖ := by
      cases j with
      | zero => simpa only [Nat.cast_zero] using
          (le_add_of_nonneg_left (show 0 ≤ (((Finset.range n).sup
            (fun i => ‖U (↑(i+1) : ℤ) ω‖₊) : ℝ≥0) : ℝ) from NNReal.zero_le_coe))
      | succ j =>
        have hj' : j ∈ Finset.range n := Finset.mem_range.mpr (Nat.lt_of_succ_le hj)
        have hu : ‖U (↑(j+1) : ℤ) ω‖₊ ≤
            (Finset.range n).sup (fun i => ‖U (↑(i+1) : ℤ) ω‖₊) := Finset.le_sup (f := fun i : ℕ => ‖U (↑(i+1) : ℤ) ω‖₊) hj'
        have huR : ‖U (↑(j+1) : ℤ) ω‖ ≤ _ := NNReal.coe_le_coe.mpr hu
        exact huR.trans (le_add_of_nonneg_right (norm_nonneg _))
    calc
      _ ≤ a * (‖U j ω‖ + ‖Y 0 ω - U 0 ω‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (by dsimp [a]; positivity)
      _ ≤ _ := by
        dsimp [transitoryMaximum, base, R]
        rw [← mul_add]
        dsimp [a]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simp only [Nat.cast_add, Nat.cast_one] at hUb
        linarith only [hUb]
  have hA0 := (tendstoInMeasure_iff_measureReal_norm.mp htmax) (δ/2) (by positivity)
  have hB0 := (tendstoInMeasure_iff_measureReal_norm.mp htbase) (δ/2) (by positivity)
  have hA' : Tendsto (fun n => P.real {ω | δ/2 ≤ ‖transitoryMaximum U n ω‖}) atTop (𝓝 0) := by
    simpa only [Pi.zero_apply, sub_zero] using hA0
  have hB' : Tendsto (fun n => P.real {ω | δ/2 ≤ ‖base n ω‖}) atTop (𝓝 0) := by
    simpa only [Pi.zero_apply, sub_zero] using hB0
  have hSum := hA'.add hB'
  rw [add_zero] at hSum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSum
    (fun _ => ENNReal.toReal_nonneg) ?_
  intro n
  let A := {ω | δ/2 ≤ ‖transitoryMaximum U n ω‖}
  let B := {ω | δ/2 ≤ ‖base n ω‖}
  have hs : {ω | δ ≤ dist (brownianSpatialMap T (normalizedPartialSumPath e n ω))
      (normalizedLevelPath Y n ω)} ≤ᵐ[P] A ∪ B := by
    filter_upwards [hdist n] with ω hω hw
    by_contra! hout
    have ha : ‖transitoryMaximum U n ω‖ < δ/2 := not_le.mp (fun h => hout (Or.inl h))
    have hb : ‖base n ω‖ < δ/2 := not_le.mp (fun h => hout (Or.inr h))
    rw [Real.norm_eq_abs] at ha hb
    have ha' := (le_abs_self (transitoryMaximum U n ω)).trans_lt ha
    have hb' := (le_abs_self (base n ω)).trans_lt hb
    change δ ≤ _ at hw
    linarith
  calc
    _ ≤ P.real (A ∪ B) := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hs)
    _ ≤ P.real A + P.real B := measureReal_union_le _ _

/-- The Beveridge-Nelson transitory term leaves the Brownian limit unchanged
in the uniform path metric. The initial level only needs measurability. -/
theorem integratedWold_from_brownianPartialSums {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} (Y e : VectorSeries Ω m)
    (D E : ℤ → TimeSeriesL2 P m) (θ : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (hA : Assumption16_1 D E θ) (hE : ∀ t, E t =ᵐ[P] e t)
    (hY : ∀ t, Measurable (Y t))
    (hDiff : ∀ t, D t =ᵐ[P] fun ω => Y t ω - Y (t-1) ω)
    (hS : (seriesLagCovariance P e 0).PosSemidef)
    {ν : Measure (UnitPath m)} (hLaw : IsVectorBrownianPathLaw (seriesLagCovariance P e 0) ν)
    (hConv : WeakConvergesOuter (fun _ => P) (normalizedPartialSumPath e) ν) :
    let T := ∑' j, θ j
    ∃ νY : Measure (UnitPath m),
      IsVectorBrownianPathLaw (T * innovationCrossMoment (E 0) (E 0) * Tᵀ) νY ∧
      WeakConvergesOuter (fun _ => P) (normalizedLevelPath Y) νY := by
  let T := ∑' j, θ j
  let G := brownianSpatialMap T
  have hBrown := vectorBrownianPathLaw_map_matrix hS hLaw T
  have hCov : seriesLagCovariance P e 0 = innovationCrossMoment (E 0) (E 0) := by
    ext i j
    apply integral_congr_ae
    filter_upwards [hE 0] with ω hω
    simp [hω]
  have := hBrown.probability
  refine ⟨ν.map G, hCov ▸ hBrown, ?_⟩
  exact (hConv.map G G.continuous G.continuous.measurable.aemeasurable)
    |>.slutsky_of_tendstoInOuterProbability_dist
      (beveridgeNelson_normalized_paths_close Y e D E θ hA hE hY hDiff)

end Hansen_METRICS.Ch16






