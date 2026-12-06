import Hansen_METRICS.Ch16.MixingGridDistributions
import Hansen_METRICS.Ch16.BrownianCanonical
import StatLean.AsymptoticStatistics.ForMathlib.WeakConvergence.OuterSlutsky

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open Hansen_PSE.Ch18 AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped ENNReal Topology Matrix

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.4. The nonstationary partial-sum path of centered
strongly mixing increments satisfies the functional central limit theorem. -/
theorem stationaryMixingIncrements_partialSums_FCLT {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} {u : VectorSeries Ω m} {r : ℝ}
    (h : StationaryMixingIncrements P u r) :
    ∃ ν : Measure (UnitPath m), IsVectorBrownianPathLaw (seriesLongRunCovariance P u) ν ∧
      WeakConvergesOuter (fun _ => P) (normalizedPartialSumPath u) ν := by
  let C := seriesLongRunCovariance P u
  have hC : C.PosSemidef := (stationaryMixingIncrements_endpoint h).2.1
  obtain ⟨ν,hν⟩ := exists_vectorBrownianPathLaw hC
  let _ : IsProbabilityMeasure ν := hν.probability
  have hFDD : FDDConvergesOuter (fun _ => P) (normalizedPartialSumPath u) ν :=
    path_fdd_of_sorted_grid u C h.measurable hν (fun t ht h0 =>
      grid_levels_tendsto_of_blocks u C hC t ht h0 (mixing_grid_blocks_tendsto h t ht))
  exact ⟨ν,hν,result_16_2_functional_central_limit_theorem P (normalizedPartialSumPath u) ν
    hν.tight hFDD (fun ε η hε hη => mixing_path_equicontinuous h hε hη)⟩

private theorem vectorLevel_telescope {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {Y u : VectorSeries Ω m}
    (h : ∀ t, ∀ᵐ ω ∂P, Y t ω - Y (t-1) ω = u t ω) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, Y n ω = vectorPartialSum u n ω + Y 0 ω := by
  filter_upwards [ae_all_iff.mpr h] with ω hw
  intro n
  induction n with
  | zero => simp [vectorPartialSum]
  | succ n ih =>
    have ht := hw ((n : ℤ)+1)
    rw [add_sub_cancel_right] at ht
    have hs : vectorPartialSum u (n+1) ω = vectorPartialSum u n ω + u ((n : ℤ)+1) ω := by
      simp only [vectorPartialSum, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
    rw [Nat.cast_succ, hs, ← add_right_comm, ← ih]
    exact sub_eq_iff_eq_add.mp ht |>.trans (add_comm _ _)

private theorem normalizedLevel_close_partialSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {Y u : VectorSeries Ω m}
    (hY : Measurable (Y 0)) (h : ∀ t, ∀ᵐ ω ∂P, Y t ω - Y (t-1) ω = u t ω) :
    ∀ ε > 0, Tendsto (fun n => P.real {ω | ε ≤ dist (normalizedPartialSumPath u n ω)
      (normalizedLevelPath Y n ω)}) atTop (𝓝 0) := by
  intro ε hε
  let T (n : ℕ) (ω : Ω) := (Real.sqrt n)⁻¹ * ‖Y 0 ω‖
  have hT : TendstoInMeasure P T atTop (fun _ => 0) := by
    apply tendstoInMeasure_of_tendsto_ae (fun n => (hY.norm.const_mul _).aestronglyMeasurable)
    apply Eventually.of_forall
    intro ω
    have hh : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa only [T, zero_mul] using hh.mul_const ‖Y 0 ω‖
  have hTn (n : ℕ) (ω : Ω) : 0 ≤ T n ω := by positivity
  have hB (n : ℕ) : ∀ᵐ ω ∂P,
      dist (normalizedPartialSumPath u n ω) (normalizedLevelPath Y n ω) ≤ T n ω := by
    filter_upwards [vectorLevel_telescope h] with ω hw
    rw [dist_comm, dist_eq_norm]
    apply lp.norm_le_of_forall_le (hTn n ω)
    rintro ⟨t,j⟩
    let k := (seriesGridIndex n t).val
    change ‖(Real.sqrt n)⁻¹ * (Y k ω).ofLp j -
      (Real.sqrt n)⁻¹ * (vectorPartialSum u k ω).ofLp j‖ ≤ _
    rw [hw k, WithLp.ofLp_add, Pi.add_apply, ← mul_sub, add_sub_cancel_left, norm_mul,
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (Y 0 ω) j)
      (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hUpper := (tendstoInMeasure_iff_measureReal_norm.mp hT) ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUpper
    (fun _ => ENNReal.toReal_nonneg) fun n => ?_
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [hB n] with ω hw hω
  change ε ≤ ‖T n ω - 0‖
  rw [sub_zero, Real.norm_of_nonneg (hTn n ω)]
  exact (show ε ≤ _ from hω).trans hw

/-- ECON Theorem 16.4. The normalized level path of stationary strongly
mixing centered increments converges to Brownian motion with the two-sided
long-run covariance. -/
theorem theorem_16_4 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} (Y u : VectorSeries Ω m) {r : ℝ}
    (h : StationaryMixingIncrements P u r) (hY : ∀ t, Measurable (Y t))
    (hDiff : ∀ t, ∀ᵐ ω ∂P, Y t ω - Y (t-1) ω = u t ω) :
    ∃ ν : Measure (UnitPath m), IsVectorBrownianPathLaw (seriesLongRunCovariance P u) ν ∧
      WeakConvergesOuter (fun _ => P) (normalizedLevelPath Y) ν := by
  obtain ⟨ν,hν,hP⟩ := stationaryMixingIncrements_partialSums_FCLT h
  let _ : IsProbabilityMeasure ν := hν.probability
  exact ⟨ν,hν,hP.slutsky_of_tendstoInOuterProbability_dist
    (normalizedLevel_close_partialSum (hY 0) hDiff)⟩

end Hansen_METRICS.Ch16
