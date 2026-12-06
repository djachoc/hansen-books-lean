import Hansen_METRICS.Ch23.ThresholdLocalScore

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set AsymptoticStatistics.EmpiricalProcess
open scoped BigOperators

namespace Hansen_METRICS.Ch23

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). Under the zero conditional marked-error mean, the empirical-process
coordinate is exactly the normalized raw score sum in the finite threshold
profile decomposition. -/
theorem threshold_profile_score_readout {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {q z : Ω → ℝ} (hq : Measurable q)
    (hz : Integrable z P)
    (hzero : P[z | MeasurableSpace.comap q inferInstance] =ᵐ[P] 0)
    (γ : ℝ) {h : ℝ} (_hh : 0 < h) (u v : ℝ) (n : ℕ) (X : Fin n → Ω) :
    empiricalProcess P n X (thresholdLocalScore q z γ h u v) =
      (Real.sqrt ((n : ℝ)*h))⁻¹ * ∑ i, (thresholdLocalBin q γ h u v).indicator z (X i) := by
  let A := thresholdLocalBin q γ h u v
  let H := MeasurableSpace.comap q inferInstance
  let _ : MeasurableSpace Ω := mΩ
  have hAm : MeasurableSet A := thresholdLocalBin_measurableSet hq _ _ _ _
  have hAH : MeasurableSet[H] A :=
    ⟨(fun t : ℝ => (t-γ)/h) ⁻¹' Ico u v,
      ((measurable_id.sub_const γ).div_const _) measurableSet_Ico, rfl⟩
  have hI : (∫ ω in A, z ω ∂P) = 0 := by
    rw [← setIntegral_condExp hq.comap_le hz hAH,
      integral_congr_ae (ae_restrict_of_ae hzero)]
    simp only [Pi.zero_apply, integral_zero]
  have hn0 : (∫ ω, thresholdLocalScore q z γ h u v ω ∂P) = 0 := by
    simp only [thresholdLocalScore]
    rw [integral_const_mul, integral_indicator hAm, hI, mul_zero]
  by_cases hn : n = 0
  · subst n
    simp
  have hnp : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hFactor : Real.sqrt (n : ℝ) * (n : ℝ)⁻¹ = (Real.sqrt (n : ℝ))⁻¹ := by
    rw [show (n : ℝ)⁻¹ = (Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (n : ℝ))⁻¹ by
      rw [← mul_inv, Real.mul_self_sqrt hnp.le],
      ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hnp).ne', one_mul]
  rw [empiricalProcess, hn0, sub_zero, empiricalAvg, Real.sqrt_mul hnp.le, mul_inv]
  simp only [thresholdLocalScore, ← Finset.mul_sum]
  rw [← mul_assoc, hFactor]
  ring

end Hansen_METRICS.Ch23
