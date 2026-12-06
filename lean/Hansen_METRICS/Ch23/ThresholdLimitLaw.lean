import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Distributions.Exponential

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace Hansen_METRICS.Ch23

/-- The candidate threshold-`F` limit is the larger of two independent
exponential random variables, each with rate one half. -/
def thresholdMaxExponentialLaw : Measure ℝ :=
  ((expMeasure (1 / 2)).prod (expMeasure (1 / 2))).map
    (fun xy : ℝ × ℝ => max xy.1 xy.2)

instance : IsProbabilityMeasure thresholdMaxExponentialLaw := by
  let _ : IsProbabilityMeasure (expMeasure (1 / 2)) :=
    isProbabilityMeasure_expMeasure (by norm_num)
  unfold thresholdMaxExponentialLaw
  exact (Measure.isProbabilityMeasure_map_iff
    (Measurable.aemeasurable (by fun_prop : Measurable
      (fun xy : ℝ × ℝ => max xy.1 xy.2)))).2 inferInstance

/-- The exact cumulative distribution function of the threshold candidate law. -/
theorem thresholdMaxExponentialLaw_cdf (x : ℝ) :
    thresholdMaxExponentialLaw.real (Iic x) =
      if x < 0 then 0 else (1 - Real.exp (-x / 2)) ^ 2 := by
  let _ : IsProbabilityMeasure (expMeasure (1 / 2)) :=
    isProbabilityMeasure_expMeasure (by norm_num)
  have hpre : (fun xy : ℝ × ℝ => max xy.1 xy.2) ⁻¹' Iic x = Iic x ×ˢ Iic x := by
    ext xy
    change max xy.1 xy.2 ≤ x ↔ xy.1 ≤ x ∧ xy.2 ≤ x
    exact max_le_iff
  have hmap : thresholdMaxExponentialLaw (Iic x) =
      expMeasure (1 / 2) (Iic x) * expMeasure (1 / 2) (Iic x) := by
    rw [thresholdMaxExponentialLaw, Measure.map_apply (by fun_prop) measurableSet_Iic, hpre,
      Measure.prod_prod]
  rw [measureReal_def, hmap, ENNReal.toReal_mul, ← measureReal_def, ← cdf_eq_real,
    cdf_expMeasure_eq (by norm_num)]
  by_cases h : x < 0
  · simp [h, not_le.mpr h]
  · rw [ite_eq_right h, ite_eq_left (le_of_not_gt h), pow_two,
      show -((1 / 2 : ℝ) * x) = -x / 2 by ring]

/-- The event that the Brownian path with the threshold-test drift stays
below a given level at every nonnegative time. -/
def thresholdDriftStaysBelow {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (x : ℝ) : Set Ω :=
  {ω | ∀ t : ℝ≥0, 2 * W t ω - (t : ℝ) ≤ x}

private def denseDriftEvent (D : Set ℝ≥0) (x : ℝ) : Set (ℝ≥0 → ℝ) :=
  ⋂ t : D, {w | 2 * w t.1 - (t.1 : ℝ) ≤ x}

private theorem measurableSet_denseDriftEvent {D : Set ℝ≥0} (hD : D.Countable) (x : ℝ) :
    MeasurableSet (denseDriftEvent D x) := by
  let _ := hD.to_subtype
  exact MeasurableSet.iInter fun t => measurableSet_le (by fun_prop) measurable_const

private theorem ae_driftEvent_preimage {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W ν)
    {D : Set ℝ≥0} (hD : Dense D) (x : ℝ) :
    thresholdDriftStaysBelow W x =ᵐ[ν] (fun ω t => W t ω) ⁻¹' denseDriftEvent D x := by
  filter_upwards [hW.cont] with ω hω
  apply propext
  change (∀ t : ℝ≥0, 2 * W t ω - (t : ℝ) ≤ x) ↔
    (fun t => W t ω) ∈ denseDriftEvent D x
  simp only [denseDriftEvent, mem_iInter, mem_ofPred_eq]
  refine ⟨fun h t => h t, fun h t => ?_⟩
  let C : Set ℝ≥0 := {s | 2 * W s ω - (s : ℝ) ≤ x}
  have hClosed : IsClosed C :=
    isClosed_le ((continuous_const.mul hω).sub NNReal.continuous_coe) continuous_const
  have hsub : D ⊆ C := fun s hs => h ⟨s, hs⟩
  have hclos : closure D ⊆ C := hClosed.closure_subset_iff.mpr hsub
  apply hclos
  rw [hD.closure_eq]
  trivial

/-- Path independence makes the all-time drift events independent. The
proof replaces each event almost surely by a countable cylinder event. -/
theorem thresholdDriftStaysBelow_independent {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    (hW₁ : IsBrownianReal W₁ ν) (hW₂ : IsBrownianReal W₂ ν)
    (hind : IndepFun (fun ω t => W₁ t ω) (fun ω t => W₂ t ω) ν) (x : ℝ) :
    ν.real (thresholdDriftStaysBelow W₁ x ∩ thresholdDriftStaysBelow W₂ x) =
      ν.real (thresholdDriftStaysBelow W₁ x) * ν.real (thresholdDriftStaysBelow W₂ x) := by
  obtain ⟨D, hcount, hdense⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have h₁ := ae_driftEvent_preimage hW₁ hdense x
  have h₂ := ae_driftEvent_preimage hW₂ hdense x
  have hBoth : (thresholdDriftStaysBelow W₁ x ∩ thresholdDriftStaysBelow W₂ x) =ᵐ[ν]
      ((fun ω t => W₁ t ω) ⁻¹' denseDriftEvent D x) ∩
        ((fun ω t => W₂ t ω) ⁻¹' denseDriftEvent D x) := by
    filter_upwards [h₁, h₂] with ω hω₁ hω₂
    exact congrArg₂ And hω₁ hω₂
  have hm := measurableSet_denseDriftEvent hcount x
  simp only [measureReal_def, measure_congr hBoth, measure_congr h₁, measure_congr h₂,
    hind.measure_inter_preimage_eq_mul _ _ hm hm, ENNReal.toReal_mul]

end Hansen_METRICS.Ch23
