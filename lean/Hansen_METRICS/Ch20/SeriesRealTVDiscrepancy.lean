import Hansen_METRICS.Ch20.SeriesCommonMassCoupling

noncomputable section

open Set MeasureTheory
open scoped ENNReal NNReal BoundedContinuousFunction

namespace Hansen_METRICS.Ch20

/-- ECON Result (20.21 Gaussian strong approximation for series process).
The real bounded-test integral estimate from the Gaussian swap bounds
differences in the probabilities of measurable sets. -/
theorem series_measure_discrepancy_of_continuous_real {E : Type*}
    [TopologicalSpace E] [T2Space E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [HasOuterApproxClosed E] (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [Measure.InnerRegular ν] {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ F : E → ℝ, Continuous F → (∀ x, |F x| ≤ 1) →
      |(∫ x, F x ∂μ) - (∫ x, F x ∂ν)| ≤ δ) :
    ∀ s : Set E, MeasurableSet s → ν s ≤ μ s + ENNReal.ofReal δ := by
  apply series_measure_discrepancy_of_continuous μ ν
  intro f hf
  let F (x : E) : ℝ := f x
  have hF : Continuous F := NNReal.continuous_coe.comp f.continuous
  have hB (x : E) : |F x| ≤ 1 := by
    rw [abs_of_nonneg (NNReal.coe_nonneg _)]
    exact_mod_cast hf x
  have hInt (κ : Measure E) [IsFiniteMeasure κ] : Integrable F κ :=
    (integrable_const (1 : ℝ)).mono' hF.measurable.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hB x)
  have hPos (κ : Measure E) : (0 : ℝ) ≤ ∫ x, F x ∂κ :=
    integral_nonneg (fun _ => NNReal.coe_nonneg _)
  have hFint (κ : Measure E) [IsFiniteMeasure κ] :
      ENNReal.ofReal (∫ x, F x ∂κ) = ∫⁻ x, (f x : ℝ≥0∞) ∂κ := by
    rw [ofReal_integral_eq_lintegral_ofReal (hInt κ) (ae_of_all _ fun _ => NNReal.coe_nonneg _)]
    simp [F]
  rw [← hFint μ, ← hFint ν, ← ENNReal.ofReal_add (hPos μ) hδ]
  apply ENNReal.ofReal_le_ofReal
  have h' := (abs_le.mp (h F hF hB)).1
  linarith

end Hansen_METRICS.Ch20
