import Hansen_METRICS.Ch29.HonestForestBiasRate

noncomputable section

open MeasureTheory

namespace Hansen_METRICS.Ch29

/-- The expectation of a seed-averaged tree kernel depends only on the sample
law, so the bias bound applies to the centering constant of its projection. -/
theorem forest_seed_averaged_expectation_map {Ω E Seed : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [MeasurableSpace Seed] {μ : Measure Ω} {Q : Measure E}
    {ν : Measure Seed} [IsProbabilityMeasure ν]
    (data : Ω → E) (hData : MeasurePreserving data μ Q)
    (f : E × Seed → ℝ) (hf : Measurable f) :
    (∫ ω, ∫ seed, f (data ω,seed) ∂ν ∂μ) = ∫ z, ∫ seed, f (z,seed) ∂ν ∂Q := by
  have hKernel : StronglyMeasurable (fun z => ∫ seed, f (z,seed) ∂ν) :=
    hf.stronglyMeasurable.integral_prod_right'
  have hMap := integral_map hData.measurable.aemeasurable
    (hKernel.aestronglyMeasurable (μ := Measure.map data μ))
  rw [hData.map_eq] at hMap
  exact hMap.symm

end Hansen_METRICS.Ch29
