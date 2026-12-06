import StatLean.AsymptoticStatistics.EmpiricalProcess.HalfLineQuantile
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Tactic

noncomputable section

open Filter Set MeasureTheory ProbabilityTheory AsymptoticStatistics.EmpiricalProcess

namespace Hansen_METRICS.Ch27

private theorem cdfQuantile_le_iff {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {τ : ℝ} (h₀ : 0 < τ) (h₁ : τ < 1) (t : ℝ) :
    cdfQuantile ν τ ≤ t ↔ τ ≤ cdf ν t := by
  constructor
  · intro h
    exact (cdfQuantile_spec ν h₀ h₁).1.trans (monotone_cdf ν h)
  · intro h
    apply csInf_le
    · have h' : ∀ᶠ x in atBot, cdf ν x < τ :=
        (tendsto_cdf_atBot ν).eventually (Iio_mem_nhds h₀)
      obtain ⟨a, ha⟩ := h'.exists
      refine ⟨a, fun x hx => ?_⟩
      by_contra! hlt
      exact (not_lt_of_ge hx) ((monotone_cdf ν hlt.le).trans_lt ha)
    · exact h

/-- ECON Result (27.6 Powell identification of censored conditional quantiles). Lower censoring
at zero commutes with the generalized conditional quantile. The latent quantile is positive
exactly when the conditional mass at zero falls below the quantile level. -/
theorem result_27_6_powell_identification_censored_conditional (ν : Measure ℝ)
    [IsProbabilityMeasure ν] {τ : ℝ} (h₀ : 0 < τ) (h₁ : τ < 1) :
    let νc := ν.map (fun y => max y 0)
    cdfQuantile νc τ = max (cdfQuantile ν τ) 0 ∧
      (0 < cdfQuantile ν τ ↔ νc.real {0} < τ) := by
  let νc := ν.map (fun y : ℝ => max y 0)
  have hm : Measurable (fun y : ℝ => max y 0) := measurable_id.max measurable_const
  have : IsProbabilityMeasure νc := ⟨by
    dsimp [νc]
    rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hCDF (t : ℝ) : cdf νc t = if 0 ≤ t then cdf ν t else 0 := by
    rw [cdf_eq_real, measureReal_def, Measure.map_apply hm measurableSet_Iic]
    by_cases ht : 0 ≤ t
    · rw [ite_eq_left ht, cdf_eq_real, measureReal_def]
      have hs : (fun y : ℝ => max y 0) ⁻¹' Iic t = Iic t := by
        ext y
        simp [ht]
      rw [hs]
    · rw [ite_eq_right ht]
      have hs : (fun y : ℝ => max y 0) ⁻¹' Iic t = ∅ := by
        ext y
        simp [ht]
      rw [hs, measure_empty, ENNReal.toReal_zero]
  have hzero : νc.real {0} = cdf ν 0 := by
    rw [cdf_eq_real, measureReal_def, measureReal_def,
      Measure.map_apply hm (measurableSet_singleton 0)]
    have hs : (fun y : ℝ => max y 0) ⁻¹' {0} = Iic 0 := by
      ext y
      change max y 0 = 0 ↔ y ≤ 0
      exact max_eq_right_iff
    rw [hs]
  change cdfQuantile νc τ = max (cdfQuantile ν τ) 0 ∧
    (0 < cdfQuantile ν τ ↔ νc.real {0} < τ)
  constructor
  · apply eq_of_forall_ge_iff
    intro t
    rw [cdfQuantile_le_iff h₀ h₁, hCDF, max_le_iff]
    by_cases ht : 0 ≤ t
    · rw [ite_eq_left ht, ← cdfQuantile_le_iff h₀ h₁ t, and_iff_left ht]
    · simp [ht, h₀.not_ge]
  · rw [hzero, ← not_le, ← not_le, cdfQuantile_le_iff h₀ h₁ 0]

/-- ECON Result (27.6 Powell identification of censored conditional quantiles). The
latent and observed conditional quantiles agree wherever the observed mass at zero is below
the quantile level. -/
theorem powell_conditional_quantiles {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → A} {Y : Ω → ℝ}
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    {τ : ℝ} (h₀ : 0 < τ) (h₁ : τ < 1) :
    ∀ᵐ x ∂μ.map X,
      let ν := condDistrib Y X μ x
      let νc := condDistrib (fun ω => max (Y ω) 0) X μ x
      cdfQuantile νc τ = max (cdfQuantile ν τ) 0 ∧
        (0 < cdfQuantile ν τ ↔ νc.real {0} < τ) := by
  let cap : ℝ → ℝ := fun y => max y 0
  have hm : Measurable cap := measurable_id.max measurable_const
  filter_upwards [condDistrib_comp hX hY hm] with x hx
  change cdfQuantile (condDistrib (cap ∘ Y) X μ x) τ =
    max (cdfQuantile (condDistrib Y X μ x) τ) 0 ∧
    (0 < cdfQuantile (condDistrib Y X μ x) τ ↔
      (condDistrib (cap ∘ Y) X μ x).real {0} < τ)
  have hx' := hx
  rw [hx', Kernel.map_apply _ hm]
  exact result_27_6_powell_identification_censored_conditional (condDistrib Y X μ x) h₀ h₁

end Hansen_METRICS.Ch27
