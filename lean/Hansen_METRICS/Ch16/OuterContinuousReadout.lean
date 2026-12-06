import StatLean.AsymptoticStatistics.ForMathlib.WeakConvergence.OuterTightness
import Mathlib.MeasureTheory.Measure.Portmanteau
import StatLean.AsymptoticStatistics.EmpiricalProcess.Donsker

noncomputable section

open Set Filter MeasureTheory AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped Topology ENNReal

namespace Hansen_METRICS.Ch16

/-- Almost sure continuity suffices for a measurable readout of an outer
weak limit, provided the sample readouts are measurable. -/
theorem outer_weakConverges_ae_continuous_readout {Ω D E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace D] [MeasurableSpace E]
    [PseudoMetricSpace D] [PseudoMetricSpace E] [OpensMeasurableSpace D] [OpensMeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure D} [IsProbabilityMeasure ν]
    {X : ℕ → Ω → D} (hX : WeakConvergesOuter (fun _ => P) X ν)
    {g : D → E} (hg : Measurable g) (hgX : ∀ n, Measurable (g ∘ X n))
    (hgc : ∀ᵐ x ∂ν, ContinuousAt g x) :
    WeakConvergesOuter (fun _ => P) (fun n => g ∘ X n) (ν.map g) := by
  let ρ (n : ℕ) : ProbabilityMeasure E :=
    ⟨P.map (g ∘ X n), (Measure.isProbabilityMeasure_map_iff (hgX n).aemeasurable).2 inferInstance⟩
  let ρ₀ : ProbabilityMeasure E := ⟨ν.map g, (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance⟩
  apply (weakConvergesOuter_of_measurable hgX).2
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (show Tendsto ρ atTop (𝓝 ρ₀) from ?_)
  apply tendsto_of_forall_isClosed_limsup_le'
  intro K hK
  let C := closure (g ⁻¹' K)
  have hC : ν C ≤ ν (g ⁻¹' K) := by
    apply measure_mono_ae
    filter_upwards [hgc] with x hx hxc
    have hgx := mem_closure_image hx hxc
    have hsub : g '' (g ⁻¹' K) ⊆ K := image_preimage_subset _ _
    exact (hK.closure_eq ▸ closure_mono hsub hgx)
  have hm (n : ℕ) : (ρ n : Measure E) K ≤ P.outerMeasureStar (X n ⁻¹' C) := by
    change P.map (g ∘ X n) K ≤ _
    rw [Measure.map_apply (hgX n) hK.measurableSet, ← outerMeasureStar_eq_measure
      ((hgX n) hK.measurableSet)]
    exact outerMeasureStar_mono P fun x hx => subset_closure hx
  calc
    _ ≤ limsup (fun n => P.outerMeasureStar (X n ⁻¹' C)) atTop :=
      limsup_le_limsup (Eventually.of_forall hm)
    _ ≤ ν C := limsup_outerMeasureStar_preimage_isClosed_le hX isClosed_closure
    _ ≤ ν (g ⁻¹' K) := hC
    _ = (ρ₀ : Measure E) K := by
      change _ = ν.map g K
      rw [Measure.map_apply hg hK.measurableSet]

end Hansen_METRICS.Ch16




