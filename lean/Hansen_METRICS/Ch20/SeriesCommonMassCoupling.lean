import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.Regular

noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace Hansen_METRICS.Ch20

/-- ECON Result (20.21 Gaussian strong approximation for series process).
A common submeasure of two laws can be coupled identically, with the remaining
mass coupled independently after normalization. -/
theorem series_coupling_of_common_submeasure {E : Type*} [MeasurableSpace E]
    (μ ν κ : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hκμ : κ ≤ μ) (hκν : κ ≤ ν)
    (hNe : MeasurableSet {z : E × E | z.1 ≠ z.2}) :
    ∃ π : Measure (E × E), IsProbabilityMeasure π ∧ π.fst = μ ∧
      π.snd = ν ∧ π {z | z.1 ≠ z.2} ≤ 1 - κ univ := by
  let : IsFiniteMeasure κ := isFiniteMeasure_of_le μ hκμ
  let r := 1 - κ univ
  have hrfin : r ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have hμr : (μ - κ) univ = r := by rw [Measure.sub_apply MeasurableSet.univ hκμ, measure_univ]
  have hνr : (ν - κ) univ = r := by rw [Measure.sub_apply MeasurableSet.univ hκν, measure_univ]
  let d := κ.map (fun x : E => (x, x))
  have hd₁ : d.fst = κ := by
    simpa [d] using (Measure.fst_map_prodMk (μ := κ) (X := (id : E → E)) (Y := (id : E → E))
      measurable_id measurable_id)
  have hd₂ : d.snd = κ := by
    simpa [d] using (Measure.snd_map_prodMk (μ := κ) (X := (id : E → E)) (Y := (id : E → E))
      measurable_id measurable_id)
  have hd0 : d {z | z.1 ≠ z.2} = 0 := by
    dsimp [d]
    have hdmeas : Measurable (fun x : E => (x, x)) := measurable_id.prodMk measurable_id
    rw [Measure.map_apply hdmeas hNe]
    simp
  by_cases hr : r = 0
  · have hu : μ - κ = 0 := Measure.measure_univ_eq_zero.mp (hμr.trans hr)
    have hv : ν - κ = 0 := Measure.measure_univ_eq_zero.mp (hνr.trans hr)
    have h1 := Measure.sub_add_cancel_of_le hκμ
    have h2 := Measure.sub_add_cancel_of_le hκν
    simp only [hu, hv, zero_add] at h1 h2
    have hd : IsProbabilityMeasure d := ⟨by rw [← Measure.fst_univ, hd₁, h1, measure_univ]⟩
    exact ⟨d, hd, hd₁.trans h1, hd₂.trans h2, by rw [hd0]; exact bot_le⟩
  let e : Measure (E × E) := r⁻¹ • (μ - κ).prod (ν - κ)
  have he₁ : e.fst = μ - κ := by
    ext1 s hs
    rw [Measure.fst_apply hs, ← prod_univ]
    change r⁻¹ * ((μ - κ).prod (ν - κ)) (s ×ˢ univ) = _
    rw [Measure.prod_prod, hνr, mul_comm ((μ - κ) s) r, ← mul_assoc,
      ENNReal.inv_mul_cancel hr hrfin, one_mul]
  have he₂ : e.snd = ν - κ := by
    ext1 s hs
    rw [Measure.snd_apply hs, ← univ_prod]
    change r⁻¹ * ((μ - κ).prod (ν - κ)) (univ ×ˢ s) = _
    rw [Measure.prod_prod, hμr, ← mul_assoc, ENNReal.inv_mul_cancel hr hrfin, one_mul]
  have he : e univ = r := by rw [← Measure.fst_univ, he₁, hμr]
  let π := e + d
  have hπ₁ : π.fst = μ := by
    rw [show π = e + d from rfl, Measure.fst_add, he₁, hd₁, Measure.sub_add_cancel_of_le hκμ]
  have hπ₂ : π.snd = ν := by
    rw [show π = e + d from rfl, Measure.snd_add, he₂, hd₂, Measure.sub_add_cancel_of_le hκν]
  have hπ : IsProbabilityMeasure π := ⟨by rw [← Measure.fst_univ, hπ₁, measure_univ]⟩
  refine ⟨π, hπ, hπ₁, hπ₂, ?_⟩
  change (e + d) _ ≤ r
  rw [Measure.add_apply, hd0, add_zero, ← he]
  exact measure_mono (subset_univ _)

/-- ECON Result (20.21 Gaussian strong approximation for series process).
A total variation bound produces an exact-marginal coupling with the same
bound on its probability of unequal outcomes. -/
theorem series_coupling_of_measure_discrepancy {E : Type*} [MeasurableSpace E]
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {δ : ℝ≥0∞}
    (hTV : ∀ s : Set E, MeasurableSet s → ν s ≤ μ s + δ)
    (hNe : MeasurableSet {z : E × E | z.1 ≠ z.2}) :
    ∃ π : Measure (E × E), IsProbabilityMeasure π ∧ π.fst = μ ∧ π.snd = ν ∧
      π {z | z.1 ≠ z.2} ≤ δ := by
  have hInf : 1 - δ ≤ (μ ⊓ ν) univ := by
    rw [Measure.inf_apply MeasurableSet.univ]
    refine le_sInf fun x ⟨s, hs⟩ => ?_
    rw [hs, inter_univ, inter_univ, tsub_le_iff_right]
    have h' : ν s ≤ μ s + δ := by
      calc
        ν s ≤ ν (toMeasurable μ s) := measure_mono (subset_toMeasurable μ s)
        _ ≤ μ (toMeasurable μ s) + δ := hTV _ (measurableSet_toMeasurable _ _)
        _ = _ := by rw [measure_toMeasurable]
    calc
      1 = ν (s ∪ sᶜ) := by rw [union_compl_self, measure_univ]
      _ ≤ ν s + ν sᶜ := measure_union_le _ _
      _ ≤ (μ s + δ) + ν sᶜ := add_le_add h' le_rfl
      _ = _ := by ac_rfl
  obtain ⟨π, hπ, h₁, h₂, hbd⟩ :=
    series_coupling_of_common_submeasure μ ν (μ ⊓ ν) inf_le_left inf_le_right hNe
  have hb : 1 - (μ ⊓ ν) univ ≤ δ := by
    apply tsub_le_iff_right.mpr
    simpa only [add_comm] using (tsub_le_iff_right.mp hInf)
  exact ⟨π, hπ, h₁, h₂, hbd.trans hb⟩

/-- ECON Result (20.21 Gaussian strong approximation for series process).
Testing two regular probability laws against bounded continuous functions
with values in the unit interval suffices for a total variation bound. -/
theorem series_measure_discrepancy_of_continuous {E : Type*}
    [TopologicalSpace E] [T2Space E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [HasOuterApproxClosed E] (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [Measure.InnerRegular ν] {δ : ℝ≥0∞}
    (h : ∀ (f : E →ᵇ ℝ≥0), (∀ x, f x ≤ 1) →
      (∫⁻ x, f x ∂ν) ≤ (∫⁻ x, f x ∂μ) + δ) :
    ∀ s : Set E, MeasurableSet s → ν s ≤ μ s + δ := by
  have hc (F : Set E) (hF : IsClosed F) : ν F ≤ μ F + δ := by
    refine le_of_tendsto_of_tendsto' (HasOuterApproxClosed.tendsto_lintegral_apprSeq hF ν)
      ((HasOuterApproxClosed.tendsto_lintegral_apprSeq hF μ).add tendsto_const_nhds)
      (fun n => h (hF.apprSeq n) (HasOuterApproxClosed.apprSeq_apply_le_one hF n))
  intro s hs
  rw [hs.measure_eq_iSup_isCompact ν]
  exact iSup_le fun K => iSup_le fun hKs => iSup_le fun hK =>
    (hc K hK.isClosed).trans (add_le_add (measure_mono hKs) le_rfl)

end Hansen_METRICS.Ch20
