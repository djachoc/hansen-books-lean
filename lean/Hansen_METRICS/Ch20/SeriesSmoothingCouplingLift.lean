import Hansen_METRICS.Ch20.SeriesCouplingExtension
import Mathlib.Topology.Separation.Hausdorff

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Hansen_METRICS.Ch20

/-- ECON Result (20.21 Gaussian strong approximation for series process).
Disintegration joins two probability couplings with the same intermediate
marginal and keeps both original paired laws. -/
theorem series_glue_adjacent_couplings {A B C : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    [StandardBorelSpace C] [Nonempty C]
    (ρ : Measure (A × B)) [IsProbabilityMeasure ρ]
    (σ : Measure (B × C)) [IsProbabilityMeasure σ] (h : ρ.snd = σ.fst) :
    ∃ θ : Measure ((A × B) × C), IsProbabilityMeasure θ ∧
      θ.fst = ρ ∧ θ.map (fun z => (z.1.2, z.2)) = σ := by
  let K : Kernel (A × B) C := σ.condKernel.comap Prod.snd measurable_snd
  let : IsMarkovKernel K := by dsimp only [K]; infer_instance
  let θ : Measure ((A × B) × C) := ρ ⊗ₘ K
  refine ⟨θ, inferInstance, Measure.fst_compProd ρ _, ?_⟩
  have hm : Measurable (fun z : (A × B) × C => (z.1.2,z.2)) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  ext1 s hs
  rw [Measure.map_apply hm hs, Measure.compProd_apply (hs.preimage hm),
    ← σ.disintegrate σ.condKernel, ← h, Measure.compProd_apply hs]
  change (∫⁻ z, σ.condKernel z.2 ((fun w : C => (z.2,w)) ⁻¹' s) ∂ρ) =
    ∫⁻ y, σ.condKernel y ((fun w : C => (y,w)) ⁻¹' s) ∂ρ.snd
  rw [Measure.snd, lintegral_map (Kernel.measurable_kernel_prodMk_left hs) measurable_snd]

/-- ECON Result (20.21 Gaussian strong approximation for series process).
A coupling of smoothed laws can be lifted to the unsmoothed laws at the cost
of the two marginal smoothing tails. -/
theorem series_lift_smoothed_coupling {E : Type*}
    [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [StandardBorelSpace E] [Nonempty E]
    (left middle right : Measure (E × E))
    [IsProbabilityMeasure left] [IsProbabilityMeasure middle] [IsProbabilityMeasure right]
    (hl : left.snd = middle.fst) (hr : middle.snd = right.fst) (r : ℝ) :
    ∃ π : Measure (E × E), IsProbabilityMeasure π ∧ π.fst = left.fst ∧ π.snd = right.snd ∧
      π {z | 2 * r ≤ dist z.1 z.2} ≤ left {z | r ≤ dist z.1 z.2} +
        middle {z | z.1 ≠ z.2} + right {z | r ≤ dist z.1 z.2} := by
  obtain ⟨θ, hθ, hθfst, hθmid⟩ := series_glue_adjacent_couplings left middle hl
  let : IsProbabilityMeasure θ := hθ
  have hθsnd : θ.snd = right.fst := by
    rw [← hr, ← hθmid, Measure.snd, Measure.snd, Measure.map_map measurable_snd (by fun_prop)]
    rfl
  obtain ⟨ω, hω, hωfst, hωright⟩ := series_glue_adjacent_couplings θ right hθsnd
  let W := (((E × E) × E) × E)
  let F (z : W) := (z.1.1.1,z.2)
  have hF : Measurable F := by dsimp [F]; fun_prop
  let A (z : W) := z.1.1
  let B (z : W) := (z.1.1.2,z.1.2)
  let C (z : W) := (z.1.2,z.2)
  have hmA : Measurable A := by dsimp [A]; fun_prop
  have hmB : Measurable B := by dsimp [B]; fun_prop
  have hmC : Measurable C := by dsimp [C]; fun_prop
  have hA : ω.map A = left := by
    change ω.map (Prod.fst ∘ Prod.fst) = left
    rw [← Measure.map_map measurable_fst measurable_fst]
    change ω.fst.fst = left
    rw [hωfst, hθfst]
  have hB : ω.map B = middle := by
    rw [show B = (fun z : (E × E) × E => (z.1.2,z.2)) ∘ Prod.fst from rfl,
      ← Measure.map_map (by fun_prop) measurable_fst]
    change Measure.map (fun z : (E × E) × E => (z.1.2,z.2)) ω.fst = middle
    rw [hωfst, hθmid]
  have hC : ω.map C = right := hωright
  let π := ω.map F
  let : IsProbabilityMeasure ω := hω
  have hπ : IsProbabilityMeasure π :=
    (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 hω
  have hπ₁ : π.fst = left.fst := by
    rw [Measure.fst, Measure.fst, ← hA, Measure.map_map measurable_fst hF,
      Measure.map_map measurable_fst hmA]
    rfl
  have hπ₂ : π.snd = right.snd := by
    rw [Measure.snd, Measure.snd, ← hC, Measure.map_map measurable_snd hF,
      Measure.map_map measurable_snd hmC]
    rfl
  refine ⟨π, hπ, hπ₁, hπ₂, ?_⟩
  let L : Set (E × E) := {z | r ≤ dist z.1 z.2}
  let M : Set (E × E) := {z | z.1 ≠ z.2}
  let R : Set (E × E) := {z | 2 * r ≤ dist z.1 z.2}
  have hmeas {t : ℝ} : MeasurableSet {z : E × E | t ≤ dist z.1 z.2} :=
    measurableSet_le measurable_const (measurable_fst.dist measurable_snd)
  have hmM : MeasurableSet M :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  change π R ≤ left L + middle M + right L
  rw [Measure.map_apply hF hmeas, ← hA, ← hB, ← hC,
    Measure.map_apply hmA hmeas, Measure.map_apply hmB hmM, Measure.map_apply hmC hmeas]
  have hsub : F ⁻¹' R ⊆ (A ⁻¹' L ∪ B ⁻¹' M) ∪ C ⁻¹' L := by
    intro z hz
    by_contra hb
    simp only [mem_union, mem_preimage, L, M, mem_ofPred_eq, not_or, not_le, not_ne_iff] at hb
    change 2 * r ≤ dist z.1.1.1 z.2 at hz
    have htri := dist_triangle z.1.1.1 z.1.1.2 z.2
    have he : z.1.1.2 = z.1.2 := hb.1.2
    have hL : dist z.1.1.1 z.1.1.2 < r := hb.1.1
    have hR : dist z.1.2 z.2 < r := hb.2
    rw [he] at htri hL
    linarith only [hz,htri,hL,hR]
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add (measure_union_le _ _) le_rfl))

end Hansen_METRICS.Ch20
