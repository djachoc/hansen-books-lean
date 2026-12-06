import Hansen_METRICS.Ch29.HonestForestLeafWeights
import Hansen_METRICS.Ch29.HonestForestBinomialTail

noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal

namespace Hansen_METRICS.Ch29

/-- ECON Result (29.17 Wager and Athey asymptotic normality of honest random forests).
Conditional on the candidate feature value, positive weight requires that the independent
features of the other estimation points seldom visit its rectangle with the query. -/
theorem forest_leafWeight_positive_probability_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d s k : ℕ} {α : ℝ}
    (I : Finset (Fin s)) (i : Fin s) (x y : Fin d → ℝ)
    (data : Ω → Fin s → (Fin d → ℝ) × ℝ) (tree : Ω → AxisTree d)
    (hreg : ∀ᵐ ω ∂μ, (tree ω).regular (data ω) α k I)
    (hX : iIndepFun (fun j ω => (data ω j).1) μ)
    (hY : ∀ᵐ ω ∂μ, (data ω i).1 = y)
    (hsize : 2 * k - 1 ≤ (I.erase i).card)
    {p : ℝ≥0∞} (hp : ∀ j ∈ I.erase i,
      μ {ω | (data ω j).1 ∉ forestBetweenBox x y} = p) :
    μ {ω | 0 < (tree ω).leafWeight I (fun j => (data ω j).1) x i} ≤
      (((I.erase i).card.choose (2 * k - 1) : ℕ) : ℝ≥0∞) *
        p ^ ((I.erase i).card - (2 * k - 1)) := by
  let J := I.erase i
  let X (j : J) (ω : Ω) := (data ω j).1
  have hB : MeasurableSet (forestBetweenBox x y) := by
    have h : forestBetweenBox x y = Icc (fun j => min (x j) (y j))
        (fun j => max (x j) (y j)) := by
      ext z
      exact ⟨fun hz => ⟨fun j => (hz j).1, fun j => (hz j).2⟩,
        fun hz j => ⟨hz.1 j, hz.2 j⟩⟩
    rw [h]
    exact measurableSet_Icc
  have hind : iIndepFun X μ := hX.precomp Subtype.val_injective
  have hCard : Fintype.card J = J.card := Fintype.card_coe J
  have hfilter (ω : Ω) :
      (Finset.univ.filter fun j : J => X j ω ∈ forestBetweenBox x y).card =
        (J.filter fun j => (data ω j).1 ∈ forestBetweenBox x y).card := by
    apply Finset.card_bij (fun j _ => j.val)
    · intro j hj
      exact Finset.mem_filter.mpr ⟨j.property, (Finset.mem_filter.mp hj).2⟩
    · intro a _ b _ hab
      exact Subtype.ext hab
    · intro j hj
      obtain ⟨hJ, hJ'⟩ := Finset.mem_filter.mp hj
      exact ⟨⟨j, hJ⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ'⟩, rfl⟩
  have hRare := forest_few_box_visits X hind hB (2*k-1)
    (hCard.symm ▸ hsize) (fun j => hp j j.property)
  apply (measure_mono_ae ?_).trans (by simpa only [hCard] using hRare)
  filter_upwards [hreg, hY] with ω hR hYi hpos
  change (Finset.univ.filter fun j : J => X j ω ∈ forestBetweenBox x y).card ≤ 2*k-1
  rw [hfilter]
  have hpos' : 0 < (tree ω).leafWeight I (fun j => (data ω j).1) x i := hpos
  have hocc := ((tree ω).regular_between_card_of_leafWeight_pos (data ω) hR x hpos').2
  rw [hYi] at hocc
  apply (Finset.card_le_card ?_).trans hocc
  exact Finset.filter_subset_filter _ (Finset.erase_subset _ _)

end Hansen_METRICS.Ch29
