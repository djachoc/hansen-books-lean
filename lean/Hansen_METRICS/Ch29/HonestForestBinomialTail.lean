import Mathlib.Data.Finset.Powerset
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Classical

namespace Hansen_METRICS.Ch29

/-- ECON Result (29.17 Wager and Athey asymptotic normality of honest random forests).
An independent sample visits a measurable set at most k times with probability
bounded by the number of k-subsets times the probability that every remaining
sample point misses the set. -/
theorem forest_few_box_visits {ι Ω E : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] [MeasurableSpace E] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ι → Ω → E) (hX : iIndepFun X μ)
    {B : Set E} (hB : MeasurableSet B) (k : ℕ) (hk : k ≤ Fintype.card ι)
    {pMiss : ℝ≥0∞} (hp : ∀ i, μ (X i ⁻¹' Bᶜ) = pMiss) :
    μ {ω | ((Finset.univ : Finset ι).filter fun i => X i ω ∈ B).card ≤ k} ≤
      ((Fintype.card ι).choose k : ℝ≥0∞) * pMiss^(Fintype.card ι - k) := by
  let K := (Finset.univ : Finset ι).powersetCard k
  let A (J : K) := ⋂ i ∈ (Finset.univ : Finset ι) \ (J : Finset ι), X i ⁻¹' Bᶜ
  have hSub : {ω | ((Finset.univ : Finset ι).filter fun i => X i ω ∈ B).card ≤ k} ⊆
      ⋃ J : K, A J := by
    intro ω hω
    let H := (Finset.univ : Finset ι).filter fun i => X i ω ∈ B
    obtain ⟨J, hHJ, _, hJ⟩ := Finset.exists_subsuperset_card_eq
      (show H ⊆ (Finset.univ : Finset ι) from Finset.filter_subset _ _) hω
      (by simpa using hk)
    have hi : J ∈ K := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hJ⟩
    apply mem_iUnion.mpr
    refine ⟨⟨J,hi⟩, ?_⟩
    simp only [A, mem_iInter, mem_preimage, mem_compl_iff]
    intro i hdiff hXmem
    exact (Finset.mem_sdiff.mp hdiff).2
      (hHJ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hXmem⟩))
  have hA (J : K) : μ (A J) = pMiss ^ (Fintype.card ι - k) := by
    have hJ := (Finset.mem_powersetCard.mp J.property).2
    simp only [A]
    rw [hX.meas_biInter (S := (Finset.univ : Finset ι) \ (J : Finset ι))
      (s := fun i => X i ⁻¹' Bᶜ) (fun _ _ => ⟨Bᶜ, hB.compl, rfl⟩)]
    simp only [hp, Finset.prod_const, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, hJ]
  calc
    _ ≤ μ (⋃ J : K, A J) := measure_mono hSub
    _ ≤ ∑ J : K, μ (A J) := measure_iUnion_fintype_le μ A
    _ = _ := by simp [hA, K, Finset.card_powersetCard, nsmul_eq_mul]

end Hansen_METRICS.Ch29
