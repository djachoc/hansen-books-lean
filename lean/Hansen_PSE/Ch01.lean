import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Independence.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Sym.Card
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv

/-!
PSE Chapter 1: Basic Probability Theory.

Lean 4 formalization of the 15 in-scope theorems and results of Hansen (2022),
*Probability and Statistics for Economists*, Chapter 1.
-/

noncomputable section

open Set Function MeasureTheory ProbabilityTheory Finset
open scoped ENNReal Nat

namespace Hansen_PSE.Ch01

/-! ### Section 1.2: Outcomes and Events -/

/-- PSE Theorem 1.1.
Partitioning theorem: if `B` is a pairwise-disjoint family whose union is `univ`, then any set `A`
decomposes as the pairwise-disjoint union `⋃ i, A ∩ B i`. -/
theorem theorem_1_1 {Ω ι : Type*} (B : ι → Set Ω) (hd : Pairwise (Disjoint on B))
    (hU : ⋃ i, B i = univ) (A : Set Ω) :
    (A = ⋃ i, A ∩ B i) ∧ Pairwise (Disjoint on fun i => A ∩ B i) := by
  refine ⟨?_, ?_⟩
  · rw [← Set.inter_iUnion, hU, Set.inter_univ]
  · intro i j hij
    exact (hd hij).mono Set.inter_subset_right Set.inter_subset_right

/-! ### Section 1.4: Properties of the Probability Function -/

/-- PSE Theorem 1.2.
Part 1 (complement rule): `μ.real Aᶜ = 1 - μ.real A`. -/
theorem theorem_1_2_part1 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {A : Set Ω} (hA : MeasurableSet A) :
    μ.real Aᶜ = 1 - μ.real A :=
  probReal_compl_eq_one_sub hA

/-- PSE Theorem 1.2.
Part 2 (empty event probability): `μ ∅ = 0`. -/
theorem theorem_1_2_part2 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] :
    μ ∅ = 0 :=
  measure_empty

/-- PSE Theorem 1.2.
Part 3 (upper bound by one): `μ A ≤ 1`. -/
theorem theorem_1_2_part3 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : Set Ω) :
    μ A ≤ 1 :=
  prob_le_one

/-- PSE Theorem 1.2.
Part 4 (monotone probability inequality): `A ⊆ B → μ A ≤ μ B`. -/
theorem theorem_1_2_part4 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {A B : Set Ω} (hAB : A ⊆ B) :
    μ A ≤ μ B :=
  measure_mono hAB

/-- PSE Theorem 1.2.
Part 5 (inclusion-exclusion principle): `μ.real (A ∪ B) = μ.real A + μ.real B - μ.real (A ∩ B)`. -/
theorem theorem_1_2_part5 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {A B : Set Ω} (hB : MeasurableSet B) :
    μ.real (A ∪ B) = μ.real A + μ.real B - μ.real (A ∩ B) := by
  linarith [measureReal_union_add_inter (μ := μ) (s := A) hB]

/-- PSE Theorem 1.2.
Part 6 (Boole's inequality): `μ (A ∪ B) ≤ μ A + μ B`. -/
theorem theorem_1_2_part6 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A B : Set Ω) :
    μ (A ∪ B) ≤ μ A + μ B :=
  measure_union_le A B

/-- PSE Theorem 1.2.
Part 7 (Bonferroni's inequality): `μ.real A + μ.real B - 1 ≤ μ.real (A ∩ B)`. -/
theorem theorem_1_2_part7 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {A B : Set Ω} (hB : MeasurableSet B) :
    μ.real A + μ.real B - 1 ≤ μ.real (A ∩ B) := by
  have hunion : μ.real (A ∪ B) + μ.real (A ∩ B) = μ.real A + μ.real B :=
    measureReal_union_add_inter (μ := μ) (s := A) hB
  have hle1 : μ.real (A ∪ B) ≤ 1 := measureReal_le_one
  linarith

/-- PSE Theorem 1.2.
Combined seven elementary properties of a probability measure on events `A` and `B`:
complement rule, nullity of `∅`, upper bound by `1`, monotonicity, inclusion-exclusion,
Boole's inequality, and Bonferroni's inequality. -/
theorem theorem_1_2 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    μ.real Aᶜ = 1 - μ.real A ∧
    μ ∅ = 0 ∧
    μ A ≤ 1 ∧
    (A ⊆ B → μ A ≤ μ B) ∧
    μ.real (A ∪ B) = μ.real A + μ.real B - μ.real (A ∩ B) ∧
    μ (A ∪ B) ≤ μ A + μ B ∧
    μ.real A + μ.real B - 1 ≤ μ.real (A ∩ B) :=
  ⟨theorem_1_2_part1 μ hA,
   theorem_1_2_part2 μ,
   theorem_1_2_part3 μ A,
   fun hAB => theorem_1_2_part4 μ hAB,
   theorem_1_2_part5 μ hB,
   theorem_1_2_part6 μ A B,
   theorem_1_2_part7 μ hB⟩

/-! ### Section 1.5: Equally-Likely Outcomes -/

/-- PSE Theorem 1.3.
Principle of equally-likely outcomes: if every singleton outcome on a finite sample space `Ω`
has the same probability under `μ`, then `μ {a} = (Fintype.card Ω)⁻¹` for every `a : Ω`. -/
theorem theorem_1_3 {Ω : Type*} [MeasurableSpace Ω] [Fintype Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (h : ∀ a b : Ω, μ {a} = μ {b}) :
    ∀ a : Ω, μ {a} = (Fintype.card Ω : ℝ≥0∞)⁻¹ := by
  intro a
  have hsum : (Fintype.card Ω : ℝ≥0∞) * μ {a} = 1 := by
    calc
      (Fintype.card Ω : ℝ≥0∞) * μ {a}
          = ∑ _x : Ω, μ {a} := by simp
      _ = ∑ x : Ω, μ {x} := Finset.sum_congr rfl fun x _ => h a x
      _ = μ (↑(Finset.univ : Finset Ω)) := sum_measure_singleton
      _ = μ univ := by simp
      _ = 1 := measure_univ
  have hcard_ne_zero : (Fintype.card Ω : ℝ≥0∞) ≠ 0 := by
    have : Nonempty Ω := ⟨a⟩
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcard_ne_top : (Fintype.card Ω : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top (Fintype.card Ω)
  calc
    μ {a} = ((Fintype.card Ω : ℝ≥0∞)⁻¹ * (Fintype.card Ω : ℝ≥0∞)) * μ {a} := by
      rw [ENNReal.inv_mul_cancel hcard_ne_zero hcard_ne_top, one_mul]
    _ = (Fintype.card Ω : ℝ≥0∞)⁻¹ * ((Fintype.card Ω : ℝ≥0∞) * μ {a}) := mul_assoc _ _ _
    _ = (Fintype.card Ω : ℝ≥0∞)⁻¹ := by rw [hsum, mul_one]

/-! ### Section 1.8: Independence -/

/-- PSE Theorem 1.4.
Left conditional identity under independence: if `A` and `B` are independent and `μ B ≠ 0`,
then `μ[A | B] = μ A`. -/
theorem theorem_1_4_part1 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {A B : Set Ω} (hB : MeasurableSet B)
    (hind : IndepSet A B μ) (hB0 : μ B ≠ 0) :
    μ[A | B] = μ A := by
  rw [cond_apply hB, Set.inter_comm, hind.measure_inter_eq_mul, mul_comm (μ A) (μ B), ← mul_assoc,
    ENNReal.inv_mul_cancel hB0 (measure_ne_top μ B), one_mul]

/-- PSE Theorem 1.4.
Right conditional identity under independence: if `A` and `B` are independent and `μ A ≠ 0`,
then `μ[B | A] = μ B`. -/
theorem theorem_1_4_part2 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {A B : Set Ω} (hA : MeasurableSet A)
    (hind : IndepSet A B μ) (hA0 : μ A ≠ 0) :
    μ[B | A] = μ B :=
  theorem_1_4_part1 μ hA hind.symm hA0

/-- PSE Theorem 1.4.
If events `A` and `B` are independent, then `μ B ≠ 0 → μ[A | B] = μ A` and
`μ A ≠ 0 → μ[B | A] = μ B`. -/
theorem theorem_1_4 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hind : IndepSet A B μ) :
    (μ B ≠ 0 → μ[A | B] = μ A) ∧ (μ A ≠ 0 → μ[B | A] = μ B) :=
  ⟨theorem_1_4_part1 μ hB hind, theorem_1_4_part2 μ hA hind⟩

/-- PSE Result (1.8 disjoint events and independence).
Disjoint events with strictly positive probabilities cannot be independent. -/
theorem result_1_8_disjoint_events_independence {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {A B : Set Ω} (hdisj : Disjoint A B) (hA0 : μ A ≠ 0) (hB0 : μ B ≠ 0) :
    ¬ IndepSet A B μ := by
  intro hind
  have hinter : μ (A ∩ B) = 0 := by
    rw [Set.disjoint_iff_inter_eq_empty.mp hdisj, measure_empty]
  have hmul : μ A * μ B = 0 := hind.measure_inter_eq_mul.symm.trans hinter
  exact mul_ne_zero hA0 hB0 hmul

/-- PSE Result (1.8 disjoint events and independence).
Equivalence form: disjoint measurable events `A` and `B` in a probability space are independent
if and only if `μ A = 0` or `μ B = 0`. -/
theorem result_1_8_disjoint_events_independence_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {A B : Set Ω}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hdisj : Disjoint A B) :
    IndepSet A B μ ↔ μ A = 0 ∨ μ B = 0 := by
  rw [indepSet_iff_measure_inter_eq_mul hA hB μ, Set.disjoint_iff_inter_eq_empty.mp hdisj,
    measure_empty, eq_comm, mul_eq_zero]

/-- PSE Result (1.8 product rule for independent events).
Product rule for a mutually independent family of events (`iIndepSet A μ`): for every finite
index subset `s : Finset ι`, `μ (⋂ i ∈ s, A i) = ∏ i ∈ s, μ (A i)`. -/
theorem result_1_8_product_rule_independent_events {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {A : ι → Set Ω} (hind : iIndepSet A μ) (s : Finset ι) :
    μ (⋂ i ∈ s, A i) = ∏ i ∈ s, μ (A i) :=
  hind.meas_biInter s

/-- PSE Result (1.8 product rule for independent events).
Characterization of mutual independence of measurable events via finite-subcollection products. -/
theorem result_1_8_product_rule_independent_events_iff {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {A : ι → Set Ω} (hA : ∀ i, MeasurableSet (A i)) :
    iIndepSet A μ ↔ ∀ s : Finset ι, μ (⋂ i ∈ s, A i) = ∏ i ∈ s, μ (A i) :=
  iIndepSet_iff_meas_biInter hA

/-! ### Section 1.9: Law of Total Probability -/

/-- PSE Theorem 1.5.
Law of total probability over a finite or countably infinite measurable partition `B : ι → Set Ω`
of `Ω`: `μ A = ∑' i, μ[A | B i] * μ (B i)`. -/
theorem theorem_1_5 {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (B : ι → Set Ω) (hB : ∀ i, MeasurableSet (B i))
    (hd : Pairwise (Disjoint on B)) (hU : ⋃ i, B i = univ) (hpos : ∀ i, μ (B i) ≠ 0)
    {A : Set Ω} (hA : MeasurableSet A) :
    μ A = ∑' i, μ[A | B i] * μ (B i) := by
  let _ := hpos
  obtain ⟨hdecomp, hdisj⟩ := theorem_1_1 B hd hU A
  calc
    μ A = μ (⋃ i, A ∩ B i) := congr_arg μ hdecomp
    _ = ∑' i, μ (A ∩ B i) := measure_iUnion hdisj fun i => hA.inter (hB i)
    _ = ∑' i, μ[A | B i] * μ (B i) := by
      refine tsum_congr fun i => ?_
      rw [cond_mul_eq_inter (hB i) A μ, Set.inter_comm]

/-! ### Section 1.10: Bayes Rule -/

/-- PSE Theorem 1.6.
Bayes' rule for a binary partition `{A, Aᶜ}` with `μ A ≠ 0`, `μ Aᶜ ≠ 0`, and `μ B ≠ 0`:
`μ[A | B] = μ[B | A] * μ A / (μ[B | A] * μ A + μ[B | Aᶜ] * μ Aᶜ)`. -/
theorem theorem_1_6 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hA0 : μ A ≠ 0) (hAc0 : μ Aᶜ ≠ 0) (hB0 : μ B ≠ 0) :
    μ[A | B] = μ[B | A] * μ A / (μ[B | A] * μ A + μ[B | Aᶜ] * μ Aᶜ) := by
  have _ : μ A ≠ 0 ∧ μ Aᶜ ≠ 0 ∧ μ B ≠ 0 := ⟨hA0, hAc0, hB0⟩
  calc
    μ[A | B] = (μ B)⁻¹ * μ[B | A] * μ A := cond_eq_inv_mul_cond_mul hB hA μ
    _ = (μ[B | A] * μ A) / μ B := by
      rw [mul_assoc, mul_comm (μ B)⁻¹, div_eq_mul_inv]
    _ = μ[B | A] * μ A / (μ[B | A] * μ A + μ[B | Aᶜ] * μ Aᶜ) := by
      rw [cond_add_cond_compl_eq hA μ (t := B)]

/-! ### Section 1.11: Permutations and Combinations -/

/-- PSE Theorem 1.7.
Counting rule for `K` independent tasks: if task `k` has `Fintype.card (T k)` choices, then the
total number of `K`-tuples is `∏ k, Fintype.card (T k)`. -/
theorem theorem_1_7 {K : ℕ} (T : Fin K → Type*) [∀ k, Fintype (T k)] :
    Fintype.card (∀ k, T k) = ∏ k, Fintype.card (T k) :=
  Fintype.card_pi

/-- PSE Theorem 1.8.
Number of permutations of a finite set `α` of cardinality `N` is `N!`. -/
theorem theorem_1_8 {α : Type*} [DecidableEq α] [Fintype α] :
    Fintype.card (Equiv.Perm α) = (Fintype.card α)! :=
  Fintype.card_perm

/-- PSE Theorem 1.9.
Number of ordered `K`-permutations without replacement from a finite type `α` with
`K ≤ Fintype.card α` is `(Fintype.card α)! / (Fintype.card α - K)!`. -/
theorem theorem_1_9 {α : Type*} [DecidableEq α] [Fintype α] {K : ℕ}
    (hK : K ≤ Fintype.card α) :
    Fintype.card (Fin K ↪ α) = (Fintype.card α)! / (Fintype.card α - K)! := by
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Nat.descFactorial_eq_div hK]

/-- PSE Theorem 1.10.
Number of `K`-combinations from a finite set `s` with `K ≤ s.card` is
`s.card ! / (K ! * (s.card - K)!)`. -/
theorem theorem_1_10 {α : Type*} (s : Finset α) {K : ℕ} (hK : K ≤ s.card) :
    (s.powersetCard K).card = s.card ! / (K ! * (s.card - K)!) := by
  rw [Finset.card_powersetCard, Nat.choose_eq_factorial_div_factorial hK]

/-- PSE Theorem 1.11.
Binomial theorem: in any commutative semiring `R`,
`(a + b) ^ N = ∑ K ∈ range (N + 1), a ^ K * b ^ (N - K) * N.choose K`. -/
theorem theorem_1_11 {R : Type*} [CommSemiring R] (a b : R) (N : ℕ) :
    (a + b) ^ N = ∑ K ∈ range (N + 1), a ^ K * b ^ (N - K) * N.choose K :=
  add_pow a b N

/-! ### Section 1.12: Sampling With and Without Replacement -/

/-- PSE Theorem 1.12.
Stars and bars theorem (`finsuppAntidiag` formulation): the number of `N`-tuples of nonnegative
integers summing to `K` is `(N + K - 1).choose K`. -/
theorem theorem_1_12 (N K : ℕ) :
    #((Finset.univ : Finset (Fin N)).finsuppAntidiag K) = (N + K - 1).choose K := by
  simpa using Finset.card_finsuppAntidiag_nat_eq_choose (s := (Finset.univ : Finset (Fin N))) K

/-- PSE Theorem 1.12.
Stars and bars theorem (plain `Fin N → ℕ` tuple formulation): the cardinality of the subtype
`{x : Fin N → ℕ // ∑ i, x i = K}` equals `(N + K - 1).choose K`. -/
theorem theorem_1_12_tuples (N K : ℕ) :
    Nat.card {x : Fin N → ℕ // ∑ i, x i = K} = (N + K - 1).choose K := by
  have hequiv : ((Finset.univ : Finset (Fin N)).finsuppAntidiag K) ≃
      {x : Fin N → ℕ // ∑ i, x i = K} :=
    { toFun := fun f => ⟨fun i => f.val i, by
        have hf := (Finset.mem_finsuppAntidiag.mp f.2).1
        simpa [Finsupp.sum_fintype] using hf⟩
      invFun := fun x => ⟨Finsupp.equivFunOnFinite.symm x.val, by
        rw [Finset.mem_finsuppAntidiag]
        refine ⟨?_, fun i _ => Finset.mem_univ i⟩
        simpa [Finsupp.sum_fintype] using x.2⟩
      left_inv := fun f => by
        ext i
        simp
      right_inv := fun x => by
        ext i
        simp }
  rw [← Nat.card_congr hequiv, Nat.card_eq_fintype_card, Fintype.card_coe, theorem_1_12]

/-- PSE Result (1.12 counts for four sampling schemes).
Table 1.1 counts for samples of size `K` from a finite population `α` of size `N = Fintype.card α`:
(1) ordered with replacement `N ^ K`,
(2) ordered without replacement `N.descFactorial K`,
(3) unordered without replacement `N.choose K`, and
(4) unordered with replacement `(N + K - 1).choose K`. -/
theorem result_1_12_counts_four_sampling_schemes {α : Type*} [DecidableEq α] [Fintype α]
    (K : ℕ) :
    Fintype.card (Fin K → α) = (Fintype.card α) ^ K ∧
    Fintype.card (Fin K ↪ α) = (Fintype.card α).descFactorial K ∧
    ((Finset.univ : Finset α).powersetCard K).card = (Fintype.card α).choose K ∧
    Fintype.card (Sym α K) = (Fintype.card α + K - 1).choose K := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp
  · simp [Fintype.card_embedding_eq]
  · simp
  · exact Sym.card_sym_eq_choose K

/-- PSE Result (1.12 counts for four sampling schemes).
Table 1.1 factorial specialization when `K ≤ Fintype.card α`, writing ordered without-replacement
samples as `N! / (N - K)!` and unordered without-replacement samples as `N! / (K! * (N - K)!)`. -/
theorem result_1_12_counts_four_sampling_schemes_factorial {α : Type*} [DecidableEq α] [Fintype α]
    {K : ℕ} (hK : K ≤ Fintype.card α) :
    Fintype.card (Fin K → α) = (Fintype.card α) ^ K ∧
    Fintype.card (Fin K ↪ α) = (Fintype.card α)! / (Fintype.card α - K)! ∧
    ((Finset.univ : Finset α).powersetCard K).card =
      (Fintype.card α)! / (K ! * (Fintype.card α - K)!) ∧
    Fintype.card (Sym α K) = (Fintype.card α + K - 1).choose K := by
  have h := result_1_12_counts_four_sampling_schemes (α := α) K
  refine ⟨h.1, theorem_1_9 hK, ?_, h.2.2.2⟩
  simpa using theorem_1_10 (Finset.univ : Finset α) (by simpa using hK)

end Hansen_PSE.Ch01
