import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic
import Mathlib.Algebra.Order.Field.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Function
open scoped BigOperators Classical

namespace Hansen_METRICS.Ch29

private lemma pairEmbedding_perm {n : ℕ} (b c : Fin 2 ↪ Fin n) :
    ∃ p : Equiv.Perm (Fin n), b.trans p.toEmbedding = c := by
  let p₁ := Equiv.swap (b 0) (c 0)
  let p₂ := Equiv.swap (p₁ (b 1)) (c 1)
  have h0 : p₁ (b 0) = c 0 := Equiv.swap_apply_left _ _
  have h10 : p₁ (b 1) ≠ c 0 := by
    rw [← h0]
    exact fun h => (by decide : (1 : Fin 2) ≠ 0) (b.injective (p₁.injective h))
  have h01 : c 0 ≠ c 1 := fun h => (by decide : (0 : Fin 2) ≠ 1) (c.injective h)
  refine ⟨p₁.trans p₂, ?_⟩
  apply Embedding.ext
  intro i
  fin_cases i
  · change p₂ (p₁ (b 0)) = c 0
    rw [h0]
    exact Equiv.swap_apply_of_ne_of_ne h10.symm h01
  · change p₂ (p₁ (b 1)) = c 1
    exact Equiv.swap_apply_left _ _

private noncomputable def pairInclusionCount {n s : ℕ} (b : Fin 2 ↪ Fin n) : ℕ :=
  (Finset.univ.filter fun e : Fin s ↪ Fin n => Set.range b ⊆ Set.range e).card

private lemma pairInclusionCount_eq {n s : ℕ} (b c : Fin 2 ↪ Fin n) :
    pairInclusionCount (s := s) b = pairInclusionCount (s := s) c := by
  classical
  obtain ⟨p, hp⟩ := pairEmbedding_perm b c
  rw [← hp]
  unfold pairInclusionCount
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  refine Fintype.card_congr ((Equiv.embeddingCongr (Equiv.refl (Fin s)) p).subtypeEquiv ?_)
  intro e
  change Set.range b ⊆ Set.range e ↔ Set.range (b.trans p.toEmbedding) ⊆
    Set.range (e.trans p.toEmbedding)
  constructor
  · intro h a ha
    obtain ⟨j, hj⟩ := ha
    rw [← hj]
    obtain ⟨i, hi⟩ := h (Set.mem_range_self j)
    exact ⟨i, congrArg p hi⟩
  · intro h a ha
    obtain ⟨j, hj⟩ := ha
    rw [← hj]
    obtain ⟨i, hi⟩ := h (Set.mem_range_self j)
    exact ⟨i, p.injective hi⟩

private lemma count_pairs_in_embedding {n s : ℕ} (e : Fin s ↪ Fin n) :
    (Finset.univ.filter fun b : Fin 2 ↪ Fin n => Set.range b ⊆ Set.range e).card =
      Fintype.card (Fin 2 ↪ Fin s) := by
  classical
  rw [← Fintype.card_subtype]
  exact Fintype.card_congr
    ((Equiv.subtypeEquivRight (fun b : Fin 2 ↪ Fin n => Set.range_subset_iff)).trans
      ((Equiv.codRestrict (Fin 2) (Set.range e)).trans
        (Equiv.embeddingCongr (Equiv.refl (Fin 2)) e.toEquivRange.symm)))

private lemma pairInclusionCount_mul_eq {n s : ℕ} (b₀ : Fin 2 ↪ Fin n) :
    pairInclusionCount (s := s) b₀ * Fintype.card (Fin 2 ↪ Fin n) =
      Fintype.card (Fin s ↪ Fin n) * Fintype.card (Fin 2 ↪ Fin s) := by
  classical
  calc
    _ = ∑ b : Fin 2 ↪ Fin n, pairInclusionCount (s := s) b := by
      simp_rw [pairInclusionCount_eq _ b₀]
      simp [mul_comm]
    _ = ∑ b : Fin 2 ↪ Fin n, ∑ e : Fin s ↪ Fin n,
      if Set.range b ⊆ Set.range e then (1 : ℕ) else 0 := by
      simp only [Finset.sum_boole, pairInclusionCount, Nat.cast_id]
    _ = ∑ e : Fin s ↪ Fin n, ∑ b : Fin 2 ↪ Fin n,
      if Set.range b ⊆ Set.range e then (1 : ℕ) else 0 := Finset.sum_comm
    _ = _ := by simp [Finset.sum_boole, count_pairs_in_embedding]

/-- The fraction of embeddings containing a fixed pair is the ratio of second
descending factorials. -/
theorem forest_pair_embedding_fraction_eq {n s : ℕ} (hs : s ≤ n) (b : Fin 2 ↪ Fin n) :
    ((Finset.univ.filter fun e : Fin s ↪ Fin n => Set.range b ⊆ Set.range e).card : ℝ) /
      Fintype.card (Fin s ↪ Fin n) =
      ((s : ℝ) * ((s : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1)) := by
  classical
  have hn : 2 ≤ n := by simpa using Fintype.card_le_of_embedding b
  have hN : 0 < Fintype.card (Fin s ↪ Fin n) := by
    let : Nonempty (Fin s ↪ Fin n) := ⟨Fin.castLEEmb hs⟩
    exact Fintype.card_pos
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hNR : (0 : ℝ) < Fintype.card (Fin s ↪ Fin n) := by exact_mod_cast hN
  have h := congrArg (fun a : ℕ => (a : ℝ)) (pairInclusionCount_mul_eq (s := s) b)
  have h2 (m : ℕ) : (Fintype.card (Fin 2 ↪ Fin m) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
    by_cases hm : m = 0
    · subst m
      simp
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin, show 2 = 1 + 1 by decide,
      Nat.descFactorial_succ, Nat.descFactorial_one, Nat.cast_mul, Nat.cast_sub (by omega)]
    push_cast
    ring
  push_cast at h
  rw [h2, h2] at h
  change (pairInclusionCount (s := s) b : ℝ) / Fintype.card (Fin s ↪ Fin n) = _
  have hdenom : (n : ℝ) * ((n : ℝ) - 1) ≠ 0 := by nlinarith
  apply (div_eq_div_iff hNR.ne' hdenom).2
  linear_combination h

/-- The fraction of size-s embeddings containing any given pair is at most (s/n)². -/
theorem forest_pair_embedding_fraction_le {n s : ℕ} (hs : s ≤ n) (b : Fin 2 ↪ Fin n) :
    ((Finset.univ.filter fun e : Fin s ↪ Fin n => Set.range b ⊆ Set.range e).card : ℝ) /
      Fintype.card (Fin s ↪ Fin n) ≤ ((s : ℝ) / n) ^ 2 := by
  classical
  rw [forest_pair_embedding_fraction_eq hs b]
  have hn : 2 ≤ n := by simpa using Fintype.card_le_of_embedding b
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hsR : (s : ℝ) ≤ n := by exact_mod_cast hs
  have hn0 : (0 : ℝ) < n := by positivity
  have hn1 : 0 < (n : ℝ) - 1 := by linarith
  have h : ((s : ℝ) - 1) / ((n : ℝ) - 1) ≤ (s : ℝ) / n := by
    apply (div_le_div_iff₀ hn1 hn0).2
    nlinarith only [hsR]
  have hs0 : 0 ≤ (s : ℝ) / n := by positivity
  calc
    ((s : ℝ) * ((s : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1)) =
        ((s : ℝ) / n) * (((s : ℝ) - 1) / ((n : ℝ) - 1)) := by rw [div_mul_div_comm]
    _ ≤ ((s : ℝ) / n) * ((s : ℝ) / n) := mul_le_mul_of_nonneg_left h hs0
    _ = _ := (sq _).symm

end Hansen_METRICS.Ch29
