import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Complex.Basic

/-! # ECON Chapter 14: Stable Lag Polynomial Inversion -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Set
open scoped Topology NNReal

noncomputable section

namespace Hansen_METRICS.Ch14

/-- Power-series coefficients of the reciprocal of
`∏ i, (1 - a i * z)`. The recursion multiplies by a geometric series. -/
def lagInverseCoefficients : (p : ℕ) → (Fin p → ℂ) → ℕ → ℂ
  | 0, _, n => if n = 0 then 1 else 0
  | p + 1, a, n =>
    ∑ k ∈ Finset.range (n + 1), (a 0) ^ k * lagInverseCoefficients p (Fin.tail a) (n - k)

private lemma inverse_coeff_bound (p : ℕ) (a : Fin p → ℂ)
    {l : ℝ} (hl : 0 ≤ l) (ha : ∀ i, ‖a i‖ ≤ l) (n : ℕ) :
    ‖lagInverseCoefficients p a n‖ ≤ ((n : ℝ) + 1) ^ p * l ^ n := by
  induction p generalizing n with
  | zero =>
    by_cases hn : n = 0
    · subst n
      simp [lagInverseCoefficients]
    · simp only [lagInverseCoefficients, ite_eq_right hn, norm_zero, pow_zero, one_mul]
      exact pow_nonneg hl _
  | succ p ih =>
    change ‖∑ k ∈ Finset.range (n + 1), a 0 ^ k *
      lagInverseCoefficients p (Fin.tail a) (n - k)‖ ≤ _
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ k ∈ Finset.range (n + 1), (((n : ℝ) + 1) ^ p * l ^ n) := by
        apply Finset.sum_le_sum
        intro k hk
        have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
        have hk₁ := pow_le_pow_left₀ (norm_nonneg (a 0)) (ha 0) k
        have hk₂ : ‖lagInverseCoefficients p (Fin.tail a) (n - k)‖ ≤
            ((n : ℝ) + 1) ^ p * l ^ (n - k) := by
          refine (ih (Fin.tail a) (fun i => ha i.succ) (n - k)).trans ?_
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
            (add_le_add (Nat.cast_le.mpr (Nat.sub_le n k)) le_rfl) p) (pow_nonneg hl _)
        rw [norm_mul, norm_pow]
        refine (mul_le_mul hk₁ hk₂ (norm_nonneg _) (pow_nonneg hl _)).trans_eq ?_
        calc
          _ = ((n : ℝ) + 1) ^ p * (l ^ k * l ^ (n - k)) := by ring
          _ = _ := by rw [← pow_add, Nat.add_sub_of_le hkn]
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_succ, pow_succ]
        ring

private lemma summable_shifted_pow_geometric (p : ℕ) {l : ℝ} (hl : 0 ≤ l) (hl₁ : l < 1) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ p * l ^ n) := by
  rcases eq_or_lt_of_le hl with rfl | hpos
  · apply summable_of_ne_finset_zero (s := {0})
    intro n hn
    have hn₀ : n ≠ 0 := by simpa using hn
    simp [zero_pow hn₀]
  · have h := summable_pow_mul_geometric_of_norm_lt_one p
      (show ‖l‖ < 1 by simpa [Real.norm_eq_abs, abs_of_nonneg hl] using hl₁)
    have hShift := (summable_nat_add_iff 1).mpr h
    refine (hShift.mul_right l⁻¹).congr fun n => ?_
    rw [Nat.cast_add, Nat.cast_one, pow_succ l]
    simp [mul_assoc, hpos.ne']

private lemma inverse_coeff_summable (p : ℕ) (a : Fin p → ℂ)
    {l : ℝ} (hl : 0 ≤ l) (hl₁ : l < 1) (ha : ∀ i, ‖a i‖ ≤ l) :
    Summable (fun j => ‖lagInverseCoefficients p a j‖) :=
  (summable_shifted_pow_geometric p hl hl₁).of_nonneg_of_le
    (fun _ => norm_nonneg _) (inverse_coeff_bound p a hl ha)

private lemma inverse_coeff_evaluation (p : ℕ) (a : Fin p → ℂ)
    {l : ℝ} (hl : 0 ≤ l) (hl₁ : l < 1) (ha : ∀ i, ‖a i‖ ≤ l)
    (z : ℂ) (hz : ‖z‖ ≤ 1) :
    (∑' j : ℕ, lagInverseCoefficients p a j * z ^ j) =
      (∏ i : Fin p, (1 - a i * z))⁻¹ := by
  induction p with
  | zero =>
    simp only [lagInverseCoefficients, ite_mul, zero_mul, Fin.prod_univ_zero, inv_one]
    simp
  | succ p ih =>
    have hAz : ‖a 0 * z‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hz).trans_lt ((ha 0).trans_lt hl₁)
    have hAbsTail := inverse_coeff_summable p (Fin.tail a) hl hl₁ (fun i => ha i.succ)
    have ht : Summable (fun j : ℕ => ‖lagInverseCoefficients p (Fin.tail a) j * z ^ j‖) :=
      hAbsTail.of_nonneg_of_le (fun _ => norm_nonneg _) fun j => by
        rw [norm_mul, norm_pow]
        exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)
    have hCauchy := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      (summable_norm_geometric_of_norm_lt_one hAz) ht
    have hConv (n : ℕ) :
        (∑ x ∈ Finset.antidiagonal n,
          (a 0 * z) ^ x.1 * (lagInverseCoefficients p (Fin.tail a) x.2 * z ^ x.2)) =
          lagInverseCoefficients (p + 1) a n * z ^ n := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      change _ = (∑ k ∈ Finset.range (n + 1), a 0 ^ k * lagInverseCoefficients p (Fin.tail a) (n - k)) * z ^ n
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hp : z ^ n = z ^ k * z ^ (n - k) := by
        rw [← pow_add, Nat.add_sub_of_le (by have := Finset.mem_range.mp hk; omega)]
      rw [mul_pow, hp]
      ring
    simp_rw [hConv] at hCauchy
    rw [← hCauchy, tsum_geometric_of_norm_lt_one hAz, ih (Fin.tail a) (fun i => ha i.succ),
      Fin.prod_univ_succ]
    exact (mul_inv _ _).symm

/-- ECON Theorem 14.24.
The normalized lag polynomial with roots outside the closed unit disc
has an absolutely summable causal inverse. Its coefficient bound uses
the maximum inverse-root modulus. -/
theorem theorem_14_24 {p : ℕ} (roots : Fin p → ℂ) (hRoots : ∀ i, 1 < ‖roots i‖) :
    let a := fun i => (roots i)⁻¹
    let maxRoot : ℝ≥0 := (Finset.univ : Finset (Fin p)).sup (fun i => ‖a i‖₊)
    let l : ℝ := maxRoot
    let b := lagInverseCoefficients p a
    (∀ j : ℕ, ‖b j‖ ≤ ((j : ℝ) + 1) ^ p * l ^ j) ∧
    Summable (fun j => ‖b j‖) ∧
    (∀ z : ℂ, ‖z‖ ≤ 1 → HasSum (fun j : ℕ => b j * z ^ j)
      (∏ i : Fin p, (1 - z / roots i))⁻¹) := by
  intro a maxRoot l b
  have hl : 0 ≤ l := NNReal.coe_nonneg _
  have hA (i : Fin p) : ‖a i‖ ≤ l := Finset.le_sup (f := fun i => ‖a i‖₊) (Finset.mem_univ i)
  have hA₁ (i : Fin p) : ‖a i‖ < 1 := by
    change ‖(roots i)⁻¹‖ < 1
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ (hRoots i)
  have hl₁ : l < 1 := by
    change (Finset.univ.sup (fun i => ‖a i‖₊) : ℝ≥0) < 1
    exact (Finset.sup_lt_iff (by norm_num : (⊥ : ℝ≥0) < 1)).mpr fun i _ => hA₁ i
  refine ⟨inverse_coeff_bound p a hl hA, inverse_coeff_summable p a hl hl₁ hA, ?_⟩
  intro z hz
  have hInt : Summable (fun j : ℕ => b j * z ^ j) := by
    apply Summable.of_norm
    exact (inverse_coeff_summable p a hl hl₁ hA).of_nonneg_of_le
      (fun _ => norm_nonneg _) fun j => by
        rw [norm_mul, norm_pow]
        exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)
  have hProd : (∏ i : Fin p, (1 - z / roots i)) = ∏ i : Fin p, (1 - a i * z) :=
    Finset.prod_congr rfl fun i _ => by simp [a, div_eq_mul_inv, mul_comm]
  rw [hProd, ← inverse_coeff_evaluation p a hl hl₁ hA z hz]
  exact hInt.hasSum

end Hansen_METRICS.Ch14
