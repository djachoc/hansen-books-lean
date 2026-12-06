import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Basic.Real.Basic

/-! # ECON Chapter 15: VAR Transfer Coefficient Recursion -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped PowerSeries
noncomputable section
namespace Hansen_METRICS.Ch15

/-- The normalized autoregressive lag polynomial with coefficient matrices
indexed from 1, extended by zero past the autoregression order. -/
def varLagSeries {m p : ℕ} (A : Fin p → Matrix (Fin m) (Fin m) ℝ) :
    PowerSeries (Matrix (Fin m) (Fin m) ℝ) :=
  PowerSeries.mk fun
    | 0 => 1
    | n + 1 => if hn : n < p then -A ⟨n, hn⟩ else 0

/-- The coefficient at positive lag `n+1`, extended by zero beyond the model order. -/
def varLagCoefficient {m p : ℕ} (A : Fin p → Matrix (Fin m) (Fin m) ℝ) (n : ℕ) :
    Matrix (Fin m) (Fin m) ℝ :=
  if hn : n < p then A ⟨n, hn⟩ else 0

/-- ECON Theorem 15.5.
Multiplying the autoregressive lag polynomial by the causal transfer series
gives the identity exactly when the latter has identity constant term and
satisfies the coefficient recursion, preserving matrix multiplication order. -/
theorem theorem_15_5 {m p : ℕ} (A : Fin p → Matrix (Fin m) (Fin m) ℝ)
    (Θ : ℕ → Matrix (Fin m) (Fin m) ℝ) :
    varLagSeries A * PowerSeries.mk Θ = 1 ↔
      Θ 0 = 1 ∧ ∀ j : ℕ, Θ (j + 1) =
        ∑ k ∈ Finset.range (j + 1), varLagCoefficient A k * Θ (j - k) := by
  have hPos (j : ℕ) : PowerSeries.coeff (j + 1) (varLagSeries A * PowerSeries.mk Θ) =
      Θ (j + 1) - ∑ k ∈ Finset.range (j + 1), varLagCoefficient A k * Θ (j - k) := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ']
    simp only [PowerSeries.coeff_mk, varLagSeries, varLagCoefficient, Nat.sub_zero, one_mul]
    have hTerm (k : ℕ) : (if hn : k < p then -A ⟨k, hn⟩ else 0) * Θ (j + 1 - (k + 1)) =
        -(if hn : k < p then A ⟨k, hn⟩ else 0) * Θ (j - k) := by
      by_cases hk : k < p <;> simp [hk]
    simp_rw [hTerm, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg, add_comm]
  have hZero : PowerSeries.coeff 0 (varLagSeries A * PowerSeries.mk Θ) = Θ 0 := by
    simp [PowerSeries.coeff_mul, varLagSeries]
  constructor
  · intro h
    constructor
    · rw [← hZero, h, PowerSeries.coeff_one]; simp
    · intro j
      have hj := hPos j
      rw [h, PowerSeries.coeff_one] at hj
      simp at hj
      exact sub_eq_zero.mp hj.symm
  · rintro ⟨h0, hs⟩
    apply PowerSeries.ext
    intro j
    cases j with
    | zero => simpa [hZero, PowerSeries.coeff_one] using h0
    | succ j => rw [hPos, hs, sub_self, PowerSeries.coeff_one]; simp

end Hansen_METRICS.Ch15
