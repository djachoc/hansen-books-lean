import Hansen_METRICS.Ch16.TimeSeriesModels

noncomputable section

open Set Filter MeasureTheory
open scoped Topology Matrix

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.6. The equally spaced grid points in the unit interval. -/
def unitTimeGrid (n : ℕ) (i : Fin (n+1)) : UnitTime :=
  ⟨(i.val : ℝ) / n, by
    constructor
    · positivity
    · by_cases hn : n = 0
      · simp [hn]
      · have hp : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
        exact (div_le_one hp).2 (by exact_mod_cast Nat.le_of_lt_succ i.isLt)⟩

/-- ECON Theorem 16.6. Left-endpoint matrix forward sum for two bounded paths. -/
def unitForwardSum {a b : ℕ} (n : ℕ) (X : UnitPath a) (B : UnitPath b) :
    Matrix (Fin a) (Fin b) ℝ :=
  fun j l => ∑ i : Fin n, X (unitTimeGrid n i.castSucc,j) *
    (B (unitTimeGrid n i.succ,l) - B (unitTimeGrid n i.castSucc,l))

/-- ECON Theorem 16.7. The scalar forward sum over a discrete partial-sum
path has the exact terminal-square minus quadratic-variation identity. -/
theorem partial_sum_forward_identity (n : ℕ) (z : ℕ → ℝ) :
    (2 : ℝ) * (∑ t ∈ Finset.range n, (∑ i ∈ Finset.range t, z i) * z t) =
      (∑ i ∈ Finset.range n, z i)^2 - ∑ i ∈ Finset.range n, (z i)^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ (f := fun t => (∑ i ∈ Finset.range t, z i)*z t),
      Finset.sum_range_succ (f := z),
      Finset.sum_range_succ (f := fun i => (z i)^2)]
    rw [mul_add, ih]
    ring

end Hansen_METRICS.Ch16
