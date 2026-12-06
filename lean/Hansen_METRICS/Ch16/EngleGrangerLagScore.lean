import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Intervals

noncomputable section

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.20. The contribution of a lagged difference to the
integrated-level score equals a shifted contemporaneous score plus a triangular
sum of difference cross products. This identity holds for every fitted residual. -/
theorem engleGranger_shifted_level_score (R : ℤ → ℝ) (s : ℤ) (n j : ℕ) :
    let d (t : ℤ) := R (t+1) - R t
    (∑ t ∈ Finset.range n, R (s+t) * d (s+t-j)) =
      (∑ t ∈ Finset.range n, R (s+t-j) * d (s+t-j)) +
        (∑ k ∈ Finset.range j, ∑ t ∈ Finset.range n, d (s+t-j+k) * d (s+t-j)) := by
  let d (t : ℤ) := R (t+1) - R t
  change (∑ t ∈ Finset.range n, R (s+t) * d (s+t-j)) = _
  rw [Finset.sum_comm (s := Finset.range j), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  change R (s+t) * d (s+t-j) = R (s+t-j) * d (s+t-j) +
    ∑ k ∈ Finset.range j, d (s+t-j+k) * d (s+t-j)
  rw [← Finset.sum_mul, ← add_mul]
  have htel : (∑ k ∈ Finset.range j, d (s+t-j+k)) = R (s+t) - R (s+t-j) := by
    have h := Finset.sum_range_sub (fun k : ℕ => R (s+t-j+k)) j
    push_cast at h
    simpa only [d, Nat.cast_zero, add_zero, sub_add_cancel, add_assoc] using h
  rw [htel]
  ring

end Hansen_METRICS.Ch16
