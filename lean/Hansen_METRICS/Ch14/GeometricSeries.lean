import Mathlib.Analysis.SpecificLimits.Normed

/-! # ECON Chapter 14: Geometric Power Series -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Hansen_METRICS.Ch14

/-- ECON Theorem 14.20.
The geometric power series sums to the reciprocal of one minus its ratio
and converges absolutely whenever the ratio has absolute value below one. -/
theorem theorem_14_20 (β : ℝ) (hβ : |β| < 1) :
    HasSum (fun n : ℕ => β ^ n) (1 - β)⁻¹ ∧
      Summable (fun n : ℕ => |β| ^ n) := by
  exact ⟨hasSum_geometric_of_abs_lt_one hβ,
    summable_geometric_of_abs_lt_one (by rwa [abs_abs])⟩

end Hansen_METRICS.Ch14
