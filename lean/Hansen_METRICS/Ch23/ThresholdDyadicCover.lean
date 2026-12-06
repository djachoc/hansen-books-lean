import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Real

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Hansen_METRICS.Ch23

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). Every positive distance beyond a base radius belongs to a dyadic shell. -/
theorem threshold_dyadic_shell {r d : ℝ} (hr : 0 < r) (hd : r ≤ d) :
    ∃ j : ℕ, r * 2^j ≤ d ∧ d < r * 2^(j+1) := by
  have hFind : ∃ n : ℕ, d < r * 2^n := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (d/r) (by norm_num : (1 : ℝ) < 2)
    exact ⟨n, by rw [mul_comm]; exact (div_lt_iff₀ hr).1 hn⟩
  have hne : Nat.find hFind ≠ 0 := by
    intro h
    have hn := Nat.find_spec hFind
    rw [h, pow_zero, mul_one] at hn
    exact (not_lt_of_ge hd) hn
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hne
  refine ⟨j, le_of_not_gt (Nat.find_min hFind (by omega)), ?_⟩
  simpa only [hj, Nat.succ_eq_add_one] using Nat.find_spec hFind

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). A dyadic error budget can be summed without assuming that either
the shell events or their union are measurable. -/
theorem threshold_dyadic_probability_bound {Ξ : Type*} [MeasurableSpace Ξ]
    (μ : Measure Ξ) {D E : Set Ξ} {B : ℕ → Set Ξ}
    (hCover : D ⊆ E ∪ ⋃ j, B j) {C q : ℝ≥0∞}
    (hBound : ∀ j, μ (B j) ≤ C * q^j) :
    μ D ≤ μ E + C * (1-q)⁻¹ := by
  calc
    _ ≤ μ (E ∪ ⋃ j, B j) := measure_mono hCover
    _ ≤ μ E + μ (⋃ j, B j) := measure_union_le _ _
    _ ≤ μ E + ∑' j, μ (B j) := add_le_add_right (measure_iUnion_le _) _
    _ ≤ μ E + ∑' j : ℕ, C * q^j := add_le_add_right (ENNReal.tsum_le_tsum hBound) _
    _ = _ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]

end Hansen_METRICS.Ch23
