import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # ECON Chapter 14: Linear Trends -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Set
open scoped Topology

noncomputable section

namespace Hansen_METRICS.Ch14

private lemma shifted_rpow_sum (r : ℝ) (hr : 0 < r) (n : ℕ) :
    (∑ i ∈ Finset.range n, ((i + 1 : ℕ) : ℝ) ^ r) =
      (∑ i ∈ Finset.range n, (i : ℝ) ^ r) + (n : ℝ) ^ r := by
  induction n with
  | zero => simp [Real.zero_rpow hr.ne']
  | succ n ih =>
    simp only [Finset.sum_range_succ, ih]

/-- ECON Theorem 14.36.
Positive real power sums have the normalized integral limit, with error bounded
by the reciprocal of the number of terms. -/
theorem theorem_14_36 (r : ℝ) (hr : 0 < r) :
    (∀ n : ℕ, 0 < n → (1 : ℝ) / (1 + r) ≤
        (n : ℝ) ^ (-1 - r) * (∑ i ∈ Finset.range n, ((i + 1 : ℕ) : ℝ) ^ r) ∧
      (n : ℝ) ^ (-1 - r) * (∑ i ∈ Finset.range n, ((i + 1 : ℕ) : ℝ) ^ r) ≤
        1 / (1 + r) + (n : ℝ)⁻¹) ∧
    Tendsto (fun n : ℕ => (n : ℝ) ^ (-1 - r) *
      ∑ i ∈ Finset.range n, ((i + 1 : ℕ) : ℝ) ^ r) atTop (𝓝 (1 / (1 + r))) := by
  have hSand (n : ℕ) (hn : 0 < n) :
      (1 : ℝ) / (1 + r) ≤ (n : ℝ) ^ (-1 - r) *
          (∑ i ∈ Finset.range n, ((i + 1 : ℕ) : ℝ) ^ r) ∧
        (n : ℝ) ^ (-1 - r) * (∑ i ∈ Finset.range n, ((i + 1 : ℕ) : ℝ) ^ r) ≤
          1 / (1 + r) + (n : ℝ)⁻¹ := by
    have hnPos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hMon : MonotoneOn (fun x : ℝ => x ^ r) (Icc 0 (0 + (n : ℝ))) :=
      fun _ hx _ _ hxy => Real.rpow_le_rpow hx.1 hxy hr.le
    have hLow := hMon.integral_le_sum
    have hHigh := hMon.sum_le_integral
    simp only [zero_add] at hLow hHigh
    have hInt : (∫ x in (0 : ℝ)..(n : ℝ), x ^ r) = (n : ℝ) ^ (1 + r) / (1 + r) := by
      rw [integral_rpow (Or.inl (by linarith : -1 < r))]
      rw [add_comm r 1, Real.zero_rpow (by linarith : 1 + r ≠ 0), sub_zero]
    rw [hInt] at hLow hHigh
    rw [show -1 - r = -(1 + r) by ring, Real.rpow_neg hnPos.le]
    let d := (n : ℝ) ^ (1 + r)
    have hd : 0 < d := Real.rpow_pos_of_pos hnPos _
    have hScale : d⁻¹ * (d / (1 + r)) = 1 / (1 + r) := by
      rw [← mul_div_assoc, inv_mul_cancel₀ hd.ne']
    have hTail : d⁻¹ * (n : ℝ) ^ r = (n : ℝ)⁻¹ := by
      unfold d
      rw [Real.rpow_add hnPos, Real.rpow_one]
      field_simp [hnPos.ne', (Real.rpow_pos_of_pos hnPos r).ne']
    constructor
    · rw [← hScale]
      exact mul_le_mul_of_nonneg_left hLow (inv_nonneg.mpr hd.le)
    · rw [shifted_rpow_sum r hr, mul_add, hTail, ← hScale]
      exact add_le_add (mul_le_mul_of_nonneg_left hHigh (inv_nonneg.mpr hd.le)) le_rfl
  refine ⟨hSand, ?_⟩
  have hN := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hUpper := (tendsto_const_nhds (x := (1 : ℝ) / (1 + r))).add hN
  rw [add_zero] at hUpper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn using (hSand n hn).1
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn using (hSand n hn).2

end Hansen_METRICS.Ch14
