import Hansen_METRICS.Ch29.HonestForestGeometry
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

noncomputable section

open scoped BigOperators

namespace Hansen_METRICS.Ch29

/-- ECON Result (29.17 Wager and Athey asymptotic normality of honest random forests).
A relative volume contraction in a single-coordinate split bounds the contraction
of that side of the cell. -/
theorem forest_split_width_le_of_volume_le {d : ℕ} (a : Fin d) (before after : Fin d → ℝ)
    {θ : ℝ} (hPos : ∀ j, 0 < before j) (hSame : ∀ j, j ≠ a → after j = before j)
    (hVol : (∏ j, after j) ≤ θ * ∏ j, before j) :
    after a ≤ θ * before a := by
  classical
  let P := ∏ j ∈ Finset.univ.erase a, before j
  have hP : 0 < P := Finset.prod_pos fun j _ => hPos j
  have hEq : (∏ j ∈ Finset.univ.erase a, after j) = P := by
    apply Finset.prod_congr rfl
    intro j hj
    exact hSame j (Finset.ne_of_mem_erase hj)
  rw [← Finset.mul_prod_erase Finset.univ after (Finset.mem_univ a),
    ← Finset.mul_prod_erase Finset.univ before (Finset.mem_univ a), hEq,
    ← mul_assoc] at hVol
  exact le_of_mul_le_mul_right hVol hP

/-- ECON Result (29.17 Wager and Athey asymptotic normality of honest random forests).
Before a cell reaches the volume threshold at which the relative contraction
hypothesis is applied, its width along an axis contracts geometrically with the
number of splits on that axis. -/
theorem forest_coordinate_width_le_of_split_count {d : ℕ} (axis : ℕ → Fin d)
    (width : ℕ → Fin d → ℝ) {θ : ℝ} (hθ : 0 ≤ θ) (n : ℕ)
    (hPos : ∀ i < n, ∀ j, 0 < width i j)
    (hSame : ∀ i < n, ∀ j, j ≠ axis i → width (i+1) j = width i j)
    (hVol : ∀ i < n, (∏ j, width (i+1) j) ≤ θ * ∏ j, width i j)
    (j : Fin d) :
    width n j ≤ θ ^ ((Finset.range n).filter fun i => axis i = j).card * width 0 j := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    have hprev := ih (fun i hi => hPos i (Nat.lt_succ_of_lt hi))
      (fun i hi => hSame i (Nat.lt_succ_of_lt hi)) (fun i hi => hVol i (Nat.lt_succ_of_lt hi))
    have hmem : n ∉ (Finset.range n).filter (fun i => axis i = j) := by simp
    by_cases h : axis n = j
    · have hStep := forest_split_width_le_of_volume_le (axis n) (width n) (width (n+1))
        (hPos n (Nat.lt_succ_self n)) (hSame n (Nat.lt_succ_self n)) (hVol n (Nat.lt_succ_self n))
      rw [h] at hStep
      rw [Finset.range_add_one, Finset.filter_insert, ite_eq_left h,
        Finset.card_insert_of_notMem hmem, pow_succ]
      refine hStep.trans ?_
      rw [mul_comm _ θ, mul_assoc]
      exact mul_le_mul_of_nonneg_left hprev hθ
    · rw [hSame n (Nat.lt_succ_self n) j (Ne.symm h), Finset.range_add_one,
        Finset.filter_insert, ite_eq_right h]
      exact hprev

/-- ECON Result (29.17 Wager and Athey asymptotic normality of honest random forests).
A regular empirical split with relative mass errors bounded by ε has a
corresponding population volume contraction. -/
theorem forest_relative_volume_of_regular_split {α ε parent child parentEmp childEmp : ℝ}
    (hα : α ≤ 1) (hε : ε < 1)
    (hParent : parentEmp ≤ (1+ε)*parent) (hChild : (1-ε)*child ≤ childEmp)
    (hSplit : childEmp ≤ (1-α)*parentEmp) :
    child ≤ ((1-α)*(1+ε)/(1-ε))*parent := by
  calc
    child ≤ childEmp / (1-ε) :=
      (le_div_iff₀ (sub_pos.mpr hε)).2 (by simpa [mul_comm] using hChild)
    _ ≤ ((1-α)*(1+ε)*parent)/(1-ε) := by
      apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hε.le)
      calc
        childEmp ≤ (1-α)*parentEmp := hSplit
        _ ≤ (1-α)*((1+ε)*parent) := mul_le_mul_of_nonneg_left hParent (sub_nonneg.mpr hα)
        _ = (1-α)*(1+ε)*parent := (mul_assoc _ _ _).symm
    _ = _ := by ring

/-- ECON Result (29.17 Wager and Athey asymptotic normality of honest random forests).
Taking relative error tolerance α/4 leaves a strictly contracting population
volume factor for every regular split with positive α. -/
theorem forest_relative_volume_factor_lt_one {α : ℝ} (hα : α ∈ Set.Ioc 0 1) :
    (1-α)*(1+α/4)/(1-α/4) < 1 := by
  have hDen : 0 < 1-α/4 := by linarith only [hα.2]
  apply (div_lt_iff₀ hDen).2
  nlinarith only [hα.1, sq_nonneg α]

end Hansen_METRICS.Ch29
