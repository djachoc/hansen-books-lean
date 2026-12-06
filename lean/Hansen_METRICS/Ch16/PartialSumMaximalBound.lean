import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

noncomputable section

namespace Hansen_METRICS.Ch16

/-- Running maximum of the positive excess over a fixed threshold. -/
def runningPositive (s : ℕ → ℝ) (a : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => max (runningPositive s a n) (s (n + 1) - a)

private theorem runningPositive_nonneg (s : ℕ → ℝ) (a : ℝ) (n : ℕ) :
    0 ≤ runningPositive s a n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact ih.trans (le_max_left _ _)

private theorem positivePart_le_runningPositive (s : ℕ → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (hs : s 0 = 0) (n : ℕ) : max 0 (s n - a) ≤ runningPositive s a n := by
  cases n with
  | zero => simpa [hs, runningPositive] using ha
  | succ n => exact max_le (runningPositive_nonneg s a _) (le_max_right _ _)

/-- The deterministic path inequality underlying the one-sided maximal
estimate for stationary mixing sums. The increment of the predictable
multiplier is bounded by twice the corresponding path increment and
vanishes before the running maximum crosses the threshold.
See Dedecker and Rio (2000), Proposition 1(a). -/
theorem partialSum_oneSided_maximal_bound (s : ℕ → ℝ) (hs : s 0 = 0)
    {a : ℝ} (ha : 0 ≤ a) :
    let M := runningPositive s a
    let X := fun k => s (k+1) - s k
    let D := fun k => 2 * max 0 (s k - a) - M k
    (∀ n, M n ^ 2 ≤
      4 * (∑ k ∈ Finset.range n, (D (k+1) - D k) * (s n - s (k+1))) +
      4 * (∑ k ∈ Finset.range n, if 0 < M (k+1) then X k ^ 2 else 0)) ∧
    (∀ k, |D (k+1) - D k| ≤ if 0 < M (k+1) then 2 * |X k| else 0) := by
  intro M X D
  let P := fun k => max 0 (s k - a)
  have hM (k : ℕ) : 0 ≤ M k := runningPositive_nonneg s a k
  have hP (k : ℕ) : P k ≤ M k := positivePart_le_runningPositive s ha hs k
  have hP₀ (k : ℕ) : 0 ≤ P k := le_max_left _ _
  have hPinit : P 0 = 0 := by simp [P, hs, max_eq_left (neg_nonpos.mpr ha)]
  have hDinit : D 0 = 0 := by
    change 2 * P 0 - 0 = 0
    simp only [hPinit, mul_zero, sub_zero]
  have hStep (k : ℕ) : M (k+1) = max (M k) (s (k+1) - a) := rfl
  have hMax (n : ℕ) : M n ^ 2 ≤ 2 * (s n - a) * M n -
      2 * (∑ k ∈ Finset.range n, M k * X k) := by
    induction n with
    | zero => simp [M, runningPositive]
    | succ k ih =>
        rw [Finset.sum_range_succ]
        have ht : M (k+1) ^ 2 - M k ^ 2 ≤ 2 * (s (k+1) - a) * (M (k+1) - M k) := by
          rw [hStep]
          by_cases h₀ : s (k+1) - a ≤ M k
          · rw [max_eq_left h₀]; ring_nf; exact le_rfl
          · rw [max_eq_right (le_of_not_ge h₀)]
            nlinarith [sq_nonneg (s (k+1) - a - M k)]
        dsimp only [X] at ih ⊢
        nlinarith only [ht, ih]
  have hSquare (n : ℕ) : P n ^ 2 ≤ 2 * (∑ k ∈ Finset.range n, P k * X k) +
      ∑ k ∈ Finset.range n, if 0 < M (k+1) then X k ^ 2 else 0 := by
    induction n with
    | zero => simp [hPinit]
    | succ k ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have hLocal : P (k+1) ^ 2 ≤ P k ^ 2 + 2 * P k * X k +
            (if 0 < M (k+1) then X k ^ 2 else 0) := by
          by_cases hNew : 0 < M (k+1)
          · rw [ite_eq_left hNew]
            dsimp only [P, X]
            by_cases hOld : s k - a ≤ 0 <;> by_cases hNext : s (k+1) - a ≤ 0
            · rw [max_eq_left hOld, max_eq_left hNext]
              nlinarith [sq_nonneg (s (k+1) - s k)]
            · rw [max_eq_left hOld, max_eq_right (le_of_not_ge hNext)]
              nlinarith [mul_nonneg (neg_nonneg.mpr hOld) (sub_nonneg.mpr (show s k ≤ s (k+1) by linarith))]
            · rw [max_eq_right (le_of_not_ge hOld), max_eq_left hNext]
              nlinarith [sq_nonneg (s (k+1) - a)]
            · rw [max_eq_right (le_of_not_ge hOld), max_eq_right (le_of_not_ge hNext)]
              ring_nf
              exact le_rfl
          · have hEq : M (k+1) = 0 := le_antisymm (le_of_not_gt hNew) (hM _)
            have hBoth : P k = 0 ∧ P (k+1) = 0 :=
              ⟨le_antisymm ((hP k).trans ((le_max_left _ _).trans_eq
                ((hStep k).symm.trans hEq))) (hP₀ k),
                le_antisymm ((hP _).trans_eq hEq) (hP₀ _)⟩
            simp [hBoth.1, hBoth.2, hNew]
        linarith only [hLocal, ih]
  have hSummation (n : ℕ) :
      (∑ k ∈ Finset.range n, (D (k+1) - D k) * (s n - s (k+1))) =
        ∑ k ∈ Finset.range n, D k * X k := by
    induction n with
    | zero => simp
    | succ k ih =>
        have hTel : (∑ j ∈ Finset.range k, (D (j+1) - D j)) = D k := by
          rw [Finset.sum_range_sub, hDinit, sub_zero]
        have hFun (j : ℕ) : (D (j+1) - D j) * (s (k+1) - s (j+1)) =
            (D (j+1) - D j) * (s k - s (j+1)) + (D (j+1) - D j) * X k := by
          dsimp only [X]
          ring
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        simp only [sub_self, mul_zero, add_zero]
        simp_rw [hFun]
        rw [Finset.sum_add_distrib, ih, ← Finset.sum_mul, hTel]
  constructor
  · intro n
    have hUse : 2 * (s n - a) * M n ≤ (M n ^ 2) / 2 + 2 * P n ^ 2 := by
      have hh : 2 * (s n - a) * M n ≤ 2 * P n * M n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
          (hM n)
      nlinarith [sq_nonneg (M n - 2 * P n)]
    rw [hSummation]
    have hLin : (∑ k ∈ Finset.range n, D k * X k) =
        2 * (∑ k ∈ Finset.range n, P k * X k) - ∑ k ∈ Finset.range n, M k * X k := by
      change (∑ k ∈ Finset.range n, (2 * P k - M k) * X k) = _
      simp_rw [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hLin]
    linarith only [hUse, hMax n, hSquare n]
  · intro k
    have hD : D (k+1) - D k = 2 * (P (k+1) - P k) - (M (k+1) - M k) := by
      change (2 * P (k+1) - M (k+1)) - (2 * P k - M k) = _
      ring
    rw [hD]
    by_cases hNew : 0 < M (k+1)
    · rw [ite_eq_left hNew]
      by_cases hStay : s (k+1) - a ≤ M k
      · have hEq := (hStep k).trans (max_eq_left hStay)
        rw [hEq, sub_self, sub_zero, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        dsimp only [P, X]
        rw [max_comm 0 (s (k+1) - a), max_comm 0 (s k - a)]
        exact (abs_max_sub_max_le_abs (s (k+1) - a) (s k - a) 0).trans_eq
          (congrArg abs (by ring))
      · have hEq := (hStep k).trans (max_eq_right (le_of_not_ge hStay))
        have hNext : P (k+1) = M (k+1) := by
          change max 0 (s (k+1) - a) = _
          rw [hEq, max_eq_right (hEq ▸ (hM (k+1)))]
        have hRise : 0 ≤ M (k+1) - M k := sub_nonneg.mpr (by rw [hStep]; exact le_max_left _ _)
        have hPdiff : 0 ≤ P (k+1) - P k := by linarith [hP k]
        have hSmall : P (k+1) - P k ≤ X k := by
          change P (k+1) - P k ≤ s (k+1) - s k
          linarith [show s k - a ≤ P k from le_max_right _ _]
        have hNonneg : 0 ≤ 2 * (P (k+1) - P k) - (M (k+1) - M k) := by
          linarith [hP k]
        rw [abs_of_nonneg hNonneg, abs_of_nonneg (hPdiff.trans hSmall)]
        linarith
    · have hEq : M (k+1) = 0 := le_antisymm (le_of_not_gt hNew) (hM _)
      have hOld : M k = 0 := le_antisymm ((le_max_left (M k) (s (k+1) - a)).trans_eq
        ((hStep k).symm.trans hEq)) (hM _)
      have hp : P k = 0 := le_antisymm ((hP k).trans_eq hOld) (hP₀ _)
      have hq : P (k+1) = 0 := le_antisymm ((hP _).trans_eq hEq) (hP₀ _)
      simp [hEq, hOld, hp, hq]

end Hansen_METRICS.Ch16
