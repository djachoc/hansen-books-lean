import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section

open Polynomial

namespace Hansen_PSE.Ch09.SmoothEdgeworth

private theorem edgeworth_quadratic_eval {p : Polynomial ℝ} (hp : p.natDegree ≤ 2) (x : ℝ) :
    p.eval x = p.coeff 0+p.coeff 1*x+p.coeff 2*x^2 := by
  rw [Polynomial.eval_eq_sum_range' (show p.natDegree < 3 by omega),Finset.sum_range_succ,
    Finset.sum_range_succ,Finset.sum_range_succ]
  simp

private theorem edgeworth_cubic_eval {p : Polynomial ℝ} (hp : p.natDegree ≤ 3) (x : ℝ) :
    p.eval x = p.coeff 0+p.coeff 1*x+p.coeff 2*x^2+p.coeff 3*x^3 := by
  rw [Polynomial.eval_eq_sum_range' (show p.natDegree < 4 by omega),Finset.sum_range_succ,
    Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ]
  simp

theorem edgeworth_quadratic_line_remainder
    {p : Polynomial ℝ} (hp : p.natDegree ≤ 2) (x z : ℝ) :
    p.eval z-p.eval x-p.derivative.eval x*(z-x) = p.coeff 2*(z-x)^2 := by
  have hpD : p.derivative.natDegree < 2 :=
    lt_of_le_of_lt (p.natDegree_derivative_le.trans (by omega : p.natDegree-1 ≤ 1)) (by decide)
  rw [edgeworth_quadratic_eval hp,edgeworth_quadratic_eval hp,
    Polynomial.eval_eq_sum_range' hpD,Finset.sum_range_succ,Finset.sum_range_succ]
  simp only [Finset.range_zero,Finset.sum_empty,zero_add,pow_zero,pow_one,mul_one,
    Polynomial.coeff_derivative,show 0+1=1 by decide,show 1+1=2 by decide,
    Nat.cast_one,show ((2 : ℕ) : ℝ)=2 by norm_num]
  ring

theorem edgeworth_cubic_line_divided_difference
    {p : Polynomial ℝ} (hp : p.natDegree ≤ 3) (x z : ℝ) :
    p.eval z-p.eval x = (z-x)*
      (p.coeff 1+p.coeff 2*(z+x)+p.coeff 3*(z^2+z*x+x^2)) := by
  rw [edgeworth_cubic_eval hp,edgeworth_cubic_eval hp]
  ring

/-- PSE Theorem 9.11. The conditional cubic has a quadratic Lipschitz envelope on each
finite cutoff window. -/
theorem edgeworth_cubic_line_window_lipschitz
    {p : Polynomial ℝ} (hp : p.natDegree ≤ 3) {R x z : ℝ}
    (hx : |x| ≤ R) (hz : |z| ≤ R) :
    |p.eval z-p.eval x| ≤
      (|p.coeff 1|+2*R*|p.coeff 2|+3*R^2*|p.coeff 3|) * |z-x| := by
  have hR : 0 ≤ R := (abs_nonneg x).trans hx
  have hLin : |z+x| ≤ 2*R := (abs_add_le z x).trans (by linarith)
  have hQuad : |z^2+z*x+x^2| ≤ 3*R^2 := by
    calc
      _ ≤ |z^2+z*x|+|x^2| := abs_add_le _ _
      _ ≤ |z^2|+|z*x|+|x^2| := add_le_add (abs_add_le _ _) le_rfl
      _ = |z|^2+|z| *|x|+|x|^2 := by rw [abs_pow,abs_pow,abs_mul]
      _ ≤ 3*R^2 := by
        have h₁ : |z|^2 ≤ R^2 := pow_le_pow_left₀ (abs_nonneg z) hz 2
        have h₂ : |x|^2 ≤ R^2 := pow_le_pow_left₀ (abs_nonneg x) hx 2
        have h₃ := mul_le_mul hz hx (abs_nonneg _) hR
        linarith
  rw [edgeworth_cubic_line_divided_difference hp,abs_mul,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  calc
    _ ≤ |p.coeff 1+p.coeff 2*(z+x)|+|p.coeff 3*(z^2+z*x+x^2)| := abs_add_le _ _
    _ ≤ |p.coeff 1|+|p.coeff 2*(z+x)|+|p.coeff 3*(z^2+z*x+x^2)| :=
      add_le_add (abs_add_le _ _) le_rfl
    _ ≤ _ := by
      simp only [abs_mul]
      linarith [mul_le_mul_of_nonneg_left hLin (abs_nonneg (p.coeff 2)),
        mul_le_mul_of_nonneg_left hQuad (abs_nonneg (p.coeff 3))]

end Hansen_PSE.Ch09.SmoothEdgeworth
