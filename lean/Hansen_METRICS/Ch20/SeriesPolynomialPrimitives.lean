import Hansen_METRICS.Ch20.SeriesApproximation
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section

open Set Filter MeasureTheory Polynomial
open scoped Topology Polynomial Interval

namespace Hansen_METRICS.Ch20

/-- ECON Theorem 20.1. Integrate the monomials of a polynomial with zero
constant of integration. -/
def seriesPolynomialPrimitive (p : ℝ[X]) : ℝ[X] :=
  p.sum fun j a => monomial (j + 1) (a / ((j : ℝ) + 1))

/-- ECON Theorem 20.1. A polynomial primitive differentiates to the original
polynomial and increases the degree by at most one. -/
theorem seriesPolynomialPrimitive_spec (p : ℝ[X]) :
    (seriesPolynomialPrimitive p).derivative = p ∧
      (seriesPolynomialPrimitive p).natDegree ≤ p.natDegree + 1 := by
  constructor
  · unfold seriesPolynomialPrimitive Polynomial.sum
    rw [Polynomial.derivative_sum]
    calc
      _ = p.sum fun j a => monomial j a := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Polynomial.derivative_monomial_succ, div_mul_cancel₀ _ (by positivity : (j : ℝ) + 1 ≠ 0)]
      _ = p := Polynomial.sum_monomial_eq p
  · unfold seriesPolynomialPrimitive Polynomial.sum
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j hj
    exact (Polynomial.natDegree_monomial_le _).trans
      (Nat.add_le_add_right (Polynomial.le_natDegree_of_mem_supp j hj) 1)

/-- ECON Theorem 20.1. Integrating the evaluation of a polynomial between
two endpoints gives the difference of the primitive values. -/
theorem seriesPolynomialPrimitive_interval (p : ℝ[X]) (a b : ℝ) :
    (∫ t in a..b, p.eval t) = (seriesPolynomialPrimitive p).eval b - (seriesPolynomialPrimitive p).eval a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x _
    simpa only [(seriesPolynomialPrimitive_spec p).1] using (seriesPolynomialPrimitive p).hasDerivAt x
  · exact p.continuous.intervalIntegrable a b

end Hansen_METRICS.Ch20
