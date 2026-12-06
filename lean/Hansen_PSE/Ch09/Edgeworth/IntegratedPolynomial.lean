import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section

open Polynomial MeasureTheory

namespace Hansen_PSE.Ch09.SmoothEdgeworth

/-- PSE Theorem 9.11. Integrate a family of polynomials of uniformly bounded degree
coefficient by coefficient. -/
def edgeworthIntegratedPolynomial {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) (N : ℕ) (p : Y → Polynomial ℝ) : Polynomial ℝ :=
  ∑ i ∈ Finset.range (N+1), monomial i (∫ y, (p y).coeff i ∂ν)

theorem edgeworth_integrated_polynomial_natDegree
    {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) (N : ℕ) (p : Y → Polynomial ℝ) :
    (edgeworthIntegratedPolynomial ν N p).natDegree ≤ N := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.2
  intro j hj
  rw [edgeworthIntegratedPolynomial,finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i hi
  have hij : i ≠ j := by
    have hi' := Finset.mem_range.1 hi
    omega
  simp [coeff_monomial,hij]

theorem edgeworth_integrated_polynomial_eval_integrable
    {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {N : ℕ} {p : Y → Polynomial ℝ}
    (hD : ∀ y, (p y).natDegree ≤ N)
    (hI : ∀ i ≤ N, Integrable (fun y => (p y).coeff i) ν)
    (x : ℝ) : Integrable (fun y => (p y).eval x) ν := by
  simp_rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_iff.2 (hD _))]
  apply integrable_finsetSum
  intro i hi
  exact (hI i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))).mul_const _

theorem edgeworth_integrated_polynomial_eval
    {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {N : ℕ} {p : Y → Polynomial ℝ}
    (hD : ∀ y, (p y).natDegree ≤ N)
    (hI : ∀ i ≤ N, Integrable (fun y => (p y).coeff i) ν)
    (x : ℝ) :
    (edgeworthIntegratedPolynomial ν N p).eval x = ∫ y, (p y).eval x ∂ν := by
  simp_rw [Polynomial.eval_eq_sum_range' (p := p _) (Nat.lt_succ_iff.2 (hD _))]
  rw [integral_finsetSum]
  · simp [edgeworthIntegratedPolynomial,Polynomial.eval_finsetSum,integral_mul_const]
  · exact fun i hi => (hI i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))).mul_const _

/-- PSE Theorem 9.11. Simultaneous parity in a visible coordinate and a measure-preserving
transformation of the other coordinates yields the same parity after
integrating the other coordinates. -/
theorem edgeworth_integrated_polynomial_eval_parity
    {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {N : ℕ} {p : Y → Polynomial ℝ}
    (hD : ∀ y, (p y).natDegree ≤ N)
    (hI : ∀ i ≤ N, Integrable (fun y => (p y).coeff i) ν)
    {s : Y → Y} (hs : AEMeasurable s ν) (hMap : ν.map s = ν) (c : ℝ)
    (hEval : ∀ (y : Y) (x : ℝ), (p (s y)).eval (-x) = c*(p y).eval x) (x : ℝ) :
    (edgeworthIntegratedPolynomial ν N p).eval (-x) =
      c*(edgeworthIntegratedPolynomial ν N p).eval x := by
  rw [edgeworth_integrated_polynomial_eval hD hI,edgeworth_integrated_polynomial_eval hD hI,
    ← integral_const_mul]
  have hM : AEStronglyMeasurable (fun y => (p y).eval (-x)) (ν.map s) := by
    rw [hMap]
    exact (edgeworth_integrated_polynomial_eval_integrable hD hI _).aestronglyMeasurable
  conv_lhs => rw [← hMap, integral_map hs hM]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y => hEval y x)

end Hansen_PSE.Ch09.SmoothEdgeworth
