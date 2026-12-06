import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Degree.Lemmas

noncomputable section

open Polynomial

namespace Hansen_PSE.Ch09.SmoothEdgeworth

/-- PSE Theorem 9.11. A diagonal multilinear form restricted to an affine real line,
written as a scalar polynomial. -/
def edgeworthDiagonalLinePolynomial
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (D : ContinuousMultilinearMap ℝ (fun _ : Fin m => E) ℝ) (v w : E) : Polynomial ℝ :=
  ∑ s : Finset (Fin m), Polynomial.monomial s.card
    (D (s.piecewise (fun _ => w) (fun _ => v)))

theorem edgeworth_diagonal_line_polynomial_degree
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (D : ContinuousMultilinearMap ℝ (fun _ : Fin m => E) ℝ) (v w : E) :
    (edgeworthDiagonalLinePolynomial D v w).natDegree ≤ m := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.2
  intro j hj
  simp only [edgeworthDiagonalLinePolynomial,Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro s _
  have hsm : s.card ≤ m := s.card_le_univ.trans_eq (Fintype.card_fin m)
  have h : s.card ≠ j := by omega
  simp [Polynomial.coeff_monomial,h]

theorem edgeworth_diagonal_line_polynomial_eval
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (D : ContinuousMultilinearMap ℝ (fun _ : Fin m => E) ℝ) (v w : E) (t : ℝ) :
    (edgeworthDiagonalLinePolynomial D v w).eval t = D (fun _ => v+t • w) := by
  have hPoint (s : Finset (Fin m)) :
      D (s.piecewise (fun _ => t • w) (fun _ => v)) =
        (t^s.card)*D (s.piecewise (fun _ => w) (fun _ => v)) := by
    let p := s.piecewise (fun _ => w) (fun _ => v)
    have hp : s.piecewise (fun i => t • p i) p =
        s.piecewise (fun _ => t • w) (fun _ => v) := by
      funext i
      by_cases h : i ∈ s <;> simp [p,h]
    have h := D.toMultilinearMap.map_piecewise_smul (fun _ => t) p s
    simpa only [hp,p,Finset.prod_const,smul_eq_mul,
      ContinuousMultilinearMap.coe_coe] using h
  simp only [edgeworthDiagonalLinePolynomial,Polynomial.eval_finsetSum,Polynomial.eval_monomial]
  have hsum := D.toMultilinearMap.map_add_univ (fun _ => t • w) (fun _ => v)
  have hLine : ((fun _ : Fin m => t • w) + (fun _ : Fin m => v)) =
      fun _ => v+t • w := funext (fun _ => add_comm _ _)
  simp only [ContinuousMultilinearMap.coe_coe,hLine] at hsum
  rw [hsum]
  exact Finset.sum_congr rfl (fun s _ => by rw [hPoint,mul_comm])

/-- PSE Theorem 9.11. Reflection of the point on the line changes the diagonal form by
the parity of its degree. -/
theorem edgeworth_diagonal_line_polynomial_parity
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (D : ContinuousMultilinearMap ℝ (fun _ : Fin m => E) ℝ) (v w : E) (t : ℝ) :
    (edgeworthDiagonalLinePolynomial D (-v) w).eval (-t) =
      (-1 : ℝ)^m * (edgeworthDiagonalLinePolynomial D v w).eval t := by
  rw [edgeworth_diagonal_line_polynomial_eval,edgeworth_diagonal_line_polynomial_eval]
  have h := D.toMultilinearMap.map_smul_univ (fun _ => (-1 : ℝ)) (fun _ => v+t • w)
  simpa [Finset.prod_const,neg_add,neg_smul,smul_eq_mul] using h

end Hansen_PSE.Ch09.SmoothEdgeworth
