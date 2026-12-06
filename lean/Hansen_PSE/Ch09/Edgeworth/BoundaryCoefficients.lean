import Hansen_PSE.Ch09.Edgeworth.IntegratedPolynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Comp

noncomputable section

open MeasureTheory Polynomial

namespace Hansen_PSE.Ch09.SmoothEdgeworth

/-- PSE Theorem 9.11. The coefficient introduced at first order by the movement of the
leading Gaussian cutoff. -/
def edgeworthBoundaryFirst (A : Polynomial ℝ) : Polynomial ℝ := -A

/-- PSE Theorem 9.11. The second-order coefficient from moving the cutoff against the
leading Gaussian density and the cubic Hermite correction. -/
def edgeworthBoundarySecond (A B H₃ : Polynomial ℝ) : Polynomial ℝ :=
  A.derivative*A - B - Polynomial.C (1/2)*Polynomial.X*A^2 - A*H₃

theorem edgeworth_boundary_coefficients_eval (A B H₃ : Polynomial ℝ) (x : ℝ) :
    (edgeworthBoundaryFirst A).eval x = -(A.eval x) ∧
    (edgeworthBoundarySecond A B H₃).eval x =
      A.derivative.eval x * A.eval x - B.eval x - (x/2)*(A.eval x)^2 - A.eval x*H₃.eval x := by
  constructor
  · simp [edgeworthBoundaryFirst]
  · simp only [edgeworthBoundarySecond,Polynomial.eval_sub,Polynomial.eval_mul,
      Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_pow]
    ring

theorem edgeworth_boundary_coefficients_degree {A B H₃ : Polynomial ℝ}
    (hA : A.natDegree ≤ 2) (hB : B.natDegree ≤ 3) (hH : H₃.natDegree ≤ 3) :
    (edgeworthBoundaryFirst A).natDegree ≤ 2 ∧ (edgeworthBoundarySecond A B H₃).natDegree ≤ 5 := by
  constructor
  · simpa [edgeworthBoundaryFirst] using hA
  · have h₁ : (A.derivative*A).natDegree ≤ 5 := by
      refine natDegree_mul_le.trans ?_
      have hD := A.natDegree_derivative_le
      omega
    have h₂ : B.natDegree ≤ 5 := hB.trans (by decide)
    have h₃ : (Polynomial.C (1/2 : ℝ)*Polynomial.X*A^2).natDegree ≤ 5 := by
      refine natDegree_mul_le.trans ?_
      have hp : (A^2).natDegree ≤ 2 * A.natDegree := natDegree_pow_le
      have hc : (Polynomial.C (1/2 : ℝ)*Polynomial.X).natDegree ≤ 1 := by
        simpa using (natDegree_mul_le (p := Polynomial.C (1/2 : ℝ)) (q := Polynomial.X))
      omega
    have h₄ : (A*H₃).natDegree ≤ 5 := natDegree_mul_le.trans (by omega)
    have hs : (A.derivative*A-B).natDegree ≤ 5 := by
      simpa only [max_self] using natDegree_sub_le_of_le h₁ h₂
    have ht : (A.derivative*A-B-Polynomial.C (1/2)*Polynomial.X*A^2).natDegree ≤ 5 := by
      simpa only [max_self] using natDegree_sub_le_of_le hs h₃
    simpa only [edgeworthBoundarySecond,max_self] using natDegree_sub_le_of_le ht h₄

private theorem edgeworth_reflected_derivative_neg
    {A A' : Polynomial ℝ} (hA : ∀ x : ℝ, A'.eval (-x) = A.eval x) (x : ℝ) :
    A'.derivative.eval (-x) = -A.derivative.eval x := by
  have hD := (A'.hasDerivAt (-x)).comp x ((hasDerivAt_id x).neg)
  have hF : (A'.eval ∘ (Neg.neg : ℝ → ℝ)) = A.eval := funext hA
  rw [hF] at hD
  have hh := hD.unique (A.hasDerivAt x)
  simp only [mul_neg, mul_one] at hh
  linarith

theorem edgeworth_boundary_coefficients_parity
    {A A' B B' H₃ H₃' : Polynomial ℝ}
    (hA : ∀ x : ℝ, A'.eval (-x) = A.eval x)
    (hB : ∀ x : ℝ, B'.eval (-x) = -B.eval x)
    (hH : ∀ x : ℝ, H₃'.eval (-x) = -H₃.eval x)
    (x : ℝ) :
    (edgeworthBoundaryFirst A').eval (-x) = (edgeworthBoundaryFirst A).eval x ∧
    (edgeworthBoundarySecond A' B' H₃').eval (-x) = -(edgeworthBoundarySecond A B H₃).eval x := by
  constructor
  · simp [edgeworthBoundaryFirst,hA]
  · rw [(edgeworth_boundary_coefficients_eval A' B' H₃' (-x)).2,
      (edgeworth_boundary_coefficients_eval A B H₃ x).2,
      hA,hB,hH,edgeworth_reflected_derivative_neg hA]
    ring

/-- PSE Theorem 9.11. Integrating out the orthogonal Gaussian coordinates preserves the
degree and parity of the two cutoff corrections. -/
theorem edgeworth_integrated_boundary_coefficients
    {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) {s : Y → Y}
    (hs : AEMeasurable s ν) (hMap : ν.map s = ν)
    (A B H₃ : Y → Polynomial ℝ)
    (hA : ∀ y, (A y).natDegree ≤ 2) (hB : ∀ y, (B y).natDegree ≤ 3)
    (hH : ∀ y, (H₃ y).natDegree ≤ 3)
    (hAR : ∀ y x, (A (s y)).eval (-x) = (A y).eval x)
    (hBR : ∀ y x, (B (s y)).eval (-x) = -(B y).eval x)
    (hHR : ∀ y x, (H₃ (s y)).eval (-x) = -(H₃ y).eval x)
    (hI₁ : ∀ i ≤ 2, Integrable (fun y => (edgeworthBoundaryFirst (A y)).coeff i) ν)
    (hI₂ : ∀ i ≤ 5, Integrable (fun y => (edgeworthBoundarySecond (A y) (B y) (H₃ y)).coeff i) ν) :
    ∃ p₁ p₂ : Polynomial ℝ,
      p₁.natDegree ≤ 2 ∧ (∀ x, p₁.eval (-x) = p₁.eval x) ∧
      p₂.natDegree ≤ 5 ∧ (∀ x, p₂.eval (-x) = -p₂.eval x) ∧
      (∀ x, p₁.eval x = ∫ y, (edgeworthBoundaryFirst (A y)).eval x ∂ν) ∧
      (∀ x, p₂.eval x = ∫ y, (edgeworthBoundarySecond (A y) (B y) (H₃ y)).eval x ∂ν) := by
  let P₁ := fun y => edgeworthBoundaryFirst (A y)
  let P₂ := fun y => edgeworthBoundarySecond (A y) (B y) (H₃ y)
  have hD₁ (y : Y) : (P₁ y).natDegree ≤ 2 :=
    (edgeworth_boundary_coefficients_degree (hA y) (hB y) (hH y)).1
  have hD₂ (y : Y) : (P₂ y).natDegree ≤ 5 :=
    (edgeworth_boundary_coefficients_degree (hA y) (hB y) (hH y)).2
  refine ⟨edgeworthIntegratedPolynomial ν 2 P₁,edgeworthIntegratedPolynomial ν 5 P₂,
    edgeworth_integrated_polynomial_natDegree _ _ _,?_,
    edgeworth_integrated_polynomial_natDegree _ _ _,?_,
    edgeworth_integrated_polynomial_eval hD₁ hI₁,
    edgeworth_integrated_polynomial_eval hD₂ hI₂⟩
  · intro x
    simpa only [one_mul] using
      edgeworth_integrated_polynomial_eval_parity hD₁ hI₁ hs hMap 1
        (fun y z => by simpa [P₁] using
          (edgeworth_boundary_coefficients_parity (hAR y) (hBR y) (hHR y) z).1) x
  · intro x
    simpa only [neg_one_mul] using
      edgeworth_integrated_polynomial_eval_parity hD₂ hI₂ hs hMap (-1)
        (fun y z => by simpa [P₂] using
          (edgeworth_boundary_coefficients_parity (hAR y) (hBR y) (hHR y) z).2) x

end Hansen_PSE.Ch09.SmoothEdgeworth
