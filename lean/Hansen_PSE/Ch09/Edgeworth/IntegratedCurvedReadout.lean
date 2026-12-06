import Hansen_PSE.Ch09.Edgeworth.BoundaryCoefficients
import Mathlib.Probability.Distributions.Gaussian.Real

noncomputable section

open Set MeasureTheory ProbabilityTheory Polynomial

namespace Hansen_PSE.Ch09.SmoothEdgeworth

/-- PSE Theorem 9.11. After inserting the Gaussian derivative, the movement of the curved
cutoff gives exactly the two polynomial correction terms. -/
theorem edgeworth_curved_boundary_gaussian_readout
    (A B H₃ : Polynomial ℝ) (x h : ℝ) :
    let φ := gaussianPDFReal 0 1 x
    let u := -A.eval x
    let v := A.derivative.eval x*A.eval x-B.eval x
    h*(φ*u)+h^2*((φ*H₃.eval x)*u+φ*v+(-x*φ)*u^2/2) =
      h*(edgeworthBoundaryFirst A).eval x*φ+
      h^2*(edgeworthBoundarySecond A B H₃).eval x*φ := by
  intro φ u v
  rw [(edgeworth_boundary_coefficients_eval A B H₃ x).1,
    (edgeworth_boundary_coefficients_eval A B H₃ x).2]
  dsimp [u,v]
  ring

/-- PSE Theorem 9.11. Both signed cutoff corrections integrate to fixed polynomials in
the scalar cutoff, with the precise degree bounds and parities. -/
theorem edgeworth_integrate_curved_boundary_gaussian_readout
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
      ∀ x h : ℝ,
        let φ := gaussianPDFReal 0 1 x
        let u := fun y => -(A y).eval x
        let v := fun y => (A y).derivative.eval x*(A y).eval x-(B y).eval x
        (∫ y, h*(φ*u y)+h^2*((φ*(H₃ y).eval x)*u y+φ*v y+(-x*φ)*(u y)^2/2) ∂ν) =
          h*p₁.eval x*φ+h^2*p₂.eval x*φ := by
  obtain ⟨p₁,p₂,hD₁,hP₁,hD₂,hP₂,hR₁,hR₂⟩ :=
    edgeworth_integrated_boundary_coefficients ν hs hMap A B H₃ hA hB hH hAR hBR hHR hI₁ hI₂
  refine ⟨p₁,p₂,hD₁,hP₁,hD₂,hP₂,?_⟩
  intro x h φ u v
  have hd₁ (y : Y) : (edgeworthBoundaryFirst (A y)).natDegree ≤ 2 :=
    (edgeworth_boundary_coefficients_degree (hA y) (hB y) (hH y)).1
  have hd₂ (y : Y) : (edgeworthBoundarySecond (A y) (B y) (H₃ y)).natDegree ≤ 5 :=
    (edgeworth_boundary_coefficients_degree (hA y) (hB y) (hH y)).2
  have h1 := edgeworth_integrated_polynomial_eval_integrable hd₁ hI₁ x
  have h2 := edgeworth_integrated_polynomial_eval_integrable hd₂ hI₂ x
  have hh (y : Y) :
      h*(φ*u y)+h^2*((φ*(H₃ y).eval x)*u y+φ*v y+(-x*φ)*(u y)^2/2) =
        h*(edgeworthBoundaryFirst (A y)).eval x*φ+
        h^2*(edgeworthBoundarySecond (A y) (B y) (H₃ y)).eval x*φ :=
    edgeworth_curved_boundary_gaussian_readout (A y) (B y) (H₃ y) x h
  simp_rw [hh]
  rw [integral_add ((h1.const_mul h).mul_const φ) ((h2.const_mul (h^2)).mul_const φ)]
  simp_rw [integral_mul_const,integral_const_mul]
  rw [← hR₁,← hR₂]

end Hansen_PSE.Ch09.SmoothEdgeworth
