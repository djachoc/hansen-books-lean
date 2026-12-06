import Hansen_PSE.Ch09.Edgeworth.ActualSectionGrowth
import Hansen_PSE.Ch09.Edgeworth.CoordinateCoefficientGrowth
import Hansen_PSE.Ch09.Edgeworth.IntegratedCurvedReadout

noncomputable section

open Set Polynomial MeasureTheory ProbabilityTheory
open scoped ContDiff

namespace Hansen_PSE.Ch09.SmoothEdgeworth

/-- PSE Theorem 9.11. The actual curved HC0-map correction coefficients integrate to
fixed even and odd polynomials of the required degrees. -/
theorem edgeworth_actual_curvature_polynomials
    {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin (d+1))))
    {F : EuclideanSpace ℝ (Fin (d+1)) → ℝ}
    (hF : ContDiffAt ℝ 4 F 0) (h₀ : F 0 = 0)
    (hLin : ∀ z, fderiv ℝ F 0 z = z 0) :
    let A := fun y : Fin d → ℝ => edgeworthDiagonalLinePolynomial
      ((1/2 : ℝ) • iteratedFDeriv ℝ 2 F 0)
      (edgeworthJoinCoordinates d (y,0)) (edgeworthJoinCoordinates d (0,1))
    let B := fun y : Fin d → ℝ => edgeworthDiagonalLinePolynomial
      ((1/6 : ℝ) • iteratedFDeriv ℝ 3 F 0)
      (edgeworthJoinCoordinates d (y,0)) (edgeworthJoinCoordinates d (0,1))
    ∃ p₁ p₂ : Polynomial ℝ,
      p₁.natDegree ≤ 2 ∧ (∀ x, p₁.eval (-x) = p₁.eval x) ∧
      p₂.natDegree ≤ 5 ∧ (∀ x, p₂.eval (-x) = -p₂.eval x) ∧
      ∀ x h : ℝ,
        let φ := gaussianPDFReal 0 1 x
        let u := fun y => -(A y).eval x
        let v := fun y => (A y).derivative.eval x*(A y).eval x-(B y).eval x
        (∫ y, h*(φ*u y)+h^2*((φ*(edgeworthHermiteFirstSection μ y).eval x)*u y+
          φ*v y+(-x*φ)*(u y)^2/2) ∂(edgeworthOrthogonalGaussianLaw d)) =
          h*p₁.eval x*φ+h^2*p₂.eval x*φ := by
  intro A B
  obtain ⟨_,_,_,_,hA,hB,hAR,hBR,_⟩ :=
    edgeworth_actual_smooth_coordinate_taylor_explicit hF h₀ hLin
  have hCoA (j : ℕ) : edgeworthCoefficientGrowth (fun y => (A y).coeff j) := by
    obtain ⟨C,hC,h⟩ := edgeworth_coordinate_line_coeff_growth
      ((1/2 : ℝ) • iteratedFDeriv ℝ 2 F 0)
    exact ⟨(h j).1,C,hC,2,(h j).2⟩
  have hCoB (j : ℕ) : edgeworthCoefficientGrowth (fun y => (B y).coeff j) := by
    obtain ⟨C,hC,h⟩ := edgeworth_coordinate_line_coeff_growth
      ((1/6 : ℝ) • iteratedFDeriv ℝ 3 F 0)
    exact ⟨(h j).1,C,hC,3,(h j).2⟩
  have hCoH (j : ℕ) : edgeworthCoefficientGrowth (fun y => (edgeworthHermiteFirstSection μ y).coeff j) :=
    edgeworth_hermite_first_section_growth μ j
  obtain ⟨hI₁,hI₂⟩ := edgeworth_boundary_coefficients_integrable hCoA hCoB hCoH
  have hs : AEMeasurable (fun y : Fin d → ℝ => -y) (edgeworthOrthogonalGaussianLaw d) :=
    (by fun_prop : Measurable (fun y : Fin d → ℝ => -y)).aemeasurable
  exact edgeworth_integrate_curved_boundary_gaussian_readout
    (edgeworthOrthogonalGaussianLaw d) hs edgeworth_orthogonal_gaussian_reflection
    A B (edgeworthHermiteFirstSection μ) hA hB (edgeworth_hermite_first_section_degree μ)
    hAR hBR (edgeworth_hermite_first_section_parity μ) (fun j _ => hI₁ j) (fun j _ => hI₂ j)

end Hansen_PSE.Ch09.SmoothEdgeworth
