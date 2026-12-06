import Hansen_PSE.Ch09.Edgeworth.ActualCurvaturePolynomials
import Hansen_PSE.Ch09.Edgeworth.GaussianPolynomialFamily
import Hansen_PSE.Ch09.Edgeworth.ComparatorEventCoordinates
import Hansen_PSE.Ch09.Edgeworth.StraightComparator

noncomputable section

open Set MeasureTheory Polynomial ProbabilityTheory
open scoped ContDiff

namespace Hansen_PSE.Ch09.SmoothEdgeworth

/-- PSE Theorem 9.11. The actual second-order conditional boundary approximation
integrates to the two-term Edgeworth comparator, with the fixed
even/odd polynomial coefficients of the required degrees. -/
theorem edgeworth_actual_conditional_cdf_readout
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
    let ν := edgeworthOrthogonalGaussianLaw d
    let f₀ := fun z : (Fin d → ℝ) × ℝ => gaussianPDFReal 0 1 z.2
    let f₁ := fun z : (Fin d → ℝ) × ℝ => (edgeworthHermiteFirstSection μ z.1).eval z.2 *
      gaussianPDFReal 0 1 z.2
    let f₂ := fun z : (Fin d → ℝ) × ℝ => (edgeworthHermiteSecondSection μ z.1).eval z.2 *
      gaussianPDFReal 0 1 z.2
    ∃ p₁ p₂ : Polynomial ℝ,
      p₁.natDegree ≤ 2 ∧ (∀ x, p₁.eval (-x) = p₁.eval x) ∧
      p₂.natDegree ≤ 5 ∧ (∀ x, p₂.eval (-x) = -p₂.eval x) ∧
      ∀ x h : ℝ,
        let u := fun y => -(A y).eval x
        let v := fun y => (A y).derivative.eval x*(A y).eval x-(B y).eval x
        let Q := fun y =>
          (∫ t in Iic x, f₀ (y,t)) +
          h*((∫ t in Iic x, f₁ (y,t))+f₀ (y,x)*u y) +
          h^2*((∫ t in Iic x, f₂ (y,t))+f₁ (y,x)*u y+f₀ (y,x)*v y+
            (-x*f₀ (y,x))*(u y)^2/2)
        Integrable Q ν ∧ (∫ y, Q y ∂ν) =
          cdf (gaussianReal 0 1) x+h*p₁.eval x*gaussianPDFReal 0 1 x+
            h^2*p₂.eval x*gaussianPDFReal 0 1 x := by
  intro A B ν f₀ f₁ f₂
  let : IsProbabilityMeasure ν := edgeworth_orthogonal_gaussian_isProbability d
  obtain ⟨P₁,P₂,hD₁,hP₁,hD₂,hP₂,hLine⟩ := edgeworth_hermite_comparator_straight_cdf μ
  obtain ⟨R₁,R₂,hE₁,hR₁,hE₂,hR₂,hCurve⟩ := edgeworth_actual_curvature_polynomials μ hF h₀ hLin
  have hI₀ : Integrable f₀ (ν.prod volume) := by
    have hφ : Integrable (gaussianPDFReal 0 1) := by
      simpa only [Polynomial.eval_one,one_mul] using
        (edgeworth_polynomial_stdGaussian_envelope (1 : Polynomial ℝ)).1
    exact hφ.comp_snd ν
  have hI₁ : Integrable f₁ (ν.prod volume) :=
    (edgeworth_gaussian_polynomial_family_bounds (edgeworth_hermite_first_section_degree μ)
      (edgeworth_hermite_first_section_growth μ)).1
  have hI₂ : Integrable f₂ (ν.prod volume) :=
    (edgeworth_gaussian_polynomial_family_bounds (edgeworth_hermite_second_section_degree μ)
      (edgeworth_hermite_second_section_growth μ)).1
  have hCoA (j : ℕ) : edgeworthCoefficientGrowth (fun y => (A y).coeff j) := by
    obtain ⟨C,hC,h⟩ := edgeworth_coordinate_line_coeff_growth
      ((1/2 : ℝ) • iteratedFDeriv ℝ 2 F 0)
    exact ⟨(h j).1,C,hC,2,(h j).2⟩
  have hCoB (j : ℕ) : edgeworthCoefficientGrowth (fun y => (B y).coeff j) := by
    obtain ⟨C,hC,h⟩ := edgeworth_coordinate_line_coeff_growth
      ((1/6 : ℝ) • iteratedFDeriv ℝ 3 F 0)
    exact ⟨(h j).1,C,hC,3,(h j).2⟩
  obtain ⟨hCoI₁,hCoI₂⟩ := edgeworth_boundary_coefficients_integrable hCoA hCoB
    (edgeworth_hermite_first_section_growth μ)
  obtain ⟨_,_,_,_,hA,hB,_,_,_⟩ := edgeworth_actual_smooth_coordinate_taylor_explicit hF h₀ hLin
  have hD (y : Fin d → ℝ) := edgeworth_boundary_coefficients_degree (hA y) (hB y)
    (edgeworth_hermite_first_section_degree μ y)
  refine ⟨P₁+R₁,P₂+R₂,?_,?_,?_,?_,?_⟩
  · simpa only [max_self] using natDegree_add_le_of_le hD₁ hE₁
  · intro x; simp [hP₁,hR₁]
  · simpa only [max_self] using natDegree_add_le_of_le hD₂ hE₂
  · intro x; simp [hP₂,hR₂]; ring
  · intro x h u v Q
    let φ := gaussianPDFReal 0 1 x
    let Swift := fun y : Fin d → ℝ => ∫ t in Iic x, edgeworthConditionalComparator μ h (y,t)
    let Curve := fun y : Fin d → ℝ =>
      h*(φ*u y)+h^2*((φ*(edgeworthHermiteFirstSection μ y).eval x)*u y+φ*v y+(-x*φ)*(u y)^2/2)
    have hCond (z : (Fin d → ℝ) × ℝ) : edgeworthConditionalComparator μ h z =
        f₀ z+h*f₁ z+h^2*f₂ z := by dsimp [edgeworthConditionalComparator,f₀,f₁,f₂]; ring
    have hJoint := (hI₀.add (hI₁.const_mul h)).add (hI₂.const_mul (h^2))
    have hJInt : Integrable (edgeworthConditionalComparator μ h) (ν.prod volume) :=
      hJoint.congr (Filter.Eventually.of_forall fun z => (hCond z).symm)
    have hXS : MeasurableSet {z : (Fin d → ℝ) × ℝ | z.2 ≤ x} :=
      measurableSet_le measurable_snd measurable_const
    have hSwiftI : Integrable Swift ν := by
      have hInt := (hJInt.indicator hXS).integral_prod_left
      have he (y : Fin d → ℝ) :
          (∫ t : ℝ, {z : (Fin d → ℝ) × ℝ | z.2 ≤ x}.indicator
            (edgeworthConditionalComparator μ h) (y,t)) = Swift y := by
        dsimp only [Swift]
        rw [← integral_indicator measurableSet_Iic]
        rfl
      simp_rw [he] at hInt
      exact hInt
    have hIφ₁ := edgeworth_integrated_polynomial_eval_integrable (fun y => (hD y).1)
      (fun i _ => hCoI₁ i) x
    have hIφ₂ := edgeworth_integrated_polynomial_eval_integrable (fun y => (hD y).2)
      (fun i _ => hCoI₂ i) x
    have hCurveI : Integrable Curve ν := by
      apply (((hIφ₁.const_mul h).mul_const φ).add ((hIφ₂.const_mul (h^2)).mul_const φ)).congr
      exact Filter.Eventually.of_forall fun y =>
        (edgeworth_curved_boundary_gaussian_readout (A y) (B y) (edgeworthHermiteFirstSection μ y) x h).symm
    have hQ : Q =ᵐ[ν] Swift+Curve := by
      filter_upwards [hI₀.prod_right_ae,hI₁.prod_right_ae,hI₂.prod_right_ae] with y hy₀ hy₁ hy₂
      have hAdd := integral_add (μ := volume.restrict (Iic x))
        (hy₀.add (hy₁.const_mul h)).integrableOn (hy₂.const_mul (h^2)).integrableOn
      have hAdd' := integral_add (μ := volume.restrict (Iic x))
        hy₀.integrableOn (hy₁.const_mul h).integrableOn
      simp only [Pi.add_apply] at hAdd hAdd'
      have hS : Swift y = (∫ t in Iic x, f₀ (y,t))+
          h*(∫ t in Iic x, f₁ (y,t))+h^2*(∫ t in Iic x, f₂ (y,t)) := by
        dsimp only [Swift]
        simp_rw [hCond]
        rw [hAdd,hAdd',integral_const_mul,integral_const_mul]
      simp only [Q,Pi.add_apply,hS,Curve,φ,f₀,f₁,mul_comm (gaussianPDFReal 0 1 x)]
      ring
    have hQInt : Integrable Q ν := (hSwiftI.add hCurveI).congr hQ.symm
    refine ⟨hQInt,?_⟩
    rw [integral_congr_ae hQ]
    simp only [Pi.add_apply]
    rw [integral_add hSwiftI hCurveI]
    have hS : (∫ y, Swift y ∂ν) =
        (∫ z in {z : EuclideanSpace ℝ (Fin (d+1)) | z 0 ≤ x}, edgeworthHermiteComparator μ h z) := by
      rw [edgeworth_comparator_event_coordinates μ h
        (measurableSet_le (by fun_prop) measurable_const)]
      have he : (edgeworthJoinCoordinates d ⁻¹'
          {z : EuclideanSpace ℝ (Fin (d+1)) | z 0 ≤ x}) = {p : (Fin d → ℝ) × ℝ | p.2 ≤ x} := by
        ext p
        rcases p with ⟨y,t⟩
        simp
      rw [he,edgeworth_joint_curved_sublevel_fubini (c := fun _ => x) measurable_const hJInt]
    rw [hS,hLine h x]
    have hcEq : (∫ y, Curve y ∂ν) = h*R₁.eval x*φ+h^2*R₂.eval x*φ := hCurve x h
    rw [hcEq,Polynomial.eval_add,Polynomial.eval_add]
    ring

end Hansen_PSE.Ch09.SmoothEdgeworth
