import Hansen_PSE.Ch09.Edgeworth.ActualCurvaturePolynomials
import Hansen_PSE.Ch09.Edgeworth.GaussianPolynomialFamily
import Hansen_PSE.Ch09.Edgeworth.GaussianDensityTaylor

noncomputable section

open Polynomial ProbabilityTheory Set MeasureTheory

namespace Hansen_PSE.Ch09.SmoothEdgeworth

private theorem edgeworth_signed_integral_sublevel_abs
    {f : ℝ → ℝ} (hf : Integrable f) (x : ℝ) :
    |∫ t in Iic x, f t| ≤ ∫ t : ℝ, |f t| := by
  have hi : Integrable (fun t => |f t|) := by simpa only [Real.norm_eq_abs] using hf.norm
  have h := norm_integral_le_integral_norm (μ := volume.restrict (Iic x)) f
  simp only [Real.norm_eq_abs] at h
  exact h.trans (integral_mono_measure Measure.restrict_le_self
    (Filter.Eventually.of_forall fun _ => abs_nonneg _) hi)

/-- PSE Theorem 9.11. The three actual conditional density terms, as well as the
conditional cutoff approximation outside the log window, have a
common polynomial envelope in the Gaussian orthogonal coordinates. -/
theorem edgeworth_actual_conditional_window_envelope
    {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin (d+1))))
    {A B : (Fin d → ℝ) → Polynomial ℝ}
    (hA : ∀ y, (A y).natDegree ≤ 2) (hB : ∀ y, (B y).natDegree ≤ 3)
    (hCoA : ∀ j, edgeworthCoefficientGrowth (fun y => (A y).coeff j))
    (hCoB : ∀ j, edgeworthCoefficientGrowth (fun y => (B y).coeff j)) :
    let f₀ := fun z : (Fin d → ℝ) × ℝ => gaussianPDFReal 0 1 z.2
    let f₁ := fun z : (Fin d → ℝ) × ℝ => (edgeworthHermiteFirstSection μ z.1).eval z.2 *
      gaussianPDFReal 0 1 z.2
    let f₂ := fun z : (Fin d → ℝ) × ℝ => (edgeworthHermiteSecondSection μ z.1).eval z.2 *
      gaussianPDFReal 0 1 z.2
    ∃ C : ℝ, 0 ≤ C ∧ ∃ p : ℕ, ∀ y : Fin d → ℝ,
      let K := C*(1+‖y‖)^p
      (∀ x t : ℝ, |f₀ (y,t)-f₀ (y,x)-(-x*f₀ (y,x))*(t-x)| ≤ K*(t-x)^2) ∧
      (∀ x : ℝ, |-x*f₀ (y,x)| ≤ K) ∧
      (∀ x : ℝ, |f₁ (y,x)| ≤ K) ∧
      (∀ x t : ℝ, |f₁ (y,t)-f₁ (y,x)| ≤ K*|t-x|) ∧
      (∀ t : ℝ, |f₂ (y,t)| ≤ K) ∧
      (∀ (t h : ℝ), 0 ≤ h → h ≤ 1 →
        |f₀ (y,t)+h*f₁ (y,t)+h^2*f₂ (y,t)| ≤ K) ∧
      ∀ (x c h : ℝ), 0 ≤ h → h ≤ 1 →
        let u := -(A y).eval x
        let v := (A y).derivative.eval x*(A y).eval x-(B y).eval x
        let Q := (∫ t in Iic x, f₀ (y,t)) +
          h*((∫ t in Iic x, f₁ (y,t))+f₀ (y,x)*u) +
          h^2*((∫ t in Iic x, f₂ (y,t))+f₁ (y,x)*u+f₀ (y,x)*v+(-x*f₀ (y,x))*u^2/2)
        |(∫ t in Iic c, f₀ (y,t)+h*f₁ (y,t)+h^2*f₂ (y,t))-Q| ≤ K := by
  intro f₀ f₁ f₂
  obtain ⟨_,C₀,hC₀,p₀,hF₀⟩ := edgeworth_gaussian_polynomial_family_bounds
    (d := d) (N := 0) (P := fun _ => (1 : Polynomial ℝ))
    (fun _ => by simp) (fun j => edgeworth_coefficient_growth_const _)
  obtain ⟨_,C₁,hC₁,p₁,hF₁⟩ := edgeworth_gaussian_polynomial_family_bounds
    (edgeworth_hermite_first_section_degree μ) (edgeworth_hermite_first_section_growth μ)
  obtain ⟨_,C₂,hC₂,p₂,hF₂⟩ := edgeworth_gaussian_polynomial_family_bounds
    (edgeworth_hermite_second_section_degree μ) (edgeworth_hermite_second_section_growth μ)
  obtain ⟨hAg,hBg⟩ := edgeworth_boundary_coefficients_growth hCoA hCoB
    (edgeworth_hermite_first_section_growth μ)
  have hDeg (y : Fin d → ℝ) := edgeworth_boundary_coefficients_degree (hA y) (hB y)
    (edgeworth_hermite_first_section_degree μ y)
  obtain ⟨_,C₃,hC₃,p₃,hF₃⟩ := edgeworth_gaussian_polynomial_family_bounds (fun y => (hDeg y).1) hAg
  obtain ⟨_,C₄,hC₄,p₄,hF₄⟩ := edgeworth_gaussian_polynomial_family_bounds (fun y => (hDeg y).2) hBg
  obtain ⟨CD,hCD,hD⟩ := edgeworth_polynomial_gaussian_uniform_bound (-Polynomial.X)
  obtain ⟨CT,hCT,hT⟩ := edgeworth_std_gaussian_density_taylor
  let p := p₀+p₁+p₂+p₃+p₄
  let C := 2*(C₀+C₁+C₂)+C₃+C₄+CD+CT
  refine ⟨C,by dsimp [C]; positivity,p,fun y => ?_⟩
  let J := (1+‖y‖)^p
  let K := C*J
  have hJ : 1 ≤ J := one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))
  have hMul (b : ℝ) (q : ℕ) (hb : 0 ≤ b) (hq : q ≤ p) : b*(1+‖y‖)^q ≤ b*J :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) hq) hb
  have h₀a (t : ℝ) : |f₀ (y,t)| ≤ C₀*J :=
    (by simpa [f₀] using (hF₀ y).1 t : |f₀ (y,t)| ≤ C₀*(1+‖y‖)^p₀).trans
      (hMul C₀ p₀ hC₀ (by dsimp [p]; omega))
  have h₀b : (∫ t : ℝ, |f₀ (y,t)|) ≤ C₀*J :=
    (by simpa [f₀] using (hF₀ y).2.2 : (∫ t : ℝ, |f₀ (y,t)|) ≤ C₀*(1+‖y‖)^p₀).trans
      (hMul C₀ p₀ hC₀ (by dsimp [p]; omega))
  have h₁a (t : ℝ) : |f₁ (y,t)| ≤ C₁*J :=
    ((hF₁ y).1 t).trans (hMul C₁ p₁ hC₁ (by dsimp [p]; omega))
  have h₁b : (∫ t : ℝ, |f₁ (y,t)|) ≤ C₁*J :=
    (hF₁ y).2.2.trans (hMul C₁ p₁ hC₁ (by dsimp [p]; omega))
  have h₂a (t : ℝ) : |f₂ (y,t)| ≤ C₂*J :=
    ((hF₂ y).1 t).trans (hMul C₂ p₂ hC₂ (by dsimp [p]; omega))
  have h₂b : (∫ t : ℝ, |f₂ (y,t)|) ≤ C₂*J :=
    (hF₂ y).2.2.trans (hMul C₂ p₂ hC₂ (by dsimp [p]; omega))
  have hTop : C₀+C₁+C₂ ≤ C := by dsimp [C]; linarith
  have hJ₀ : 0 ≤ J := by linarith
  have hsC (b : ℝ) (hb : b ≤ C) : b*J ≤ K := mul_le_mul_of_nonneg_right hb hJ₀
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro x t
    have h : CT ≤ K := ((le_mul_of_one_le_right hCT hJ)).trans (hsC CT (by dsimp [C]; linarith))
    exact (hT x t).trans (mul_le_mul_of_nonneg_right h (sq_nonneg _))
  · intro x
    have h : |-x*f₀ (y,x)| ≤ CD := by simpa [f₀] using hD x
    exact h.trans ((le_mul_of_one_le_right hCD hJ).trans (hsC CD (by dsimp [C]; linarith)))
  · intro x
    exact (h₁a x).trans (hsC C₁ (by dsimp [C]; linarith))
  · intro x t
    exact ((hF₁ y).2.1 t x).trans (mul_le_mul_of_nonneg_right
      ((hMul C₁ p₁ hC₁ (by dsimp [p]; omega)).trans (hsC C₁ (by dsimp [C]; linarith)))
      (abs_nonneg _))
  · intro t
    exact (h₂a t).trans (hsC C₂ (by dsimp [C]; linarith))
  · intro t h hh hh₁
    have hh₂ := pow_le_one₀ hh hh₁ (n := 2)
    calc
      _ ≤ |f₀ (y,t)|+|h*f₁ (y,t)|+|h^2*f₂ (y,t)| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ C₀*J+C₁*J+C₂*J := by
        rw [abs_mul h (f₁ (y,t)),abs_mul (h^2) (f₂ (y,t)),abs_of_nonneg hh,abs_of_nonneg (sq_nonneg h)]
        exact add_le_add (add_le_add (h₀a t) ((mul_le_of_le_one_left (abs_nonneg _) hh₁).trans (h₁a t)))
          ((mul_le_of_le_one_left (abs_nonneg _) hh₂).trans (h₂a t))
      _ ≤ K := by rw [← add_mul,← add_mul]; exact hsC _ hTop
  · intro x c h hh hh₁ u v Q
    let f := fun t : ℝ => f₀ (y,t)+h*f₁ (y,t)+h^2*f₂ (y,t)
    have i₀ : Integrable (fun t => f₀ (y,t)) := by
      simpa [f₀] using (edgeworth_polynomial_stdGaussian_envelope (1 : Polynomial ℝ)).1
    have i₁ : Integrable (fun t => f₁ (y,t)) :=
      (edgeworth_polynomial_stdGaussian_envelope (edgeworthHermiteFirstSection μ y)).1
    have i₂ : Integrable (fun t => f₂ (y,t)) :=
      (edgeworth_polynomial_stdGaussian_envelope (edgeworthHermiteSecondSection μ y)).1
    have hh₂ : h^2 ≤ 1 := pow_le_one₀ hh hh₁
    have hInt (z : ℝ) : (∫ t in Iic z, f t) =
        (∫ t in Iic z, f₀ (y,t))+h*(∫ t in Iic z, f₁ (y,t))+h^2*(∫ t in Iic z, f₂ (y,t)) := by
      have ha := integral_add (μ := volume.restrict (Iic z))
        (i₀.add (i₁.const_mul h)).integrableOn (i₂.const_mul (h^2)).integrableOn
      have hb := integral_add (μ := volume.restrict (Iic z)) i₀.integrableOn (i₁.const_mul h).integrableOn
      simp only [Pi.add_apply] at ha hb
      dsimp only [f]
      rw [ha,hb,integral_const_mul,integral_const_mul]
    have hBound (z : ℝ) : |∫ t in Iic z, f t| ≤ (C₀+C₁+C₂)*J := by
      have h₀ := (edgeworth_signed_integral_sublevel_abs i₀ z).trans h₀b
      have h₁ := (edgeworth_signed_integral_sublevel_abs i₁ z).trans h₁b
      have h₂ := (edgeworth_signed_integral_sublevel_abs i₂ z).trans h₂b
      rw [hInt]
      calc
        _ ≤ |∫ t in Iic z, f₀ (y,t)|+|h*(∫ t in Iic z, f₁ (y,t))|+
            |h^2*(∫ t in Iic z, f₂ (y,t))| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ C₀*J+C₁*J+C₂*J := by
          rw [abs_mul h (∫ t in Iic z, f₁ (y,t)),abs_mul (h^2) (∫ t in Iic z, f₂ (y,t)),
            abs_of_nonneg hh,abs_of_nonneg (sq_nonneg h)]
          exact add_le_add (add_le_add h₀ ((mul_le_of_le_one_left (abs_nonneg _) hh₁).trans h₁))
            ((mul_le_of_le_one_left (abs_nonneg _) hh₂).trans h₂)
        _ = _ := by ring
    let w₁ := (edgeworthBoundaryFirst (A y)).eval x*gaussianPDFReal 0 1 x
    let w₂ := (edgeworthBoundarySecond (A y) (B y) (edgeworthHermiteFirstSection μ y)).eval x*
      gaussianPDFReal 0 1 x
    have hw₁ : |w₁| ≤ C₃*J :=
      ((hF₃ y).1 x).trans (hMul C₃ p₃ hC₃ (by dsimp [p]; omega))
    have hw₂ : |w₂| ≤ C₄*J :=
      ((hF₄ y).1 x).trans (hMul C₄ p₄ hC₄ (by dsimp [p]; omega))
    have hQ : Q = (∫ t in Iic x, f t)+h*w₁+h^2*w₂ := by
      rw [hInt]
      have hRead := edgeworth_curved_boundary_gaussian_readout (A y) (B y)
        (edgeworthHermiteFirstSection μ y) x h
      dsimp only [Q,f₀,f₁,u,v,w₁,w₂]
      dsimp only at hRead
      linear_combination hRead
    change |(∫ t in Iic c, f t)-Q| ≤ K
    rw [hQ]
    have hCq : |(∫ t in Iic x, f t)+h*w₁+h^2*w₂| ≤ ((C₀+C₁+C₂)+C₃+C₄)*J := by
      calc
        _ ≤ |∫ t in Iic x, f t|+|h*w₁|+|h^2*w₂| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ (C₀+C₁+C₂)*J+C₃*J+C₄*J := by
          rw [abs_mul h w₁,abs_mul (h^2) w₂,abs_of_nonneg hh,abs_of_nonneg (sq_nonneg h)]
          exact add_le_add (add_le_add (hBound x) ((mul_le_of_le_one_left (abs_nonneg _) hh₁).trans hw₁))
            ((mul_le_of_le_one_left (abs_nonneg _) hh₂).trans hw₂)
        _ = _ := by ring
    refine (abs_sub _ _).trans ((add_le_add (hBound c) hCq).trans ?_)
    rw [← add_mul]
    exact hsC _ (by dsimp [C]; linarith)

end Hansen_PSE.Ch09.SmoothEdgeworth
