import Hansen_PSE.Ch09.Edgeworth.HermiteSection
import Mathlib.MeasureTheory.Measure.Haar.Unique

noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Hansen_PSE.Ch09.SmoothEdgeworth

/-- PSE Theorem 9.11. Standard Gaussian law on the orthogonal coordinates in the
conditional signed boundary integral. -/
def edgeworthOrthogonalGaussianLaw (d : ℕ) : Measure (Fin d → ℝ) :=
  volume.withDensity (fun y => ENNReal.ofReal (edgeworthOrthogonalGaussianDensity y))

theorem edgeworth_orthogonal_gaussian_density_continuous (d : ℕ) :
    Continuous (edgeworthOrthogonalGaussianDensity (d := d)) := by
  have hPDF : Continuous (gaussianPDFReal 0 1) := by
    unfold gaussianPDFReal
    fun_prop
  unfold edgeworthOrthogonalGaussianDensity
  fun_prop

theorem edgeworth_orthogonal_gaussian_density_nonneg {d : ℕ} (y : Fin d → ℝ) :
    0 ≤ edgeworthOrthogonalGaussianDensity y :=
  Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _

theorem edgeworth_orthogonal_gaussian_isProbability (d : ℕ) :
    IsProbabilityMeasure (edgeworthOrthogonalGaussianLaw d) := by
  have hi₀ : Integrable (gaussianPDFReal 0 1) := by
    simpa only [Polynomial.eval_one,one_mul] using
      (edgeworth_polynomial_stdGaussian_envelope (1 : Polynomial ℝ)).1
  have hi : Integrable (edgeworthOrthogonalGaussianDensity (d := d)) :=
    Integrable.fintype_prod (fun _ : Fin d => hi₀)
  refine ⟨?_⟩
  rw [edgeworthOrthogonalGaussianLaw,withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ,← ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall edgeworth_orthogonal_gaussian_density_nonneg)]
  simp only [edgeworthOrthogonalGaussianDensity]
  rw [integral_fintype_prod_volume_eq_prod
    (f := fun _ : Fin d => gaussianPDFReal 0 1)]
  have h₁ : (∫ x : ℝ, gaussianPDFReal 0 1 x) = 1 :=
    integral_gaussianPDFReal_eq_one 0 (by norm_num)
  simp [h₁]

theorem edgeworth_orthogonal_gaussian_reflection {d : ℕ} :
    (edgeworthOrthogonalGaussianLaw d).map (fun y => -y) = edgeworthOrthogonalGaussianLaw d := by
  have hC : Measurable (fun y : Fin d → ℝ => ENNReal.ofReal (edgeworthOrthogonalGaussianDensity y)) :=
    (edgeworth_orthogonal_gaussian_density_continuous d).measurable.ennreal_ofReal
  have hN : Measurable (fun y : Fin d → ℝ => -y) := by fun_prop
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf hN,edgeworthOrthogonalGaussianLaw]
  have hL := lintegral_withDensity_eq_lintegral_mul (volume : Measure (Fin d → ℝ)) hC (hf.comp hN)
  simp only [Function.comp_apply] at hL
  rw [hL,lintegral_withDensity_eq_lintegral_mul _ hC hf]
  have hG : Measurable (fun y : Fin d → ℝ =>
      ENNReal.ofReal (edgeworthOrthogonalGaussianDensity y)*f y) := hC.mul hf
  simp only [Pi.mul_apply,Function.comp_apply]
  rw [← (Measure.measurePreserving_neg (volume : Measure (Fin d → ℝ))).lintegral_comp hG]
  apply lintegral_congr
  intro y
  have hEven : edgeworthOrthogonalGaussianDensity (-y) = edgeworthOrthogonalGaussianDensity y := by
    simp [edgeworthOrthogonalGaussianDensity,gaussianPDFReal]
  simp [hEven]

/-- PSE Theorem 9.11. Insert the orthogonal Gaussian product into an ordinary signed
Lebesgue integral on the split coordinates. -/
theorem edgeworth_integral_orthogonal_gaussian_product {d : ℕ}
    (f : (Fin d → ℝ) × ℝ → ℝ) :
    (∫ p, f p ∂((edgeworthOrthogonalGaussianLaw d).prod volume)) =
      ∫ p, edgeworthOrthogonalGaussianDensity p.1*f p
        ∂((volume : Measure (Fin d → ℝ)).prod (volume : Measure ℝ)) := by
  have hM : Measurable (fun y : Fin d → ℝ => ENNReal.ofReal (edgeworthOrthogonalGaussianDensity y)) :=
    (edgeworth_orthogonal_gaussian_density_continuous d).measurable.ennreal_ofReal
  have hMF : Measurable (fun p : (Fin d → ℝ) × ℝ =>
      ENNReal.ofReal (edgeworthOrthogonalGaussianDensity p.1)) := hM.comp measurable_fst
  rw [edgeworthOrthogonalGaussianLaw,prod_withDensity_left hM,
    integral_withDensity_eq_integral_toReal_smul hMF
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) f]
  simp [ENNReal.toReal_ofReal,edgeworth_orthogonal_gaussian_density_nonneg,smul_eq_mul]


/-- PSE Theorem 9.11. The orthogonal Gaussian density has a radial envelope in the usual
product norm on its coordinates. -/
theorem edgeworth_orthogonal_gaussian_density_bound {d : ℕ} (y : Fin d → ℝ) :
    edgeworthOrthogonalGaussianDensity y ≤
      ((Real.sqrt (2*Real.pi))⁻¹)^d * Real.exp (-(1/2 : ℝ)*‖y‖^2) := by
  let a := (Real.sqrt (2*Real.pi))⁻¹
  let S := ∑ i, (y i)^2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => by positivity
  have hNorm : ‖y‖ ≤ Real.sqrt S := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg S)).2
    intro i
    rw [Real.norm_eq_abs,← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt
      (Finset.single_le_sum (f := fun j => (y j)^2) (fun _ _ => by positivity) (Finset.mem_univ i))
  have hSq : ‖y‖^2 ≤ S := by
    simpa only [Real.sq_sqrt hS] using pow_le_pow_left₀ (norm_nonneg y) hNorm 2
  have hPDF (x : ℝ) : gaussianPDFReal 0 1 x = a * Real.exp (-(1/2 : ℝ)*x^2) := by
    have h : gaussianPDFReal 0 1 x = a*Real.exp (-(x^2/2)) := by simp [gaussianPDFReal,a,neg_div]
    rw [h,show -(x^2/2) = -(1/2 : ℝ)*x^2 by ring]
  simp only [edgeworthOrthogonalGaussianDensity,hPDF,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,← Real.exp_sum,← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by dsimp [a]; positivity)
  exact Real.exp_le_exp.2 (by change -(1/2 : ℝ)*S ≤ -(1/2 : ℝ)*‖y‖^2; linarith)

/-- PSE Theorem 9.11. Polynomial growth in the orthogonal coordinates is integrable
under their joint standard Gaussian law. -/
theorem edgeworth_integrable_orthogonal_polynomial_growth
    {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : 0 ≤ C) {p : ℕ}
    (hF : ∀ y, |f y| ≤ C*(1+‖y‖)^p) :
    Integrable f (edgeworthOrthogonalGaussianLaw d) := by
  let a := ((Real.sqrt (2*Real.pi))⁻¹)^d
  have hM := (edgeworth_orthogonal_gaussian_density_continuous d).measurable
  unfold edgeworthOrthogonalGaussianLaw
  apply (integrable_withDensity_iff_integrable_smul' hM.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).2
  simp only [ENNReal.toReal_ofReal,edgeworth_orthogonal_gaussian_density_nonneg,smul_eq_mul]
  have hRad := edgeworth_integrable_polynomial_gaussian_radial (E := Fin d → ℝ)
    (μ := volume) (by norm_num : 0 < (1/2 : ℝ)) p
  apply (hRad.const_mul (a*C)).mono' (hM.mul hf).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro y
  rw [Real.norm_eq_abs,Pi.mul_apply,abs_mul,abs_of_nonneg (edgeworth_orthogonal_gaussian_density_nonneg _)]
  exact (mul_le_mul (edgeworth_orthogonal_gaussian_density_bound y) (hF y)
    (abs_nonneg _) (by positivity)).trans_eq (by dsimp [a]; ring)

end Hansen_PSE.Ch09.SmoothEdgeworth
