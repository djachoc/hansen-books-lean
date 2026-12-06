import Hansen_PSE.Ch09.Edgeworth.HermiteMarginal
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.CDF

noncomputable section

open Set Filter Polynomial MeasureTheory ProbabilityTheory Asymptotics
open scoped Topology Interval NNReal

namespace Hansen_PSE.Ch09.SmoothEdgeworth

theorem edgeworth_gaussian_cdf_as_integral (x : ℝ) :
    cdf (gaussianReal 0 1) x = ∫ t in Iic x, gaussianPDFReal 0 1 t := by
  have h := gaussianReal_of_var_ne_zero (0 : ℝ) (by norm_num : (1 : ℝ≥0) ≠ 0)
  have hi : Integrable (gaussianPDFReal 0 1) := by
    simpa only [Polynomial.eval_one,one_mul] using
      (edgeworth_polynomial_stdGaussian_envelope (1 : Polynomial ℝ)).1
  rw [cdf_eq_real,h,measureReal_def,withDensity_apply _ measurableSet_Iic]
  have he : (fun t => ENNReal.ofReal (gaussianPDFReal 0 1 t)) = gaussianPDF 0 1 := rfl
  rw [← he,← ofReal_integral_eq_lintegral_ofReal hi.integrableOn
    (Eventually.of_forall (gaussianPDFReal_nonneg _ _)),
    ENNReal.toReal_ofReal (integral_nonneg fun _ => gaussianPDFReal_nonneg _ _ _)]

theorem edgeworth_polynomial_gaussian_uniform_bound (p : Polynomial ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, |p.eval x*gaussianPDFReal 0 1 x| ≤ B := by
  let f := fun x : ℝ => p.eval x*gaussianPDFReal 0 1 x
  have hPDF (x : ℝ) : gaussianPDFReal 0 1 x =
      (Real.sqrt (2*Real.pi))⁻¹*Real.exp (-(x^2/2)) := by simp [gaussianPDFReal,neg_div]
  have hCont : Continuous f := by dsimp [f]; simp_rw [hPDF]; fun_prop
  have hTail := (edgeworth_polynomial_stdGaussian_envelope p).2
  have hBig : f =O[cocompact ℝ] (1 : ℝ → ℝ) := by
    apply IsBigO.of_bound 1
    have hT : Tendsto (fun x => ‖f x‖) (cocompact ℝ) (𝓝 0) := by
      simpa only [f,norm_zero] using hTail.norm
    filter_upwards [hT.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)] with x hx
    simpa [f] using hx.le
  obtain ⟨B,hB⟩ := (hCont.isBounded_range_iff_isBigO.2 hBig).exists_norm_le
  refine ⟨B,(norm_nonneg _).trans (hB (f 0) ⟨0,rfl⟩),fun x => ?_⟩
  simpa [f,Real.norm_eq_abs] using hB (f x) ⟨x,rfl⟩

theorem edgeworth_gaussian_polynomial_hasDerivAt (p : Polynomial ℝ) (x : ℝ) :
    HasDerivAt (fun t => p.eval t*gaussianPDFReal 0 1 t)
      ((p.derivative - Polynomial.X*p).eval x*gaussianPDFReal 0 1 x) x := by
  have hPDF (t : ℝ) : gaussianPDFReal 0 1 t =
      (Real.sqrt (2*Real.pi))⁻¹*Real.exp (-(t^2/2)) := by simp [gaussianPDFReal,neg_div]
  have hEx : HasDerivAt (fun t : ℝ => -(t^2/2)) (-x) x := by
    convert (((hasDerivAt_id x).pow 2).div_const 2).neg using 1
    · funext y
      simp [Pi.neg_apply,Pi.pow_apply,id,div_eq_mul_inv]
    · norm_num [id]
  simp only [hPDF,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_X]
  convert (p.hasDerivAt x).mul (hEx.exp.const_mul ((Real.sqrt (2*Real.pi))⁻¹)) using 1
  ring

/-- PSE Theorem 9.11. All probability comparators of the required two-term form share a
finite global Lipschitz constant whenever both sample factors are at
most one in absolute value. -/
theorem edgeworth_gaussian_cdf_comparator_lipschitz (p₁ p₂ : Polynomial ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a b : ℝ, |a| ≤ 1 → |b| ≤ 1 →
      ∀ x y : ℝ,
        |(cdf (gaussianReal 0 1) x + a*p₁.eval x*gaussianPDFReal 0 1 x +
            b*p₂.eval x*gaussianPDFReal 0 1 x) -
          (cdf (gaussianReal 0 1) y + a*p₁.eval y*gaussianPDFReal 0 1 y +
            b*p₂.eval y*gaussianPDFReal 0 1 y)| ≤ K*|x-y| := by
  obtain ⟨K₀,hK₀,h₀⟩ := edgeworth_polynomial_gaussian_uniform_bound (1 : Polynomial ℝ)
  obtain ⟨K₁,hK₁,h₁⟩ := edgeworth_polynomial_gaussian_uniform_bound
    (p₁.derivative-Polynomial.X*p₁)
  obtain ⟨K₂,hK₂,h₂⟩ := edgeworth_polynomial_gaussian_uniform_bound
    (p₂.derivative-Polynomial.X*p₂)
  have hLip (p : Polynomial ℝ) {L : ℝ} (hL : 0 ≤ L)
      (hB : ∀ x : ℝ, |(p.derivative - Polynomial.X*p).eval x*gaussianPDFReal 0 1 x| ≤ L) :
      ∀ x y : ℝ, |p.eval x*gaussianPDFReal 0 1 x - p.eval y*gaussianPDFReal 0 1 y| ≤ L*|x-y| := by
    have hf : Differentiable ℝ (fun x => p.eval x*gaussianPDFReal 0 1 x) :=
      fun x => (edgeworth_gaussian_polynomial_hasDerivAt p x).differentiableAt
    have hBd (x : ℝ) : ‖deriv (fun t => p.eval t*gaussianPDFReal 0 1 t) x‖₊ ≤ ⟨L,hL⟩ := by
      change ‖deriv (fun t => p.eval t*gaussianPDFReal 0 1 t) x‖ ≤ L
      rw [Real.norm_eq_abs,(edgeworth_gaussian_polynomial_hasDerivAt p x).deriv]
      exact hB x
    have hLip := lipschitzWith_of_nnnorm_deriv_le hf hBd
    intro x y
    have h := hLip.dist_le_mul x y
    change dist (p.eval x*gaussianPDFReal 0 1 x) (p.eval y*gaussianPDFReal 0 1 y) ≤ L*dist x y at h
    simpa only [dist_eq_norm,Real.norm_eq_abs] using h
  have hC (x y : ℝ) : |cdf (gaussianReal 0 1) x-cdf (gaussianReal 0 1) y| ≤ K₀*|x-y| := by
    rw [edgeworth_gaussian_cdf_as_integral,edgeworth_gaussian_cdf_as_integral,
      intervalIntegral.integral_Iic_sub_Iic (a := y) (b := x)]
    · simpa [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_of_norm_le_const
          (a := y) (b := x) (f := gaussianPDFReal 0 1) (C := K₀)
          (fun t _ => by simpa [Real.norm_eq_abs] using h₀ t)
    all_goals exact (by
      simpa only [Polynomial.eval_one,one_mul] using
        (edgeworth_polynomial_stdGaussian_envelope (1 : Polynomial ℝ)).1.integrableOn)
  refine ⟨K₀+K₁+K₂,by positivity,fun a b ha hb x y => ?_⟩
  let u := cdf (gaussianReal 0 1) x-cdf (gaussianReal 0 1) y
  let v := p₁.eval x*gaussianPDFReal 0 1 x-p₁.eval y*gaussianPDFReal 0 1 y
  let w := p₂.eval x*gaussianPDFReal 0 1 x-p₂.eval y*gaussianPDFReal 0 1 y
  have hEq : (cdf (gaussianReal 0 1) x + a*p₁.eval x*gaussianPDFReal 0 1 x +
      b*p₂.eval x*gaussianPDFReal 0 1 x) -
      (cdf (gaussianReal 0 1) y + a*p₁.eval y*gaussianPDFReal 0 1 y +
      b*p₂.eval y*gaussianPDFReal 0 1 y) = u+a*v+b*w := by dsimp [u,v,w]; ring
  rw [hEq]
  calc
    _ ≤ |u+a*v|+|b*w| := abs_add_le _ _
    _ ≤ |u|+|a*v|+|b*w| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ K₀*|x-y|+K₁*|x-y|+K₂*|x-y| := by
      rw [abs_mul,abs_mul]
      exact add_le_add (add_le_add (hC x y)
        ((mul_le_of_le_one_left (abs_nonneg v) ha).trans (hLip p₁ hK₁ h₁ x y)))
        ((mul_le_of_le_one_left (abs_nonneg w) hb).trans (hLip p₂ hK₂ h₂ x y))
    _ = _ := by ring

end Hansen_PSE.Ch09.SmoothEdgeworth
