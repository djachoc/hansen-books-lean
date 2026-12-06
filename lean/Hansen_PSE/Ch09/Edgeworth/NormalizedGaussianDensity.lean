import Hansen_PSE.Ch09.Edgeworth.GaussianMixtureDensity
import Hansen_PSE.Ch09.Edgeworth.FourierSmoothedDensity
import Hansen_PSE.Ch09.Edgeworth.GaussianEnvelope

noncomputable section

open MeasureTheory Complex
open scoped FourierTransform

namespace Hansen_PSE.Ch09.SmoothEdgeworth

/-- PSE Theorem 9.11. Gaussian smoothing kernel whose characteristic multiplier is
exp(−b‖t‖²). The real coordinate density has variance parameter 2b. -/
def edgeworthGaussianKernel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (b : ℝ) (x : E) : ℝ :=
  ((2*Real.pi)^Module.finrank ℝ E)⁻¹ * (Real.pi/b) ^ (Module.finrank ℝ E / 2 : ℝ) *
    Real.exp (-(‖x‖^2/(4*b)))

theorem edgeworth_gaussian_kernel_integral_one
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {b : ℝ} (hb : 0 < b) :
    (∫ x : E, edgeworthGaussianKernel b x) = 1 := by
  let d := Module.finrank ℝ E
  let β := (4*b)⁻¹
  have hβ : 0 < β := by dsimp [β]; positivity
  have hp : 0 < Real.pi := Real.pi_pos
  have he (x : E) : -(‖x‖^2/(4*b)) = -β*‖x‖^2 := by
    dsimp [β]
    rw [div_eq_mul_inv]
    ring
  simp_rw [edgeworthGaussianKernel, he]
  rw [integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm hβ]
  change (((2*Real.pi)^d)⁻¹*(Real.pi/b)^((d : ℝ)/2)) *
    (Real.pi/β)^((d : ℝ)/2) = 1
  have hBase : (Real.pi/b)*(Real.pi/β) = (2*Real.pi)^2 := by
    dsimp [β]
    rw [div_inv_eq_mul]
    field_simp [hb.ne']
    ring
  have hRpow : (Real.pi/b)^((d : ℝ)/2)*(Real.pi/β)^((d : ℝ)/2) =
      (2*Real.pi)^d := by
    rw [← Real.mul_rpow (by positivity) (by positivity), hBase]
    rw [← Real.rpow_natCast (2*Real.pi) 2, ← Real.rpow_mul (by positivity)]
    rw [show ((2 : ℕ) : ℝ)*((d : ℝ)/2) = (d : ℝ) by norm_num; ring, Real.rpow_natCast]
  rw [mul_assoc, hRpow, inv_mul_cancel₀ (by positivity)]

/-- PSE Theorem 9.11. The Gaussian smoothing law is given by the normalized kernel. -/
def edgeworthGaussianSmoothingLaw {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (b : ℝ) : Measure E :=
  volume.withDensity (fun x => ENNReal.ofReal (edgeworthGaussianKernel b x))

theorem edgeworth_gaussian_smoothing_law_isProbability
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {b : ℝ} (hb : 0 < b) :
    IsProbabilityMeasure (edgeworthGaussianSmoothingLaw (E := E) b) := by
  have hβ : 0 < (4*b)⁻¹ := by positivity
  have hi₀ := edgeworth_integrable_polynomial_gaussian_radial (E := E) (μ := volume) hβ 0
  have hi : Integrable (edgeworthGaussianKernel (E := E) b) (volume : Measure E) := by
    have he (x : E) : -(‖x‖^2/(4*b)) = -(4*b)⁻¹*‖x‖^2 := by rw [div_eq_mul_inv]; ring
    simp only [pow_zero,one_mul] at hi₀
    unfold edgeworthGaussianKernel
    simp_rw [he]
    exact hi₀.const_mul
      (((2*Real.pi)^Module.finrank ℝ E)⁻¹ * (Real.pi/b) ^ (Module.finrank ℝ E / 2 : ℝ))
  refine ⟨?_⟩
  rw [edgeworthGaussianSmoothingLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi, edgeworth_gaussian_kernel_integral_one hb,
    ENNReal.ofReal_one]
  exact Filter.Eventually.of_forall fun x => by dsimp [edgeworthGaussianKernel]; positivity

/-- PSE Theorem 9.11. The smoothed law of any finite input distribution has its ordinary
Lebesgue density given by the Gaussian mixture kernel. -/
theorem edgeworth_gaussian_smoothed_law_density
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure E} [IsFiniteMeasure μ] {b : ℝ} (hb : 0 < b) :
    μ ∗ edgeworthGaussianSmoothingLaw (E := E) b =
      volume.withDensity (fun x =>
        ENNReal.ofReal (edgeworthMixtureDensity μ (edgeworthGaussianKernel b) x)) := by
  let _ : IsProbabilityMeasure (edgeworthGaussianSmoothingLaw (E := E) b) :=
    edgeworth_gaussian_smoothing_law_isProbability hb
  have hC : Continuous (edgeworthGaussianKernel (E := E) b) := by
    unfold edgeworthGaussianKernel
    fun_prop
  have h₀ (x : E) : 0 ≤ edgeworthGaussianKernel b x := by dsimp [edgeworthGaussianKernel]; positivity
  have hBd (x : E) : edgeworthGaussianKernel b x ≤
      ((2*Real.pi)^Module.finrank ℝ E)⁻¹*(Real.pi/b)^(Module.finrank ℝ E / 2 : ℝ) := by
    apply mul_le_of_le_one_right (by positivity)
    exact Real.exp_le_one_iff.2 (neg_nonpos.mpr (by positivity))
  exact edgeworth_conv_has_mixture_density hC.measurable h₀ hBd

/-- PSE Theorem 9.11. Fourier inversion in the characteristic-function convention.
Rescaling the argument and amplitude together preserves the L¹ norm. -/
def edgeworthCharacteristicInversion {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (f : E → ℂ) (x : E) : ℂ :=
  ((((2*Real.pi)^Module.finrank ℝ E)⁻¹ : ℝ) : ℂ) * 𝓕 f ((2*Real.pi)⁻¹ • x)

theorem edgeworth_characteristic_inversion_L1
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (f : E → ℂ) :
    (∫ x : E, ‖edgeworthCharacteristicInversion f x‖) = ∫ x, ‖𝓕 f x‖ := by
  let c := 2*Real.pi
  have hc : 0 < c := by dsimp [c]; positivity
  have hnorm (x : E) : ‖edgeworthCharacteristicInversion f x‖ =
      (c^Module.finrank ℝ E)⁻¹ * ‖𝓕 f (c⁻¹ • x)‖ := by
    dsimp [edgeworthCharacteristicInversion, c]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  simp_rw [hnorm]
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg (volume : Measure E)
    (fun x => ‖𝓕 f x‖) c⁻¹ (hR := by positivity)]
  simp [inv_pow, smul_eq_mul, hc.ne']

/-- PSE Theorem 9.11. Exact inversion yields the Gaussian-smoothed law's real density in
the original observation coordinates. -/
theorem edgeworth_characteristic_inversion_smoothed_density
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasure μ]
    {b : ℝ} (hb : 0 < b) (x : E) :
    edgeworthCharacteristicInversion (fun t => charFun μ t*exp (-(b : ℂ)*(‖t‖ : ℂ)^2)) x =
      (edgeworthMixtureDensity μ (edgeworthGaussianKernel b) x : ℂ) := by
  let L := 2*Real.pi
  have hL : 0 < L := by dsimp [L]; positivity
  have hPow : ((Real.pi : ℂ)/(b : ℂ))^((Module.finrank ℝ E : ℂ)/2) =
      (((Real.pi/b)^((Module.finrank ℝ E : ℝ)/2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (show 0 ≤ Real.pi/b by positivity)]
    push_cast
    rfl
  rw [edgeworthCharacteristicInversion, edgeworth_fourier_smoothed_charFun hb,hPow]
  have he (y : E) :
      -(Real.pi : ℂ)^2 * (‖(L⁻¹ : ℝ) • y-L⁻¹ • x‖ : ℂ)^2/(b : ℂ) =
        ((-(‖x-y‖^2/(4*b)) : ℝ) : ℂ) := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity), norm_sub_rev y x]
    dsimp [L]
    push_cast
    field_simp [Real.pi_ne_zero, show (b : ℂ) ≠ 0 by exact_mod_cast hb.ne']
    ring
  have hMix : (∫ y, exp (-(Real.pi : ℂ)^2 *
      (‖((2*Real.pi)⁻¹ : ℝ) • y-(2*Real.pi)⁻¹ • x‖ : ℂ)^2/(b : ℂ)) ∂μ) =
        ((∫ y, Real.exp (-(‖x-y‖^2/(4*b))) ∂μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro y
    change exp (-(Real.pi : ℂ)^2 * (‖(L⁻¹ : ℝ) • y-L⁻¹ • x‖ : ℂ)^2/(b : ℂ)) =
      (Real.exp (-(‖x-y‖^2/(4*b))) : ℂ)
    rw [he,Complex.ofReal_exp]
  rw [hMix]
  dsimp [edgeworthMixtureDensity,edgeworthGaussianKernel]
  rw [integral_const_mul]
  push_cast
  ring

end Hansen_PSE.Ch09.SmoothEdgeworth
