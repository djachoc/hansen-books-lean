import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section

open Complex MeasureTheory
open scoped RealInnerProductSpace FourierTransform

namespace Hansen_PSE.Ch09.SmoothEdgeworth

/-- PSE Theorem 9.11. Fourier inversion of a Gaussian-smoothed characteristic
function is a mixture of translated Gaussian kernels. This identity uses
Mathlib's Fourier transform convention and needs only finiteness of the law. -/
theorem edgeworth_fourier_smoothed_charFun
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasure μ]
    {b : ℝ} (hb : 0 < b) (x : E) :
    𝓕 (fun t : E => charFun μ t * exp (-(b : ℂ)*(‖t‖ : ℂ)^2)) x =
      ((Real.pi : ℂ)/(b : ℂ))^(Module.finrank ℝ E / 2 : ℂ) *
        ∫ y, exp (-(Real.pi : ℂ)^2 *
          (‖((2*Real.pi)⁻¹ : ℝ) • y-x‖ : ℂ)^2/(b : ℂ)) ∂μ := by
  let G := fun t : E => exp (-(b : ℂ)*(‖t‖ : ℂ)^2)
  let F := fun (t y : E) => exp ((⟪y,t⟫ : ℂ)*I)
  let Q := fun t : E => exp ((-2*Real.pi*⟪t,x⟫ : ℝ)*I)
  let K := fun (t y : E) => Q t*(F t y*G t)
  have hG : Integrable G := by
    have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (V := E) (b := (b : ℂ)) (show 0 < (b : ℂ).re from hb) 0 (0 : E)
    simpa only [zero_mul,add_zero] using h
  have hFNorm (t y : E) : ‖F t y‖ = 1 := by simp [F, norm_exp, Complex.mul_re]
  have hQNorm (t : E) : ‖Q t‖ = 1 := by simp [Q, norm_exp, Complex.mul_re]
  have hKI : Integrable (fun z : E × E => K z.1 z.2) (volume.prod μ) := by
    apply (hG.norm.comp_fst μ).mono' (by dsimp [K,Q,F,G]; fun_prop)
    exact Filter.Eventually.of_forall fun p => by
      simp only [K, norm_mul, hQNorm, hFNorm, one_mul, le_rfl]
  have hStep (t : E) : Q t * (charFun μ t * G t) = ∫ y, K t y ∂μ := by
    dsimp only [K]
    rw [charFun_apply, integral_const_mul, integral_mul_const]
  rw [Real.fourier_eq']
  change (∫ t : E, Q t * (charFun μ t * G t)) = _
  simp_rw [hStep]
  rw [integral_integral_swap hKI]
  have hInner (y : E) : (∫ t : E, K t y) =
      ((Real.pi : ℂ)/(b : ℂ))^(Module.finrank ℝ E / 2 : ℂ) *
        exp (-(Real.pi : ℂ)^2 *
          (‖((2*Real.pi)⁻¹ : ℝ) • y-x‖ : ℂ)^2/(b : ℂ)) := by
    rw [← fourier_gaussian_innerProductSpace' (V := E)
      (b := (b : ℂ)) (show 0 < (b : ℂ).re from hb) (((2*Real.pi)⁻¹ : ℝ) • y) x,
      Real.fourier_eq']
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro t
    dsimp [K,Q,F,G]
    rw [Complex.exp_add, real_inner_smul_left]
    have hPhase : (2 : ℂ)*Real.pi*I*((((2*Real.pi)⁻¹ : ℝ)*⟪y,t⟫ : ℝ) : ℂ) =
        (⟪y,t⟫ : ℂ)*I := by
      push_cast
      field_simp [Real.pi_ne_zero]
    rw [hPhase]
    ring
  simp_rw [hInner]
  rw [integral_const_mul]

end Hansen_PSE.Ch09.SmoothEdgeworth
