import Hansen_PSE.Ch09.Edgeworth.GaussianEnvelope
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.RingTheory.Polynomial.Hermite.Gaussian

noncomputable section

open Complex Filter MeasureTheory Polynomial Set
open scoped Topology

namespace Hansen_PSE.Ch09.SmoothEdgeworth

def edgeworthHermiteFrequencyKernel (j : ℕ) (x t : ℝ) : ℂ :=
  (I*(t : ℂ))^j * exp ((-(t^2/2) : ℝ) - I*(t : ℂ)*(x : ℂ))

private theorem edgeworth_hermite_frequency_kernel_norm (j : ℕ) (x t : ℝ) :
    ‖edgeworthHermiteFrequencyKernel j x t‖ =
      ‖t‖^j * Real.exp (-(‖t‖^2/2)) := by
  have hSq : ((t : ℂ)^2).re = t^2 := by norm_cast
  simp [edgeworthHermiteFrequencyKernel,norm_pow,norm_exp,
    Complex.mul_re,Complex.mul_im,Real.norm_eq_abs,sq_abs,hSq]

private theorem edgeworth_gaussian_norm_moment (j : ℕ) :
    Integrable (fun t : ℝ => ‖t‖^j * Real.exp (-(‖t‖^2/2))) := by
  have h := edgeworth_integrable_polynomial_gaussian_radial (E := ℝ) (μ := volume)
    (show 0 < (1/2 : ℝ) by norm_num) j
  apply h.mono' (by fun_prop)
  apply Eventually.of_forall
  intro t
  rw [Real.norm_of_nonneg (by positivity), show -(‖t‖^2/2) = -(1/2 : ℝ)*‖t‖^2 by ring]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (by linarith) j)
    (Real.exp_nonneg _)

private theorem edgeworth_hermite_frequency_integral_deriv (j : ℕ) (x : ℝ) :
    HasDerivAt (fun y => ∫ t, edgeworthHermiteFrequencyKernel j y t)
      (-∫ t, edgeworthHermiteFrequencyKernel (j+1) x t) x := by
  let F := fun (y t : ℝ) => edgeworthHermiteFrequencyKernel j y t
  let G := fun (y t : ℝ) => -edgeworthHermiteFrequencyKernel (j+1) y t
  have hMeas (y : ℝ) : AEStronglyMeasurable (F y) (volume : Measure ℝ) := by
    dsimp [F,edgeworthHermiteFrequencyKernel]
    fun_prop
  have hGMeas : AEStronglyMeasurable (G x) (volume : Measure ℝ) := by
    dsimp [G,edgeworthHermiteFrequencyKernel]
    fun_prop
  have hInt : Integrable (F x) (volume : Measure ℝ) :=
    (edgeworth_gaussian_norm_moment j).mono' (hMeas x) (Eventually.of_forall fun t => by
      exact (edgeworth_hermite_frequency_kernel_norm j x t).le)
  have hDeriv (t y : ℝ) : HasDerivAt (fun u => F u t) (G y t) y := by
    have hP : HasDerivAt (fun u : ℂ => (-(t^2/2) : ℝ) - (I*(t : ℂ))*u)
        (-(I*(t : ℂ))) (y : ℂ) := by
      simpa only [sub_eq_add_neg,id_eq,mul_one,Pi.neg_apply] using
        ((hasDerivAt_id (y : ℂ)).const_mul (I*(t : ℂ))).neg.const_add
          ((-(t^2/2) : ℝ) : ℂ)
    have h := (hP.cexp.const_mul ((I*(t : ℂ))^j)).comp_ofReal
    convert h using 1 <;> simp only [F,G,edgeworthHermiteFrequencyKernel,pow_succ] <;> ring
  have h :=
    hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (s := univ)
      univ_mem (Eventually.of_forall hMeas) hInt hGMeas
      (Eventually.of_forall fun t y _ => by
        simp only [G,norm_neg,edgeworth_hermite_frequency_kernel_norm,Real.norm_eq_abs,le_rfl])
      (edgeworth_gaussian_norm_moment (j+1))
      (Eventually.of_forall fun t y _ => hDeriv t y)
  simpa only [F,G,integral_neg] using h.2

/-- PSE Theorem 9.11. Fourier inversion of one Gaussian frequency monomial. The phase powers
from the characteristic expansion become the corresponding Hermite
polynomial with its usual positive sign. -/
theorem edgeworth_hermite_frequency_integral (j : ℕ) (x : ℝ) :
    (∫ t, edgeworthHermiteFrequencyKernel j x t) =
      ((Real.sqrt (2*Real.pi) * aeval x (hermite j) * Real.exp (-(x^2/2)) : ℝ) : ℂ) := by
  induction j generalizing x with
  | zero =>
    have h := fourierIntegral_gaussian (b := (1/2 : ℂ))
      (by norm_num : 0 < (1/2 : ℂ).re) (-(x : ℂ))
    have hFun (t : ℝ) : edgeworthHermiteFrequencyKernel 0 x t =
        exp (I * -(x : ℂ) * t) * exp (-(1/2 : ℂ)*(t : ℂ)^2) := by
      dsimp [edgeworthHermiteFrequencyKernel]
      rw [pow_zero,one_mul,← exp_add]
      congr 1
      push_cast
      ring
    simp_rw [hFun]
    rw [h]
    have hRoot : ((Real.pi : ℂ)/(1/2 : ℂ))^(1/2 : ℂ) =
        (Real.sqrt (2*Real.pi) : ℂ) := by
      rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow (by positivity)]
      push_cast
      ring_nf
    rw [hRoot, hermite_zero]
    simp only [map_one, mul_one]
    push_cast
    congr 1
    congr 1
    ring
  | succ j ih =>
    let p := (hermite j).map (Int.castRingHom ℝ)
    let q := (hermite (j+1)).map (Int.castRingHom ℝ)
    have hq : q = Polynomial.X*p-p.derivative := by
      simp only [q,p,hermite_succ,Polynomial.map_sub,Polynomial.map_mul,
        Polynomial.map_X,Polynomial.derivative_map]
    have hPExp : HasDerivAt (fun y : ℝ => Real.exp (-(y^2/2)))
        (-x*Real.exp (-(x^2/2))) x := by
      have hLin := (((hasDerivAt_id x).pow 2).div_const 2).neg
      convert hLin.exp using 1 <;> simp [id,mul_comm]
    have hReal : HasDerivAt (fun y => Real.sqrt (2*Real.pi)*p.eval y*Real.exp (-(y^2/2)))
        (-(Real.sqrt (2*Real.pi)*q.eval x*Real.exp (-(x^2/2)))) x := by
      rw [hq,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_X]
      convert ((p.hasDerivAt x).const_mul _).mul hPExp using 1
      ring
    have hCast := hReal.ofReal_comp
    have hEq : (fun y : ℝ => ((Real.sqrt (2*Real.pi)*p.eval y*Real.exp (-(y^2/2)) : ℝ) : ℂ)) =
        (fun y => ∫ t, edgeworthHermiteFrequencyKernel j y t) := by
      funext y
      rw [ih y]
      simp [p,Polynomial.aeval_def,Polynomial.eval_map]
    rw [hEq] at hCast
    have h := (edgeworth_hermite_frequency_integral_deriv j x).unique hCast
    apply neg_injective
    simpa [q,Polynomial.aeval_def,Polynomial.eval_map,Complex.ofReal_neg] using h

end Hansen_PSE.Ch09.SmoothEdgeworth
