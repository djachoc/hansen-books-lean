import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section

open Complex MeasureTheory
open scoped InnerProductSpace

namespace Hansen_PSE.Ch09.SmoothEdgeworth

/-- PSE Theorem 9.11. The characteristic quadratic coefficient of an
isotropic law is exactly the analytic extension of the Gaussian exponent. -/
theorem edgeworth_isotropic_complex_quadratic_coefficient
    {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : Ω → E)
    (hInt : ∀ t v : E, Integrable (fun x => ⟪t,X x⟫_ℝ * ⟪v,X x⟫_ℝ) μ)
    (hIso : ∀ t v : E, (∫ x, ⟪t,X x⟫_ℝ * ⟪v,X x⟫_ℝ ∂μ) = ⟪t,v⟫_ℝ)
    (t v : E) (z : ℂ) :
    (∫ x, ((((⟪t,X x⟫_ℝ : ℂ) + z * (⟪v,X x⟫_ℝ : ℂ)) * I)^2) ∂μ) / 2 =
      -(‖t‖^2/2 : ℝ) - z * (⟪t,v⟫_ℝ : ℂ) - z^2 * ((‖v‖^2/2 : ℝ) : ℂ) := by
  let f : Ω → ℝ := fun x => ⟪t,X x⟫_ℝ * ⟪t,X x⟫_ℝ
  let g : Ω → ℝ := fun x => ⟪t,X x⟫_ℝ * ⟪v,X x⟫_ℝ
  let h : Ω → ℝ := fun x => ⟪v,X x⟫_ℝ * ⟪v,X x⟫_ℝ
  have hf : Integrable (fun x => (f x : ℂ)) μ := (hInt t t).ofReal
  have hg : Integrable (fun x => (g x : ℂ)) μ := (hInt t v).ofReal
  have hh : Integrable (fun x => (h x : ℂ)) μ := (hInt v v).ofReal
  have hEq (x : Ω) :
      (((⟪t,X x⟫_ℝ : ℂ) + z * (⟪v,X x⟫_ℝ : ℂ)) * I)^2 =
        -(f x : ℂ) - (2*z) * (g x : ℂ) - z^2 * (h x : ℂ) := by
    rw [mul_pow, I_sq]
    dsimp [f,g,h]
    push_cast
    ring
  simp_rw [hEq]
  have hf' : Integrable (fun x => -(f x : ℂ)) μ := hf.neg
  have hfg : Integrable (fun x => -(f x : ℂ) - (2*z)*(g x : ℂ)) μ :=
    hf'.sub (hg.const_mul (2*z))
  rw [integral_sub hfg (hh.const_mul (z^2)),
    integral_sub hf' (hg.const_mul (2*z)), integral_neg]
  simp only [integral_const_mul, integral_complex_ofReal]
  dsimp [f,g,h]
  rw [hIso t t, hIso v v, hIso t v, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  push_cast
  ring

end Hansen_PSE.Ch09.SmoothEdgeworth
