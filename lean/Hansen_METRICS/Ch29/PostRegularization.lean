import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Tactic

noncomputable section

open MeasureTheory
open scoped InnerProductSpace ENNReal

namespace Hansen_METRICS.Ch29

/-- ECON Result (29.21 zero sensitivity of post-regularization moment). The
population moment uses the residualized treatment `D - X'γ`. -/
def postRegularizationMoment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {d : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin d)) (D Y : Ω → ℝ) (θ : ℝ)
    (γ β : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ ω, (D ω - ⟪γ, X ω⟫_ℝ) * (Y ω - θ * D ω - ⟪β, X ω⟫_ℝ) ∂μ

/-- ECON Result (29.21 zero sensitivity of post-regularization moment). The
affine dependence on the outcome coefficient is constant when treatment
residuals are orthogonal to every regressor coordinate. -/
theorem result_29_21_zero_sensitivity_post_regularization {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin d)} {D Y : Ω → ℝ}
    (hX : MemLp X 2 μ) (hD : MemLp D 2 μ) (hY : MemLp Y 2 μ)
    (θ : ℝ) (γ : EuclideanSpace ℝ (Fin d))
    (horth : ∀ i : Fin d, (∫ ω, (D ω - ⟪γ, X ω⟫_ℝ) * (X ω).ofLp i ∂μ) = 0) :
    ∀ β, HasFDerivAt (𝕜 := ℝ) (postRegularizationMoment μ X D Y θ γ) 0 β := by
  let V : Ω → ℝ := fun ω => D ω - ⟪γ, X ω⟫_ℝ
  have hV : MemLp V 2 μ := hD.sub (hX.const_inner γ)
  have hE : MemLp (fun ω => Y ω - θ * D ω) 2 μ := hY.sub (hD.const_mul θ)
  have hProd : Integrable (fun ω => V ω * (Y ω - θ * D ω)) μ :=
    hV.integrable_mul hE
  have hzero (β : EuclideanSpace ℝ (Fin d)) :
      (∫ ω, V ω * ⟪β, X ω⟫_ℝ ∂μ) = 0 := by
    have hinner (ω : Ω) : ⟪β, X ω⟫_ℝ = ∑ i : Fin d, β.ofLp i * (X ω).ofLp i := by
      simp only [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact mul_comm _ _
    have hint (i : Fin d) : Integrable (fun ω => V ω * (X ω).ofLp i) μ :=
      hV.integrable_mul (hX.eval_piLp i)
    calc
      (∫ ω, V ω * ⟪β, X ω⟫_ℝ ∂μ) =
          ∫ ω, ∑ i : Fin d, β.ofLp i * (V ω * (X ω).ofLp i) ∂μ := by
        apply integral_congr_ae
        refine .of_forall fun ω => ?_
        change V ω * ⟪β, X ω⟫_ℝ = _
        rw [hinner, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by
        rw [integral_finsetSum _ fun i _ => (hint i).const_mul _]
        simp [integral_const_mul, V, horth]
  have hconst : postRegularizationMoment μ X D Y θ γ =
      (fun _ : EuclideanSpace ℝ (Fin d) => ∫ ω, V ω * (Y ω - θ * D ω) ∂μ) := by
    funext β
    change (∫ ω, V ω * (Y ω - θ * D ω - ⟪β, X ω⟫_ℝ) ∂μ) =
      ∫ ω, V ω * (Y ω - θ * D ω) ∂μ
    have hprodβ : Integrable (fun ω => V ω * ⟪β, X ω⟫_ℝ) μ :=
      hV.integrable_mul (hX.const_inner β)
    calc
      _ = (∫ ω, V ω * (Y ω - θ * D ω) - V ω * ⟪β, X ω⟫_ℝ ∂μ) :=
        integral_congr_ae (.of_forall fun ω => mul_sub _ _ _)
      _ = _ := by rw [integral_sub hProd hprodβ, hzero β, sub_zero]
  rw [hconst]
  exact fun _ => hasFDerivAt_const _ _

end Hansen_METRICS.Ch29
