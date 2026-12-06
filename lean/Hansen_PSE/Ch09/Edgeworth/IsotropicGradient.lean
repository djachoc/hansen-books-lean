import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace Hansen_PSE.Ch09.SmoothEdgeworth

/-- PSE Theorem 9.11. A unit-variance linear functional of an isotropic law is a
projection onto a unit direction. This is the leading coordinate
of the smooth-function Gaussian readout. -/
theorem edgeworth_isotropic_unit_gradient
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] {μ : Measure E}
    (hIso : ∀ u v : E, (∫ x, ⟪u,x⟫_ℝ * ⟪v,x⟫_ℝ ∂μ) = ⟪u,v⟫_ℝ)
    (L : E →L[ℝ] ℝ) (hUnit : (∫ x, (L x)^2 ∂μ) = 1) :
    ∃ u : E, ‖u‖ = 1 ∧ ∀ x : E, L x = ⟪u,x⟫_ℝ := by
  let u := (InnerProductSpace.toDual ℝ E).symm L
  have hPair (x : E) : L x = ⟪u,x⟫_ℝ :=
    (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)).symm
  have hN : ‖u‖^2 = 1 := by
    simp_rw [hPair, pow_two] at hUnit
    rw [← real_inner_self_eq_norm_sq u, ← hIso u u]
    exact hUnit
  refine ⟨u,?_,hPair⟩
  nlinarith [norm_nonneg u]

end Hansen_PSE.Ch09.SmoothEdgeworth
