import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter MeasureTheory Set
open scoped ENNReal

namespace Hansen_METRICS.Ch29

variable {X Seed : Type*} [MeasurableSpace X] [MeasurableSpace Seed]

/-- The absolute p-moment of a seed-averaged prediction is bounded by its joint
data-and-seed prediction moment. -/
theorem forest_seed_average_rpow_moment (P : Measure X) [IsProbabilityMeasure P]
    (ν : Measure Seed) [IsProbabilityMeasure ν] {p : ℝ} (hp : 1 ≤ p)
    {K : X × Seed → ℝ} (hK : Measurable K)
    (hMoment : Integrable (fun x => |K x|^p) (P.prod ν)) :
    let τ (x : X) := ∫ u, K (x,u) ∂ν
    Integrable (fun x => |τ x|^p) P ∧
      (∫ x, |τ x|^p ∂P) ≤ ∫ x, |K x|^p ∂(P.prod ν) := by
  dsimp only
  let τ (x : X) := ∫ u, K (x,u) ∂ν
  have hτ : Measurable τ := hK.stronglyMeasurable.integral_prod_right'.measurable
  have hp₀ : 0 ≤ p := zero_le_one.trans hp
  have hK₁ : Integrable K (P.prod ν) := by
    refine ((integrable_const (1 : ℝ)).add hMoment).mono' hK.aestronglyMeasurable ?_
    apply Eventually.of_forall
    intro x
    simp only [Real.norm_eq_abs, Pi.add_apply]
    by_cases h : |K x| ≤ 1
    · exact h.trans (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _))
    · have hle := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) hp
      rw [Real.rpow_one] at hle
      exact hle.trans (le_add_of_nonneg_left zero_le_one)
  let D (x : X) := ∫ u, |K (x,u)|^p ∂ν
  have hD : Integrable D P := hMoment.integral_prod_left
  have hJ : ∀ᵐ x ∂P, |τ x|^p ≤ D x := by
    filter_upwards [hK₁.prod_right_ae, hMoment.prod_right_ae] with x hx hxP
    have hNorm : |τ x| ≤ ∫ u, |K (x,u)| ∂ν := abs_integral_le_integral_abs
    have hMean : (∫ u, |K (x,u)| ∂ν)^p ≤ D x :=
      (convexOn_rpow hp).map_integral_le (Real.continuous_rpow_const hp₀).continuousOn
        isClosed_Ici (Eventually.of_forall fun u : Seed => Set.mem_Ici.2 (abs_nonneg (K (x,u)))) hx.abs hxP
    exact (Real.rpow_le_rpow (abs_nonneg _) hNorm hp₀).trans hMean
  have hInt : Integrable (fun x => |τ x|^p) P :=
    hD.mono' (((Real.continuous_rpow_const hp₀).measurable.comp (continuous_abs.measurable.comp hτ)).aestronglyMeasurable) (hJ.mono fun _ h => by
      rwa [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)])
  refine ⟨hInt, (integral_mono_ae hInt hD hJ).trans_eq ?_⟩
  exact (integral_prod (fun x => |K x|^p) hMoment).symm

/-- A probability-space p-moment with p at least two bounds the second moment
and supplies the square-integrability required by the projection theorem. -/
theorem forest_second_moment_of_rpow_moment (P : Measure X) [IsProbabilityMeasure P]
    {p : ℝ} (hp : 2 ≤ p) {f : X → ℝ} (hf : Measurable f)
    (hMoment : Integrable (fun x => |f x|^p) P) :
    MemLp f 2 P ∧ (∫ x, (f x)^2 ∂P) ≤ 1 + ∫ x, |f x|^p ∂P := by
  have hPoint (x : X) : (f x)^2 ≤ 1 + |f x| ^ p := by
    by_cases h : |f x| ≤ 1
    · have hle := pow_le_pow_left₀ (abs_nonneg _) h 2
      rw [sq_abs] at hle
      exact (hle.trans_eq (one_pow 2)).trans (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _))
    · have hge := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) hp
      rw [Real.rpow_two, sq_abs] at hge
      exact hge.trans (le_add_of_nonneg_left zero_le_one)
  have hInt : Integrable (fun x => (f x)^2) P :=
    ((integrable_const (1 : ℝ)).add hMoment).mono' ((hf.pow_const (2 : ℕ)).aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (f x)), Pi.add_apply] using hPoint x)
  refine ⟨(memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 hInt, ?_⟩
  have hIntBound := integral_mono hInt ((integrable_const (1 : ℝ)).add hMoment) hPoint
  change (∫ x, (f x)^2 ∂P) ≤ ∫ x, 1 + |f x|^p ∂P at hIntBound
  rw [integral_add (integrable_const (1 : ℝ)) hMoment] at hIntBound
  simpa using hIntBound

/-- The moment inputs needed for the symmetric Gaussian closure follow directly
from a joint seed-and-data moment bound of order 2 + δ. -/
theorem forest_seed_average_projection_moments (P : Measure X) [IsProbabilityMeasure P]
    (ν : Measure Seed) [IsProbabilityMeasure ν] {δ M : ℝ} (hδ : 0 < δ)
    {K : X × Seed → ℝ} (hK : Measurable K)
    (hJoint : Integrable (fun x => |K x|^(2+δ)) (P.prod ν))
    (hJointBound : (∫ x, |K x|^(2+δ) ∂(P.prod ν)) ≤ M) :
    let τ (x : X) := ∫ u, K (x,u) ∂ν
    Measurable τ ∧ MemLp τ 2 P ∧ (∫ x, (τ x)^2 ∂P) ≤ 1 + M ∧
      Integrable (fun x => |τ x|^(2+δ)) P ∧ (∫ x, |τ x|^(2+δ) ∂P) ≤ M := by
  let τ (x : X) := ∫ u, K (x,u) ∂ν
  have hτ : Measurable τ := hK.stronglyMeasurable.integral_prod_right'.measurable
  have hMom := forest_seed_average_rpow_moment P ν (by linarith : 1 ≤ 2+δ) hK hJoint
  have h₂ := forest_second_moment_of_rpow_moment P (by linarith : 2 ≤ 2+δ) hτ hMom.1
  refine ⟨hτ, h₂.1, h₂.2.trans ?_,
    hMom.1, hMom.2.trans hJointBound⟩
  linarith only [hMom.2.trans hJointBound]

end Hansen_METRICS.Ch29
