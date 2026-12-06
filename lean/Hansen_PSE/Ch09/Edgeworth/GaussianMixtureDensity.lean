import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Normed.Group.Basic

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace Hansen_PSE.Ch09.SmoothEdgeworth

/-- PSE Theorem 9.11. The ordinary Lebesgue density after mixing translates of a bounded kernel. -/
def edgeworthMixtureDensity {E : Type*} [Sub E] [MeasurableSpace E]
    (μ : Measure E) (k : E → ℝ) (x : E) : ℝ :=
  ∫ y, k (x-y) ∂μ

/-- PSE Theorem 9.11. A finite measure convolved with a bounded nonnegative density has the
translated mixture as its density. The first measure can be singular. -/
theorem edgeworth_conv_has_mixture_density
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {ν μ : Measure E} [SFinite ν] [ν.IsAddLeftInvariant] [IsFiniteMeasure μ]
    {k : E → ℝ} (hk : Measurable k) (hk₀ : ∀ x, 0 ≤ k x)
    {M : ℝ} (hM : ∀ x, k x ≤ M)
    [SFinite (ν.withDensity fun x => ENNReal.ofReal (k x))] :
    μ ∗ (ν.withDensity fun x => ENNReal.ofReal (k x)) =
      ν.withDensity (fun x => ENNReal.ofReal (edgeworthMixtureDensity μ k x)) := by
  ext V hV
  let a := V.indicator (1 : E → ℝ≥0∞)
  let D := fun (x y : E) => ENNReal.ofReal (k (x-y))
  have ha : Measurable a := measurable_const.indicator hV
  have hDmix (x : E) : ENNReal.ofReal (edgeworthMixtureDensity μ k x) =
      ∫⁻ y, D x y ∂μ := by
    have hI : Integrable (fun y => k (x-y)) μ :=
      Integrable.of_bound (hk.comp (measurable_const.sub measurable_id)).aestronglyMeasurable M (Filter.Eventually.of_forall fun y => by
        simpa only [Real.norm_of_nonneg (hk₀ _)] using hM (x-y))
    exact ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall fun _ => hk₀ _)
  rw [← lintegral_indicator_one hV, Measure.lintegral_conv ha, withDensity_apply _ hV,
    ← lintegral_indicator hV]
  have hcon (y : E) : (∫⁻ z, a (y+z) ∂(ν.withDensity fun x => ENNReal.ofReal (k x))) =
      ∫⁻ x, a x * D x y ∂ν := by
    have hg : Measurable (fun z : E => a (y+z)) :=
      ha.comp (measurable_const.add measurable_id)
    rw [lintegral_withDensity_eq_lintegral_mul ν hk.ennreal_ofReal hg]
    rw [← lintegral_add_left_eq_self (fun x : E => a x*D x y) y]
    apply lintegral_congr
    intro z
    simp only [Pi.mul_apply, D, add_sub_cancel_left]
    exact mul_comm _ _
  simp_rw [hcon]
  have hSwap : Measurable (Function.uncurry (fun (y x : E) => a x * D x y)) :=
    (ha.comp measurable_snd).mul (hk.comp (measurable_snd.sub measurable_fst)).ennreal_ofReal
  rw [lintegral_lintegral_swap hSwap.aemeasurable]
  apply lintegral_congr
  intro x
  have hMul : (∫⁻ y, a x*D x y ∂μ) = a x * ∫⁻ y, D x y ∂μ := by
    exact lintegral_const_mul (a x)
      (show Measurable (D x) from (hk.comp (measurable_const.sub measurable_id)).ennreal_ofReal)
  rw [hMul, ← hDmix]
  by_cases hx : x ∈ V
  · simp [a, hx]
  · simp [a, hx]

end Hansen_PSE.Ch09.SmoothEdgeworth
