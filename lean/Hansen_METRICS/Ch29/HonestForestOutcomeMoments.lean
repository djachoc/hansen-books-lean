import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic

noncomputable section

open MeasureTheory

namespace Hansen_METRICS.Ch29

/-- ECON Result (29.17 Wager and Athey asymptotic normality of honest random forests).
The mean and second-moment assumptions give the centered outcome residual zero
conditional mean and conditional second moment equal to the conditional variance. -/
theorem forest_outcome_residual_conditional_moments
    {E : Type*} {m mΩ : MeasurableSpace E} (hm : m ≤ mΩ)
    (μ : Measure E) [IsFiniteMeasure μ] (Y M M₂ : E → ℝ)
    (hY : MemLp Y 2 μ) (hM : AEStronglyMeasurable[m] M μ)
    (hMean : μ[Y | m] =ᵐ[μ] M) (hSecond : μ[Y ^ 2 | m] =ᵐ[μ] M₂) :
    MemLp (Y - M) 2 μ ∧ μ[Y - M | m] =ᵐ[μ] 0 ∧
      μ[(Y - M) ^ 2 | m] =ᵐ[μ] M₂ - M ^ 2 := by
  let : IsFiniteMeasure (μ.trim hm) := isFiniteMeasure_trim hm
  have hM₂ : MemLp M 2 μ := (hY.condExp one_le_two).ae_eq hMean
  have hμY := hY.integrable one_le_two
  have hμM := hM₂.integrable one_le_two
  have hMY := hM₂.integrable_mul hY
  have hMm : μ[M | m] =ᵐ[μ] M := condExp_of_aestronglyMeasurable' hm hM hμM
  have hMmsq : μ[M ^ 2 | m] =ᵐ[μ] M ^ 2 :=
    condExp_of_aestronglyMeasurable' hm (hM.pow 2) hM₂.integrable_sq
  have hMYm : μ[M * Y | m] =ᵐ[μ] M ^ 2 := by
    filter_upwards [condExp_mul_of_aestronglyMeasurable_left hM hMY hμY, hMean] with ω h h'
    simp [h, h', pow_two]
  refine ⟨hY.sub hM₂, ?_, ?_⟩
  · filter_upwards [condExp_sub hμY hμM m, hMean, hMm] with ω h h' h''
    simp [h, h', h'']
  let R : E → ℝ := (2 : ℝ) • (M * Y)
  have hR : Integrable R μ := hMY.smul _
  have hRm : μ[R | m] =ᵐ[μ] (2 : ℝ) • (M ^ 2) := by
    filter_upwards [condExp_smul (2 : ℝ) (M * Y) m, hMYm] with ω h h'
    simp [R, h, h']
  have hPoly : (Y - M) ^ 2 = Y ^ 2 - R + M ^ 2 := by
    ext ω
    simp only [R, Pi.pow_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
    ring
  rw [hPoly]
  filter_upwards [condExp_add (hY.integrable_sq.sub hR) hM₂.integrable_sq m,
    condExp_sub hY.integrable_sq hR m, hSecond, hRm, hMmsq] with ω ha hb hc hd he
  simp only [Pi.add_apply, Pi.sub_apply] at ha hb
  change μ[Y ^ 2 - R + M ^ 2 | m] ω = μ[Y ^ 2 - R | m] ω + μ[M ^ 2 | m] ω at ha
  change μ[Y ^ 2 - R | m] ω = μ[Y ^ 2 | m] ω - μ[R | m] ω at hb
  rw [ha, hb, hc, hd, he, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

end Hansen_METRICS.Ch29
