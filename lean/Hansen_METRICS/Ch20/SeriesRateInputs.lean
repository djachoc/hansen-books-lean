import Hansen_METRICS.Ch20.SeriesEnvelopeBounds
import Hansen_METRICS.Ch20.SeriesSampling
import Hansen_METRICS.Ch14.OLSScoreLimit
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! Square-integrability and rate comparisons for the stochastic series bounds. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Matrix

namespace Hansen_METRICS.Ch20

/-- Population conditional means inherit square integrability from the outcome. -/
theorem SeriesRegression.mean_memLp {Ω Ξ S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace S]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Ξ} {k : ℕ → ℕ}
    (R : SeriesRegression Ω Ξ S P μ k) : MemLp R.mean 2 (P.map R.regressor) := by
  apply (memLp_map_measure_iff R.measurable_mean.aestronglyMeasurable
    R.measurable_regressor.aemeasurable).2
  exact (R.square_integrable_outcome.condExp (by norm_num)).ae_eq R.conditional_mean

/-- The logarithmic leverage rate implies the leverage divided by the square root of sample size vanishes. -/
theorem series_squaredEnvelope_div_tendsto {S : Type*} [MeasurableSpace S]
    {P : Measure S} {k : ℕ → ℕ} {X : (d : ℕ) → S → Fin d → ℝ}
    (hA : Assumption20_1 P k X) :
    Tendsto (fun n => (seriesEnvelope P (X (k n)))^2 / (n : ℝ)) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hA.leverageRate
  · exact Eventually.of_forall fun n => div_nonneg (sq_nonneg _) (Nat.cast_nonneg n)
  · obtain ⟨M, hM⟩ := exists_nat_ge (Real.exp 1)
    filter_upwards [hA.dimension.eventually (eventually_ge_atTop M)] with n hn
    have hM' : Real.exp 1 ≤ (k n : ℝ) := hM.trans (by exact_mod_cast hn)
    have hl : 1 ≤ Real.log (k n : ℝ) := (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hM')).2 hM'
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    exact le_mul_of_one_le_right (sq_nonneg _) hl

/-- Eventual deterministic domination transfers the stochastic order. -/
theorem seriesIsBigOInProb_mono_rate {Ξ : Type*} [MeasurableSpace Ξ]
    {μ : Measure Ξ} [IsFiniteMeasure μ] {f : ℕ → Ξ → ℝ} {r s : ℕ → ℝ}
    (hF : SeriesIsBigOInProb μ f r) {C : ℝ} (hC : 0 ≤ C)
    (hRS : ∀ᶠ n in atTop, r n ≤ C * s n) : SeriesIsBigOInProb μ f s := by
  intro ε hε
  obtain ⟨M, hM, hev⟩ := hF ε hε
  refine ⟨M*C, mul_nonneg hM hC, ?_⟩
  filter_upwards [hev, hRS] with n hn hRn
  apply (measureReal_mono ?_).trans hn
  intro ξ hξ
  change M*r n < |f n ξ|
  change (M*C)*s n < |f n ξ| at hξ
  exact (mul_le_mul_of_nonneg_left hRn hM).trans_lt (by simpa only [mul_assoc] using hξ)

/-- The fitted coefficient is measurable even where the sample Gram is singular. -/
theorem measurable_fittedSeriesCoefficient {Ω Ξ S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace S]
    {P : Measure Ω} {μ : Measure Ξ} {k : ℕ → ℕ}
    (R : SeriesRegression Ω Ξ S P μ k) (n : ℕ) : Measurable (fittedSeriesCoefficient R n) := by
  have hX (i : Fin n) (j : Fin (k n)) :
      Measurable fun ξ => R.basis (k n) (R.regressor (R.draw i ξ)) j :=
    (measurable_pi_apply j).comp ((R.measurable_basis _).comp
      (R.measurable_regressor.comp (R.measurable_draw i)))
  have hG : Measurable (sampleSeriesGram R.toSeriesDesign n) := by
    refine Measurable.of_eval fun j => Measurable.of_eval fun l => ?_
    simp only [sampleSeriesGram]
    exact (Finset.measurable_sum _ fun i _ => (hX i j).mul (hX i l)).const_mul _
  have hInv := Hansen_METRICS.Ch14.measurable_matrix_total_inverse.comp hG
  refine Measurable.of_eval fun j => ?_
  simp only [fittedSeriesCoefficient, Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum _ fun l _ =>
    ((measurable_pi_apply l).comp ((measurable_pi_apply j).comp hInv)).mul
      ((Finset.measurable_sum _ fun i _ => (hX i l).mul
        (R.measurable_outcome.comp (R.measurable_draw i))).const_mul _)

end Hansen_METRICS.Ch20
