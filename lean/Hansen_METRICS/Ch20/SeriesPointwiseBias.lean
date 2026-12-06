import Hansen_METRICS.Ch20.SeriesOracleScore

/-! Pointwise projection bias and the undersmoothing step for series inference. -/

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix ENNReal

namespace Hansen_METRICS.Ch20

variable {Ω Ξ S : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace S]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Ξ} {k : ℕ → ℕ}
  (R : SeriesRegression Ω Ξ S P μ k)

omit [IsProbabilityMeasure P] in
/-- Positive pointwise leverage ensures that the evaluation direction is nonzero. -/
theorem series_basis_ne_zero_of_one_le_leverage (d : ℕ) (x : S)
    (hx : 1 ≤ ‖whitenedSeries (P.map R.regressor) (R.basis d) x‖) :
    R.basis d x ≠ 0 := by
  intro h
  have := hx
  rw [show whitenedSeries (P.map R.regressor) (R.basis d) x = 0 by simp [whitenedSeries, h],
    norm_zero] at this
  norm_num at this

/-- ECON Theorem 20.10. The variance-standardized pointwise projection bias
vanishes under undersmoothing and the pointwise leverage premise. -/
theorem series_undersmoothing_bias (hA : Assumption20_1 (P.map R.regressor) k R.basis)
    (hN : R.normalityAssumptions) (x : S)
    (hx : ∀ᶠ n in atTop, 1 ≤ ‖whitenedSeries (P.map R.regressor) (R.basis (k n)) x‖)
    (hδ : Tendsto (fun (n : ℕ) =>
      (n : ℝ≥0∞) * (seriesUniformError (R.basis (k n)) R.mean)^2) atTop (𝓝 0)) :
    Tendsto (fun (n : ℕ) =>
      Real.sqrt ((n : ℝ) / ∫ ω, (seriesFunctionalScore R (k n) (R.basis (k n) x) ω)^2 ∂P) *
        seriesResidual (P.map R.regressor) (R.basis (k n)) R.mean x) atTop (𝓝 0) := by
  obtain ⟨b, hb, hLower⟩ := hN.positiveVariance
  let δ (n : ℕ) := seriesUniformError (R.basis (k n)) R.mean
  let L (n : ℕ) := ‖whitenedSeries (P.map R.regressor) (R.basis (k n)) x‖
  let V (n : ℕ) := ∫ ω, (seriesFunctionalScore R (k n) (R.basis (k n) x) ω)^2 ∂P
  let r (n : ℕ) := seriesResidual (P.map R.regressor) (R.basis (k n)) R.mean x
  have ht : Tendsto (fun (n : ℕ) => (n : ℝ) * (δ n).toReal^2) atTop (𝓝 0) := by
    have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hδ
    simpa only [Function.comp_def, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_natCast, ENNReal.toReal_zero, δ] using ht
  have ht' : Tendsto (fun (n : ℕ) => Real.sqrt n * (δ n).toReal * (2 * (Real.sqrt b)⁻¹)) atTop (𝓝 0) := by
    have hs := ((Real.continuous_sqrt.tendsto 0).comp ht).mul_const (2 * (Real.sqrt b)⁻¹)
    simpa only [Function.comp_apply, Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq ENNReal.toReal_nonneg, Real.sqrt_zero, zero_mul] using hs
  have hfin : ∀ᶠ n in atTop, δ n ≠ ∞ := by
    filter_upwards [hδ.eventually (Iio_mem_nhds (show (0 : ℝ≥0∞) < 1 by simp)),
      eventually_ge_atTop (1 : ℕ)] with n hn hn'
    intro ht
    have hc : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    change (n : ℝ≥0∞) * (δ n)^2 < 1 at hn
    simp [ht, hc] at hn
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht'
  · exact Eventually.of_forall fun _ => norm_nonneg _
  · filter_upwards [hx, hfin] with n hn hnfin
    change 1 ≤ L n at hn
    have hbias := series_pointwise_bias_bound (series_memLp_of_posDef (R.measurable_basis (k n))
      (hA.positiveGram (k n))) R.mean_memLp (hA.positiveGram (k n)) x
    change ENNReal.ofReal (|r n| / (1 + L n)) ≤ δ n at hbias
    have hbias' := ENNReal.toReal_mono hnfin hbias
    rw [ENNReal.toReal_ofReal (by positivity)] at hbias'
    have hbias'' := (div_le_iff₀ (show 0 < 1 + L n by linarith)).1 hbias'
    have hL : 0 < L n := by linarith
    have hlow : b * (L n)^2 ≤ V n :=
      series_functionalScore_variance_lower R _ _ (hA.positiveGram _) hb.le hLower
    have hV : 0 < V n := (mul_pos hb (sq_pos_of_pos hL)).trans_le hlow
    have hnorm : L n / Real.sqrt (V n) ≤ (Real.sqrt b)⁻¹ := by
      have hnorm := series_normalizedDirection_norm_le R (k n) (R.basis (k n) x)
        (hA.positiveGram _) hb hLower
      change ‖(Real.sqrt (V n))⁻¹ • whitenedSeries (P.map R.regressor) (R.basis (k n)) x‖ ≤ _ at hnorm
      simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
        ← div_eq_inv_mul] using hnorm
    have hpos := Real.sqrt_pos.2 hV
    have hr : |r n| / Real.sqrt (V n) ≤ (δ n).toReal * (2 * (Real.sqrt b)⁻¹) := by
      calc
        _ ≤ ((δ n).toReal * (1 + L n)) / Real.sqrt (V n) := div_le_div_of_nonneg_right hbias'' hpos.le
        _ ≤ ((δ n).toReal * (2 * L n)) / Real.sqrt (V n) := by
          apply div_le_div_of_nonneg_right _ hpos.le
          apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
          linarith
        _ = ((δ n).toReal * 2) * (L n / Real.sqrt (V n)) := by ring
        _ ≤ _ := by
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hnorm
            (show 0 ≤ (δ n).toReal * 2 by positivity)
    change ‖Real.sqrt ((n : ℝ) / V n) * r n‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs,
      Real.sqrt_div (Nat.cast_nonneg _)]
    simpa only [mul_div_assoc, div_mul_eq_mul_div, ← mul_assoc] using
      mul_le_mul_of_nonneg_left hr (Real.sqrt_nonneg (n : ℝ))

/-- ECON Theorem 20.10. The pointwise normal limit centered at the regression
function follows from the centered series limit and vanishing projection bias. -/
theorem series_pointwise_normality_of_centered [IsProbabilityMeasure μ]
    (hA : Assumption20_1 (P.map R.regressor) k R.basis)
    (hN : R.normalityAssumptions) (x : S)
    (hx : ∀ᶠ n in atTop, 1 ≤ ‖whitenedSeries (P.map R.regressor) (R.basis (k n)) x‖)
    (hδ : Tendsto (fun (n : ℕ) =>
      (n : ℝ≥0∞) * (seriesUniformError (R.basis (k n)) R.mean)^2) atTop (𝓝 0))
    (hCLT : TendstoInDistribution (fun n => seriesCenteredStatistic R n (R.basis (k n) x))
      atTop id (fun _ => μ) (gaussianReal 0 1)) :
    TendstoInDistribution (fun n => seriesPointwiseStatistic R n x)
      atTop id (fun _ => μ) (gaussianReal 0 1) := by
  let F (n : ℕ) := seriesPointwiseStatistic R n x
  let G (n : ℕ) := seriesCenteredStatistic R n (R.basis (k n) x)
  let b (n : ℕ) := Real.sqrt ((n : ℝ) /
      ∫ ω, (seriesFunctionalScore R (k n) (R.basis (k n) x) ω)^2 ∂P) *
    seriesResidual (P.map R.regressor) (R.basis (k n)) R.mean x
  have hDiff (n : ℕ) (ξ : Ξ) : (F - G) n ξ = -b n := by
    change F n ξ - G n ξ = _
    simp only [F, G, b, seriesPointwiseStatistic, seriesCenteredStatistic, seriesResidual,
      Pi.sub_apply, seriesPredictor, dotProduct, mul_sub, Finset.sum_sub_distrib]
    ring
  have hBias : Tendsto b atTop (𝓝 0) := series_undersmoothing_bias R hA hN x hx hδ
  have hDiffEq (n : ℕ) : (F - G) n = fun _ : Ξ => -b n := funext (hDiff n)
  have hErr : TendstoInMeasure μ (F - G) atTop 0 := by
    refine tendstoInMeasure_of_tendsto_ae (fun n => ?_) (Eventually.of_forall fun ξ => ?_)
    · rw [hDiffEq]
      exact aestronglyMeasurable_const
    · simpa only [hDiffEq, Pi.zero_apply, neg_zero] using hBias.neg
  refine tendstoInDistribution_of_tendstoInMeasure_sub F id hCLT hErr (fun n => ?_)
  apply Measurable.aemeasurable
  dsimp [F, seriesPointwiseStatistic, seriesPredictor]
  refine ((Finset.measurable_sum _ fun j _ => ?_).sub_const _).const_mul _
  exact ((measurable_pi_apply j).comp (measurable_fittedSeriesCoefficient R n)).const_mul _

end Hansen_METRICS.Ch20

