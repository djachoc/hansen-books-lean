import Hansen_METRICS.Ch20.SeriesScoreMoments
import Hansen_METRICS.Ch20.SeriesRisk
import Hansen_METRICS.Ch20.SeriesGramConcentration

/-! ECON Chapter 20: Integrated Error Bounds for Series Regression. -/

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix MatrixOrder ENNReal Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch20

variable {Ω Ξ S : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace S]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Ξ} [IsProbabilityMeasure μ] {k : ℕ → ℕ}

private theorem integrable_square {T : Type*} [MeasurableSpace T] {Q : Measure T}
    {f : T → ℝ} (hf : MemLp f 2 Q) : Integrable (fun x => (f x)^2) Q := by
  simp only [pow_two]
  change Integrable (f * f) Q
  exact hf.integrable_mul hf

omit [IsProbabilityMeasure P] in
private theorem weighted_error_sq_integrable {X : Ω → S} {e : Ω → ℝ}
    (hX : Measurable X) (he : MemLp e 2 P) {w : S → ℝ} (hw : Measurable w)
    {C : ℝ} (hC : ∀ x, |w x| ≤ C) :
    Integrable (fun ω => (w (X ω))^2 * (e ω)^2) P := by
  have hProd : MemLp (fun ω => w (X ω) * e ω) 2 P := by
    refine (he.const_mul C).mono ((hw.comp hX).aestronglyMeasurable.mul he.aestronglyMeasurable)
      (Eventually.of_forall fun ω => ?_)
    simp only [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right ((hC (X ω)).trans (le_abs_self C)) (abs_nonneg _)
  simp only [← mul_pow]
  exact integrable_square hProd

private theorem conditional_error_sq_weight_bound {X : Ω → S} {e : Ω → ℝ}
    (hX : Measurable X) (he : Measurable e) {w : S → ℝ} (hw : Measurable w)
    {C : ℝ} (hC : 0 ≤ C) (hVar : ∀ᵐ x ∂(P.map X), errorSecondMoment P e X x ≤ ENNReal.ofReal C)
    (hInt : Integrable (fun ω => (w (X ω))^2 * (e ω)^2) P)
    (hw₂ : Integrable (fun x => (w x)^2) (P.map X)) :
    (∫ ω, (w (X ω))^2 * (e ω)^2 ∂P) ≤ C * ∫ x, (w x)^2 ∂P.map X := by
  have hNonneg : 0 ≤ ∫ x, (w x)^2 ∂P.map X := integral_nonneg fun _ => sq_nonneg _
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC hNonneg)).mp
  rw [ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall fun _ => by positivity),
    ENNReal.ofReal_mul hC, ofReal_integral_eq_lintegral_ofReal hw₂ (Eventually.of_forall fun _ => sq_nonneg _)]
  let a := fun x : S => ENNReal.ofReal ((w x)^2)
  let b := fun y : ℝ => ENNReal.ofReal (y^2)
  have ha : Measurable a := (hw.pow_const 2).ennreal_ofReal
  have hb : Measurable b := (measurable_id.pow_const 2).ennreal_ofReal
  have hab : Measurable (fun z : S × ℝ => a z.1 * b z.2) :=
    (ha.comp measurable_fst).mul (hb.comp measurable_snd)
  have heq (ω : Ω) : ENNReal.ofReal ((w (X ω))^2 * (e ω)^2) = a (X ω) * b (e ω) :=
    ENNReal.ofReal_mul (sq_nonneg _)
  simp_rw [heq]
  change (∫⁻ ω, a (X ω) * b (e ω) ∂P) ≤ ENNReal.ofReal C * ∫⁻ x, a x ∂P.map X
  rw [← lintegral_map hab (hX.prodMk he), ← compProd_map_condDistrib hX.aemeasurable he.aemeasurable,
    Measure.lintegral_compProd hab]
  simp_rw [lintegral_const_mul _ hb]
  rw [mul_comm (ENNReal.ofReal C), ← lintegral_mul_const _ ha]
  apply lintegral_mono_ae
  filter_upwards [hVar] with x hx
  gcongr
  exact hx

private theorem series_expected_score_bound (R : SeriesRegression Ω Ξ S P μ k)
    (n : ℕ) (hQ : (seriesGram (P.map R.regressor) (R.basis (k n))).PosDef) :
    let Q := P.map R.regressor
    let ζ := seriesEnvelope Q (R.basis (k n))
    let δ := seriesL2Error Q (R.basis (k n)) R.mean
    let e := R.outcome - R.mean ∘ R.regressor
    (∫ ξ, 4 * ‖seriesAverageScore R n ξ‖^2 ∂μ) ≤
      8 * (ζ^2 / (n : ℝ)) * ((∫ ω, (e ω)^2 ∂P) + δ^2) := by
  intro Q ζ δ e
  let X := R.regressor
  let Z := R.basis (k n)
  let w := fun x => ‖whitenedSeries Q Z x‖
  let ρ := seriesResidual Q Z R.mean
  have hw : Measurable w := (measurable_whitenedSeries (R.measurable_basis _)).norm
  have hwB (x : S) : |w x| ≤ ζ := by
    rw [abs_of_nonneg (norm_nonneg _)]
    exact series_whitened_norm_le_envelope R.toSeriesDesign (k n) x
  have he : MemLp e 2 P := R.square_integrable_outcome.sub
    (R.mean_memLp.comp_measurePreserving ⟨R.measurable_regressor, rfl⟩)
  have hρ := series_residual_memLp R n hQ
  have hρ' : MemLp (ρ ∘ X) 2 P := hρ.comp_measurePreserving ⟨R.measurable_regressor, rfl⟩
  have hρ₂ : Integrable (fun x => ρ x ^ 2) Q := integrable_square hρ
  have hδ : (∫ ω, (ρ (X ω))^2 ∂P) = δ^2 := by
    rw [← integral_map R.measurable_regressor.aemeasurable hρ₂.aestronglyMeasurable]
    exact (Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)).symm
  have hIntE : Integrable (fun ω => (e ω)^2) P := integrable_square he
  have hIntR : Integrable (fun ω => (ρ (X ω))^2) P := integrable_square hρ'
  have hRes (ω : Ω) : seriesRegressionResidual R n ω = e ω + ρ (X ω) := by
    change R.outcome ω - _ = R.outcome ω - R.mean (X ω) + (R.mean (X ω) - _)
    ring
  have hM := series_averageScore_secondMoment R n hQ
  rw [integral_const_mul, hM.2.2]
  have hBound : (∫ ω, (w (X ω))^2 * (seriesRegressionResidual R n ω)^2 ∂P) ≤
      (∫ ω, (2*ζ^2) * (e ω)^2 + (2*ζ^2) * (ρ (X ω))^2 ∂P) := by
    refine integral_mono hM.1 ((hIntE.const_mul _).add (hIntR.const_mul _)) fun ω => ?_
    rw [hRes]
    have hW : (w (X ω))^2 ≤ ζ^2 := by
      rw [← sq_abs (w (X ω))]
      exact pow_le_pow_left₀ (abs_nonneg _) (hwB (X ω)) 2
    calc
      _ ≤ ζ^2 * (e ω + ρ (X ω))^2 := mul_le_mul_of_nonneg_right hW (sq_nonneg _)
      _ ≤ ζ^2 * (2 * (e ω)^2 + 2 * (ρ (X ω))^2) :=
        mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (e ω - ρ (X ω))]) (sq_nonneg _)
      _ = _ := by ring
  rw [integral_add (hIntE.const_mul _) (hIntR.const_mul _), integral_const_mul, integral_const_mul, hδ] at hBound
  calc
    _ ≤ 4 * ((n : ℝ)⁻¹ * (2 * ζ^2 * (∫ ω, (e ω)^2 ∂P) + 2 * ζ^2 * δ^2)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBound (by positivity)) (by norm_num)
    _ = _ := by ring

/-- The trace bound for the centered sample score, including the sieve approximation residual. -/
theorem series_expected_score_rate (R : SeriesRegression Ω Ξ S P μ k)
    (n : ℕ) (hQ : (seriesGram (P.map R.regressor) (R.basis (k n))).PosDef)
    {C : ℝ} (hC : 0 ≤ C)
    (hVar : ∀ᵐ x ∂(P.map R.regressor), errorSecondMoment P (R.outcome - R.mean ∘ R.regressor) R.regressor x ≤ ENNReal.ofReal C) :
    let Q := P.map R.regressor
    let ζ := seriesEnvelope Q (R.basis (k n))
    let δ := seriesL2Error Q (R.basis (k n)) R.mean
    (∫ ξ, 4 * ‖seriesAverageScore R n ξ‖^2 ∂μ) ≤
      8 * (C * ((k n : ℝ) / n) + (ζ^2 / (n : ℝ)) * δ^2) := by
  intro Q ζ δ
  let X := R.regressor
  let Z := R.basis (k n)
  let w := fun x => ‖whitenedSeries Q Z x‖
  let ρ := seriesResidual Q Z R.mean
  let e := R.outcome - R.mean ∘ R.regressor
  have hw : Measurable w := (measurable_whitenedSeries (R.measurable_basis _)).norm
  have hwB (x : S) : |w x| ≤ ζ := by
    rw [abs_of_nonneg (norm_nonneg _)]
    exact series_whitened_norm_le_envelope R.toSeriesDesign (k n) x
  have hw₂ : MemLp w 2 Q := (memLp_top_of_bound hw.aestronglyMeasurable ζ
    (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hwB x)).mono_exponent (show (2 : ℝ≥0∞) ≤ ⊤ from le_top)
  have hwInt : Integrable (fun x => w x ^ 2) Q := integrable_square hw₂
  have hX := series_memLp_of_posDef (R.measurable_basis (k n)) hQ
  have hGram := whitenedSeries_orthonormal hQ hX
  let z := whitenedSeries Q Z
  have hz : Measurable z := measurable_whitenedSeries (R.measurable_basis _)
  have hCoord (j : Fin (k n)) : MemLp (fun x => z x j) 2 Q := by
    refine hw₂.mono ((PiLp.continuous_apply 2 _ j).measurable.comp hz).aestronglyMeasurable ?_
    exact Eventually.of_forall fun x => (PiLp.norm_apply_le (z x) j).trans (le_abs_self _)
  have hWhit : (∫ x, w x ^ 2 ∂Q) = (k n : ℝ) := by
    change (∫ x, ‖z x‖^2 ∂Q) = _
    simp_rw [EuclideanSpace.real_norm_sq_eq]
    rw [integral_finsetSum _ (fun j _ => integrable_square (hCoord j))]
    have hD (j : Fin (k n)) : (∫ x, (z x j)^2 ∂Q) = 1 := by
      have h := congrArg (fun M : Matrix (Fin (k n)) (Fin (k n)) ℝ => M j j) hGram
      simpa [seriesGram, pow_two] using h
    simp [hD]
  have heM : Measurable e := R.measurable_outcome.sub (R.measurable_mean.comp R.measurable_regressor)
  have he : MemLp e 2 P := R.square_integrable_outcome.sub
    (R.mean_memLp.comp_measurePreserving ⟨R.measurable_regressor, rfl⟩)
  have hρ := series_residual_memLp R n hQ
  have hρ' : MemLp (ρ ∘ X) 2 P := hρ.comp_measurePreserving ⟨R.measurable_regressor, rfl⟩
  have hEint : Integrable (fun ω => (w (X ω))^2 * (e ω)^2) P :=
    weighted_error_sq_integrable R.measurable_regressor he hw hwB
  have hRint : Integrable (fun ω => (w (X ω))^2 * (ρ (X ω))^2) P :=
    weighted_error_sq_integrable R.measurable_regressor hρ' hw hwB
  have hEvar : (∫ ω, (w (X ω))^2 * (e ω)^2 ∂P) ≤ C * (k n : ℝ) :=
    (conditional_error_sq_weight_bound R.measurable_regressor heM hw hC hVar hEint hwInt).trans_eq
      (congrArg (C * ·) hWhit)
  have hρ₂ : Integrable (fun x => ρ x ^ 2) Q := integrable_square hρ
  have hδ : (∫ ω, (ρ (X ω))^2 ∂P) = δ^2 := by
    rw [← integral_map R.measurable_regressor.aemeasurable hρ₂.aestronglyMeasurable]
    exact (Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)).symm
  have hIntR : Integrable (fun ω => (ρ (X ω))^2) P := integrable_square hρ'
  have hRvar : (∫ ω, (w (X ω))^2 * (ρ (X ω))^2 ∂P) ≤ ζ^2 * δ^2 := by
    rw [← hδ, ← integral_const_mul]
    refine integral_mono hRint (hIntR.const_mul _) fun ω => ?_
    have hW : (w (X ω))^2 ≤ ζ^2 := by
      rw [← sq_abs (w (X ω))]
      exact pow_le_pow_left₀ (abs_nonneg _) (hwB (X ω)) 2
    exact mul_le_mul_of_nonneg_right hW (sq_nonneg _)
  have hRes (ω : Ω) : seriesRegressionResidual R n ω = e ω + ρ (X ω) := by
    change R.outcome ω - _ = R.outcome ω - R.mean (X ω) + (R.mean (X ω) - _)
    ring
  have hM := series_averageScore_secondMoment R n hQ
  rw [integral_const_mul, hM.2.2]
  have hLe : (∫ ω, (w (X ω))^2 * (seriesRegressionResidual R n ω)^2 ∂P) ≤
      2 * (C * (k n : ℝ)) + 2 * (ζ^2 * δ^2) := by
    calc
      _ ≤ ∫ ω, 2 * ((w (X ω))^2 * (e ω)^2) + 2 * ((w (X ω))^2 * (ρ (X ω))^2) ∂P := by
        refine integral_mono hM.1 ((hEint.const_mul _).add (hRint.const_mul _)) fun ω => ?_
        rw [hRes]
        have hh : (e ω + ρ (X ω))^2 ≤ 2 * (e ω)^2 + 2 * (ρ (X ω))^2 :=
          by nlinarith [sq_nonneg (e ω - ρ (X ω))]
        linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg (w (X ω)))]
      _ ≤ _ := by
        rw [integral_add (hEint.const_mul _) (hRint.const_mul _), integral_const_mul, integral_const_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hEvar (by norm_num))
          (mul_le_mul_of_nonneg_left hRvar (by norm_num))
  calc
    _ ≤ 4 * ((n : ℝ)⁻¹ * (2 * (C * (k n : ℝ)) + 2 * (ζ^2 * δ^2))) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLe (by positivity)) (by norm_num)
    _ = _ := by ring


omit [IsProbabilityMeasure P] in
private theorem bad_seriesGram_probability_tendsto (D : SeriesDesign Ω Ξ S P μ k)
    (hGram : TendstoInMeasure μ (fun n ξ => ‖sampleWhitenedGram D n ξ - 1‖)
      atTop (fun _ => 0)) :
    Tendsto (fun n => μ.real {ξ | 1/2 < ‖sampleWhitenedGram D n ξ - 1‖}) atTop (𝓝 0) := by
  have htail := (tendstoInMeasure_iff_measureReal_norm.mp hGram) (1/2) (by norm_num)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htail
  · exact Eventually.of_forall fun _ => measureReal_nonneg
  · refine Eventually.of_forall fun n => measureReal_mono (fun ξ hξ => ?_)
    change 1/2 ≤ ‖‖sampleWhitenedGram D n ξ - 1‖ - 0‖
    rw [sub_zero, Real.norm_of_nonneg (norm_nonneg _)]
    exact (show 1/2 < ‖sampleWhitenedGram D n ξ - 1‖ from hξ).le

set_option maxHeartbeats 900000 in
/-- ECON Theorem 20.6. The logarithmic-rate Gram limit and vanishing
population approximation error imply integrated squared error consistency. -/
theorem series_ISE_consistency_of_gram_limit (R : SeriesRegression Ω Ξ S P μ k)
    (hA : Assumption20_1 (P.map R.regressor) k R.basis)
    (hδ : Tendsto (fun n => seriesL2Error (P.map R.regressor) (R.basis (k n)) R.mean)
      atTop (𝓝 0))
    (hGram : TendstoInMeasure μ (fun n ξ => ‖sampleWhitenedGram R.toSeriesDesign n ξ - 1‖)
      atTop (fun _ => 0)) :
    TendstoInMeasure μ (seriesISE R) atTop (fun _ => 0) := by
  let Q := P.map R.regressor
  let δ n := seriesL2Error Q (R.basis (k n)) R.mean
  let ζ n := seriesEnvelope Q (R.basis (k n))
  let b n ξ := 4 * ‖seriesAverageScore R n ξ‖^2
  let q (n : ℕ) := ζ n ^ 2 / (n : ℝ)
  let e := R.outcome - R.mean ∘ R.regressor
  let M := ∫ x, (R.mean x)^2 ∂Q
  let bad n := {ξ | 1/2 < ‖sampleWhitenedGram R.toSeriesDesign n ξ - 1‖}
  have hX (n : ℕ) := series_memLp_of_posDef (R.measurable_basis (k n)) (hA.positiveGram (k n))
  have hδBound (n : ℕ) : δ n ^ 2 ≤ M := by
    have h := series_pythagorean (hX n) R.mean_memLp (hA.positiveGram (k n)) (0 : Fin (k n) → ℝ)
    have hz (x : S) : seriesPredictor (R.basis (k n)) 0 x = 0 := by simp [seriesPredictor]
    simp only [hz, sub_zero] at h
    have hδSq : δ n ^ 2 = ∫ x, (seriesResidual Q (R.basis (k n)) R.mean x)^2 ∂Q :=
      Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
    rw [hδSq]
    change (∫ x, seriesResidual (P.map R.regressor) (R.basis (k n)) R.mean x ^ 2 ∂P.map R.regressor) ≤
      ∫ x, (R.mean x)^2 ∂P.map R.regressor
    rw [h]
    exact le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)
  have hLim : Tendsto (fun n => 8*q n * ((∫ ω, (e ω)^2 ∂P) + M)) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using
      ((tendsto_const_nhds (x := (8 : ℝ))).mul (series_squaredEnvelope_div_tendsto hA)).mul_const
        ((∫ ω, (e ω)^2 ∂P) + M)
  have hb : Tendsto (fun n => ∫ ξ, b n ξ ∂μ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLim
      (Eventually.of_forall fun _ => integral_nonneg fun _ => by dsimp [b]; positivity)
      (Eventually.of_forall fun n => ?_)
    exact (series_expected_score_bound R n (hA.positiveGram (k n))).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right (hδBound n) _) (by positivity))
  refine series_consistency_from_estimation_bound μ (seriesISE R) b (fun n => (δ n)^2) bad
    (fun n ξ => integral_nonneg fun _ => sq_nonneg _) (fun n ξ => by dsimp [b]; positivity)
    (fun n => (series_averageScore_secondMoment R n (hA.positiveGram (k n))).2.1.const_mul 4)
    (bad_seriesGram_probability_tendsto R.toSeriesDesign hGram) (fun n ξ hξ => ?_) ?_ hb
  · exact series_ISE_le_averageScore n ξ R.mean_memLp (hA.positiveGram (k n)) (hX n) (not_lt.mp hξ)
  · simpa only [zero_pow (by decide : 2 ≠ 0)] using hδ.pow 2

set_option maxHeartbeats 900000 in
/-- ECON Theorem 20.7. The logarithmic-rate Gram limit and the conditional
variance bound yield the integrated squared error rate. -/
theorem series_ISE_rate_of_gram_limit (R : SeriesRegression Ω Ξ S P μ k)
    (hA : Assumption20_1 (P.map R.regressor) k R.basis) (hσ : seriesUniformVarianceBound R)
    (hGram : TendstoInMeasure μ (fun n ξ => ‖sampleWhitenedGram R.toSeriesDesign n ξ - 1‖)
      atTop (fun _ => 0)) :
    SeriesIsBigOInProb μ (seriesISE R) (fun n =>
      (seriesL2Error (P.map R.regressor) (R.basis (k n)) R.mean)^2 + (k n : ℝ)/n) ∧
    ((∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      seriesUniformError (R.basis (k n)) R.mean ≤ ENNReal.ofReal (C/(k n : ℝ)^2)) →
      SeriesIsBigOInProb μ (seriesISE R) (fun n => ((k n : ℝ)^4)⁻¹ + (k n : ℝ)/n)) := by
  let Q := P.map R.regressor
  let δ n := seriesL2Error Q (R.basis (k n)) R.mean
  let ζ n := seriesEnvelope Q (R.basis (k n))
  let b n ξ := 4 * ‖seriesAverageScore R n ξ‖^2
  let q (n : ℕ) := ζ n ^ 2 / (n : ℝ)
  let bad n := {ξ | 1/2 < ‖sampleWhitenedGram R.toSeriesDesign n ξ - 1‖}
  let r (n : ℕ) := (δ n)^2 + (k n : ℝ)/n
  let : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff R.measurable_regressor.aemeasurable).2 inferInstance
  have hX (n : ℕ) := series_memLp_of_posDef (R.measurable_basis (k n)) (hA.positiveGram (k n))
  have hk : ∀ᶠ n in atTop, 0 < k n := hA.dimension.eventually (eventually_gt_atTop 0)
  suffices hRate : SeriesIsBigOInProb μ (seriesISE R) r by
    refine ⟨hRate, ?_⟩
    rintro ⟨C, hC, hApp⟩
    refine seriesIsBigOInProb_mono_rate hRate (show 0 ≤ C^2+1 by positivity) ?_
    filter_upwards [hApp] with n hn
    have hδ : δ n ≤ C / (k n : ℝ)^2 := by
      have hh := theorem_20_2 (hX n) R.mean_memLp (hA.positiveGram (k n))
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hh.trans hn)
    have hb : (δ n)^2 ≤ C^2 * ((k n : ℝ)^4)⁻¹ := by
      calc
        _ ≤ (C / (k n : ℝ)^2)^2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hδ 2
        _ = _ := by rw [div_pow, ← pow_mul]; ring
    have hA₁ : 0 ≤ ((k n : ℝ)^4)⁻¹ := by positivity
    have hA₂ : 0 ≤ (k n : ℝ)/n := by positivity
    dsimp [r]
    nlinarith only [hb, hA₁, mul_nonneg (sq_nonneg C) hA₂]
  obtain ⟨C, hC, hσ⟩ := hσ
  refine series_rate_from_estimation_bound μ (seriesISE R) b r bad
    (fun n ξ => integral_nonneg fun _ => sq_nonneg _) (fun n ξ => by dsimp [b]; positivity)
    (fun n => (series_averageScore_secondMoment R n (hA.positiveGram (k n))).2.1.const_mul 4)
    (bad_seriesGram_probability_tendsto R.toSeriesDesign hGram) (fun n ξ hξ => ?_) ?_
    (C := 8*(C+1)) (by positivity) ?_
  · refine (series_ISE_le_averageScore n ξ R.mean_memLp (hA.positiveGram (k n)) (hX n)
      (not_lt.mp hξ)).trans ?_
    exact add_le_add_left (le_add_of_nonneg_right (by positivity : 0 ≤ (k n : ℝ)/n)) _
  · filter_upwards [hk, eventually_gt_atTop (0 : ℕ)] with n hn hnp
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (div_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hnp))
  · have hq : ∀ᶠ n in atTop, q n ≤ 1 :=
      (series_squaredEnvelope_div_tendsto hA).eventually (Iic_mem_nhds zero_lt_one)
    filter_upwards [hq] with n hn
    refine (series_expected_score_rate R n (hA.positiveGram (k n)) hC hσ).trans ?_
    change 8 * (C * ((k n : ℝ) / n) + q n * δ n ^ 2) ≤ 8 * (C + 1) * r n
    have hV : C * ((k n : ℝ)/n) ≤ (C+1) * ((k n : ℝ)/n) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hB : q n * δ n ^ 2 ≤ (C+1) * δ n ^ 2 :=
      mul_le_mul_of_nonneg_right (hn.trans (by linarith)) (sq_nonneg _)
    dsimp [r]
    linarith only [hV,hB]


/-- ECON Theorem 20.6. Integrated squared error tends to zero in probability
if the population approximation error tends to zero. -/
theorem theorem_20_6 (R : SeriesRegression Ω Ξ S P μ k)
    (hA : Assumption20_1 (P.map R.regressor) k R.basis)
    (hδ : Tendsto (fun n => seriesL2Error (P.map R.regressor) (R.basis (k n)) R.mean)
      atTop (𝓝 0)) :
    TendstoInMeasure μ (seriesISE R) atTop (fun _ => 0) :=
  series_ISE_consistency_of_gram_limit R hA hδ (theorem_20_4 R.toSeriesDesign hA)

/-- ECON Theorem 20.7. Integrated squared error is stochastically of order
δ² + K/n. The order is K⁻⁴ + K/n when the best uniform approximation
error is of order K⁻². -/
theorem theorem_20_7 (R : SeriesRegression Ω Ξ S P μ k)
    (hA : Assumption20_1 (P.map R.regressor) k R.basis) (hσ : seriesUniformVarianceBound R) :
    SeriesIsBigOInProb μ (seriesISE R) (fun n =>
      (seriesL2Error (P.map R.regressor) (R.basis (k n)) R.mean)^2 + (k n : ℝ)/n) ∧
    ((∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      seriesUniformError (R.basis (k n)) R.mean ≤ ENNReal.ofReal (C/(k n : ℝ)^2)) →
      SeriesIsBigOInProb μ (seriesISE R) (fun n => ((k n : ℝ)^4)⁻¹ + (k n : ℝ)/n)) :=
  series_ISE_rate_of_gram_limit R hA hσ (theorem_20_4 R.toSeriesDesign hA)


end Hansen_METRICS.Ch20
