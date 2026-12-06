import Hansen_METRICS.Ch20.SeriesNormalScore
import Hansen_METRICS.Ch20.SeriesRateInputs
import Hansen_METRICS.Ch20.SeriesGramInputs
import Hansen_METRICS.Ch02.LogAndCEF

/-! Population variance, normalization, and oracle score for series inference. -/

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix ENNReal MatrixOrder InnerProductSpace

namespace Hansen_METRICS.Ch20

section Population

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → S} {e : Ω → ℝ}

/-- The squared weighted error disintegrates over the regressor law. -/
theorem series_weighted_second_moment_lintegral
    (hX : Measurable X) (he : Measurable e) {w : S → ℝ} (hw : Measurable w) :
    (∫⁻ ω, ENNReal.ofReal ((w (X ω) * e ω)^2) ∂P) =
      ∫⁻ x, ENNReal.ofReal (w x ^ 2) * errorSecondMoment P e X x ∂P.map X := by
  let a := fun x : S => ENNReal.ofReal (w x ^ 2)
  let b := fun y : ℝ => ENNReal.ofReal (y^2)
  have ha : Measurable a := (hw.pow_const 2).ennreal_ofReal
  have hb : Measurable b := (measurable_id.pow_const (2 : ℕ)).ennreal_ofReal
  have hab : Measurable (fun z : S × ℝ => a z.1 * b z.2) :=
    (ha.comp measurable_fst).mul (hb.comp measurable_snd)
  calc
    _ = ∫⁻ ω, a (X ω) * b (e ω) ∂P := by
      apply lintegral_congr
      intro ω
      rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
    _ = _ := by
      rw [← lintegral_map hab (hX.prodMk he), ← compProd_map_condDistrib hX.aemeasurable he.aemeasurable,
        Measure.lintegral_compProd hab]
      simp_rw [lintegral_const_mul _ hb]
      rfl

/-- A lower bound on conditional error variance also bounds the variance of
each score by the population second moment of its weight. -/
theorem series_weighted_second_moment_lower
    (hX : Measurable X) (he : Measurable e) {w : S → ℝ} (hw : Measurable w)
    (hw₂ : MemLp w 2 (P.map X)) (h₂ : MemLp (fun ω => w (X ω) * e ω) 2 P)
    {b : ℝ} (hb : 0 ≤ b)
    (hLower : ∀ᵐ x ∂(P.map X), ENNReal.ofReal b ≤ errorSecondMoment P e X x) :
    b * (∫ x, w x ^ 2 ∂P.map X) ≤ ∫ ω, (w (X ω) * e ω) ^ 2 ∂P := by
  have hwInt := (memLp_two_iff_integrable_sq hw.aestronglyMeasurable).1 hw₂
  have heInt : Integrable (fun ω => (w (X ω) * e ω)^2) P := (memLp_two_iff_integrable_sq ((hw.comp hX).mul he).aestronglyMeasurable).1 h₂
  have hLin := series_weighted_second_moment_lintegral (P := P) hX he hw
  have hl : (∫⁻ x, ENNReal.ofReal (w x ^ 2) ∂P.map X) * ENNReal.ofReal b ≤
      ∫⁻ ω, ENNReal.ofReal ((w (X ω) * e ω)^2) ∂P := by
    rw [hLin, ← lintegral_mul_const _ (hw.pow_const 2).ennreal_ofReal]
    exact lintegral_mono_ae (by filter_upwards [hLower] with x hx; gcongr)
  rw [← ofReal_integral_eq_lintegral_ofReal hwInt (ae_of_all _ fun _ => sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal heInt (ae_of_all _ fun _ => sq_nonneg _), mul_comm,
    ← ENNReal.ofReal_mul hb] at hl
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ => sq_nonneg _)).1 hl

end Population

section Regression

variable {Ω Ξ S : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace S]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Ξ} {k : ℕ → ℕ}
  (R : SeriesRegression Ω Ξ S P μ k)

theorem SeriesRegression.error_memLp :
    MemLp (R.outcome - R.mean ∘ R.regressor) 2 P :=
  R.square_integrable_outcome.sub
    (R.mean_memLp.comp_measurePreserving ⟨R.measurable_regressor, rfl⟩)

omit [IsProbabilityMeasure P] in
theorem SeriesRegression.measurable_error :
    Measurable (R.outcome - R.mean ∘ R.regressor) :=
  R.measurable_outcome.sub (R.measurable_mean.comp R.measurable_regressor)

theorem SeriesRegression.condExp_error_ae_zero :
    P[R.outcome - R.mean ∘ R.regressor | MeasurableSpace.comap R.regressor ‹MeasurableSpace S›]
      =ᵐ[P] 0 := by
  have he : (R.outcome - R.mean ∘ R.regressor) =ᵐ[P]
      fun ω => R.outcome ω - P[R.outcome | MeasurableSpace.comap R.regressor ‹MeasurableSpace S›] ω :=
    R.conditional_mean.mono (fun ω hω => by simp only [Pi.sub_apply, Function.comp_apply] at *; rw [hω])
  exact (condExp_congr_ae he).trans (Hansen_METRICS.Ch02.theorem_2_4 R.measurable_regressor
    (R.square_integrable_outcome.integrable one_le_two)).1

/-- The coefficient of the functional in population-whitened coordinates. -/
def seriesWhitenedFunctional (d : ℕ) (a : Fin d → ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 ((CFC.sqrt (seriesGram (P.map R.regressor) (R.basis d)))⁻¹ *ᵥ a)

omit [IsProbabilityMeasure P] in
theorem series_whitening_properties (d : ℕ)
    (hQ : (seriesGram (P.map R.regressor) (R.basis d)).PosDef) :
    let Q := seriesGram (P.map R.regressor) (R.basis d)
    let M := CFC.sqrt Q
    M.PosDef ∧ Mᵀ = M ∧ M * M = Q ∧ M⁻¹ * M⁻¹ = Q⁻¹ := by
  let Q := seriesGram (P.map R.regressor) (R.basis d)
  let M := CFC.sqrt Q
  obtain ⟨hM, hMt, hs⟩ := series_population_gram_sqrt hQ
  refine ⟨hM, hMt, hs, ?_⟩
  change M.PosDef at hM
  change M * M = Q at hs
  obtain ⟨u, hu⟩ := hM.isUnit
  change M⁻¹ * M⁻¹ = Q⁻¹
  rw [← hs, ← hu]
  simp only [Matrix.nonsing_inv_eq_ringInverse, ← Units.val_mul, Ring.inverse_unit, mul_inv_rev]

omit [IsProbabilityMeasure P] in
theorem series_whitenedFunctional_ne_zero (d : ℕ) {a : Fin d → ℝ} (ha : a ≠ 0)
    (hQ : (seriesGram (P.map R.regressor) (R.basis d)).PosDef) :
    seriesWhitenedFunctional R d a ≠ 0 := by
  let M := CFC.sqrt (seriesGram (P.map R.regressor) (R.basis d))
  have hM : M.PosDef := (series_whitening_properties R d hQ).1
  intro hz
  have hi : M⁻¹ *ᵥ a = 0 := congrArg WithLp.ofLp hz
  have h := congrArg (M *ᵥ ·) hi
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hM.isUnit),
    Matrix.one_mulVec, Matrix.mulVec_zero] at h
  exact ha h

omit [IsProbabilityMeasure P] in
theorem series_functionalScore_whitened (d : ℕ) (a : Fin d → ℝ)
    (hQ : (seriesGram (P.map R.regressor) (R.basis d)).PosDef) (ω : Ω) :
    seriesFunctionalScore R d a ω =
      ⟪whitenedSeries (P.map R.regressor) (R.basis d) (R.regressor ω),
        seriesWhitenedFunctional R d a⟫_ℝ *
      (R.outcome ω - R.mean (R.regressor ω)) := by
  let M := CFC.sqrt (seriesGram (P.map R.regressor) (R.basis d))
  obtain ⟨_, hMt, _, hMM⟩ := series_whitening_properties R d hQ
  change Mᵀ = M at hMt
  change M⁻¹ * M⁻¹ = (seriesGram (P.map R.regressor) (R.basis d))⁻¹ at hMM
  change (a ⬝ᵥ ((seriesGram (P.map R.regressor) (R.basis d))⁻¹ *ᵥ R.basis d (R.regressor ω))) * _ =
    ((M⁻¹ *ᵥ a) ⬝ᵥ (M⁻¹ *ᵥ R.basis d (R.regressor ω))) * _
  rw [← hMM, ← Matrix.mulVec_mulVec,
    ← Matrix.dotProduct_transpose_mulVec, Matrix.transpose_nonsing_inv, hMt, dotProduct_comm]

omit [IsProbabilityMeasure P] in
theorem series_whitened_memLp (d : ℕ)
    (hQ : (seriesGram (P.map R.regressor) (R.basis d)).PosDef) (j : Fin d) :
    MemLp (fun x => (whitenedSeries (P.map R.regressor) (R.basis d) x).ofLp j) 2 (P.map R.regressor) := by
  change MemLp (fun x => (∑ i, _ * R.basis d x i)) 2 (P.map R.regressor)
  exact memLp_finsetSum _ (fun i _ =>
    (series_memLp_of_posDef (R.measurable_basis d) hQ i).const_mul _)

omit [IsProbabilityMeasure P] in
theorem series_inner_whitened_second_moment (d : ℕ)
    (hQ : (seriesGram (P.map R.regressor) (R.basis d)).PosDef)
    (v : EuclideanSpace ℝ (Fin d)) :
    (∫ x, (⟪whitenedSeries (P.map R.regressor) (R.basis d) x, v⟫_ℝ)^2 ∂P.map R.regressor) = ‖v‖^2 := by
  let W := fun x => (whitenedSeries (P.map R.regressor) (R.basis d) x).ofLp
  have hI : seriesGram (P.map R.regressor) W = 1 := whitenedSeries_orthonormal hQ
    (series_memLp_of_posDef (R.measurable_basis d) hQ)
  change (∫ x, (v.ofLp ⬝ᵥ W x)^2 ∂P.map R.regressor) = _
  simp_rw [dotProduct_comm v.ofLp]
  change (∫ x, (seriesPredictor W v.ofLp x)^2 ∂P.map R.regressor) = _
  rw [series_predictor_second_moment (series_whitened_memLp R d hQ), hI, Matrix.one_mulVec]
  exact real_inner_self_eq_norm_sq v

omit [IsProbabilityMeasure P] in
theorem measurable_whitened_inner (d : ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun x => ⟪whitenedSeries (P.map R.regressor) (R.basis d) x, v⟫_ℝ) :=
  ((continuous_id.inner continuous_const).measurable.comp (R.toSeriesDesign.measurable_whitened_basis d))

theorem series_whitened_inner_weight_memLp (d : ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    MemLp (fun ω => ⟪whitenedSeries (P.map R.regressor) (R.basis d) (R.regressor ω), v⟫_ℝ *
      (R.outcome - R.mean ∘ R.regressor) ω) 2 P := by
  let W := whitenedSeries (P.map R.regressor) (R.basis d)
  let E := seriesEnvelope (P.map R.regressor) (R.basis d)
  apply (R.error_memLp.const_mul (E * ‖v‖)).of_le
    (((measurable_whitened_inner R d v).comp R.measurable_regressor).mul
      R.measurable_error).aestronglyMeasurable
  filter_upwards with ω
  change ‖⟪W (R.regressor ω), v⟫_ℝ * (R.outcome - R.mean ∘ R.regressor) ω‖ ≤
    ‖(E * ‖v‖) * (R.outcome - R.mean ∘ R.regressor) ω‖
  rw [norm_mul, norm_mul, Real.norm_eq_abs (⟪W (R.regressor ω), v⟫_ℝ)]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply (abs_real_inner_le_norm _ _).trans
  exact (mul_le_mul_of_nonneg_right (R.toSeriesDesign.norm_whitened_basis_le_envelope d _) (norm_nonneg v)).trans
    (le_abs_self _)

theorem series_functionalScore_variance_lower (d : ℕ) (a : Fin d → ℝ)
    (hQ : (seriesGram (P.map R.regressor) (R.basis d)).PosDef)
    {b : ℝ} (hb : 0 ≤ b)
    (hLower : ∀ᵐ x ∂(P.map R.regressor), ENNReal.ofReal b ≤
      errorSecondMoment P (R.outcome - R.mean ∘ R.regressor) R.regressor x) :
    b * ‖seriesWhitenedFunctional R d a‖^2 ≤ ∫ ω, (seriesFunctionalScore R d a ω)^2 ∂P := by
  let v := seriesWhitenedFunctional R d a
  let w := fun x => ⟪whitenedSeries (P.map R.regressor) (R.basis d) x, v⟫_ℝ
  have hw : Measurable w := measurable_whitened_inner R d v
  have hw₂ : MemLp w 2 (P.map R.regressor) := by
    change MemLp (fun x => v.ofLp ⬝ᵥ (whitenedSeries (P.map R.regressor) (R.basis d) x).ofLp)
      2 (P.map R.regressor)
    exact memLp_finsetSum _ (fun j _ => (series_whitened_memLp R d hQ j).const_mul _)
  simp_rw [series_functionalScore_whitened R d a hQ]
  rw [← series_inner_whitened_second_moment R d hQ v]
  exact series_weighted_second_moment_lower R.measurable_regressor R.measurable_error hw hw₂
    (series_whitened_inner_weight_memLp R d v) hb hLower

/-- Population standardization of the functional direction. -/
def seriesNormalizedDirection (d : ℕ) (a : Fin d → ℝ) : EuclideanSpace ℝ (Fin d) :=
  (Real.sqrt (∫ ω, (seriesFunctionalScore R d a ω)^2 ∂P))⁻¹ • seriesWhitenedFunctional R d a

theorem series_normalizedDirection_norm_le (d : ℕ) (a : Fin d → ℝ)
    (hQ : (seriesGram (P.map R.regressor) (R.basis d)).PosDef)
    {b : ℝ} (hb : 0 < b)
    (hLower : ∀ᵐ x ∂(P.map R.regressor), ENNReal.ofReal b ≤
      errorSecondMoment P (R.outcome - R.mean ∘ R.regressor) R.regressor x) :
    ‖seriesNormalizedDirection R d a‖ ≤ (Real.sqrt b)⁻¹ := by
  let V := ∫ ω, (seriesFunctionalScore R d a ω)^2 ∂P
  let v := seriesWhitenedFunctional R d a
  have hS : 0 < Real.sqrt b := Real.sqrt_pos.2 hb
  have hlow : b * ‖v‖^2 ≤ V := series_functionalScore_variance_lower R d a hQ hb.le hLower
  change ‖(Real.sqrt V)⁻¹ • v‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
  rcases (Real.sqrt_nonneg V).eq_or_lt with hV | hV
  · simp [← hV, hS.le]
  · have hs := Real.sqrt_le_sqrt hlow
    rw [Real.sqrt_mul hb.le, Real.sqrt_sq (norm_nonneg _)] at hs
    rw [← div_eq_inv_mul, div_le_iff₀ hV, ← div_eq_inv_mul, le_div_iff₀ hS]
    rwa [mul_comm]

omit [IsProbabilityMeasure P] in
theorem series_standardized_score (d : ℕ) (a : Fin d → ℝ)
    (hQ : (seriesGram (P.map R.regressor) (R.basis d)).PosDef) (ω : Ω) :
    ⟪whitenedSeries (P.map R.regressor) (R.basis d) (R.regressor ω),
      seriesNormalizedDirection R d a⟫_ℝ * (R.outcome - R.mean ∘ R.regressor) ω =
      seriesFunctionalScore R d a ω / Real.sqrt (∫ z, (seriesFunctionalScore R d a z)^2 ∂P) := by
  rw [seriesNormalizedDirection, real_inner_smul_right, series_functionalScore_whitened R d a hQ]
  simp only [Pi.sub_apply, Function.comp_apply, div_eq_inv_mul, mul_assoc]

/-- ECON Theorem 20.8. The normalized oracle score has a standard Gaussian limit
under the exact logarithmic leverage and conditional-tail assumptions. -/
theorem series_oracle_score_clt [IsProbabilityMeasure μ] (hA : Assumption20_1 (P.map R.regressor) k R.basis)
    (hN : R.normalityAssumptions)
    (a : ∀ n, Fin (k n) → ℝ) (ha : ∀ᶠ n in atTop, a n ≠ 0) :
    TendstoInDistribution (fun (n : ℕ) ξ => (Real.sqrt n)⁻¹ * ∑ i : Fin n,
      seriesFunctionalScore R (k n) (a n) (R.draw i ξ) /
        Real.sqrt (∫ ω, (seriesFunctionalScore R (k n) (a n) ω)^2 ∂P))
      atTop id (fun _ => μ) (gaussianReal 0 1) := by
  obtain ⟨b, hb, hLower⟩ := hN.positiveVariance
  let v (n : ℕ) := seriesNormalizedDirection R (k n) (a n)
  let w (n : ℕ) (x : S) := ⟪whitenedSeries (P.map R.regressor) (R.basis (k n)) x, v n⟫_ℝ
  let E (n : ℕ) := seriesEnvelope (P.map R.regressor) (R.basis (k n))
  let B := (Real.sqrt b)⁻¹
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hE (n : ℕ) : 0 ≤ E n := by
    obtain ⟨ω, _⟩ := nonempty_of_measure_ne_zero (μ := P) (s := (Set.univ : Set Ω)) (by simp)
    exact (norm_nonneg _).trans (R.toSeriesDesign.norm_whitened_basis_le_envelope (k n) (R.regressor ω))
  have hQ (n : ℕ) := hA.positiveGram (k n)
  have hV (n : ℕ) : ‖v n‖ ≤ B := series_normalizedDirection_norm_le R _ _ (hQ n) hb hLower
  have hw (n : ℕ) : Measurable (w n) := measurable_whitened_inner R _ _
  have hMom (n : ℕ) : MemLp (fun ω => w n (R.regressor ω) * (R.outcome - R.mean ∘ R.regressor) ω) 2 P :=
    series_whitened_inner_weight_memLp R _ _
  have hMean (n : ℕ) : (∫ ω, w n (R.regressor ω) * (R.outcome - R.mean ∘ R.regressor) ω ∂P) = 0 := by
    rw [(Hansen_METRICS.Ch02.theorem_2_3 R.measurable_regressor (hw n)
      (R.error_memLp.integrable one_le_two) ((hMom n).integrable one_le_two)).2]
    have h0 : (fun ω => w n (R.regressor ω) *
        P[R.outcome - R.mean ∘ R.regressor | MeasurableSpace.comap R.regressor ‹MeasurableSpace S›] ω)
        =ᵐ[P] fun _ => 0 :=
      R.condExp_error_ae_zero.mono (fun ω hω => by dsimp; rw [hω, Pi.zero_apply, mul_zero])
    rw [integral_congr_ae h0, integral_zero]
  have hBound : ∀ᶠ n in atTop, 0 ≤ B * E n ∧ ∀ x, |w n x| ≤ B * E n := by
    refine Eventually.of_forall fun n => ⟨mul_nonneg hB (hE n), fun x => ?_⟩
    rw [mul_comm B]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (R.toSeriesDesign.norm_whitened_basis_le_envelope (k n) x) (hV n) (norm_nonneg _) (hE n))
  have hRate : Tendsto (fun n => (B * E n) / Real.sqrt n) atTop (𝓝 0) := by
    have hs := (Real.continuous_sqrt.tendsto 0).comp (series_squaredEnvelope_div_tendsto hA)
    change Tendsto (fun n => Real.sqrt ((E n)^2 / (n : ℝ))) atTop (𝓝 (Real.sqrt 0)) at hs
    simp_rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (hE _), Real.sqrt_zero] at hs
    simpa only [mul_zero, ← mul_div_assoc] using hs.const_mul B
  have hSecond : ∀ᶠ n in atTop,
      (∫⁻ x, ENNReal.ofReal (w n x ^ 2) ∂P.map R.regressor) ≤ ENNReal.ofReal (B^2) := by
    refine Eventually.of_forall fun n => ?_
    have hw₂ : MemLp (w n) 2 (P.map R.regressor) := by
      change MemLp (fun x => (v n).ofLp ⬝ᵥ
        (whitenedSeries (P.map R.regressor) (R.basis (k n)) x).ofLp) 2 (P.map R.regressor)
      exact memLp_finsetSum _ (fun j _ => (series_whitened_memLp R _ (hQ n) j).const_mul _)
    have hEq : (∫ x, w n x ^ 2 ∂P.map R.regressor) = ‖v n‖^2 :=
      series_inner_whitened_second_moment R _ (hQ n) _
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((memLp_two_iff_integrable_sq (hw n).aestronglyMeasurable).1 hw₂)
      (ae_of_all _ fun _ => sq_nonneg _), hEq]
    gcongr
    exact hV n
  have hVar : Tendsto (fun n => ∫ ω, (w n (R.regressor ω) *
      (R.outcome - R.mean ∘ R.regressor) ω)^2 ∂P) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ha] with n hn
    change 1 = ∫ ω, (⟪_, seriesNormalizedDirection R (k n) (a n)⟫_ℝ * _) ^ 2 ∂P
    simp_rw [series_standardized_score R _ _ (hQ n), div_pow]
    rw [integral_div, Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _)), div_self]
    exact ne_of_gt ((mul_pos hb (sq_pos_of_pos (norm_pos_iff.2
      (series_whitenedFunctional_ne_zero R _ hn (hQ n))))).trans_le
      (series_functionalScore_variance_lower R _ _ (hQ n) hb.le hLower))
  have h := series_weighted_score_clt R.draw R.measurable_draw R.independent_draws R.population_law
    R.measurable_regressor R.measurable_error hN w hw (fun n => B * E n)
    hBound hRate (sq_nonneg B) hSecond hMom hMean hVar
  simpa only [w, v, series_standardized_score R _ _ (hQ _)] using h

end Regression

end Hansen_METRICS.Ch20

