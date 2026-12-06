import Hansen_METRICS.Ch20.SeriesFitNoise
import Hansen_METRICS.Ch20.SeriesScoreMoments
import Hansen_METRICS.Ch20.SeriesGramConcentration
import Hansen_METRICS.Ch20.SeriesPointwiseBias

/-! Finite identities and limiting readouts for linear series functionals. -/

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix Matrix.Norms.L2Operator InnerProductSpace ENNReal MatrixOrder

namespace Hansen_METRICS.Ch20

variable {Ω Ξ S : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace S]
  {P : Measure Ω} {μ : Measure Ξ} {k : ℕ → ℕ}
  (R : SeriesRegression Ω Ξ S P μ k)

/-- The whitened population approximation residual score, divided by the
square root of the sample size. -/
def seriesFitApproximationScore (n : ℕ) (ξ : Ξ) : EuclideanSpace ℝ (Fin (k n)) :=
  let r := seriesResidual (P.map R.regressor) (R.basis (k n)) R.mean
  (Real.sqrt n)⁻¹ • ∑ i : Fin n, r (R.regressor (R.draw i ξ)) • seriesWhitenedSampleRow R n i ξ

/-- The approximation-score contribution to the fitted scalar functional. -/
def seriesFitBias (n : ℕ) (v : EuclideanSpace ℝ (Fin (k n))) (ξ : Ξ) : ℝ :=
  let G := sampleWhitenedGram R.toSeriesDesign n ξ
  ⟪seriesFitApproximationScore R n ξ, Matrix.toEuclideanCLM (𝕜 := ℝ) G⁻¹ v⟫_ℝ

/-- The infeasible standardized structural score under the population Gram. -/
def seriesOracleStatistic (n : ℕ) (a : Fin (k n) → ℝ) (ξ : Ξ) : ℝ :=
  (Real.sqrt n)⁻¹ * ∑ i : Fin n, seriesFunctionalScore R (k n) a (R.draw i ξ) /
    Real.sqrt (∫ ω, (seriesFunctionalScore R (k n) a ω)^2 ∂P)

set_option maxHeartbeats 420000 in
/-- The fitted functional equals its oracle score plus structural and
approximation remainders whenever the whitened sample Gram is invertible. -/
theorem series_centeredStatistic_decomposition (n : ℕ) (hn : 0 < n) (ξ : Ξ)
    (a : Fin (k n) → ℝ) (hQ : (seriesGram (P.map R.regressor) (R.basis (k n))).PosDef)
    (hG : IsUnit (sampleWhitenedGram R.toSeriesDesign n ξ)) :
    seriesCenteredStatistic R n a ξ = seriesOracleStatistic R n a ξ +
      seriesFitNoise R n (seriesNormalizedDirection R (k n) a) ξ +
      seriesFitBias R n (seriesNormalizedDirection R (k n) a) ξ := by
  let G := sampleWhitenedGram R.toSeriesDesign n ξ
  let A := Matrix.toEuclideanCLM (𝕜 := ℝ) G⁻¹
  let D := Matrix.toEuclideanCLM (𝕜 := ℝ) (G⁻¹-1)
  let Q := seriesGram (P.map R.regressor) (R.basis (k n))
  let M := CFC.sqrt Q
  let b := seriesCoefficient (P.map R.regressor) (R.basis (k n)) R.mean
  let β := fittedSeriesCoefficient R n ξ
  let u := seriesWhitenedFunctional R (k n) a
  let V := ∫ ω, (seriesFunctionalScore R (k n) a ω)^2 ∂P
  let v := seriesNormalizedDirection R (k n) a
  let z i := seriesWhitenedSampleRow R n i ξ
  let e (i : Fin n) := (R.outcome - R.mean ∘ R.regressor) (R.draw i ξ)
  let r (i : Fin n) := seriesResidual (P.map R.regressor) (R.basis (k n)) R.mean (R.regressor (R.draw i ξ))
  let s := seriesAverageScore R n ξ
  have hMs := (series_population_gram_sqrt hQ).1
  have hM : Mᵀ = M := (series_population_gram_sqrt hQ).2.1
  have hMi := (Matrix.isUnit_iff_isUnit_det M).mp hMs.isUnit
  have hCoef : M *ᵥ (β - b) = G⁻¹ *ᵥ s.ofLp := series_whitened_fit_error R n ξ hQ hG
  have h₁ : a ⬝ᵥ (β - b) = ⟪A s, u⟫_ℝ := by
    change a ⬝ᵥ (β - b) = (M⁻¹ *ᵥ a) ⬝ᵥ (G⁻¹ *ᵥ s.ofLp)
    rw [← hCoef, ← Matrix.dotProduct_transpose_mulVec,
      hM, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hMi, Matrix.one_mulVec]
    exact dotProduct_comm _ _
  have h₁' : seriesCenteredStatistic R n a ξ = Real.sqrt n * ⟪A s, v⟫_ℝ := by
    change Real.sqrt ((n : ℝ)/V) * (a ⬝ᵥ (β-b)) = Real.sqrt n * ⟪A s, (Real.sqrt V)⁻¹ • u⟫_ℝ
    rw [h₁, Real.sqrt_div (Nat.cast_nonneg _), real_inner_smul_right]
    ring
  have hGt : (G⁻¹)ᵀ = G⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, series_sampleWhitenedGram_transpose R n ξ]
  have hSym : ⟪A s, v⟫_ℝ = ⟪s, A v⟫_ℝ := by
    change v.ofLp ⬝ᵥ (G⁻¹ *ᵥ s.ofLp) = (G⁻¹ *ᵥ v.ofLp) ⬝ᵥ s.ofLp
    rw [← Matrix.dotProduct_transpose_mulVec, hGt]
    exact dotProduct_comm _ _
  have hs : s = (n : ℝ)⁻¹ • ∑ i : Fin n, (e i + r i) • z i := by
    apply WithLp.ofLp_injective
    ext j
    have hResid (i : Fin n) : seriesRegressionResidual R n (R.draw i ξ) = e i + r i := by
      dsimp [e, r, seriesResidual, seriesRegressionResidual, Pi.sub_apply, Function.comp_apply]
      ring
    simp only [s, seriesAverageScore, WithLp.ofLp_toLp,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hResid]
    rw [show ((∑ i : Fin n, (e i + r i) • z i).ofLp) j =
        ∑ i : Fin n, ((e i + r i) • z i).ofLp j by
      change (WithLp.linearEquiv 2 ℝ (Fin (k n) → ℝ) (∑ i : Fin n, (e i + r i) • z i)) j = _
      rw [map_sum]
      simp only [Finset.sum_apply]
      rfl]
    change (n : ℝ)⁻¹ * (∑ i : Fin n, (z i).ofLp j * (e i + r i)) = _
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_comm (e _ + r _)]
  have hDirection : A v = v + D v := by
    dsimp only [A, D]
    rw [map_sub, map_one, sub_apply, one_apply_eq_self, add_sub_cancel]
  have hScale : Real.sqrt n * (n : ℝ)⁻¹ = (Real.sqrt n)⁻¹ := by
    have hpos : 0 < (n : ℝ) := by exact_mod_cast hn
    have hss := Real.sq_sqrt hpos.le
    field_simp [hpos.ne', (Real.sqrt_pos.2 hpos).ne']
    nlinarith only [hss]
  have hOracle : seriesOracleStatistic R n a ξ = (Real.sqrt n)⁻¹ *
      ∑ i : Fin n, ⟪z i,v⟫_ℝ * e i := by
    unfold seriesOracleStatistic
    congr 1
    exact Finset.sum_congr rfl (fun i _ => (series_standardized_score R _ _ hQ (R.draw i ξ)).symm)
  rw [h₁', hSym, hs, real_inner_smul_left, ← mul_assoc, hScale, sum_inner, hOracle]
  change _ = _ + ((Real.sqrt n)⁻¹ * ∑ i : Fin n, ⟪z i,D v⟫_ℝ * e i) +
    ⟪(Real.sqrt n)⁻¹ • ∑ i : Fin n, r i • z i, A v⟫_ℝ
  rw [real_inner_smul_left, sum_inner, ← mul_add, ← mul_add, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [real_inner_smul_left]
  simp only [hDirection, inner_add_right]
  ring

set_option maxHeartbeats 650000 in
/-- ECON Theorem 20.8. The squared mean of the normalized approximation
score is bounded by the square of the leverage-bias product. -/
theorem series_fitApproximationScore_secondMoment [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    (n : ℕ) (hQ : (seriesGram (P.map R.regressor) (R.basis (k n))).PosDef) :
    MemLp (fun ξ => ‖seriesFitApproximationScore R n ξ‖) 2 μ ∧
    (∫ ξ, ‖seriesFitApproximationScore R n ξ‖^2 ∂μ) ≤
      (seriesEnvelope (P.map R.regressor) (R.basis (k n)) *
        seriesL2Error (P.map R.regressor) (R.basis (k n)) R.mean)^2 := by
  let Q := P.map R.regressor
  let X := R.basis (k n)
  let z := whitenedSeries Q X
  let ζ := seriesEnvelope Q X
  let ρ := seriesResidual Q X R.mean
  let e := ρ ∘ R.regressor
  let Z := seriesWhitenedSampleRow R n
  let F (ξ : Ξ) : EuclideanSpace ℝ (Fin (k n)) := WithLp.toLp 2 (fun j =>
    (n : ℝ)⁻¹ * ∑ i : Fin n, (Z i ξ).ofLp j * e (R.draw i ξ))
  have hm : Measurable ρ := by
    apply R.measurable_mean.sub
    exact Finset.measurable_sum _ fun j _ =>
      ((measurable_pi_apply j).comp (R.measurable_basis (k n))).mul_const _
  have he : Measurable e := hm.comp R.measurable_regressor
  have hρ₂ := series_residual_memLp R n hQ
  have he₂ : MemLp e 2 P := hρ₂.comp_measurePreserving ⟨R.measurable_regressor, rfl⟩
  have hz := R.toSeriesDesign.measurable_whitened_basis (k n)
  have hMean (j : Fin (k n)) :
      (∫ ω, (z (R.regressor ω)).ofLp j * e ω ∂P) = 0 := by
    have hMeas : Measurable (fun x => (z x).ofLp j * ρ x) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin (k n) => ℝ) j).measurable.comp hz).mul hm
    change (∫ ω, (z (R.regressor ω)).ofLp j * ρ (R.regressor ω) ∂P) = 0
    rw [← integral_map R.measurable_regressor.aemeasurable hMeas.aestronglyMeasurable]
    exact series_whitened_residual_orthogonal R n hQ j
  obtain ⟨hPopInt, hFinInt, hSecond⟩ :=
    series_averageWhitenedScore_secondMoment R.toSeriesDesign n e he he₂ hMean
  change Integrable (fun ξ => ‖F ξ‖^2) μ at hFinInt
  change (∫ ξ, ‖F ξ‖^2 ∂μ) = (n : ℝ)⁻¹ * ∫ ω, ‖z (R.regressor ω)‖^2 * (e ω)^2 ∂P at hSecond
  have hScale : Real.sqrt n * (n : ℝ)⁻¹ = (Real.sqrt n)⁻¹ := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hpos : 0 < (n : ℝ) := by exact_mod_cast hn
    have hss := Real.sq_sqrt hpos.le
    field_simp [hpos.ne', (Real.sqrt_pos.2 hpos).ne']
    nlinarith only [hss]
  have hScaleF (ξ : Ξ) : seriesFitApproximationScore R n ξ = Real.sqrt n • F ξ := by
    apply WithLp.ofLp_injective
    ext j
    change ((Real.sqrt n)⁻¹ • ∑ i : Fin n, e (R.draw i ξ) • Z i ξ).ofLp j =
      (Real.sqrt n • WithLp.toLp 2 (fun j => (n : ℝ)⁻¹ *
        ∑ i : Fin n, (Z i ξ).ofLp j * e (R.draw i ξ))).ofLp j
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc, hScale]
    congr 1
    change (WithLp.linearEquiv 2 ℝ (Fin (k n) → ℝ) (∑ i : Fin n, e (R.draw i ξ) • Z i ξ)) j = _
    rw [map_sum]
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  have hNormEq (ξ : Ξ) : ‖seriesFitApproximationScore R n ξ‖^2 = (n : ℝ) * ‖F ξ‖^2 := by
    rw [hScaleF, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hZ (i : Fin n) : Measurable (Z i) :=
    (measurable_seriesWhitenedSampleRow R n i).mono (series_designSigma_le R n) le_rfl
  have hMeas : Measurable (seriesFitApproximationScore R n) := by
    unfold seriesFitApproximationScore
    exact (Finset.measurable_sum _ fun (i : Fin n) _ => (he.comp (R.measurable_draw i)).smul (hZ i)).const_smul (Real.sqrt (n : ℝ))⁻¹
  have hMem : MemLp (fun ξ => ‖seriesFitApproximationScore R n ξ‖) 2 μ := by
    apply (memLp_two_iff_integrable_sq hMeas.norm.aestronglyMeasurable).2
    simp_rw [hNormEq]
    exact hFinInt.const_mul _
  refine ⟨hMem, ?_⟩
  have hUpper (x : S) : ‖z x‖^2 * (ρ x)^2 ≤ ζ^2 * (ρ x)^2 :=
    mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (R.toSeriesDesign.norm_whitened_basis_le_envelope (k n) x) 2)
      (sq_nonneg _)
  have hIntρ : Integrable (fun x => (ρ x)^2) Q :=
    (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).1 hρ₂
  have hMeasZ : Measurable (fun x => ‖z x‖^2 * (ρ x)^2) :=
    (hz.norm.pow_const 2).mul (hm.pow_const 2)
  have hp : Integrable (fun x => ‖z x‖^2 * (ρ x)^2) Q :=
    (integrable_map_measure hMeasZ.aestronglyMeasurable R.measurable_regressor.aemeasurable).2 hPopInt
  have hBound : (∫ ω, ‖z (R.regressor ω)‖^2 * (e ω)^2 ∂P) ≤
      (ζ * seriesL2Error Q X R.mean)^2 := by
    change (∫ ω, ‖z (R.regressor ω)‖^2 * (ρ (R.regressor ω))^2 ∂P) ≤ _
    rw [← integral_map R.measurable_regressor.aemeasurable hMeasZ.aestronglyMeasurable, mul_pow]
    refine (integral_mono hp (hIntρ.const_mul (ζ^2)) hUpper).trans_eq ?_
    rw [integral_const_mul]
    congr 1
    exact (Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))).symm
  simp_rw [hNormEq]
  rw [integral_const_mul, hSecond, ← mul_assoc]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, inv_zero, mul_zero, zero_mul]
    positivity
  have hpos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [mul_inv_cancel₀ hpos, one_mul]
  exact hBound

private theorem series_fitApproximationScore_tendsto [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    (hA : Assumption20_1 (P.map R.regressor) k R.basis) (hN : R.normalityAssumptions) :
    TendstoInMeasure μ (fun n ξ => ‖seriesFitApproximationScore R n ξ‖)
      atTop (fun _ => (0 : ℝ)) := by
  have h (n : ℕ) := series_fitApproximationScore_secondMoment R n (hA.positiveGram (k n))
  apply Hansen_METRICS.Ch12.bekker_tendstoInMeasure_of_sq (fun n => (h n).1)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _ _
    (fun n => (h n).2)
  · simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using hN.leverageBias.pow 2
  · exact fun _ => integral_nonneg (fun _ => sq_nonneg _)

set_option maxHeartbeats 500000 in
private theorem series_fitBias_tendsto [IsProbabilityMeasure μ]
    (hDim : Tendsto k atTop atTop)
    (v : ∀ n, EuclideanSpace ℝ (Fin (k n))) {B : ℝ} (hB : 0 < B)
    (hv : ∀ n, ‖v n‖ ≤ B)
    (hGram : TendstoInMeasure μ (fun n ξ => ‖sampleWhitenedGram R.toSeriesDesign n ξ - 1‖)
      atTop (fun _ => (0 : ℝ)))
    (hApprox : TendstoInMeasure μ (fun n ξ => ‖seriesFitApproximationScore R n ξ‖)
      atTop (fun _ => (0 : ℝ))) :
    TendstoInMeasure μ (fun n => seriesFitBias R n (v n)) atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  let G (n : ℕ) := sampleWhitenedGram R.toSeriesDesign n
  let bad (n : ℕ) := {ξ | (1/2 : ℝ) ≤ ‖G n ξ - 1‖}
  let large (n : ℕ) := {ξ | ε/(2*B) ≤ ‖seriesFitApproximationScore R n ξ‖}
  have hbad : Tendsto (fun n => μ.real (bad n)) atTop (𝓝 0) := by
    simpa only [bad, G, sub_zero, Real.norm_of_nonneg (norm_nonneg _)] using
      (tendstoInMeasure_iff_measureReal_norm.mp hGram _ (by norm_num : (0 : ℝ) < 1/2))
  have hlarge : Tendsto (fun n => μ.real (large n)) atTop (𝓝 0) := by
    simpa only [large, sub_zero, Real.norm_of_nonneg (norm_nonneg _)] using
      (tendstoInMeasure_iff_measureReal_norm.mp hApprox _ (by positivity : 0 < ε/(2*B)))
  have hdom : Tendsto (fun n => μ.real (bad n) + μ.real (large n)) atTop (𝓝 0) := by
    simpa using hbad.add hlarge
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
  · exact Eventually.of_forall fun _ => measureReal_nonneg
  · filter_upwards [hDim.eventually (eventually_gt_atTop 0)] with n hn
    let : Nonempty (Fin (k n)) := Fin.pos_iff_nonempty.mp hn
    refine (measureReal_mono ?_).trans (measureReal_union_le (bad n) (large n))
    intro ξ hξ
    by_cases hbadξ : ξ ∈ bad n
    · exact Or.inl hbadξ
    right
    change ¬ (1/2 : ℝ) ≤ ‖G n ξ - 1‖ at hbadξ
    change ε ≤ ‖seriesFitBias R n (v n) ξ - 0‖ at hξ
    rw [sub_zero, Real.norm_eq_abs] at hξ
    have hinv := (series_inverse_perturbation (G n ξ) (le_of_lt (lt_of_not_ge hbadξ))).2
    have hInv : ‖(G n ξ)⁻¹‖ ≤ 2 := by
      have hh := norm_add_le ((G n ξ)⁻¹ - 1) (1 : Matrix (Fin (k n)) (Fin (k n)) ℝ)
      rw [sub_add_cancel, norm_one] at hh
      linarith
    let A := Matrix.toEuclideanCLM (𝕜 := ℝ) (G n ξ)⁻¹
    have hAv : ‖A (v n)‖ ≤ 2 * B := (A.le_opNorm _).trans
      (mul_le_mul hInv (hv n) (norm_nonneg _) (by norm_num))
    have hw : |seriesFitBias R n (v n) ξ| ≤ ‖seriesFitApproximationScore R n ξ‖ * (2*B) :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hAv (norm_nonneg _))
    exact (div_le_iff₀ (show 0 < 2*B by positivity)).2 (hξ.trans hw)

set_option maxHeartbeats 520000 in
private theorem series_centered_minus_oracle_tendsto [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    (hA : Assumption20_1 (P.map R.regressor) k R.basis)
    (hN : R.normalityAssumptions) (a : ∀ n, Fin (k n) → ℝ)
    (hApprox : TendstoInMeasure μ (fun n ξ => ‖seriesFitApproximationScore R n ξ‖)
      atTop (fun _ => (0 : ℝ))) :
    TendstoInMeasure μ (fun n ξ => seriesCenteredStatistic R n (a n) ξ -
      seriesOracleStatistic R n (a n) ξ) atTop (fun _ => 0) := by
  let G (n : ℕ) := sampleWhitenedGram R.toSeriesDesign n
  have hGram := theorem_20_4 R.toSeriesDesign hA
  have hk : ∀ᶠ n in atTop, 0 < k n := hA.dimension.eventually (eventually_gt_atTop 0)
  obtain ⟨b, hb, hLower⟩ := hN.positiveVariance
  let v (n : ℕ) := seriesNormalizedDirection R (k n) (a n)
  let B := (Real.sqrt b)⁻¹
  have hB : 0 < B := inv_pos.2 (Real.sqrt_pos.2 hb)
  have hv (n : ℕ) : ‖v n‖ ≤ B :=
    series_normalizedDirection_norm_le R _ _ (hA.positiveGram _) hb hLower
  have hNoise := series_fitNoise_tendsto R hA hN v hv hGram
  have hBias := series_fitBias_tendsto R hA.dimension v hB hv hGram hApprox
  have hUnit := (series_inverse_limits μ k G hk hGram).1
  have hBad : Tendsto (fun n => μ.real {ξ | ¬IsUnit (G n ξ)}) atTop (𝓝 0) := by
    simpa only [Function.comp_def, measureReal_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hUnit
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  have hh : 0 < ε/2 := by positivity
  let E (n : ℕ) := {ξ | ε/2 ≤ |seriesFitNoise R n (v n) ξ|}
  let F (n : ℕ) := {ξ | ε/2 ≤ |seriesFitBias R n (v n) ξ|}
  have hE : Tendsto (fun n => μ.real (E n)) atTop (𝓝 0) := by
    simpa only [E, sub_zero, Real.norm_eq_abs] using
      (tendstoInMeasure_iff_measureReal_norm.mp hNoise _ hh)
  have hF : Tendsto (fun n => μ.real (F n)) atTop (𝓝 0) := by
    simpa only [F, sub_zero, Real.norm_eq_abs] using
      (tendstoInMeasure_iff_measureReal_norm.mp hBias _ hh)
  have hDom : Tendsto (fun n => μ.real {ξ | ¬IsUnit (G n ξ)} + (μ.real (E n) + μ.real (F n)))
      atTop (𝓝 0) := by simpa using hBad.add (hE.add hF)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hDom
  · exact Eventually.of_forall fun _ => measureReal_nonneg
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hSub : {ξ | ε ≤ ‖(seriesCenteredStatistic R n (a n) ξ -
        seriesOracleStatistic R n (a n) ξ) - 0‖} ⊆ {ξ | ¬IsUnit (G n ξ)} ∪ (E n ∪ F n) := by
      intro ξ hξ
      by_cases hs : IsUnit (G n ξ)
      · right
        by_contra! hEF
        have hNoiseξ : |seriesFitNoise R n (v n) ξ| < ε/2 :=
          lt_of_not_ge (show ξ ∉ E n from fun h => hEF (Or.inl h))
        have hBiasξ : |seriesFitBias R n (v n) ξ| < ε/2 :=
          lt_of_not_ge (show ξ ∉ F n from fun h => hEF (Or.inr h))
        change ε ≤ ‖(seriesCenteredStatistic R n (a n) ξ -
          seriesOracleStatistic R n (a n) ξ) - 0‖ at hξ
        rw [series_centeredStatistic_decomposition R n hn ξ _ (hA.positiveGram _) hs, sub_zero,
          Real.norm_eq_abs, add_assoc, add_sub_cancel_left] at hξ
        have habs := abs_add_le (seriesFitNoise R n (v n) ξ) (seriesFitBias R n (v n) ξ)
        linarith only [hξ, habs, hNoiseξ, hBiasξ]
      · exact Or.inl hs
    exact (measureReal_mono hSub).trans ((measureReal_union_le _ _).trans
      (add_le_add_right (measureReal_union_le _ _) _))

section Normality

variable [IsProbabilityMeasure P] [IsProbabilityMeasure μ]

private theorem series_centered_normality
    (hA : Assumption20_1 (P.map R.regressor) k R.basis) (hN : R.normalityAssumptions)
    (a : ∀ n, Fin (k n) → ℝ) (ha : ∀ᶠ n in atTop, a n ≠ 0) :
    TendstoInDistribution (fun n => seriesCenteredStatistic R n (a n))
      atTop id (fun _ => μ) (gaussianReal 0 1) := by
  let F (n : ℕ) := seriesCenteredStatistic R n (a n)
  have hU : TendstoInDistribution (fun n => seriesOracleStatistic R n (a n))
    atTop id (fun _ => μ) (gaussianReal 0 1) := series_oracle_score_clt R hA hN a ha
  have hD := series_centered_minus_oracle_tendsto R hA hN a (series_fitApproximationScore_tendsto R hA hN)
  refine tendstoInDistribution_of_tendstoInMeasure_sub F id hU hD (fun n => ?_)
  apply Measurable.aemeasurable
  dsimp [F, seriesCenteredStatistic, dotProduct]
  refine (Finset.measurable_sum _ fun j _ => ?_).const_mul _
  exact (((measurable_pi_apply j).comp (measurable_fittedSeriesCoefficient R n)).sub_const _).const_mul _

/-- ECON Theorem 20.8. A linear functional of the fitted series is
asymptotically standard normal after adding back its population sieve bias
and normalizing by the score variance. -/
theorem theorem_20_8 (hA : Assumption20_1 (P.map R.regressor) k R.basis)
    (hN : R.normalityAssumptions) (M : Submodule ℝ (S → ℝ)) (a : M →ₗ[ℝ] ℝ)
    (_hm : R.mean ∈ M) (hX : ∀ n (j : Fin (k n)), (fun x => R.basis (k n) x j) ∈ M)
    (ha : ∀ᶠ n in atTop, (fun j => a ⟨fun x => R.basis (k n) x j, hX n j⟩) ≠ 0) :
    TendstoInDistribution
      (fun n => seriesCenteredStatistic R n (fun j => a ⟨fun x => R.basis (k n) x j, hX n j⟩))
      atTop id (fun _ => μ) (gaussianReal 0 1) :=
  series_centered_normality R hA hN (fun n j => a ⟨fun x => R.basis (k n) x j, hX n j⟩) ha

/-- ECON Theorem 20.9. The bias-corrected pointwise series estimator is
asymptotically standard normal under the functional theorem's conditions. -/
theorem theorem_20_9 (hA : Assumption20_1 (P.map R.regressor) k R.basis)
    (hN : R.normalityAssumptions) (x : S) (hx : ∀ᶠ n in atTop, R.basis (k n) x ≠ 0) :
    TendstoInDistribution (fun n => seriesCenteredStatistic R n (R.basis (k n) x))
      atTop id (fun _ => μ) (gaussianReal 0 1) :=
  series_centered_normality R hA hN (fun n => R.basis (k n) x) hx

/-- ECON Theorem 20.10. Undersmoothing removes the pointwise bias correction
when leverage at the evaluation point is at least one. -/
theorem theorem_20_10 (hA : Assumption20_1 (P.map R.regressor) k R.basis)
    (hN : R.normalityAssumptions) (x : S)
    (hx : ∀ᶠ n in atTop, 1 ≤ ‖whitenedSeries (P.map R.regressor) (R.basis (k n)) x‖)
    (hδ : Tendsto (fun (n : ℕ) =>
      (n : ℝ≥0∞) * (seriesUniformError (R.basis (k n)) R.mean)^2) atTop (𝓝 0)) :
    TendstoInDistribution (fun n => seriesPointwiseStatistic R n x)
      atTop id (fun _ => μ) (gaussianReal 0 1) :=
  series_pointwise_normality_of_centered R hA hN x hx hδ (theorem_20_9 R hA hN x
    (hx.mono (fun _ hn => series_basis_ne_zero_of_one_le_leverage R _ x hn)))

end Normality

end Hansen_METRICS.Ch20

