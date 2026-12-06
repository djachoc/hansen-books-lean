import Hansen_METRICS.Ch20.SeriesFunctionalNormality
import Hansen_METRICS.Ch20.SeriesRiskBounds

/-! Bounds uniform in the evaluation direction of the series estimator. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace ENNReal Topology

namespace Hansen_METRICS.Ch20

variable {Ω Ξ S : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace S]
  {P : Measure Ω} {μ : Measure Ξ} {k : ℕ → ℕ}
  (R : SeriesRegression Ω Ξ S P μ k)

/-- The vector structural score under the population normalization. -/
def seriesOracleVector (n : ℕ) (ξ : Ξ) : EuclideanSpace ℝ (Fin (k n)) :=
  (Real.sqrt n)⁻¹ • ∑ i : Fin n,
    (R.outcome - R.mean ∘ R.regressor) (R.draw i ξ) • seriesWhitenedSampleRow R n i ξ

private theorem series_oracle_add_approximation (n : ℕ) (hn : 0 < n) (ξ : Ξ) :
    seriesOracleVector R n ξ + seriesFitApproximationScore R n ξ =
      Real.sqrt n • seriesAverageScore R n ξ := by
  let x i := seriesWhitenedSampleRow R n i ξ
  let e (i : Fin n) := (R.outcome - R.mean ∘ R.regressor) (R.draw i ξ)
  let r (i : Fin n) := seriesResidual (P.map R.regressor) (R.basis (k n)) R.mean
    (R.regressor (R.draw i ξ))
  have hScale : Real.sqrt n * (n : ℝ)⁻¹ = (Real.sqrt n)⁻¹ := by
    have hpos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hss := Real.sq_sqrt hpos.le
    field_simp [hpos.ne', (Real.sqrt_pos.2 hpos).ne']
    nlinarith only [hss]
  have hResid (i : Fin n) : seriesRegressionResidual R n (R.draw i ξ) = e i + r i := by
    dsimp [e, r, seriesResidual, seriesRegressionResidual, Pi.sub_apply, Function.comp_apply]
    ring
  change (Real.sqrt n)⁻¹ • (∑ i : Fin n, e i • x i) +
    (Real.sqrt n)⁻¹ • (∑ i : Fin n, r i • x i) = _
  rw [← smul_add, ← Finset.sum_add_distrib]
  apply PiLp.ext
  intro j
  simp only [seriesAverageScore, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    ← mul_assoc, hScale, hResid, ← add_smul]
  congr 1
  rw [show ((∑ i : Fin n, (e i + r i) • x i).ofLp) j =
      ∑ i : Fin n, ((e i + r i) • x i).ofLp j by
    exact map_sum (EuclideanSpace.proj (𝕜 := ℝ) j) _ _]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_comm (e _ + r _)]
  rfl

private theorem series_oracleVector_inner (n : ℕ) (ξ : Ξ)
    (v : EuclideanSpace ℝ (Fin (k n))) :
    ⟪seriesOracleVector R n ξ, v⟫_ℝ = (Real.sqrt n)⁻¹ *
      ∑ i : Fin n, ⟪seriesWhitenedSampleRow R n i ξ, v⟫_ℝ *
        (R.outcome - R.mean ∘ R.regressor) (R.draw i ξ) := by
  simp only [seriesOracleVector, real_inner_smul_left, sum_inner]
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- The oracle scalar statistic is the vector score read in the
variance-normalized evaluation direction. -/
theorem series_oracleStatistic_eq_inner (n : ℕ) (ξ : Ξ) (a : Fin (k n) → ℝ)
    (hQ : (seriesGram (P.map R.regressor) (R.basis (k n))).PosDef) :
    seriesOracleStatistic R n a ξ =
      ⟪seriesOracleVector R n ξ, seriesNormalizedDirection R (k n) a⟫_ℝ := by
  rw [series_oracleVector_inner, seriesOracleStatistic]
  congr 1
  exact Finset.sum_congr rfl fun i _ =>
    (series_standardized_score R _ _ hQ (R.draw i ξ)).symm

set_option maxHeartbeats 650000 in
/-- A bound for the fitted-minus-oracle process with a right-hand side
independent of the chosen evaluation direction. It includes both the
Gram perturbation of the structural score and the fitted sieve residual. -/
theorem series_centered_oracle_uniform_bound
    (n : ℕ) (hn : 0 < n) (hk : 0 < k n) (ξ : Ξ) (a : Fin (k n) → ℝ)
    (hQ : (seriesGram (P.map R.regressor) (R.basis (k n))).PosDef)
    (hG : ‖sampleWhitenedGram R.toSeriesDesign n ξ - 1‖ ≤ 1 / 2)
    {B : ℝ} (hB : ‖seriesNormalizedDirection R (k n) a‖ ≤ B) :
    |seriesCenteredStatistic R n a ξ - seriesOracleStatistic R n a ξ| ≤
      2 * B * (‖sampleWhitenedGram R.toSeriesDesign n ξ - 1‖ * ‖seriesOracleVector R n ξ‖ +
        ‖seriesFitApproximationScore R n ξ‖) := by
  let : Nonempty (Fin (k n)) := Fin.pos_iff_nonempty.mp hk
  let G := sampleWhitenedGram R.toSeriesDesign n ξ
  let v := seriesNormalizedDirection R (k n) a
  let D := Matrix.toEuclideanCLM (𝕜 := ℝ) (G⁻¹ - 1)
  let A := Matrix.toEuclideanCLM (𝕜 := ℝ) G⁻¹
  have hPerturb : IsUnit G ∧ ‖G⁻¹ - 1‖ ≤ 2 * ‖G - 1‖ := series_inverse_perturbation G hG
  have hInv : ‖G⁻¹‖ ≤ 2 := by
    have ht := norm_add_le (G⁻¹ - 1) (1 : Matrix (Fin (k n)) (Fin (k n)) ℝ)
    rw [sub_add_cancel, norm_one] at ht
    linarith only [ht, hPerturb.2, hG]
  have hD : ‖D v‖ ≤ (2 * ‖G - 1‖) * B := by
    exact (D.le_opNorm v).trans (mul_le_mul hPerturb.2 hB (norm_nonneg _) (by positivity))
  have hA : ‖A v‖ ≤ 2 * B :=
    (A.le_opNorm v).trans (mul_le_mul hInv hB (norm_nonneg _) (by norm_num))
  have hs : |seriesFitNoise R n v ξ| ≤ ‖seriesOracleVector R n ξ‖ * ((2 * ‖G - 1‖) * B) := by
    change |(Real.sqrt n)⁻¹ * ∑ i : Fin n, ⟪seriesWhitenedSampleRow R n i ξ, D v⟫_ℝ *
      (R.outcome - R.mean ∘ R.regressor) (R.draw i ξ)| ≤ _
    rw [← series_oracleVector_inner]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hD (norm_nonneg _))
  have hr : |seriesFitBias R n v ξ| ≤ ‖seriesFitApproximationScore R n ξ‖ * (2 * B) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hA (norm_nonneg _))
  rw [series_centeredStatistic_decomposition R n hn ξ a hQ hPerturb.1, add_assoc, add_sub_cancel_left]
  exact (abs_add_le _ _).trans ((add_le_add hs hr).trans_eq (by ring))

/-- The population pointwise bias adds explicitly to the bound for the
centered process used in the Gaussian approximation. -/
theorem series_pointwise_oracle_uniform_bound
    (n : ℕ) (hn : 0 < n) (hk : 0 < k n) (ξ : Ξ) (x : S)
    (hQ : (seriesGram (P.map R.regressor) (R.basis (k n))).PosDef)
    (hG : ‖sampleWhitenedGram R.toSeriesDesign n ξ - 1‖ ≤ 1 / 2)
    {B : ℝ} (hB : ‖seriesNormalizedDirection R (k n) (R.basis (k n) x)‖ ≤ B) :
    let a := R.basis (k n) x
    let V := ∫ ω, (seriesFunctionalScore R (k n) a ω)^2 ∂P
    |seriesPointwiseStatistic R n x ξ - seriesOracleStatistic R n a ξ| ≤
      2 * B * (‖sampleWhitenedGram R.toSeriesDesign n ξ - 1‖ * ‖seriesOracleVector R n ξ‖ +
        ‖seriesFitApproximationScore R n ξ‖) +
      Real.sqrt ((n : ℝ) / V) * |seriesResidual (P.map R.regressor) (R.basis (k n)) R.mean x| := by
  intro a V
  have hEq : seriesPointwiseStatistic R n x ξ - seriesOracleStatistic R n a ξ =
      (seriesCenteredStatistic R n a ξ - seriesOracleStatistic R n a ξ) -
      Real.sqrt ((n : ℝ) / V) * seriesResidual (P.map R.regressor) (R.basis (k n)) R.mean x := by
    simp only [seriesPointwiseStatistic, seriesCenteredStatistic, seriesResidual,
      Pi.sub_apply, seriesPredictor, dotProduct, mul_sub, Finset.sum_sub_distrib, a, V]
    ring
  rw [hEq]
  have ht (u v : ℝ) : |u - v| ≤ |u| + |v| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le u (-v)
  refine (ht _ _).trans (add_le_add
    (series_centered_oracle_uniform_bound R n hn hk ξ a hQ hG hB) ?_)
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]

section Probability

variable [IsProbabilityMeasure P] [IsProbabilityMeasure μ]

/-- The sieve residual part of the uniform remainder vanishes at the
logarithmic scaling used for the Gaussian approximation. -/
theorem series_log_scaled_approximation_tendsto
    (hA : Assumption20_1 (P.map R.regressor) k R.basis)
    (hResidual : Tendsto (fun n =>
      seriesEnvelope (P.map R.regressor) (R.basis (k n)) *
        seriesL2Error (P.map R.regressor) (R.basis (k n)) R.mean *
        Real.sqrt (Real.log (k n : ℝ))) atTop (𝓝 0)) :
    TendstoInMeasure μ (fun n ξ =>
      Real.sqrt (Real.log (k n : ℝ)) * ‖seriesFitApproximationScore R n ξ‖)
      atTop 0 := by
  let L (n : ℕ) := Real.sqrt (Real.log (k n : ℝ))
  have h (n : ℕ) := series_fitApproximationScore_secondMoment R n (hA.positiveGram (k n))
  have hRate : Tendsto (fun n =>
      (seriesEnvelope (P.map R.regressor) (R.basis (k n)) *
        seriesL2Error (P.map R.regressor) (R.basis (k n)) R.mean * L n)^2)
      atTop (𝓝 0) := by
    simpa only [L, zero_pow (by decide : (2 : ℕ) ≠ 0)] using hResidual.pow 2
  apply Hansen_METRICS.Ch12.bekker_tendstoInMeasure_of_sq (fun n => (h n).1.const_mul (L n))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hRate
    (fun _ => integral_nonneg fun _ => sq_nonneg _) ?_
  intro n
  simp_rw [mul_pow, integral_const_mul]
  rw [mul_comm (L n ^ 2)]
  exact mul_le_mul_of_nonneg_right (by simpa only [mul_pow] using (h n).2) (sq_nonneg _)

/-- The available Gram concentration bound implies the larger normalized
Gram rate needed in a uniform, rather than fixed-direction, linearization. -/
theorem series_log_scaled_gram_tendsto
    (hA : Assumption20_1 (P.map R.regressor) k R.basis)
    (hCoupling : Tendsto (fun n =>
      (seriesEnvelope (P.map R.regressor) (R.basis (k n)))^2 *
        (k n : ℝ)^4 * (Real.log (k n : ℝ))^3 / n) atTop (𝓝 0)) :
    TendstoInMeasure μ (fun n ξ => Real.sqrt ((k n : ℝ) * Real.log (k n : ℝ)) *
      ‖sampleWhitenedGram R.toSeriesDesign n ξ - 1‖) atTop 0 := by
  let V (n : ℕ) (ξ : Ξ) := ‖sampleWhitenedGram R.toSeriesDesign n ξ - 1‖
  let L (n : ℕ) := Real.log (k n : ℝ)
  let Z (n : ℕ) := seriesEnvelope (P.map R.regressor) (R.basis (k n))
  let q (n : ℕ) := (Z n)^2 * L n / n
  let W (n : ℕ) := Real.sqrt ((k n : ℝ) * L n)
  let f (n : ℕ) (ξ : Ξ) := W n * V n ξ
  have hq : Tendsto q atTop (𝓝 0) := hA.leverageRate
  obtain ⟨K, hK⟩ := exists_nat_ge (Real.exp 1)
  have hL : ∀ᶠ n in atTop, 1 ≤ L n ∧ 1 ≤ (k n : ℝ) := by
    filter_upwards [hA.dimension.eventually (eventually_ge_atTop K)] with n hn
    have hN : Real.exp 1 ≤ (k n : ℝ) := hK.trans (by exact_mod_cast hn)
    exact ⟨(Real.le_log_iff_exp_le ((Real.exp_pos 1).trans_le hN)).2 hN,
      (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hN⟩
  have hTinySq : Tendsto (fun n => (W n * Real.sqrt (q n))^2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hCoupling
      (Eventually.of_forall fun _ => sq_nonneg _) ?_
    filter_upwards [hL] with n hn
    have hKn : 0 ≤ (k n : ℝ) := Nat.cast_nonneg _
    have hqn : 0 ≤ q n := div_nonneg (mul_nonneg (sq_nonneg _) (by linarith [hn.1]))
      (Nat.cast_nonneg _)
    rw [mul_pow, Real.sq_sqrt hqn, show (W n)^2 = (k n : ℝ) * L n from
      Real.sq_sqrt (mul_nonneg hKn (by linarith [hn.1]))]
    change (k n : ℝ) * L n * ((Z n)^2 * L n / n) ≤ (Z n)^2 * (k n : ℝ)^4 * (L n)^3 / n
    rw [show (k n : ℝ) * L n * ((Z n)^2 * L n / n) =
      ((Z n)^2 * (k n : ℝ) * (L n)^2) / n by ring]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have hKpow : (k n : ℝ) ≤ (k n : ℝ)^4 := by
      conv_lhs => rw [← pow_one (k n : ℝ)]
      exact pow_le_pow_right₀ hn.2 (by decide)
    have hLpow : (L n)^2 ≤ (L n)^3 := pow_le_pow_right₀ hn.1 (by decide)
    gcongr
  have hTiny : Tendsto (fun n => W n * Real.sqrt (q n)) atTop (𝓝 0) := by
    have heq (n : ℕ) : Real.sqrt ((W n * Real.sqrt (q n))^2) = W n * Real.sqrt (q n) :=
      Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    simpa only [Function.comp_def, Real.sqrt_zero, heq] using
      (Real.continuous_sqrt.tendsto 0).comp hTinySq
  obtain ⟨C, hC₀, hC⟩ := series_gram_expected_error_bound R.toSeriesDesign hA
  have hExpected : ∀ᶠ n in atTop, Integrable (f n) μ ∧
      (∫ ξ, f n ξ ∂μ) ≤ (2*C) * (W n * Real.sqrt (q n)) := by
    filter_upwards [hC, hL, hq.eventually (Iic_mem_nhds zero_lt_one)] with n hn hln hqn
    have hq₀ : 0 ≤ q n := div_nonneg (mul_nonneg (sq_nonneg _) (by linarith [hln.1]))
      (Nat.cast_nonneg _)
    have hle : q n ≤ Real.sqrt (q n) := by
      have ht : Real.sqrt (q n) ≤ 1 := (Real.sqrt_le_sqrt hqn).trans_eq Real.sqrt_one
      calc
        q n = Real.sqrt (q n) * Real.sqrt (q n) := (Real.mul_self_sqrt hq₀).symm
        _ ≤ Real.sqrt (q n) := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left ht (Real.sqrt_nonneg (q n))
    refine ⟨hn.1.const_mul _, ?_⟩
    rw [show (∫ ξ, f n ξ ∂μ) = W n * ∫ ξ, V n ξ ∂μ from integral_const_mul _ _]
    calc
      _ ≤ W n * (C * (Real.sqrt (q n) + q n)) :=
        mul_le_mul_of_nonneg_left hn.2 (Real.sqrt_nonneg _)
      _ ≤ W n * (C * (Real.sqrt (q n) + Real.sqrt (q n))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add le_rfl hle) hC₀)
          (Real.sqrt_nonneg _)
      _ = _ := by ring
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  have hUpper : Tendsto (fun n => (2*C) * (W n * Real.sqrt (q n)) / ε) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_div] using (hTiny.const_mul (2*C)).div_const ε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hExpected] with n hn
  change μ.real {ξ | ε ≤ ‖f n ξ - 0‖} ≤ _
  have hf (ξ : Ξ) : 0 ≤ f n ξ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  simp only [sub_zero, Real.norm_of_nonneg (hf _)]
  apply (le_div_iff₀ hε).2
  rw [mul_comm]
  exact (mul_meas_ge_le_integral_of_nonneg (ae_of_all μ hf) hn.1 ε).trans hn.2

/-- The total sample score divided by the square root of the dimension
has a bounded second moment. -/
theorem series_dimension_scaled_score_bound
    (hA : Assumption20_1 (P.map R.regressor) k R.basis)
    (hN : R.normalityAssumptions) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ n : ℕ in atTop,
      let f := fun ξ => Real.sqrt n * ‖seriesAverageScore R n ξ‖ / Real.sqrt (k n)
      Integrable (fun ξ => (f ξ)^2) μ ∧ (∫ ξ, (f ξ)^2 ∂μ) ≤ M := by
  obtain ⟨C, hC, hV⟩ := hN.uniform_upper_bound
  refine ⟨2*(C+1), by positivity, ?_⟩
  let H (n : ℕ) :=
    seriesEnvelope (P.map R.regressor) (R.basis (k n)) *
      seriesL2Error (P.map R.regressor) (R.basis (k n)) R.mean
  have hH : Tendsto (fun n => (H n)^2) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using hN.leverageBias.pow 2
  filter_upwards [eventually_gt_atTop (0 : ℕ), hA.dimension.eventually (eventually_gt_atTop 0),
    hH.eventually (Iic_mem_nhds zero_lt_one)] with n hn hk hHn
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hk' : 0 < (k n : ℝ) := Nat.cast_pos.mpr hk
  have hk₁ : 1 ≤ (k n : ℝ) := by exact_mod_cast hk
  let M (ξ : Ξ) := ‖seriesAverageScore R n ξ‖
  have hEq (ξ : Ξ) :
      (Real.sqrt n * M ξ / Real.sqrt (k n))^2 = ((n : ℝ) / (4 * k n)) * (4 * (M ξ)^2) := by
    rw [div_pow, mul_pow, Real.sq_sqrt hn'.le, Real.sq_sqrt hk'.le]
    field_simp [hk'.ne']
  change Integrable (fun ξ => (Real.sqrt n * M ξ / Real.sqrt (k n))^2) μ ∧
    (∫ ξ, (Real.sqrt n * M ξ / Real.sqrt (k n))^2 ∂μ) ≤ 2*(C+1)
  simp_rw [hEq]
  have fint : Integrable (fun ξ => 4 * (M ξ)^2) μ :=
    (series_averageScore_secondMoment R n (hA.positiveGram (k n))).2.1.const_mul _
  refine ⟨fint.const_mul _, ?_⟩
  rw [integral_const_mul]
  have hBase := series_expected_score_rate R n (hA.positiveGram (k n)) hC.le hV
  have hBound : (∫ ξ, 4 * (M ξ)^2 ∂μ) ≤
      8 * (C * ((k n : ℝ)/n) + (H n)^2/n) := by
    refine hBase.trans_eq ?_
    dsimp [H]
    ring
  calc
    _ ≤ ((n : ℝ)/(4 * k n)) * (8 * (C * ((k n : ℝ)/n) + (H n)^2/n)) :=
      mul_le_mul_of_nonneg_left hBound (by positivity)
    _ = 2 * (C + (H n)^2/(k n : ℝ)) := by
      field_simp [hn'.ne', hk'.ne']
      ring
    _ ≤ 2 * (C+1) := by
      apply mul_le_mul_of_nonneg_left (add_le_add le_rfl _) (by norm_num)
      exact (div_le_one hk').2 (hHn.trans hk₁)

set_option maxHeartbeats 1800000 in
/-- The centered fitted series process and the oracle score are uniformly
equivalent to the logarithmic accuracy of the strong approximation. -/
theorem series_uniform_centered_oracle_tendsto
    (hA : Assumption20_1 (P.map R.regressor) k R.basis) (hN : R.normalityAssumptions)
    (hCoupling : Tendsto (fun n =>
      (seriesEnvelope (P.map R.regressor) (R.basis (k n)))^2 *
        (k n : ℝ)^4 * (Real.log (k n : ℝ))^3 / n) atTop (𝓝 0))
    (hResidual : Tendsto (fun n =>
      seriesEnvelope (P.map R.regressor) (R.basis (k n)) *
        seriesL2Error (P.map R.regressor) (R.basis (k n)) R.mean *
        Real.sqrt (Real.log (k n : ℝ))) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => μ {ξ | ENNReal.ofReal ε ≤ ⨆ a : Fin (k n) → ℝ,
        ENNReal.ofReal (Real.sqrt (Real.log (k n : ℝ)) *
          |seriesCenteredStatistic R n a ξ - seriesOracleStatistic R n a ξ|)}) atTop (𝓝 0) := by
  let L (n : ℕ) := Real.sqrt (Real.log (k n : ℝ))
  let V (n : ℕ) (ξ : Ξ) := ‖sampleWhitenedGram R.toSeriesDesign n ξ - 1‖
  let U (n : ℕ) (ξ : Ξ) := Real.sqrt ((k n : ℝ)*Real.log (k n : ℝ)) * V n ξ
  let A (n : ℕ) (ξ : Ξ) := L n * ‖seriesFitApproximationScore R n ξ‖
  let T (n : ℕ) (ξ : Ξ) := Real.sqrt n * ‖seriesAverageScore R n ξ‖ / Real.sqrt (k n)
  let E (n : ℕ) := {ξ | ENNReal.ofReal ε ≤ ⨆ a : Fin (k n) → ℝ, ENNReal.ofReal
    (L n * |seriesCenteredStatistic R n a ξ - seriesOracleStatistic R n a ξ|)}
  obtain ⟨b, hb, hLower⟩ := hN.positiveVariance
  let B := (Real.sqrt b)⁻¹
  have hB : 0 < B := inv_pos.2 (Real.sqrt_pos.2 hb)
  have hv (n : ℕ) (a : Fin (k n) → ℝ) : ‖seriesNormalizedDirection R (k n) a‖ ≤ B :=
    series_normalizedDirection_norm_le R _ _ (hA.positiveGram _) hb hLower
  have hU : TendstoInMeasure μ U atTop 0 := series_log_scaled_gram_tendsto R hA hCoupling
  have hA' : TendstoInMeasure μ A atTop 0 := series_log_scaled_approximation_tendsto R hA hResidual
  have hV : TendstoInMeasure μ V atTop 0 := theorem_20_4 R.toSeriesDesign hA
  obtain ⟨M, hM, hT⟩ := series_dimension_scaled_score_bound R hA hN
  change Tendsto (fun n => μ (E n)) atTop (𝓝 0)
  suffices hs : Tendsto (fun n => μ.real (E n)) atTop (𝓝 0) by
    simpa only [Function.comp_def, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _),
      ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp hs
  apply Metric.tendsto_nhds.2
  intro η hη
  let K := Real.sqrt (8*(M+1)/η)
  have hK : 0 < K := by dsimp [K]; positivity
  have hK₂ : K^2 * (η/8) = M+1 := by
    dsimp [K]
    rw [Real.sq_sqrt (by positivity)]
    field_simp [hη.ne']
  let u := ε/(8*B*K)
  let a := ε/(12*B)
  have hu : 0 < u := by dsimp [u]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  let S₁ (n : ℕ) := {ξ | (1/2 : ℝ) ≤ V n ξ}
  let S₂ (n : ℕ) := {ξ | u ≤ U n ξ}
  let S₃ (n : ℕ) := {ξ | a ≤ A n ξ}
  let S₄ (n : ℕ) := {ξ | K ≤ T n ξ}
  have tail (f : ℕ → Ξ → ℝ) (hf : TendstoInMeasure μ f atTop 0) {c : ℝ} (hc : 0 < c)
      (h0 : ∀ n ξ, 0 ≤ f n ξ) :
      Tendsto (fun n => μ.real {ξ | c ≤ f n ξ}) atTop (𝓝 0) := by
    simpa only [Pi.zero_apply, sub_zero, Real.norm_of_nonneg (h0 _ _)] using
      (tendstoInMeasure_iff_measureReal_norm.mp hf c hc)
  have hS₁ := tail V hV (by norm_num : 0 < (1/2 : ℝ)) (fun _ _ => norm_nonneg _)
  have hS₂ := tail U hU hu (fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  have hS₃ := tail A hA' ha (fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  have hSumm : Tendsto (fun n => μ.real (S₁ n) + (μ.real (S₂ n) + μ.real (S₃ n))) atTop (𝓝 0) := by
    simpa only [add_zero] using hS₁.add (hS₂.add hS₃)
  have hEv := hSumm.eventually (Iio_mem_nhds (show 0 < η*7/8 by positivity))
  filter_upwards [hEv, hT, eventually_gt_atTop (0 : ℕ),
    hA.dimension.eventually (eventually_gt_atTop 0)] with n hn htn hnp hk
  have hS₄ : μ.real (S₄ n) ≤ η/8 := by
    have hsub : S₄ n ⊆ {ξ | K^2 ≤ (T n ξ)^2} := fun ξ hξ =>
      pow_le_pow_left₀ hK.le hξ 2
    have hMarkov := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all μ (fun ξ => sq_nonneg (T n ξ))) htn.1 (K^2)
    apply (le_of_mul_le_mul_left ?_ (sq_pos_of_pos hK))
    rw [hK₂]
    exact ((mul_le_mul_of_nonneg_left (measureReal_mono hsub) (sq_nonneg _)).trans
      (hMarkov.trans htn.2)).trans (le_add_of_nonneg_right zero_le_one)
  have hSub : E n ⊆ (S₁ n ∪ (S₂ n ∪ S₃ n)) ∪ S₄ n := by
    intro ξ hξ
    by_contra hξ'
    have hg : V n ξ ≤ 1/2 := le_of_not_ge (fun h => hξ' (Or.inl (Or.inl h)))
    have huξ : U n ξ ≤ u := le_of_not_ge (fun h => hξ' (Or.inl (Or.inr (Or.inl h))))
    have haξ : A n ξ ≤ a := le_of_not_ge (fun h => hξ' (Or.inl (Or.inr (Or.inr h))))
    have htξ : T n ξ ≤ K := le_of_not_ge (fun h => hξ' (Or.inr h))
    have hLn : 0 ≤ L n := Real.sqrt_nonneg _
    let C := ‖seriesFitApproximationScore R n ξ‖
    let Q := Real.sqrt n * ‖seriesAverageScore R n ξ‖
    have hOracle : ‖seriesOracleVector R n ξ‖ ≤ Q + C := by
      have heq : seriesOracleVector R n ξ =
          Real.sqrt n • seriesAverageScore R n ξ - seriesFitApproximationScore R n ξ := by
        rw [← series_oracle_add_approximation R n hnp ξ, add_sub_cancel_right]
      rw [heq]
      simpa only [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), Q, C] using
        (norm_sub_le (Real.sqrt n • seriesAverageScore R n ξ) (seriesFitApproximationScore R n ξ))
    have hProd : L n * (V n ξ * Q) = U n ξ * T n ξ := by
      dsimp only [L, U, T, Q]
      rw [Real.sqrt_mul (Nat.cast_nonneg _)]
      field_simp [(Real.sqrt_pos.2 (Nat.cast_pos.mpr hk)).ne']
    have hδ : (1/2 : ℝ) * A n ξ + A n ξ = (3/2) * A n ξ := by ring
    have hSmall (v : Fin (k n) → ℝ) :
        L n * |seriesCenteredStatistic R n v ξ - seriesOracleStatistic R n v ξ| ≤ ε/2 := by
      have hDet := series_centered_oracle_uniform_bound R n hnp hk ξ v (hA.positiveGram _) hg (hv n v)
      calc
        _ ≤ L n * (2*B * (V n ξ * ‖seriesOracleVector R n ξ‖ + C)) :=
          mul_le_mul_of_nonneg_left hDet hLn
        _ ≤ L n * (2*B * (V n ξ * (Q+C) + C)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_left hOracle (norm_nonneg _)) le_rfl)
            (by positivity)) hLn
        _ = 2*B * (U n ξ * T n ξ + V n ξ * A n ξ + A n ξ) := by
          rw [← hProd]
          change _ = 2*B * (L n * (V n ξ * Q) + V n ξ * (L n * C) + L n * C)
          ring
        _ ≤ 2*B * (u * K + (3/2)*a) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have h₁ := mul_le_mul huξ htξ
            (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (Real.sqrt_nonneg _)) hu.le
          have hA₀ : 0 ≤ A n ξ := mul_nonneg hLn (norm_nonneg _)
          have h₂ := mul_le_mul_of_nonneg_right hg hA₀
          have h₃ := mul_le_mul_of_nonneg_left haξ (by norm_num : 0 ≤ (3/2 : ℝ))
          linarith only [h₁, h₂, h₃, hδ]
        _ = _ := by dsimp [u, a]; field_simp [hB.ne', hK.ne']; ring
    change ENNReal.ofReal ε ≤ ⨆ v : Fin (k n) → ℝ,
      ENNReal.ofReal (L n * |seriesCenteredStatistic R n v ξ - seriesOracleStatistic R n v ξ|) at hξ
    have hSup := iSup_le (fun v => ENNReal.ofReal_le_ofReal (hSmall v))
    exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < ε)).2 (by linarith)).not_ge
      (hξ.trans hSup)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  calc
    _ ≤ μ.real (S₁ n ∪ (S₂ n ∪ S₃ n)) + μ.real (S₄ n) :=
      (measureReal_mono hSub).trans (measureReal_union_le _ _)
    _ ≤ μ.real (S₁ n) + (μ.real (S₂ n) + μ.real (S₃ n)) + η/8 :=
      add_le_add ((measureReal_union_le _ _).trans
        (add_le_add le_rfl (measureReal_union_le _ _))) hS₄
    _ < η := by
      change μ.real (S₁ n) + (μ.real (S₂ n) + μ.real (S₃ n)) < η*7/8 at hn
      linarith only [hn]

/-- Once the stated undersmoothing bound holds, centering at the structural
regression function preserves uniform equivalence to the oracle process. -/
theorem series_uniform_pointwise_oracle_tendsto
    (hA : Assumption20_1 (P.map R.regressor) k R.basis) (hN : R.normalityAssumptions)
    (hCoupling : Tendsto (fun n =>
      (seriesEnvelope (P.map R.regressor) (R.basis (k n)))^2 *
        (k n : ℝ)^4 * (Real.log (k n : ℝ))^3 / n) atTop (𝓝 0))
    (hResidual : Tendsto (fun n =>
      seriesEnvelope (P.map R.regressor) (R.basis (k n)) *
        seriesL2Error (P.map R.regressor) (R.basis (k n)) R.mean *
        Real.sqrt (Real.log (k n : ℝ))) atTop (𝓝 0))
    (hBias : Tendsto (fun (n : ℕ) => ⨆ x : S,
      ENNReal.ofReal (Real.sqrt (Real.log (k n : ℝ) * n) *
        |seriesResidual (P.map R.regressor) (R.basis (k n)) R.mean x| /
        Real.sqrt (∫ ω, (seriesFunctionalScore R (k n) (R.basis (k n) x) ω)^2 ∂P))) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => μ {ξ | ENNReal.ofReal ε ≤ ⨆ x : S,
      ENNReal.ofReal (Real.sqrt (Real.log (k n : ℝ)) *
        |seriesPointwiseStatistic R n x ξ -
          seriesOracleStatistic R n (R.basis (k n) x) ξ|)}) atTop (𝓝 0) := by
  let L (n : ℕ) := Real.sqrt (Real.log (k n : ℝ))
  let F (n : ℕ) (a : Fin (k n) → ℝ) (ξ : Ξ) :=
    seriesCenteredStatistic R n a ξ - seriesOracleStatistic R n a ξ
  let G (n : ℕ) (x : S) (ξ : Ξ) := seriesPointwiseStatistic R n x ξ -
    seriesOracleStatistic R n (R.basis (k n) x) ξ
  let δ (n : ℕ) (x : S) := seriesResidual (P.map R.regressor) (R.basis (k n)) R.mean x
  let V (n : ℕ) (x : S) :=
    ∫ ω, (seriesFunctionalScore R (k n) (R.basis (k n) x) ω)^2 ∂P
  let b (n : ℕ) (x : S) :=
    L n * Real.sqrt ((n : ℝ)/V n x) * |δ n x|
  have hLog : ∀ᶠ n in atTop, 0 ≤ Real.log (k n : ℝ) := by
    filter_upwards [hA.dimension.eventually (eventually_ge_atTop 1)] with n hn
    exact Real.log_nonneg (by exact_mod_cast hn)
  have hBias' : ∀ᶠ n in atTop, ∀ x, b n x ≤ ε/4 := by
    filter_upwards [hLog, hBias.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.2
      (show 0 < ε/4 by positivity)))] with n hln hBn
    intro x
    have hU := (le_iSup (fun x : S => ENNReal.ofReal (Real.sqrt (Real.log (k n : ℝ) * n) *
      |δ n x| / Real.sqrt (V n x))) x).trans hBn.le
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ ε/4)).1
    dsimp only [b, L]
    rw [Real.sqrt_div (Nat.cast_nonneg _)]
    rw [Real.sqrt_mul hln] at hU
    have heq : Real.sqrt (Real.log (k n : ℝ)) * (Real.sqrt n / Real.sqrt (V n x)) * |δ n x| =
        Real.sqrt (Real.log (k n : ℝ)) * Real.sqrt n * |δ n x| / Real.sqrt (V n x) := by ring
    rw [heq]
    exact hU
  have hEq (n : ℕ) (x : S) (ξ : Ξ) :
      G n x ξ = F n (R.basis (k n) x) ξ - Real.sqrt ((n : ℝ)/V n x) * δ n x := by
    simp only [G, F, δ, V, seriesPointwiseStatistic, seriesCenteredStatistic,
      seriesResidual, Pi.sub_apply, seriesPredictor, dotProduct, mul_sub, Finset.sum_sub_distrib]
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (series_uniform_centered_oracle_tendsto R hA hN hCoupling hResidual (ε/2) (by positivity))
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hBias'] with n hn
  refine measure_mono ?_
  intro ξ hξ
  by_contra hb
  have hTop : (⨆ a : Fin (k n) → ℝ, ENNReal.ofReal (L n * |F n a ξ|)) <
      ENNReal.ofReal (ε/2) := lt_of_not_ge hb
  have hs (x : S) : L n * |G n x ξ| ≤ 3*ε/4 := by
    have hf := (le_iSup (fun a => ENNReal.ofReal (L n * |F n a ξ|))
      (R.basis (k n) x)).trans hTop.le
    have hF := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ ε/2)).1 hf
    rw [hEq]
    have ht (u v : ℝ) : |u - v| ≤ |u| + |v| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le u (-v)
    calc
      _ ≤ L n * (|F n (R.basis (k n) x) ξ| + |Real.sqrt ((n : ℝ)/V n x) * δ n x|) :=
        mul_le_mul_of_nonneg_left (ht _ _) (Real.sqrt_nonneg _)
      _ = L n * |F n (R.basis (k n) x) ξ| + b n x := by
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        dsimp only [b]
        ring
      _ ≤ _ := by linarith only [hF, hn x]
  change ENNReal.ofReal ε ≤ ⨆ x : S, ENNReal.ofReal (L n * |G n x ξ|) at hξ
  have hSup := iSup_le (fun x => ENNReal.ofReal_le_ofReal (hs x))
  exact ((ENNReal.ofReal_lt_ofReal_iff hε).2 (by linarith)).not_ge (hξ.trans hSup)

end Probability

end Hansen_METRICS.Ch20
