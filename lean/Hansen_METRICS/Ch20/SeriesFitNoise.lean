import Hansen_METRICS.Ch20.SeriesConditionalScore
import Hansen_METRICS.Ch20.SeriesInversion

/-! The structural score perturbation under operator-norm Gram consistency. -/

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix Matrix.Norms.L2Operator InnerProductSpace ENNReal

namespace Hansen_METRICS.Ch20

variable {Ω Ξ S : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace S]
  {P : Measure Ω} {μ : Measure Ξ} {k : ℕ → ℕ}
  (R : SeriesRegression Ω Ξ S P μ k)

/-- The observed vector of a whitened basis in one sample row. -/
def seriesWhitenedSampleRow (n : ℕ) (i : Fin n) (ξ : Ξ) : EuclideanSpace ℝ (Fin (k n)) :=
  whitenedSeries (P.map R.regressor) (R.basis (k n)) (seriesRegressorSample R n ξ i)

theorem measurable_seriesWhitenedSampleRow (n : ℕ) (i : Fin n) :
    Measurable[seriesDesignSigma R n] (seriesWhitenedSampleRow R n i) := by
  have hd : Measurable[seriesDesignSigma R n] (seriesRegressorSample R n) :=
    Measurable.of_comap_le (show seriesDesignSigma R n ≤ seriesDesignSigma R n from le_rfl)
  exact (R.toSeriesDesign.measurable_whitened_basis (k n)).comp ((measurable_pi_apply i).comp hd)

theorem measurable_sampleWhitenedGram_on_design (n : ℕ) :
    Measurable[seriesDesignSigma R n] (sampleWhitenedGram R.toSeriesDesign n) := by
  let W := whitenedSeries (P.map R.regressor) (R.basis (k n))
  let F (x : Fin n → S) : Matrix (Fin (k n)) (Fin (k n)) ℝ :=
    fun j l => (n : ℝ)⁻¹ * ∑ i : Fin n, (W (x i)).ofLp j * (W (x i)).ofLp l
  have hw (i : Fin n) (j : Fin (k n)) : Measurable (fun x : Fin n → S => (W (x i)).ofLp j) :=
    ((measurable_pi_apply j).comp (WithLp.measurable_ofLp 2 (Fin (k n) → ℝ))).comp
      ((R.toSeriesDesign.measurable_whitened_basis (k n)).comp (measurable_pi_apply i))
  have hF : Measurable F := Measurable.of_eval fun j => Measurable.of_eval fun l =>
    (Finset.measurable_sum _ (fun i _ => (hw i j).mul (hw i l))).const_mul _
  have hd : Measurable[seriesDesignSigma R n] (seriesRegressorSample R n) :=
    Measurable.of_comap_le (show seriesDesignSigma R n ≤ seriesDesignSigma R n from le_rfl)
  exact hF.comp hd

theorem series_sampleWhitenedGram_transpose (n : ℕ) (ξ : Ξ) :
    (sampleWhitenedGram R.toSeriesDesign n ξ)ᵀ = sampleWhitenedGram R.toSeriesDesign n ξ := by
  ext j l
  simp only [Matrix.transpose_apply, sampleWhitenedGram]
  simp only [mul_comm]

/-- The sample average of squared weights in a direction is the Gram
quadratic form for that direction. -/
theorem series_gram_weight_energy (n : ℕ) (hn : 0 < n) (ξ : Ξ)
    (v : EuclideanSpace ℝ (Fin (k n))) :
    (∑ i : Fin n, (⟪seriesWhitenedSampleRow R n i ξ, v⟫_ℝ)^2) ≤
      (n : ℝ) * (‖sampleWhitenedGram R.toSeriesDesign n ξ‖ * ‖v‖^2) := by
  let z i := seriesWhitenedSampleRow R n i ξ
  let G := sampleWhitenedGram R.toSeriesDesign n ξ
  let A := Matrix.toEuclideanCLM (𝕜 := ℝ) G
  have hG : G = (n : ℝ)⁻¹ • ∑ i : Fin n, Matrix.vecMulVec (z i).ofLp (z i).ofLp := by
    ext j l
    simp only [G, sampleWhitenedGram, Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
      smul_eq_mul, z, seriesWhitenedSampleRow, seriesRegressorSample]
  have hquad : ⟪v, A v⟫_ℝ = (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪z i, v⟫_ℝ ^ 2 := by
    rw [Matrix.inner_toEuclideanCLM, hG, Matrix.smul_mulVec, Matrix.sum_mulVec, dotProduct_smul,
      dotProduct_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.vecMulVec_mulVec, dotProduct_smul, op_smul_eq_smul, smul_eq_mul]
    change ((z i).ofLp ⬝ᵥ v.ofLp) * (v.ofLp ⬝ᵥ (z i).ofLp) =
      (v.ofLp ⬝ᵥ (z i).ofLp)^2
    rw [dotProduct_comm (z i).ofLp, pow_two]
  have hOp : ‖A v‖ ≤ ‖G‖ * ‖v‖ := A.le_opNorm v
  have hB : ⟪v, A v⟫_ℝ ≤ ‖G‖ * ‖v‖^2 := by
    calc
      _ ≤ |⟪v, A v⟫_ℝ| := le_abs_self _
      _ ≤ ‖v‖ * ‖A v‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖v‖ * (‖G‖ * ‖v‖) := mul_le_mul_of_nonneg_left hOp (norm_nonneg _)
      _ = _ := by ring
  rw [hquad] at hB
  have hpos : 0 < (n : ℝ) := by exact_mod_cast hn
  have hh := mul_le_mul_of_nonneg_left hB hpos.le
  rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hh

/-- Observable score perturbation obtained by replacing the population
whitened Gram inverse with the sample inverse. -/
def seriesFitNoise (n : ℕ) (v : EuclideanSpace ℝ (Fin (k n))) (ξ : Ξ) : ℝ :=
  let G := sampleWhitenedGram R.toSeriesDesign n ξ
  let u := Matrix.toEuclideanCLM (𝕜 := ℝ) (G⁻¹ - 1) v
  (Real.sqrt n)⁻¹ * ∑ i : Fin n, ⟪seriesWhitenedSampleRow R n i ξ, u⟫_ℝ *
    (R.outcome - R.mean ∘ R.regressor) (R.draw i ξ)

private theorem measurable_inverse_deviation_action {d : ℕ}
    (v : EuclideanSpace ℝ (Fin d)) :
    Measurable fun A : Matrix (Fin d) (Fin d) ℝ => Matrix.toEuclideanCLM (𝕜 := ℝ) (A⁻¹ - 1) v := by
  let I : Matrix (Fin d) (Fin d) ℝ := 1
  have hInv : Measurable (Inv.inv : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) :=
    Hansen_METRICS.Ch14.measurable_matrix_total_inverse
  change Measurable (WithLp.toLp 2 ∘ fun A : Matrix (Fin d) (Fin d) ℝ => (A⁻¹ - I) *ᵥ v.ofLp)
  apply (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp
  refine Measurable.of_eval fun j => ?_
  simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply]
  refine Finset.measurable_sum _ (fun l _ => ?_)
  have hAt : Measurable (fun A : Matrix (Fin d) (Fin d) ℝ => A j l) :=
    (measurable_pi_apply l).comp (measurable_pi_apply j)
  have hEntry : Measurable (fun A : Matrix (Fin d) (Fin d) ℝ => A⁻¹ j l) := hAt.comp hInv
  exact (hEntry.sub_const (I j l)).mul_const _

set_option maxHeartbeats 400000 in
private theorem series_localized_noise_tail [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    (n : ℕ) (hn : 0 < n) (hk : 0 < k n) (v : EuclideanSpace ℝ (Fin (k n)))
    {B C : ℝ} (hv : ‖v‖ ≤ B) (hC : 0 ≤ C)
    (hVar : ∀ᵐ x ∂(P.map R.regressor), errorSecondMoment P (R.outcome - R.mean ∘ R.regressor) R.regressor x ≤
      ENNReal.ofReal C)
    {t ε : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2) (hε : 0 < ε) :
    μ.real {ξ | ε ≤ |seriesFitNoise R n v ξ|} ≤
      μ.real {ξ | t < ‖sampleWhitenedGram R.toSeriesDesign n ξ - 1‖} +
        C * (6 * (B*t)^2) / ε^2 := by
  let : Nonempty (Fin (k n)) := Fin.pos_iff_nonempty.mp hk
  let G := sampleWhitenedGram R.toSeriesDesign n
  let u (ξ : Ξ) := Matrix.toEuclideanCLM (𝕜 := ℝ) ((G ξ)⁻¹-1) v
  let good : Set Ξ := {ξ | ‖G ξ - 1‖ ≤ t}
  let w (i : Fin n) (ξ : Ξ) := if ξ ∈ good then ⟪seriesWhitenedSampleRow R n i ξ, u ξ⟫_ℝ else 0
  let e (i : Fin n) (ξ : Ξ) := (R.outcome - R.mean ∘ R.regressor) (R.draw i ξ)
  let W (ξ : Ξ) := (Real.sqrt n)⁻¹ * ∑ i : Fin n, w i ξ * e i ξ
  have hB : 0 ≤ B := (norm_nonneg _).trans hv
  have hG : Measurable[seriesDesignSigma R n] G := measurable_sampleWhitenedGram_on_design R n
  have hNormMeas : Measurable (fun A : Matrix (Fin (k n)) (Fin (k n)) ℝ => ‖A - 1‖) :=
    (continuous_id.sub continuous_const).norm.measurable
  have hGoodSet : MeasurableSet ({A : Matrix (Fin (k n)) (Fin (k n)) ℝ | ‖A - 1‖ ≤ t}) :=
    measurableSet_le hNormMeas measurable_const
  have hGood : MeasurableSet[seriesDesignSigma R n] good := hG hGoodSet
  have hU : Measurable[seriesDesignSigma R n] u :=
    (measurable_inverse_deviation_action v).comp hG
  have hw (i : Fin n) : Measurable[seriesDesignSigma R n] (w i) := by
    have hi : Measurable[seriesDesignSigma R n] (fun ξ => ⟪seriesWhitenedSampleRow R n i ξ, u ξ⟫_ℝ) :=
      continuous_inner.measurable.comp ((measurable_seriesWhitenedSampleRow R n i).prodMk hU)
    exact hi.indicator hGood
  have hEnergy (ξ : Ξ) : (∑ i : Fin n, (w i ξ)^2) ≤ (n : ℝ) * (6 * (B*t)^2) := by
    by_cases hξ : ξ ∈ good
    · have hg : ‖G ξ - 1‖ ≤ t := hξ
      have hDiff := (series_inverse_perturbation (G ξ) (hg.trans ht')).2
      have hNorm : ‖G ξ‖ ≤ 3/2 := by
        have hh := norm_add_le (G ξ-1) (1 : Matrix (Fin (k n)) (Fin (k n)) ℝ)
        rw [sub_add_cancel, norm_one] at hh
        linarith
      have hu : ‖u ξ‖ ≤ 2 * (B*t) := by
        calc
          _ ≤ ‖(G ξ)⁻¹-1‖ * ‖v‖ := ((G ξ)⁻¹-1).l2_opNorm_mulVec v
          _ ≤ (2*t)*B := mul_le_mul (hDiff.trans (mul_le_mul_of_nonneg_left hg (by norm_num))) hv (norm_nonneg _) (by positivity)
          _ = _ := by ring
      have hCouple := series_gram_weight_energy R n hn ξ (u ξ)
      have hweights : ‖G ξ‖ * ‖u ξ‖^2 ≤ 6 * (B*t)^2 := by
        calc
          _ ≤ (3/2) * (2 * (B*t))^2 := by gcongr
          _ = _ := by ring
      simpa only [w, ite_eq_left hξ] using hCouple.trans
        (mul_le_mul_of_nonneg_left hweights (Nat.cast_nonneg n))
    · simp only [w, ite_eq_right hξ, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
      positivity
  obtain ⟨he, hOrth, hVariance⟩ := series_sample_error_conditional_moments R n hC hVar
  obtain ⟨hMem, hInt⟩ := series_weighted_sample_second_moment (series_designSigma_le R n)
    e w he hw hOrth hC hVariance hEnergy
  have hWI : MemLp W 2 μ := hMem.const_mul (Real.sqrt n)⁻¹
  have hWInt : Integrable (fun ξ => W ξ ^ 2) μ :=
    (memLp_two_iff_integrable_sq hWI.aestronglyMeasurable).1 hWI
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hBound : (∫ ξ, W ξ ^ 2 ∂μ) ≤ C * (6 * (B*t)^2) := by
    change (∫ ξ, ((Real.sqrt n)⁻¹ * ∑ i : Fin n, w i ξ * e i ξ)^2 ∂μ) ≤ _
    simp only [mul_pow]
    rw [integral_const_mul, inv_pow, Real.sq_sqrt hnR.le]
    refine (mul_le_mul_of_nonneg_left hInt (inv_nonneg.2 hnR.le)).trans_eq ?_
    field_simp
  have hOn (ξ : Ξ) (hξ : ξ ∈ good) : seriesFitNoise R n v ξ = W ξ := by
    simp only [seriesFitNoise, W, w, G, u, e, ite_eq_left hξ]
  have hss : {ξ | ε ≤ |seriesFitNoise R n v ξ|} ⊆
      {ξ | t < ‖G ξ - 1‖} ∪ {ξ | ε^2 ≤ W ξ ^ 2} := by
    intro ξ hξ
    by_cases hg : ξ ∈ good
    · right
      change ε ≤ |seriesFitNoise R n v ξ| at hξ
      rw [hOn _ hg] at hξ
      exact sq_le_sq₀ hε.le (abs_nonneg _)|>.2 hξ |>.trans_eq (sq_abs _)
    · left
      exact lt_of_not_ge (show ¬ ‖G ξ - 1‖ ≤ t from hg)
  have hCheb := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all μ (fun ξ => sq_nonneg (W ξ))) hWInt (ε^2)
  calc
    _ ≤ μ.real ({ξ | t < ‖G ξ - 1‖} ∪ {ξ | ε^2 ≤ W ξ ^ 2}) := measureReal_mono hss
    _ ≤ μ.real {ξ | t < ‖G ξ - 1‖} + μ.real {ξ | ε^2 ≤ W ξ ^ 2} := measureReal_union_le _ _
    _ ≤ _ := by
      apply add_le_add_right _ _
      apply (le_div_iff₀ (sq_pos_of_pos hε)).2
      rw [mul_comm]
      exact hCheb.trans hBound

/-- ECON Theorem 20.8. The sample Gram perturbation in the structural
score vanishes for population-normalized directions of uniformly bounded norm. -/
theorem series_fitNoise_tendsto [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    (hA : Assumption20_1 (P.map R.regressor) k R.basis) (hN : R.normalityAssumptions)
    (v : ∀ n, EuclideanSpace ℝ (Fin (k n))) {B : ℝ} (hv : ∀ n, ‖v n‖ ≤ B)
    (hGram : TendstoInMeasure μ (fun n ξ => ‖sampleWhitenedGram R.toSeriesDesign n ξ - 1‖)
      atTop (fun _ => (0 : ℝ))) :
    TendstoInMeasure μ (fun n => seriesFitNoise R n (v n)) atTop (fun _ => 0) := by
  obtain ⟨C, hC, hVar⟩ := hN.uniform_upper_bound
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  refine tendsto_order.2 ⟨fun r hr => Eventually.of_forall (fun _ => hr.trans_le measureReal_nonneg), ?_⟩
  intro η hη
  let z (m : ℕ) := ((m : ℝ)+2)⁻¹
  have hz : Tendsto z atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0)).comp
      (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  have hδ : Tendsto (fun m => C * (6 * (B * z m)^2) / ε^2) atTop (𝓝 0) := by
    simpa using ((((hz.const_mul B).pow 2).const_mul 6).const_mul C).div_const (ε^2)
  obtain ⟨m, hm⟩ := (hδ.eventually (Iio_mem_nhds (show 0 < η/2 by positivity))).exists
  let t := z m
  have ht : 0 < t := by dsimp [t, z]; positivity
  have ht' : t ≤ 1/2 := by
    dsimp [t, z]
    rw [← one_div]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hProb := (tendstoInMeasure_iff_measureReal_norm.mp hGram t ht).eventually
    (Iio_mem_nhds (show 0 < η/2 by positivity))
  have hk : ∀ᶠ n in atTop, 0 < k n := hA.dimension.eventually (eventually_gt_atTop 0)
  filter_upwards [hk, eventually_gt_atTop (0 : ℕ), hProb] with n hkn hn hprob
  have hprob' : μ.real {ξ | t < ‖sampleWhitenedGram R.toSeriesDesign n ξ-1‖} < η/2 := by
    apply lt_of_le_of_lt (measureReal_mono _) hprob
    intro ξ hξ
    change t < ‖sampleWhitenedGram R.toSeriesDesign n ξ - 1‖ at hξ
    change t ≤ ‖‖sampleWhitenedGram R.toSeriesDesign n ξ - 1‖ - 0‖
    rw [sub_zero, Real.norm_of_nonneg (norm_nonneg _)]
    exact hξ.le
  have hb := series_localized_noise_tail R n hn hkn (v n) (hv n) hC.le hVar ht.le ht' hε
  change C * (6 * (B*t)^2) / ε^2 < η/2 at hm
  simp only [sub_zero, Real.norm_eq_abs]
  exact hb.trans_lt (by linarith only [hprob', hm])

end Hansen_METRICS.Ch20

