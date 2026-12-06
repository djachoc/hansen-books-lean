import Hansen_METRICS.Ch14.SecondMoments
import Hansen_METRICS.Ch14.GeometricSeries
import StatLean.TimeSeries.Process.LinearProcess
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # ECON Chapter 14: Moments of Infinite Moving Averages -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped ProbabilityTheory ENNReal Topology

noncomputable section

namespace Hansen_METRICS.Ch14

open StatLean.TimeSeries

private def lagPairEquiv : (ℤ × ℕ) ≃ (ℕ × ℕ) where
  toFun x := (x.2 + (-x.1).toNat, x.2 + x.1.toNat)
  invFun x := ((x.2 : ℤ) - (x.1 : ℤ), min x.1 x.2)
  left_inv := by
    rintro ⟨k, j⟩
    apply Prod.ext
    · dsimp only
      omega
    · dsimp only
      by_cases hk : 0 ≤ k
      · rw [Int.toNat_of_nonpos (neg_nonpos.mpr hk), add_zero, min_eq_left (Nat.le_add_right _ _)]
      · rw [Int.toNat_of_nonpos (le_of_not_ge hk), add_zero, min_eq_right (Nat.le_add_right _ _)]
  right_inv := by
    rintro ⟨i, j⟩
    apply Prod.ext
    · dsimp only
      omega
    · dsimp only
      omega

private lemma lagPairEquiv_product (a : ℕ → ℝ) (k : ℤ) (j : ℕ) :
    a (lagPairEquiv (k, j)).1 * a (lagPairEquiv (k, j)).2 = a j * a (j + k.natAbs) := by
  by_cases hk : 0 ≤ k
  · change a (j + (-k).toNat) * a (j + k.toNat) = _
    rw [Int.toNat_of_nonpos (neg_nonpos.mpr hk), add_zero, show k.toNat = k.natAbs by omega]
  · have hk' : k ≤ 0 := le_of_not_ge hk
    change a (j + (-k).toNat) * a (j + k.toNat) = _
    rw [Int.toNat_of_nonpos hk', add_zero, show (-k).toNat = (-k).natAbs by omega,
      Int.natAbs_neg, mul_comm]

set_option maxHeartbeats 600000 in
private lemma lag_convolution_summable_and_sum {a : ℕ → ℝ} (hAbs : Summable (fun j => |a j|)) :
    let γ := fun k : ℤ => ∑' j : ℕ, a j * a (j + k.natAbs)
    Summable (fun k => |γ k|) ∧ (∑' k, γ k) = (∑' j, a j) ^ 2 := by
  intro γ
  let f := fun p : ℕ × ℕ => a p.1 * a p.2
  have hFAbs : Summable (fun p : ℕ × ℕ => |a p.1| * |a p.2|) := by
    rw [summable_prod_of_nonneg (fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))]
    constructor
    · intro i
      exact hAbs.mul_left |a i|
    · simp_rw [tsum_mul_left]
      exact hAbs.mul_right _
  have hF : Summable f := by
    apply Summable.of_norm
    simpa only [Real.norm_eq_abs, abs_mul, f] using hFAbs
  have hLagAbs : Summable (fun p : ℤ × ℕ => |a p.2 * a (p.2 + p.1.natAbs)|) := by
    have h := lagPairEquiv.summable_iff.mpr (show Summable (fun p : ℕ × ℕ => |f p|) by
      simpa only [f, abs_mul] using hFAbs)
    refine h.congr fun p => ?_
    exact congrArg abs (lagPairEquiv_product a p.1 p.2)
  have hLag : Summable (fun p : ℤ × ℕ => a p.2 * a (p.2 + p.1.natAbs)) := by
    apply Summable.of_norm
    simpa only [Real.norm_eq_abs] using hLagAbs
  have hBound := (summable_prod_of_nonneg (fun p : ℤ × ℕ => abs_nonneg
    (a p.2 * a (p.2 + p.1.natAbs)))).mp hLagAbs
  refine ⟨hBound.2.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => ?_), ?_⟩
  · have hS : Summable (fun j : ℕ => ‖a j * a (j + k.natAbs)‖) := by
      simpa only [Real.norm_eq_abs] using hBound.1 k
    simpa only [γ, Real.norm_eq_abs] using norm_tsum_le_tsum_norm hS
  · calc
      (∑' k, γ k) = ∑' p : ℤ × ℕ, a p.2 * a (p.2 + p.1.natAbs) :=
        hLag.tsum_prod.symm
      _ = ∑' p : ℕ × ℕ, f p := by
        rw [← lagPairEquiv.tsum_eq f]
        exact tsum_congr fun p => (lagPairEquiv_product a p.1 p.2).symm
      _ = (∑' j, a j) ^ 2 := by
        rw [hF.tsum_prod]
        simp only [f, tsum_mul_left, tsum_mul_right, pow_two]

private lemma whiteNoise_statLean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {e : ℤ → Ω → ℝ} {σ : ℝ} (he : WhiteNoise P e σ) : IsWhiteNoise e σ P :=
  ⟨he.measurable, he.memLp, he.mean_zero, he.variance, fun s t hst => by rw [he.covariance, ite_eq_right hst]⟩

private lemma linear_process_zero_mean {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {a : ℕ → ℝ} {e X : ℤ → Ω → ℝ} {σ : ℝ}
    (he : WhiteNoise P e σ) (ha : Summable (fun j => |a j|))
    (hX : IsLinearProcessOf a X e P) (hXm : ∀ t, Measurable (X t)) (t : ℤ) :
    (∫ ω, X t ω ∂P) = 0 := by
  have hX₂ := hX.memLp ha (whiteNoise_statLean he) hXm t
  let S (n : ℕ) := fun ω => ∑ j ∈ Finset.range n, a j * e (t - j) ω
  have hS₂ (n : ℕ) : MemLp (S n) 2 P :=
    memLp_finsetSum _ fun j _ => (he.memLp (t - j)).const_mul _
  have hMeanS (n : ℕ) : (∫ ω, S n ω ∂P) = 0 := by
    unfold S
    have hTerm (j : ℕ) : Integrable (fun ω => a j * e (t - (j : ℤ)) ω) P :=
      ((he.memLp (t - (j : ℤ))).integrable (by norm_num)).const_mul (a j)
    rw [integral_finsetSum _ (fun j _ => hTerm j)]
    simp only [integral_const_mul, he.mean_zero, mul_zero, Finset.sum_const_zero]
  have hCon := hX.tendsto_eLpNorm (fun s => (hXm s).aestronglyMeasurable)
    (fun s => (he.memLp s).aestronglyMeasurable) t
  change Tendsto (fun n => eLpNorm (fun ω => X t ω - S n ω) 2 P) atTop (𝓝 0) at hCon
  have hCon' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hCon
  have hD (n : ℕ) : |∫ ω, X t ω ∂P| ≤ (eLpNorm (fun ω => X t ω - S n ω) 2 P).toReal := by
    have hDiff := (hX₂.sub (hS₂ n)).aestronglyMeasurable
    have hId : (∫ ω, X t ω - S n ω ∂P) = ∫ ω, X t ω ∂P := by
      rw [integral_sub (hX₂.integrable (by norm_num)) ((hS₂ n).integrable (by norm_num)),
        hMeanS, sub_zero]
    rw [← hId, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    change (∫ ω, ‖(X t - S n) ω‖ ∂P) ≤ (eLpNorm (X t - S n) 2 P).toReal
    rw [integral_norm_eq_lintegral_enorm hDiff, ← eLpNorm_one_eq_lintegral_enorm hDiff]
    exact ENNReal.toReal_mono (hX₂.sub (hS₂ n)).eLpNorm_lt_top.ne
      (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))
  have hNon := le_of_tendsto_of_tendsto' tendsto_const_nhds
    (show Tendsto (fun n => (eLpNorm (fun ω => X t ω - S n ω) 2 P).toReal) atTop (𝓝 0) by
      simpa only [ENNReal.toReal_zero, Function.comp_def] using hCon') hD
  exact abs_eq_zero.mp (le_antisymm hNon (abs_nonneg _))

/-- ECON Result (14.21 moments of infinite-order moving average process).
An absolutely summable moving average of scalar white noise has the
stated convolution autocovariance and the squared coefficient-sum
long-run variance. -/
theorem result_14_21_moments_infinite_order_moving
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : ℕ → ℝ} (hA : Summable (fun j => |a j|)) (hZero : a 0 = 1)
    {e : ℤ → Ω → ℝ} {σ : ℝ} (he : WhiteNoise P e σ) (m : ℝ) :
    ∃ X : ℤ → Ω → ℝ, (∀ t, Measurable (X t)) ∧
      IsLinearProcessOf a X e P ∧
      let Y := fun t ω => m + X t ω
      CovarianceStationary P Y ∧
      (∀ t, (∫ ω, Y t ω ∂P) = m) ∧
      (∀ k : ℤ, autocovariance P Y k = σ * ∑' j, a j * a (j + k.natAbs)) ∧
      (∀ (_hσ : 0 < σ) (k : ℤ), autocovariance P Y k / autocovariance P Y 0 =
        (∑' j, a j * a (j + k.natAbs)) / (∑' j, (a j) ^ 2)) ∧
      Summable (fun k : ℤ => |autocovariance P Y k|) ∧
      (∑' k : ℤ, autocovariance P Y k) = σ * (∑' j, a j) ^ 2 := by
  obtain ⟨X, hXm, hLin⟩ := exists_isLinearProcessOf hA (whiteNoise_statLean he)
  refine ⟨X, hXm, hLin, ?_⟩
  intro Y
  obtain ⟨hStat, hCov⟩ := hLin.isStationary hA (whiteNoise_statLean he) hXm
  have hYMean (t : ℤ) : (∫ ω, Y t ω ∂P) = m := by
    change (∫ ω, m + X t ω ∂P) = _
    rw [integral_add (integrable_const _) ((hStat.memLp t).integrable (by norm_num)),
      integral_const, probReal_univ, one_smul, linear_process_zero_mean he hA hLin hXm t, add_zero]
  have hYCov (s t : ℤ) : cov[Y s, Y t; P] = cov[X s, X t; P] := by
    change cov[fun ω => m + X s ω, fun ω => m + X t ω; P] = _
    rw [covariance_const_add_left ((hStat.memLp s).integrable (by norm_num)),
      covariance_const_add_right ((hStat.memLp t).integrable (by norm_num))]
  have hYAC (k : ℤ) : autocovariance P Y k = σ * ∑' j, a j * a (j + k.natAbs) := by
    rw [autocovariance, hYCov, covariance_comm]
    exact hCov k
  obtain ⟨hSummable, hTotal⟩ := lag_convolution_summable_and_sum hA
  have hPos : 0 < ∑' j, (a j) ^ 2 := by
    have hSq : Summable (fun j => (a j) ^ 2) := by
      refine (hA.mul_left (∑' j, |a j|)).of_nonneg_of_le (fun _ => sq_nonneg _) (fun j => ?_)
      rw [← sq_abs, pow_two]
      exact mul_le_mul_of_nonneg_right (hA.le_tsum j (fun _ _ => abs_nonneg _)) (abs_nonneg _)
    exact zero_lt_one.trans_le (by
      simpa only [hZero, one_pow] using hSq.le_tsum 0 (fun _ _ => sq_nonneg _))
  refine ⟨⟨fun t => measurable_const.add (hXm t), fun t => (memLp_const m).add (hStat.memLp t),
    fun t => (hYMean t).trans (hYMean 0).symm, ?_⟩, hYMean, hYAC, ?_, ?_, ?_⟩
  · intro t k
    rw [hYCov, hYCov, covariance_comm (X t), covariance_comm (X 0), hStat.cov_shift]
  · intro hσ k
    rw [hYAC, hYAC, Int.natAbs_zero]
    simp only [add_zero, ← pow_two]
    field_simp [hσ.ne', hPos.ne']
  · simp_rw [hYAC, abs_mul]
    exact hSummable.mul_left _
  · simp_rw [hYAC, tsum_mul_left]
    rw [hTotal]

/-- ECON Result (14.21 moments of infinite-order moving average process).
The mean-square limit of the filter agrees almost surely with the almost-sure
series `linearFilter`, whenever that series converges almost surely. -/
theorem result_14_21_moments_infinite_order_moving_ae_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : ℕ → ℝ} {e X : ℤ → Ω → ℝ} {σ : ℝ} (he : WhiteNoise P e σ)
    (hXm : ∀ t, Measurable (X t)) (hLin : IsLinearProcessOf a X e P)
    (hSum : ∀ᵐ ω ∂P, ∀ t : ℤ, Summable (fun j : ℕ => a j * e (t - j) ω)) (t : ℤ) :
    X t =ᵐ[P] linearFilter a e t := by
  let S : ℕ → Ω → ℝ := fun N ω => ∑ j ∈ Finset.range N, a j * e (t - (j : ℤ)) ω
  have hL2 := hLin.tendsto_eLpNorm (fun s => (hXm s).aestronglyMeasurable)
    (fun s => (he.memLp s).aestronglyMeasurable) t
  have hL2' : Tendsto (fun N => eLpNorm (S N - X t) 2 P) atTop (𝓝 0) :=
    hL2.congr fun N => eLpNorm_sub_comm (X t) (S N) 2 P
  have hMeas : TendstoInMeasure P S atTop (X t) :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hL2'
  obtain ⟨ns, hns, hae⟩ := hMeas.exists_seq_tendsto_ae
  filter_upwards [hae, hSum] with ω h1 h2
  have h3 : Tendsto (fun N => S N ω) atTop (𝓝 (linearFilter a e t ω)) :=
    (h2 t).hasSum.tendsto_sum_nat
  exact tendsto_nhds_unique h1 (h3.comp hns.tendsto_atTop)

set_option maxHeartbeats 1000000 in
/-- ECON Result (14.21 moments of infinite-order moving average process).
For every measurable mean-square limit `X` of an absolutely summable filter of
white noise (no normalization of the leading coefficient), `Y = m + X` has the
stated mean, autocovariances, autocorrelations and long-run variance, and is
strictly stationary (ergodic) whenever the white noise is. -/
theorem result_14_21_moments_infinite_order_moving_of_linearProcess
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : ℕ → ℝ} (hA : Summable (fun j => |a j|))
    {e X : ℤ → Ω → ℝ} {σ : ℝ} (he : WhiteNoise P e σ) (m : ℝ)
    (hXm : ∀ t, Measurable (X t)) (hLin : IsLinearProcessOf a X e P) :
    let Y := fun t ω => m + X t ω
    CovarianceStationary P Y ∧
      (∀ t, (∫ ω, Y t ω ∂P) = m) ∧
      (∀ k : ℤ, autocovariance P Y k = σ * ∑' j, a j * a (j + k.natAbs)) ∧
      (∀ (_hσ : 0 < σ) (_ha : ∃ j, a j ≠ 0) (k : ℤ), autocovariance P Y k / autocovariance P Y 0 =
        (∑' j, a j * a (j + k.natAbs)) / (∑' j, (a j) ^ 2)) ∧
      Summable (fun k : ℤ => |autocovariance P Y k|) ∧
      (∑' k : ℤ, autocovariance P Y k) = σ * (∑' j, a j) ^ 2 ∧
      (StrictlyStationary P e → StrictlyStationary P Y) ∧
      (ErgodicProcess P e → ErgodicProcess P Y) := by
  intro Y
  obtain ⟨hStat, hCov⟩ := hLin.isStationary hA (whiteNoise_statLean he) hXm
  have hYMean (t : ℤ) : (∫ ω, Y t ω ∂P) = m := by
    change (∫ ω, m + X t ω ∂P) = _
    rw [integral_add (integrable_const _) ((hStat.memLp t).integrable (by norm_num)),
      integral_const, probReal_univ, one_smul, linear_process_zero_mean he hA hLin hXm t, add_zero]
  have hYCov (s t : ℤ) : cov[Y s, Y t; P] = cov[X s, X t; P] := by
    change cov[fun ω => m + X s ω, fun ω => m + X t ω; P] = _
    rw [covariance_const_add_left ((hStat.memLp s).integrable (by norm_num)),
      covariance_const_add_right ((hStat.memLp t).integrable (by norm_num))]
  have hYAC (k : ℤ) : autocovariance P Y k = σ * ∑' j, a j * a (j + k.natAbs) := by
    rw [autocovariance, hYCov, covariance_comm]
    exact hCov k
  obtain ⟨hSummable, hTotal⟩ := lag_convolution_summable_and_sum hA
  -- the almost-sure series version of the process
  let φ := fun z : ℕ → ℝ => m + ∑' j : ℕ, a j * z j
  have hφ : Measurable φ :=
    measurable_const.add (Measurable.tsum fun j => measurable_const.mul (measurable_pi_apply j))
  have hLaw (hS : StrictlyStationary P e) :
      processLaw P Y = processLaw P (fun t ω => φ (fun k : ℕ => e (t - k) ω)) := by
    have hInt : Integrable (e 0) P := (he.memLp 0).integrable one_le_two
    obtain ⟨hSum, _⟩ := theorem_14_3 he.measurable hS hInt hA
    have hAE (t : ℤ) := result_14_21_moments_infinite_order_moving_ae_eq he hXm hLin hSum t
    unfold processLaw
    apply Measure.map_congr
    filter_upwards [ae_all_iff.mpr hAE] with ω hω
    funext t
    change m + X t ω = m + linearFilter a e t ω
    rw [hω t]
  refine ⟨⟨fun t => measurable_const.add (hXm t), fun t => (memLp_const m).add (hStat.memLp t),
    fun t => (hYMean t).trans (hYMean 0).symm, ?_⟩, hYMean, hYAC, ?_, ?_, ?_, ?_, ?_⟩
  · intro t k
    rw [hYCov, hYCov, covariance_comm (X t), covariance_comm (X 0), hStat.cov_shift]
  · intro hσ _ha k
    rw [hYAC, hYAC, Int.natAbs_zero]
    simp only [add_zero, ← pow_two]
    rw [mul_div_mul_left _ _ hσ.ne']
  · simp_rw [hYAC, abs_mul]
    exact hSummable.mul_left _
  · simp_rw [hYAC, tsum_mul_left]
    rw [hTotal]
  · intro hS
    have h := theorem_14_2 he.measurable hS hφ
    unfold StrictlyStationary at h ⊢
    rw [hLaw hS]
    exact h
  · intro hE
    have h := theorem_14_5 he.measurable hE hφ
    unfold ErgodicProcess at h ⊢
    rw [hLaw hE.toMeasurePreserving]
    exact h

/-- ECON Result (14.22 AR(1) moments and autocorrelations).
Under white-noise innovations, a stable AR(1) has its geometric
autocovariances and autocorrelations. The centered process is the
mean-square geometric-filter solution. -/
theorem result_14_22_ar_1_moments_autocorrelations
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {e X : ℤ → Ω → ℝ} {σ : ℝ} (he : WhiteNoise P e σ)
    {b : ℝ} (hb : |b| < 1) (c : ℝ) (hXm : ∀ t, Measurable (X t))
    (hLin : IsLinearProcessOf (fun j : ℕ => b ^ j) X e P) :
    let Y := fun t ω => c / (1 - b) + X t ω
    (∀ t, (∫ ω, Y t ω ∂P) = c / (1 - b)) ∧
    (∀ k : ℤ, autocovariance P Y k = b ^ k.natAbs * σ / (1 - b ^ 2)) ∧
    (∀ (_hσ : 0 < σ) (k : ℤ), autocovariance P Y k / autocovariance P Y 0 = b ^ k.natAbs) := by
  intro Y
  have hAbs : Summable (fun j : ℕ => |b ^ j|) := by
    simp only [abs_pow]
    exact (theorem_14_20 b hb).2
  obtain ⟨hStat, hCov⟩ := hLin.isStationary hAbs (whiteNoise_statLean he) hXm
  have hb₂ : |b ^ 2| < 1 := by
    rw [abs_pow, ← one_pow 2]
    exact pow_lt_pow_left₀ hb (abs_nonneg _) (by norm_num)
  have hDen : 0 < 1 - b ^ 2 := sub_pos.mpr ((le_abs_self _).trans_lt hb₂)
  have hGeo (k : ℤ) :
      (∑' j : ℕ, b ^ j * b ^ (j + k.natAbs)) = b ^ k.natAbs * (1 - b ^ 2)⁻¹ := by
    have hEq (j : ℕ) : b ^ j * b ^ (j + k.natAbs) = b ^ k.natAbs * (b ^ 2) ^ j := by
      rw [pow_add, pow_two, mul_pow]
      ring
    simp_rw [hEq, tsum_mul_left]
    rw [(theorem_14_20 (b ^ 2) hb₂).1.tsum_eq]
  have hYCov (k : ℤ) : autocovariance P Y k = b ^ k.natAbs * σ / (1 - b ^ 2) := by
    unfold autocovariance
    change cov[fun ω => c / (1 - b) + X 0 ω, fun ω => c / (1 - b) + X k ω; P] = _
    rw [covariance_const_add_left ((hStat.memLp 0).integrable (by norm_num)),
      covariance_const_add_right ((hStat.memLp k).integrable (by norm_num)),
      covariance_comm]
    have h := hCov k
    unfold acvf at h
    rw [h, hGeo, div_eq_mul_inv]
    ring
  refine ⟨fun t => ?_, hYCov, ?_⟩
  · change (∫ ω, c / (1 - b) + X t ω ∂P) = _
    rw [integral_add (integrable_const _) ((hStat.memLp t).integrable (by norm_num)),
      integral_const, probReal_univ, one_smul, linear_process_zero_mean he hAbs hLin hXm t, add_zero]
  · intro hσ k
    rw [hYCov, hYCov, Int.natAbs_zero, pow_zero, one_mul]
    field_simp [hDen.ne', hσ.ne']

end Hansen_METRICS.Ch14
