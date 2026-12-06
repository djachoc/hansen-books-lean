import Hansen_METRICS.AppB.TailAndMaximalInequalities
import Hansen_METRICS.Ch10.BootstrapCLTAndVariance
import Hansen_METRICS.Ch10.BootstrapGrowth
import Mathlib.Probability.Distributions.Gaussian.Fernique

noncomputable section

open Filter Set Function MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology BoundedContinuousFunction Matrix

namespace Hansen_METRICS.Ch10

set_option maxHeartbeats 1700000 in
/-- ECON Theorem 10.10. A bounded empirical second moment controls every
fixed integer moment of order at least two for the normalized scalar Efron mean. -/
theorem efron_scalar_moment_le {n r : ℕ} (hn : 0 < n) (hr : 2 ≤ r) (z : Fin n → ℝ)
    {B : ℝ} (hB : 1 ≤ B) (hz : (n : ℝ)⁻¹ * ∑ j, (z j) ^ 2 ≤ B) :
    ∫ ι, |Real.sqrt n * (ch10_bootstrapMean z ι - ch10_sampleMean z)| ^ r
        ∂(ch10j_efronIndexMeasure n) ≤
      AppB.rosenthalConst r * (B ^ ((r : ℝ) / 2) + B ^ (r - 2) * B) := by
  let μ := ch10j_efronIndexMeasure n
  let s := Real.sqrt (n : ℝ)
  let c := ch10_sampleMean z
  let w := fun j : Fin n => s⁻¹ * (z j - c)
  let X := fun (i : Fin n) (ι : Fin n → Fin n) => w (ι i)
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hs : 0 < s := Real.sqrt_pos.mpr hnR
  have hs2 : s ^ 2 = (n : ℝ) := Real.sq_sqrt hnR.le
  have hrR : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hCentral : ∑ j, w j ^ 2 = ch10_sampleCentralMoment z 2 := by
    unfold ch10_sampleCentralMoment
    simp only [w, mul_pow, inv_pow, hs2, Finset.mul_sum, c]
  have hCenLe : ∑ j, w j ^ 2 ≤ B := by
    rw [hCentral, ch10c_centralMoment_two hn z]
    linarith [sq_nonneg ((n : ℝ)⁻¹ * ∑ j, z j)]
  have hw (j : Fin n) : |w j| ≤ B := by
    have h := (Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => sq_nonneg (w j))
      (Finset.mem_univ j)).trans hCenLe
    have h' : w j ^ 2 ≤ B ^ 2 := h.trans (by nlinarith [mul_nonneg hB0 (sub_nonneg.mpr hB)])
    simpa only [sq_le_sq, abs_of_nonneg hB0] using h'
  have hindep : iIndepFun X μ := by
    have := ch10j_isProbabilityMeasure_uniformFin hn
    exact iIndepFun_pi (μ := fun _ : Fin n => ch10j_uniformFin n) (X := fun _ => w)
      (fun _ => (measurable_of_finite w).aemeasurable)
  have hmeas (i : Fin n) : Measurable (X i) := measurable_of_finite _
  have hLp (i : Fin n) : MemLp (X i) (ENNReal.ofReal (max (r : ℝ) 2)) μ :=
    MemLp.of_bound (hmeas i).aestronglyMeasurable B
      (Eventually.of_forall fun ι => by simpa only [Real.norm_eq_abs] using hw (ι i))
  have hμ (i : Fin n) : (∫ ι, X i ι ∂μ) = 0 := by
    change (∫ ι, w (ι i) ∂(ch10j_efronIndexMeasure n)) = 0
    rw [ch10_integral_efron_coord]
    simp only [w, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, c, ch10_sampleMean, smul_eq_mul]
    field_simp [hnR.ne']
    ring
  have hSq (i : Fin n) : (∫ ι, (X i ι) ^ 2 ∂μ) = (n : ℝ)⁻¹ * ∑ j, (w j) ^ 2 :=
    ch10_integral_efron_coord i (fun j => w j ^ 2)
  have hS : (∑ i : Fin n, ∫ ι, (X i ι) ^ 2 ∂μ) = ∑ j, (w j) ^ 2 := by
    simp only [hSq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hnR.ne']
  have hAbsMoment (i : Fin n) :
      (∫ ι, |X i ι| ^ r ∂μ) ≤ B ^ (r - 2) * ∫ ι, (X i ι) ^ 2 ∂μ := by
    rw [← integral_const_mul]
    apply integral_mono Integrable.of_finite Integrable.of_finite
    intro ι
    change |X i ι| ^ r ≤ B ^ (r - 2) * (X i ι) ^ 2
    have he : |X i ι| ^ r = |X i ι| ^ (r - 2) * (X i ι) ^ 2 := by
      rw [← sq_abs (X i ι), ← pow_add, Nat.sub_add_cancel hr]
    rw [he]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hw (ι i)) _) (sq_nonneg _)
  have hTotal : (∑ i : Fin n, ∫ ι, |X i ι| ^ r ∂μ) ≤ B ^ (r - 2) * B := by
    calc
      _ ≤ ∑ i : Fin n, B ^ (r - 2) * ∫ ι, (X i ι) ^ 2 ∂μ :=
        Finset.sum_le_sum fun i _ => hAbsMoment i
      _ ≤ _ := by
        rw [← Finset.mul_sum, hS]
        exact mul_le_mul_of_nonneg_left hCenLe (pow_nonneg hB0 _)
  have hR := AppB.result_rosenthal_s_inequality_b hrR hindep hLp hμ
  simp_rw [Real.rpow_natCast] at hR
  have hRepr (ι : Fin n → Fin n) :
      Real.sqrt n * (ch10_bootstrapMean z ι - ch10_sampleMean z) = ∑ i : Fin n, X i ι := by
    change s * (ch10_bootstrapMean z ι - c) = _
    simp only [ch10_bootstrapMean, ch10_sampleMean, ch10_resample, smul_eq_mul,
      X, w, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hnR.ne', hs.ne']
    rw [hs2]
  simp_rw [hRepr]
  refine hR.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ hTotal) ?_)
  · rw [hS]
    exact Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => sq_nonneg _) hCenLe (by positivity)
  · unfold AppB.rosenthalConst AppB.mzConst AppB.khintchineConst
    split_ifs <;> positivity

set_option maxHeartbeats 1400000 in
/-- ECON Theorem 10.10. The empirical second moment gives a deterministic
upper bound for any even moment of the normalized vector bootstrap mean. -/
theorem efron_vector_moment_le {Ω : Type*} [MeasurableSpace Ω] {m n s : ℕ}
    (hn : 0 < n) (hs : 0 < s)
    (W : ℕ → Ω → EuclideanSpace ℝ (Fin m)) (ω : Ω) {B : ℝ} (hB : 1 ≤ B)
    (hW : (n : ℝ)⁻¹ * ∑ j : Fin n, ‖W j ω‖ ^ 2 ≤ B) :
    ∫ ι, ‖ch10c_bootMeanRoot W n ω ι‖ ^ (2 * s) ∂(ch10c_efronKernel Ω n ω) ≤
      (m : ℝ) ^ s * ((m : ℝ) * (AppB.rosenthalConst (2 * s : ℕ) *
        (B ^ (((2 * s : ℕ) : ℝ) / 2) + B ^ (2 * s - 2) * B))) := by
  let Z := ch10c_bootMeanRoot W n ω
  let M := ch10j_efronIndexMeasure n
  let C := AppB.rosenthalConst (2 * s : ℕ) *
    (B ^ (((2 * s : ℕ) : ℝ) / 2) + B ^ (2 * s - 2) * B)
  have hCoord (i : Fin m) (ι : Fin n → Fin n) :
      Z ι i = Real.sqrt n * (ch10_bootstrapMean (fun j : Fin n => W j ω i) ι -
        ch10_sampleMean (fun j : Fin n => W j ω i)) := by
    simp [Z, ch10c_bootMeanRoot, ch10c_bootMean, ch10c_sampleMean,
      ch10_bootstrapMean, ch10_sampleMean, ch10_resample, Finset.sum_apply]
  have hMom (i : Fin m) : (∫ ι, |Z ι i| ^ (2 * s) ∂M) ≤ C := by
    simp_rw [hCoord]
    apply efron_scalar_moment_le hn (by omega) _ hB
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg n))) hW
    exact Finset.sum_le_sum fun j _ => by
      rw [← sq_abs (W j ω i)]
      exact pow_le_pow_left₀ (abs_nonneg _) (ch10c_abs_coord_le (W j ω) i) _
  change (∫ ι, ‖Z ι‖ ^ (2 * s) ∂M) ≤ (m : ℝ) ^ s * ((m : ℝ) * C)
  have hBound : (∫ ι, ‖Z ι‖ ^ (2 * s) ∂M) ≤
      ∫ ι, (m : ℝ) ^ s * ∑ i : Fin m, |Z ι i| ^ (2 * s) ∂M :=
    integral_mono Integrable.of_finite Integrable.of_finite fun ι => euclidean_even_norm_le hs _
  rw [integral_const_mul, integral_finsetSum Finset.univ
    (f := fun i ι => |Z ι i| ^ (2 * s)) (fun _ _ => Integrable.of_finite)] at hBound
  refine hBound.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) (fun i _ => hMom i)

set_option maxHeartbeats 1000000 in
/-- ECON Theorem 10.10. Tight conditional fourth moments imply conditional
uniform integrability of the squared bootstrap root and hence variance consistency. -/
theorem efron_covariance_of_fourth_tight {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    {P : Measure Ω} {V : Matrix (Fin k) (Fin k) ℝ} (hV : V.PosSemidef)
    {Z : ∀ n, Ω → (Fin n → Fin n) → EuclideanSpace ℝ (Fin k)}
    (hd : TendstoInDistStarBC P (ch10c_efronKernel Ω) Z (multivariateGaussian 0 V))
    (hFour : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ᶠ n in atTop,
      P {ω | C < ∫ ι, ‖Z n ω ι‖ ^ 4 ∂(ch10c_efronKernel Ω n ω)} ≤ ENNReal.ofReal δ) :
    ∀ i j : Fin k, TendstoInProbStar P (ch10c_efronKernel Ω)
      (fun n ω _ => ch10c_bootCov (ch10c_efronKernel Ω) Z n ω i j) (fun _ => V i j) := by
  have hUI : ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∃ M : ℝ, ∀ᶠ n in atTop,
      P {ω | ε < ∫ ι, ch10c_sqTail M (Z n ω ι) ∂(ch10c_efronKernel Ω n ω)} ≤ ENNReal.ofReal δ := by
    intro ε hε δ hδ
    obtain ⟨C, hC⟩ := hFour δ hδ
    let M := max 1 (C / ε)
    have hM : 0 < M := one_pos.trans_le (le_max_left _ _)
    refine ⟨M, ?_⟩
    filter_upwards [hC] with n hn
    refine (measure_mono ?_).trans hn
    intro ω hω
    have hPt (z : EuclideanSpace ℝ (Fin k)) : ch10c_sqTail M z ≤ ‖z‖ ^ 4 / M := by
      unfold ch10c_sqTail
      rw [Set.indicator_apply]
      split_ifs with h
      · apply (le_div_iff₀ hM).mpr
        change M < ‖z‖ ^ 2 at h
        nlinarith [mul_nonneg (sq_nonneg ‖z‖) (sub_nonneg.mpr h.le)]
      · positivity
    have hLe : (∫ ι, ch10c_sqTail M (Z n ω ι) ∂(ch10c_efronKernel Ω n ω)) ≤
        (∫ ι, ‖Z n ω ι‖ ^ 4 ∂(ch10c_efronKernel Ω n ω)) / M := by
      rw [← integral_div]
      exact integral_mono Integrable.of_finite Integrable.of_finite (fun ι => hPt _)
    have hCM : C ≤ ε * M := by
      calc C = ε * (C / ε) := by field_simp
        _ ≤ ε * M := mul_le_mul_of_nonneg_left (le_max_right _ _) hε.le
    exact hCM.trans_lt ((lt_div_iff₀ hM).mp ((show ε < _ from hω).trans_le hLe))
  have hν2 : Integrable (fun z : EuclideanSpace ℝ (Fin k) => ‖z‖ ^ 2) (multivariateGaussian 0 V) := by
    have h := IsGaussian.memLp_two_id (μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) V)
    simpa [Real.rpow_two] using h.integrable_norm_rpow (by norm_num) (by norm_num)
  have hI : Tendsto (fun n => P {ω | ¬ Integrable (fun ι => ‖Z n ω ι‖ ^ 2)
      (ch10c_efronKernel Ω n ω)}) atTop (𝓝 0) := by
    have hEmpty (n : ℕ) : {ω | ¬ Integrable (fun ι => ‖Z n ω ι‖ ^ 2)
        (ch10c_efronKernel Ω n ω)} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      exact Integrable.of_finite
    simp
  intro i j
  have h := (theorem_10_9 (fun _ _ => measurable_of_finite _) hd hUI hI hν2).2 i j
  have hGauss : MemLp id 2 (multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) V) :=
    IsGaussian.memLp_two_id
  have hCoord (c : Fin k) : MemLp (fun z : EuclideanSpace ℝ (Fin k) => z c) 2
      (multivariateGaussian 0 V) :=
    hGauss.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) c)
  have hEq : ch10c_lawCov (multivariateGaussian 0 V) i j = V i j := by
    rw [← covariance_eval_multivariateGaussian hV, covariance_eq_sub (hCoord i) (hCoord j)]
    rfl
  rwa [hEq] at h

end Hansen_METRICS.Ch10
