import Hansen_METRICS.Ch14.InfiniteMovingAverage
import Hansen_METRICS.Ch14.Autoregression
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

noncomputable section

open Filter MeasureTheory ProbabilityTheory ENNReal
open scoped ENNReal Topology

namespace Hansen_METRICS.Ch17

private theorem whiteNoise_integral_abs_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e : ℤ → Ω → ℝ} {v : ℝ} (he : Ch14.WhiteNoise P e v) (t : ℤ) :
    ∫ ω, |e t ω| ∂P ≤ v + 1 := by
  have h := he.variance t
  rw [variance_eq_integral (he.measurable t).aemeasurable, he.mean_zero] at h
  simp only [sub_zero] at h
  calc
    _ ≤ ∫ ω, (e t ω) ^ 2 + (1 : ℝ) ∂P :=
      integral_mono ((he.memLp t).integrable one_le_two).abs
        ((he.memLp t).integrable_sq.add (integrable_const _)) (fun ω => by
          have h1 := sq_nonneg (|e t ω| - 1)
          rw [sub_sq, sq_abs] at h1
          nlinarith [abs_nonneg (e t ω)])
    _ = _ := by rw [integral_add (he.memLp t).integrable_sq (integrable_const _), h]; simp

private theorem geometric_filter_summable_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e : ℤ → Ω → ℝ} {v α : ℝ} (hα : |α| < 1)
    (he : Ch14.WhiteNoise P e v) (t : ℤ) :
    ∀ᵐ ω ∂P, Summable (fun j : ℕ => α ^ j * e (t - j) ω) := by
  let F := fun (j : ℕ) (ω : Ω) => α ^ j * e (t - j) ω
  have hf (j : ℕ) : Integrable (F j) P := ((he.memLp (t - j)).integrable one_le_two).const_mul _
  have hNon (j : ℕ) : 0 ≤ ∫ ω, ‖F j ω‖ ∂P := integral_nonneg fun _ => norm_nonneg _
  have hBound (j : ℕ) : (∫ ω, ‖F j ω‖ ∂P) ≤ |α| ^ j * (v + 1) := by
    simp only [F, Real.norm_eq_abs, abs_mul, abs_pow, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (whiteNoise_integral_abs_bound he (t - j)) (by positivity)
  have hSummable : Summable (fun j => ∫ ω, ‖F j ω‖ ∂P) :=
    ((Ch14.theorem_14_20 α hα).2.mul_right _).of_nonneg_of_le hNon hBound
  have hEn (j : ℕ) : (∫⁻ ω, ‖F j ω‖ₑ ∂P) = ‖∫ ω, ‖F j ω‖ ∂P‖ₑ := by
    dsimp [enorm]
    rw [lintegral_coe_eq_integral _ (hf j).norm, coe_nnreal_eq]
    simp only [coe_nnnorm, Real.norm_eq_abs]
    rw [abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  have hNe : (∑' j, ∫⁻ ω, ‖F j ω‖ₑ ∂P) ≠ ∞ := by
    simp_rw [hEn]
    exact ENNReal.tsum_coe_ne_top_iff_summable.mpr (NNReal.summable_coe.mp hSummable.abs)
  have hm (j : ℕ) : AEMeasurable (fun ω => ‖F j ω‖ₑ) P := (hf j).aestronglyMeasurable.enorm
  rw [← lintegral_tsum hm] at hNe
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hm) hNe] with ω hω
  exact Summable.of_nnnorm (ENNReal.tsum_coe_ne_top_iff_summable.mp hω.ne)

private theorem stationary_second_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℤ → Ω → ℝ} (h : Ch14.CovarianceStationary P Y) (t : ℤ) :
    (∫ ω, Y t ω ^ 2 ∂P) = ∫ ω, Y 0 ω ^ 2 ∂P := by
  have hcov : cov[Y t, Y t; P] = cov[Y 0, Y 0; P] := by
    simpa only [add_zero] using h.covariance_lag t 0
  rw [covariance_eq_sub (h.memLp t) (h.memLp t), covariance_eq_sub (h.memLp 0) (h.memLp 0),
    h.mean_eq t] at hcov
  simpa only [Pi.mul_apply, ← sq, sub_left_inj] using hcov

private theorem stationary_ar1_unique {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y W e : ℤ → Ω → ℝ} {u a : ℝ} (ha : |a| < 1)
    (hY : Ch14.CovarianceStationary P Y) (hW : Ch14.CovarianceStationary P W)
    (hYr : Ch14.SatisfiesAR1 P u a Y e) (hWr : Ch14.SatisfiesAR1 P u a W e) (t : ℤ) :
    W t =ᵐ[P] Y t := by
  let D := fun s ω => W s ω - Y s ω
  have hd (s : ℤ) : MemLp (D s) 2 P := (hW.memLp s).sub (hY.memLp s)
  have hRec (s : ℤ) : ∀ᵐ ω ∂P, D s ω = a * D (s - 1) ω := by
    filter_upwards [hWr s, hYr s] with ω hw hy
    simp only [D, hw, hy]
    ring
  have hIter (n : ℕ) : ∀ᵐ ω ∂P, D t ω = a ^ n * D (t - n) ω := by
    induction n with
    | zero => simp
    | succ n hn =>
      filter_upwards [hn, hRec (t - n)] with ω h₁ h₂
      rw [h₁, h₂, pow_succ, mul_assoc, Nat.cast_succ, sub_add_eq_sub_sub]
  let C := 2 * ((∫ ω, W 0 ω ^ 2 ∂P) + ∫ ω, Y 0 ω ^ 2 ∂P)
  have hBound (s : ℤ) : (∫ ω, D s ω ^ 2 ∂P) ≤ C := by
    calc
      _ ≤ ∫ ω, 2 * (W s ω ^ 2 + Y s ω ^ 2) ∂P :=
        integral_mono (hd s).integrable_sq
          (((hW.memLp s).integrable_sq.add (hY.memLp s).integrable_sq).const_mul _)
          (fun ω => by dsimp [D]; nlinarith [sq_nonneg (W s ω + Y s ω)])
      _ = _ := by
        rw [integral_const_mul, integral_add (hW.memLp s).integrable_sq (hY.memLp s).integrable_sq,
          stationary_second_eq hW s, stationary_second_eq hY s]
  have hI (n : ℕ) : (∫ ω, D t ω ^ 2 ∂P) ≤ (a ^ 2) ^ n * C := by
    calc
      _ = ∫ ω, (a ^ 2) ^ n * D (t - n) ω ^ 2 ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [hIter n] with ω h
        rw [h, mul_pow, pow_right_comm a n 2]
      _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hBound _) (by positivity)
  have hA : a ^ 2 < 1 := by
    rw [← sq_abs, ← one_pow 2]
    exact pow_lt_pow_left₀ ha (abs_nonneg _) (by norm_num)
  have hp : Tendsto (fun n : ℕ => (a ^ 2) ^ n * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg a) hA).mul_const C
  have hzero : (∫ ω, D t ω ^ 2 ∂P) = 0 := le_antisymm
    (le_of_tendsto_of_tendsto' tendsto_const_nhds hp hI) (integral_nonneg fun _ => sq_nonneg _)
  have he : (fun ω => D t ω ^ 2) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ => sq_nonneg _)
      (hd t).integrable_sq).mp hzero
  filter_upwards [he] with ω hω
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hω)

/-- ECON Result (17.36 stationary representation and conditional moments of panel AR(1)).
In the law conditional on the fixed unit effect, the stationary autoregression
is the geometric filter of the idiosyncratic white noise plus the conditional
mean. The representation holds almost surely and in L². -/
theorem result_17_36_stationary_representation_conditional_moments
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {e : ℤ → Ω → ℝ} {v α : ℝ} (hα : |α| < 1)
    (he : Ch14.WhiteNoise P e v) (u : ℝ) :
    ∃ Y : ℤ → Ω → ℝ, Ch14.CovarianceStationary P Y ∧
      Ch14.SatisfiesAR1 P u α Y e ∧
      (∀ᵐ ω ∂P, ∀ t : ℤ, Summable (fun j : ℕ => α ^ j * e (t - j) ω) ∧
        Y t ω = u / (1 - α) + ∑' j : ℕ, α ^ j * e (t - j) ω) ∧
      (∀ t : ℤ, Tendsto (fun n : ℕ => eLpNorm
        (fun ω => Y t ω - (u / (1 - α) + ∑ j ∈ Finset.range n, α ^ j * e (t - j) ω)) 2 P)
        atTop (𝓝 0)) ∧
      (∀ t, (∫ ω, Y t ω ∂P) = u / (1 - α)) ∧
      (∀ (t : ℤ) (k : ℕ), cov[Y t, Y (t - k); P] = α ^ k * v / (1 - α ^ 2)) ∧
      (∀ W, Ch14.CovarianceStationary P W → Ch14.SatisfiesAR1 P u α W e → ∀ t, W t =ᵐ[P] Y t) := by
  have ha : Summable (fun j : ℕ => |α ^ j|) := by
    simpa only [abs_pow] using (Ch14.theorem_14_20 α hα).2
  obtain ⟨X, hX, hLin, hStat, hMean, _⟩ :=
    Ch14.result_14_21_moments_infinite_order_moving ha (pow_zero α) he (u / (1 - α))
  let Y := fun t ω => u / (1 - α) + X t ω
  have hL (t : ℤ) : Tendsto (fun n : ℕ => eLpNorm
      (fun ω => X t ω - ∑ j ∈ Finset.range n, α ^ j * e (t - j) ω) 2 P) atTop (𝓝 0) :=
    hLin.tendsto_eLpNorm (fun s => (hX s).aestronglyMeasurable)
      (fun s => (he.measurable s).aestronglyMeasurable) t
  have hSumm (t : ℤ) := geometric_filter_summable_ae hα he t
  have hS (t : ℤ) : X t =ᵐ[P] fun ω => ∑' j : ℕ, α ^ j * e (t - j) ω := by
    let F := fun (n : ℕ) ω => ∑ j ∈ Finset.range n, α ^ j * e (t - j) ω
    have hT₁ : TendstoInMeasure P F atTop (X t) := by
      apply tendstoInMeasure_of_tendsto_eLpNorm (p := (2 : ℝ≥0∞)) (by norm_num)
      exact (hL t).congr fun n => eLpNorm_sub_comm _ _ _ _
    have hT₂ : TendstoInMeasure P F atTop (fun ω => ∑' j : ℕ, α ^ j * e (t - j) ω) := by
      apply tendstoInMeasure_of_tendsto_ae
      · intro n
        dsimp [F]
        exact (Finset.measurable_sum (Finset.range n) fun (j : ℕ) _ =>
          (he.measurable (t - (j : ℤ))).const_mul (α ^ j)).aestronglyMeasurable
      · filter_upwards [hSumm t] with ω hω
        exact hω.hasSum.tendsto_sum_nat
    exact tendstoInMeasure_ae_unique hT₁ hT₂
  have hRep : ∀ᵐ ω ∂P, ∀ t : ℤ, Summable (fun j : ℕ => α ^ j * e (t - j) ω) ∧
      Y t ω = u / (1 - α) + ∑' j : ℕ, α ^ j * e (t - j) ω :=
    ae_all_iff.mpr fun t => by
      filter_upwards [hSumm t, hS t] with ω hs hv
      exact ⟨hs, congrArg (fun x => u / (1 - α) + x) hv⟩
  have hAR : Ch14.SatisfiesAR1 P u α Y e := by
    intro t
    filter_upwards [hRep] with ω hω
    have hSeries : (∑' j : ℕ, α ^ j * e (t - j) ω) =
        e t ω + α * ∑' j : ℕ, α ^ j * e (t - 1 - j) ω := by
      rw [(hω t).1.tsum_eq_zero_add]
      simp only [pow_zero, Nat.cast_zero, sub_zero, one_mul]
      congr 1
      rw [← tsum_mul_left]
      exact tsum_congr fun j => by
        rw [pow_succ', Nat.cast_succ, sub_add_eq_sub_sub, mul_assoc,
          show t - (j : ℤ) - 1 = t - 1 - j by ring]
    have hDen : 1 - α ≠ 0 := by linarith [(abs_lt.mp hα).2]
    rw [(hω t).2, (hω (t - 1)).2, hSeries]
    field_simp
    ring

  refine ⟨Y, hStat, hAR, hRep, ?_, hMean, ?_, fun _ hW hWr t =>
    stationary_ar1_unique hα hStat hW hAR hWr t⟩
  · intro t
    simpa only [Y, add_sub_add_left_eq_sub] using hL t
  · intro t k
    rw [hStat.covariance_eq, show t - (k : ℤ) - t = -(k : ℤ) by ring]
    have hh := (Ch14.result_14_22_ar_1_moments_autocorrelations he hα u hX hLin).2.1 (-(k : ℤ))
    simpa only [Y, Int.natAbs_neg, Int.natAbs_natCast] using hh

end Hansen_METRICS.Ch17
