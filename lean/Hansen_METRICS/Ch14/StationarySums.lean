import Hansen_METRICS.Ch14.SecondMoments
import StatLean.AsymptoticStatistics.ForMathlib.MeanVarConvergence
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace Hansen_METRICS.Ch14

/-- ECON Theorem 14.9. The sample mean over the first `n` observations. -/
def sampleMean14 {Ω E : Type*} [AddCommMonoid E] [SMul ℝ E]
    (Y : ℤ → Ω → E) (n : ℕ) (ω : Ω) : E :=
  (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Y i ω

/-- ECON Result (14.13 convergence of normalized sample mean variance).
The sample sum normalized by the square root of sample size. -/
def normalizedSampleSum14 {Ω E : Type*} [AddCommMonoid E] [SMul ℝ E]
    (Y : ℤ → Ω → E) (n : ℕ) (ω : Ω) : E :=
  (Real.sqrt n)⁻¹ • ∑ i ∈ Finset.range n, Y i ω

private theorem sum_reversed_lags (γ : ℤ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, γ ((n : ℤ) - (i : ℤ))) =
      ∑ k ∈ Finset.range n, γ ((k : ℤ) + 1) := by
  rw [← Finset.sum_range_reflect (fun k => γ ((k : ℤ) + 1)) n]
  refine Finset.sum_congr rfl fun i hi => ?_
  congr 1
  have h := Finset.mem_range.mp hi
  omega

private theorem weightedCrossSum_succ (g : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (((n + 1 : ℕ) : ℝ) - ((k : ℝ) + 1)) * g k) =
    (∑ k ∈ Finset.range n, ((n : ℝ) - ((k : ℝ) + 1)) * g k) + ∑ k ∈ Finset.range n, g k := by
  rw [Finset.sum_range_succ]
  simp only [Nat.cast_add, Nat.cast_one, sub_self, zero_mul, add_zero, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

set_option maxHeartbeats 1200000 in
private theorem stationary_covariance_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Y Z : ℤ → Ω → ℝ} (hY : ∀ t, MemLp (Y t) 2 P)
    (hZ : ∀ t, MemLp (Z t) 2 P) {γ : ℤ → ℝ}
    (hγ : ∀ t s, cov[Y t, Z s; P] = γ (s - t)) (n : ℕ) :
    cov[fun ω => ∑ i ∈ Finset.range n, Y i ω, fun ω => ∑ i ∈ Finset.range n, Z i ω; P] =
      (n : ℝ) * γ 0 + ∑ k ∈ Finset.range n, ((n : ℝ) - ((k : ℝ) + 1)) *
        (γ ((k : ℤ) + 1) + γ (-((k : ℤ) + 1))) := by
  let S := fun n ω => ∑ i ∈ Finset.range n, Y i ω
  let T := fun n ω => ∑ i ∈ Finset.range n, Z i ω
  have hS (n : ℕ) : MemLp (S n) 2 P := memLp_finsetSum _ (fun i _ => hY i)
  have hT (n : ℕ) : MemLp (T n) 2 P := memLp_finsetSum _ (fun i _ => hZ i)
  change cov[S n, T n; P] = _
  induction n with
  | zero =>
    change cov[(0 : Ω → ℝ), (0 : Ω → ℝ); P] = _
    simp
  | succ n ih =>
    have hs : S (n + 1) = S n + Y n := by funext ω; exact Finset.sum_range_succ _ _
    have ht : T (n + 1) = T n + Z n := by funext ω; exact Finset.sum_range_succ _ _
    rw [hs, ht, covariance_add_left (hS n) (hY n) ((hT n).add (hZ n)),
      covariance_add_right (hS n) (hT n) (hZ n), covariance_add_right (hY n) (hT n) (hZ n)]
    have hfirst : cov[S n, Z n; P] = ∑ k ∈ Finset.range n, γ ((k : ℤ) + 1) := by
      change cov[fun ω => ∑ i ∈ Finset.range n, Y i ω, Z n; P] = _
      rw [covariance_fun_sum_left' (s := Finset.range n) (X := fun i : ℕ => Y i)
        (fun i _ => hY i) (hZ n)]
      simp_rw [hγ]
      exact sum_reversed_lags γ n
    have hsecond : cov[Y n, T n; P] = ∑ k ∈ Finset.range n, γ (-((k : ℤ) + 1)) := by
      change cov[Y n, fun ω => ∑ i ∈ Finset.range n, Z i ω; P] = _
      rw [covariance_fun_sum_right' (s := Finset.range n) (X := fun i : ℕ => Z i)
        (fun i _ => hZ i) (hY n)]
      simp_rw [hγ, ← neg_sub (n : ℤ)]
      exact sum_reversed_lags (fun j => γ (-j)) n
    rw [hfirst, hsecond, hγ, sub_self, ih, weightedCrossSum_succ, Finset.sum_add_distrib]
    simp only [Nat.cast_succ]
    ring

private theorem doubleLagSum_eq {g : ℕ → ℝ} (n : ℕ) :
    (∑ k ∈ Finset.range n, ((n : ℝ) - ((k : ℝ) + 1)) * g k) =
      ∑ t ∈ Finset.range n, ∑ k ∈ Finset.range t, g k := by
  induction n with
  | zero => simp
  | succ n ih => rw [weightedCrossSum_succ, ih, Finset.sum_range_succ]

private theorem tendsto_normalized_doubleSum_of_cesaro {g : ℕ → ℝ}
    (h : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, g k) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹ * ∑ t ∈ Finset.range n, ∑ k ∈ Finset.range t, g k)
      atTop (𝓝 0) := by
  let a := fun n : ℕ => (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, g k
  have ha : ∀ n : ℕ, (∑ k ∈ Finset.range n, g k) = (n : ℝ) * a n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · dsimp [a]
      field_simp [(Nat.cast_ne_zero.mpr hn.ne' : (n : ℝ) ≠ 0)]
  have hlim := (h.abs).cesaro
  rw [abs_zero] at hlim
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  change ‖((n : ℝ) ^ 2)⁻¹ * (∑ t ∈ Finset.range n, ∑ k ∈ Finset.range t, g k)‖ ≤
    (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, |a t|
  rw [norm_mul, Real.norm_eq_abs (((n : ℝ) ^ 2)⁻¹), abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
  calc
    _ ≤ ((n : ℝ) ^ 2)⁻¹ * ∑ t ∈ Finset.range n, ‖∑ k ∈ Finset.range t, g k‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (sq_nonneg _))
    _ ≤ ((n : ℝ) ^ 2)⁻¹ * ∑ t ∈ Finset.range n, (n : ℝ) * |a t| := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t ht => ?_) (inv_nonneg.mpr (sq_nonneg _))
      rw [ha t, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg t)]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.mem_range.mp ht).le) (abs_nonneg _)
    _ = _ := by
      rw [← Finset.mul_sum]
      field_simp [hn'.ne']

set_option maxHeartbeats 1200000 in
/-- ECON Result (14.8 variance of sample mean under stationarity).
The finite-sample Toeplitz variance formula and mean-square consistency when
the positive-lag Cesàro mean vanishes. -/
theorem result_14_8_variance_sample_mean_stationarity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℤ → Ω → ℝ} (hY : CovarianceStationary P Y) :
    let γ := autocovariance P Y
    (∀ n : ℕ, 0 < n → variance (sampleMean14 Y n) P = γ 0 / n +
      (2 / n) * ∑ k ∈ Finset.range n, (1 - ((k : ℝ) + 1) / n) * γ ((k : ℤ) + 1)) ∧
    (Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, γ ((k : ℤ) + 1)) atTop (𝓝 0) →
      Tendsto (fun n => variance (sampleMean14 Y n) P) atTop (𝓝 0) ∧
      TendstoInMeasure P (sampleMean14 Y) atTop (fun _ => ∫ ω, Y 0 ω ∂P)) := by
  intro γ
  have hSum (n : ℕ) : MemLp (fun ω => ∑ i ∈ Finset.range n, Y i ω) 2 P :=
    memLp_finsetSum _ (fun i _ => hY.memLp i)
  have hVar (n : ℕ) : variance (sampleMean14 Y n) P = ((n : ℝ) ^ 2)⁻¹ *
      ((n : ℝ) * γ 0 + 2 * ∑ k ∈ Finset.range n, ((n : ℝ) - ((k : ℝ) + 1)) * γ ((k : ℤ) + 1)) := by
    change variance (fun ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Y i ω) P = _
    rw [variance_const_mul, ← covariance_self (hSum n).aemeasurable,
      stationary_covariance_sum hY.memLp hY.memLp hY.covariance_eq]
    have hs : (∑ k ∈ Finset.range n, ((n : ℝ) - ((k : ℝ) + 1)) *
        (γ ((k : ℤ) + 1) + γ (-((k : ℤ) + 1)))) =
        2 * ∑ k ∈ Finset.range n, ((n : ℝ) - ((k : ℝ) + 1)) * γ ((k : ℤ) + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show γ (-((k : ℤ) + 1)) = γ ((k : ℤ) + 1) from hY.autocovariance_neg _]
      ring
    rw [← inv_pow]
    rw [hs]
  constructor
  · intro n hn
    rw [hVar]
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have he : (∑ k ∈ Finset.range n, (1 - ((k : ℝ) + 1) / n) * γ ((k : ℤ) + 1)) =
        (∑ k ∈ Finset.range n, ((n : ℝ) - ((k : ℝ) + 1)) * γ ((k : ℤ) + 1)) / n := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      field_simp [hn']
    rw [he]
    field_simp [hn']
  · intro hc
    have hD := tendsto_normalized_doubleSum_of_cesaro hc
    have hVar₀ : Tendsto (fun n => variance (sampleMean14 Y n) P) atTop (𝓝 0) := by
      have h₀ : Tendsto (fun n : ℕ => γ 0 / n) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hLim := h₀.add (hD.const_mul 2)
      simp only [mul_zero, add_zero] at hLim
      refine hLim.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      rw [hVar n, doubleLagSum_eq]
      field_simp [(Nat.cast_ne_zero.mpr hn.ne' : (n : ℝ) ≠ 0)]
    refine ⟨hVar₀, AsymptoticStatistics.tendstoInMeasure_of_tendsto_mean_of_tendsto_variance
      (fun n => (hSum n).const_mul _) ?_ hVar₀⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    change _ = ∫ ω, (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, Y i ω) ∂P
    rw [integral_const_mul, integral_finsetSum (Finset.range n)
      (f := fun i : ℕ => Y i) (fun i _ => (hY.memLp i).integrable one_le_two)]
    simp_rw [hY.mean_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [(Nat.cast_ne_zero.mpr hn.ne' : (n : ℝ) ≠ 0)]

private theorem tendsto_bartlett {γ : ℤ → ℝ} (h : Summable fun k => |γ k|) :
    Tendsto (fun n : ℕ => γ 0 + ∑ k ∈ Finset.range n, (1 - ((k : ℝ) + 1) / n) *
      (γ ((k : ℤ) + 1) + γ (-((k : ℤ) + 1)))) atTop (𝓝 (∑' k : ℤ, γ k)) := by
  let G₁ := fun k : ℕ => γ ((k : ℤ) + 1)
  let G₂ := fun k : ℕ => γ (-((k : ℤ) + 1))
  let V := fun (n k : ℕ) => if k < n then (1 - ((k : ℝ) + 1) / n) * (G₁ k + G₂ k) else 0
  have h₁ : Summable (fun k => |G₁ k|) := h.comp_injective (fun i j hij => by omega)
  have h₂ : Summable (fun k => |G₂ k|) := h.comp_injective (fun i j hij => by omega)
  have hlim : Tendsto (fun n => ∑' k, V n k) atTop (𝓝 (∑' k, (G₁ k + G₂ k))) := by
    apply tendsto_tsum_of_dominated_convergence (h₁.add h₂)
    · intro k
      have hRate : Tendsto (fun n : ℕ => ((k : ℝ) + 1) / n) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hOne : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
      have hPoint := (hOne.sub hRate).mul_const (G₁ k + G₂ k)
      rw [sub_zero, one_mul] at hPoint
      refine hPoint.congr' ?_
      filter_upwards [eventually_gt_atTop k] with n hn
      simp [V, hn]
    · refine Eventually.of_forall fun n k => ?_
      by_cases hk : k < n
      · have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_le k |>.trans_lt hk)
        have hle : (k : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hk
        have hW₀ : 0 ≤ 1 - ((k : ℝ) + 1) / n := sub_nonneg.mpr ((div_le_one hn).mpr hle)
        have hW₁ : 1 - ((k : ℝ) + 1) / n ≤ 1 := sub_le_self _ (by positivity)
        simp only [V, hk, ↓reduceIte, Real.norm_eq_abs, abs_mul, abs_of_nonneg hW₀]
        exact (mul_le_mul_of_nonneg_right hW₁ (abs_nonneg _)).trans (by simpa only [one_mul] using abs_add_le _ _)
      · simp [V, hk, add_nonneg (abs_nonneg (G₁ k)) (abs_nonneg (G₂ k))]
  have hAbs : Summable γ := (summable_abs_iff.mp h)
  have hga : Summable (fun k : ℕ => γ (k : ℤ)) := hAbs.comp_injective (fun i j hij => by omega)
  have hgb : Summable G₂ := (summable_abs_iff.mp h₂)
  have hTotal : (∑' k : ℤ, γ k) = γ 0 + (∑' k, (G₁ k + G₂ k)) := by
    have he : (fun k : ℤ => Int.rec (fun n => γ n) G₂ k) = γ := by
      funext k
      cases k with
      | ofNat n => rfl
      | negSucc n =>
        change γ (-((n : ℤ) + 1)) = γ (Int.negSucc n)
        rfl
    have hT := tsum_int_rec hga hgb
    rw [he, ← hga.sum_add_tsum_nat_add 1] at hT
    simp only [Finset.sum_range_one, Nat.cast_zero] at hT
    rw [hT, add_assoc]
    congr 1
    have hPos :
        (∑' i : ℕ, γ ((i + 1 : ℕ) : ℤ)) = ∑' i, G₁ i := by
      apply tsum_congr
      simp [G₁]
    rw [hPos, Summable.tsum_add (summable_abs_iff.mp h₁) hgb]
  rw [hTotal]
  have hConst : Tendsto (fun _ : ℕ => γ 0) atTop (𝓝 (γ 0)) := tendsto_const_nhds
  have hl := hConst.add hlim
  refine hl.congr fun n => ?_
  have heq : (∑' k, V n k) = ∑ k ∈ Finset.range n, V n k := by
    refine tsum_eq_sum (fun k hk => ?_)
    simp [V, show ¬k < n from fun h => hk (Finset.mem_range.mpr h)]
  rw [heq]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  simp [V, Finset.mem_range.mp hk, G₁, G₂]

set_option maxHeartbeats 1500000 in
/-- ECON Result (14.13 convergence of normalized sample mean variance).
The covariance matrix of a normalized vector sum has exact Bartlett weights
and converges to the bilateral sum of absolutely summable lag covariances. -/
theorem result_14_13_convergence_normalized_sample_mean {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {U : ℤ → Ω → Fin d → ℝ}
    (hU : ∀ t j, MemLp (fun ω => U t ω j) 2 P)
    (Γ : ℤ → Matrix (Fin d) (Fin d) ℝ)
    (hΓ : ∀ t s i j, cov[fun ω => U t ω i, fun ω => U s ω j; P] = Γ (s - t) i j)
    (hAbs : ∀ i j, Summable (fun k => |Γ k i j|)) :
    let V := fun n : ℕ => Matrix.of fun i j : Fin d =>
      cov[fun ω => normalizedSampleSum14 U n ω i, fun ω => normalizedSampleSum14 U n ω j; P]
    (∀ n : ℕ, 0 < n → V n = Matrix.of fun i j => Γ 0 i j + ∑ k ∈ Finset.range n,
      (1 - ((k : ℝ) + 1) / n) * (Γ ((k : ℤ) + 1) i j + Γ (-((k : ℤ) + 1)) i j)) ∧
    Tendsto V atTop (𝓝 (Matrix.of fun i j => ∑' k : ℤ, Γ k i j)) := by
  intro V
  have hEq (n : ℕ) (hn : 0 < n) (i j : Fin d) : V n i j = Γ 0 i j + ∑ k ∈ Finset.range n,
      (1 - ((k : ℝ) + 1) / n) * (Γ ((k : ℤ) + 1) i j + Γ (-((k : ℤ) + 1)) i j) := by
    simp only [V, Matrix.of_apply, normalizedSampleSum14, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul]
    rw [covariance_const_mul_left, covariance_const_mul_right, stationary_covariance_sum
      (γ := fun k => Γ k i j) (fun t => hU t i) (fun t => hU t j) (fun t s => hΓ t s i j)]
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hCoef : (Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹ = (n : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    rw [← mul_assoc, hCoef, mul_add, inv_mul_cancel_left₀ hn']
    rw [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    field_simp [hn']
  constructor
  · intro n hn
    ext i j
    exact hEq n hn i j
  · apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    refine (tendsto_bartlett (hAbs i j)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact (hEq n hn i j).symm

end Hansen_METRICS.Ch14
