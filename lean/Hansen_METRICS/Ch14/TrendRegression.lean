import Hansen_METRICS.Ch14.SecondMoments
import Hansen_PSE.Common.StochasticOrder

/-! # ECON Chapter 14: Least Squares with a Linear Time Trend -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open Hansen_PSE.Common
open scoped ENNReal ProbabilityTheory Topology
noncomputable section
namespace Hansen_METRICS.Ch14

private lemma trend_weighted_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {u : ℤ → Ω → ℝ} (h : CovarianceStationary P u)
    (hZero : ∀ t, (∫ ω, u t ω ∂P) = 0)
    (hAbs : Summable (fun k : ℤ => |autocovariance P u k|)) (n : ℕ) (w : ℕ → ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hw : ∀ i < n, |w i| ≤ B) :
    let U := fun ω => ∑ i ∈ Finset.range n, w i * u ((i : ℤ) + 1) ω
    MemLp U 2 P ∧ (∫ ω, U ω ∂P) = 0 ∧
      variance U P ≤ (n : ℝ) * B ^ 2 * ∑' k : ℤ, |autocovariance P u k| := by
  intro U
  let W := fun (i : ℕ) ω => w i * u ((i : ℤ) + 1) ω
  let γ := autocovariance P u
  have hW (i : ℕ) : MemLp (W i) 2 P := (h.memLp ((i : ℤ) + 1)).const_mul (w i)
  have hU : MemLp U 2 P := memLp_finsetSum _ fun i _ => hW i
  refine ⟨hU, ?_, ?_⟩
  · change (∫ ω, ∑ i ∈ Finset.range n, W i ω ∂P) = 0
    rw [integral_finsetSum _ fun i _ => (hW i).integrable (by norm_num)]
    simp [W, integral_const_mul, hZero]
  · rw [← covariance_self hU.aemeasurable]
    change cov[fun ω => ∑ i ∈ Finset.range n, W i ω, fun ω => ∑ j ∈ Finset.range n, W j ω; P] ≤ _
    rw [covariance_fun_sum_fun_sum' (fun i _ => hW i) (fun j _ => hW j)]
    have hCov (i j : ℕ) : cov[W i, W j; P] = w i * w j * γ ((j : ℤ) - (i : ℤ)) := by
      have hLag : ((j : ℤ) + 1) - ((i : ℤ) + 1) = (j : ℤ) - (i : ℤ) := by omega
      rw [show W i = fun ω => w i * u ((i : ℤ) + 1) ω by rfl,
        show W j = fun ω => w j * u ((j : ℤ) + 1) ω by rfl,
        covariance_const_mul_left, covariance_const_mul_right, h.covariance_eq, hLag, mul_assoc]
    have hRow (i : ℕ) : (∑ j ∈ Finset.range n, |γ ((j : ℤ) - (i : ℤ))|) ≤
        ∑' k : ℤ, |γ k| := by
      let f : ℕ ↪ ℤ := ⟨fun j => (j : ℤ) - (i : ℤ), by intro a b hab; dsimp at hab; omega⟩
      calc
        (∑ j ∈ Finset.range n, |γ ((j : ℤ) - (i : ℤ))|) =
            ∑ j ∈ (Finset.range n).map f, |γ j| := by rw [Finset.sum_map]; rfl
        _ ≤ ∑' k : ℤ, |γ k| := hAbs.sum_le_tsum _ fun k _ => abs_nonneg _
    calc
      (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, cov[W i, W j; P])
        ≤ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, B ^ 2 * |γ ((j : ℤ) - (i : ℤ))| := by
          apply Finset.sum_le_sum
          intro i hi
          apply Finset.sum_le_sum
          intro j hj
          rw [hCov]
          refine (le_abs_self _).trans ?_
          rw [abs_mul, abs_mul, pow_two]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (hw i (Finset.mem_range.mp hi)) (hw j (Finset.mem_range.mp hj))
              (abs_nonneg _) hB) (abs_nonneg _)
      _ ≤ ∑ _i ∈ Finset.range n, B ^ 2 * ∑' k : ℤ, |γ k| := by
        apply Finset.sum_le_sum
        intro i _
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hRow i) (sq_nonneg B)
      _ = (n : ℝ) * B ^ 2 * ∑' k : ℤ, |γ k| := by
        simp [mul_assoc]

private lemma trend_sum_dates (n : ℕ) :
    (∑ i ∈ Finset.range n, ((i : ℝ) + 1)) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring

private lemma trend_sum_dates_sq (n : ℕ) :
    (∑ i ∈ Finset.range n, ((i : ℝ) + 1) ^ 2) =
      (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring

/-- Mean of the dates `1,…,n`. -/
def trendCenter (n : ℕ) : ℝ := ((n : ℝ) + 1) / 2

/-- Centered time regressor at observation index `i`, which is date `i+1`. -/
def centeredTrend (n i : ℕ) : ℝ := (i : ℝ) + 1 - trendCenter n

/-- Sum of squared centered dates. -/
def trendDesignSum (n : ℕ) : ℝ := (n : ℝ) * ((n : ℝ) ^ 2 - 1) / 12

private lemma sum_centered_trend (n : ℕ) : (∑ i ∈ Finset.range n, centeredTrend n i) = 0 := by
  unfold centeredTrend trendCenter
  simp only [Finset.sum_sub_distrib, trend_sum_dates, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

private lemma sum_centered_trend_sq (n : ℕ) :
    (∑ i ∈ Finset.range n, centeredTrend n i * ((i : ℝ) + 1)) = trendDesignSum n := by
  unfold centeredTrend
  simp_rw [sub_mul, ← pow_two, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [trend_sum_dates_sq, trend_sum_dates]
  unfold trendCenter trendDesignSum
  ring

/-- The least-squares intercept and slope for observations at dates `1,…,n`. -/
def trendOLS {Ω : Type*} (Y : ℤ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ × ℝ :=
  let b := (∑ i ∈ Finset.range n, centeredTrend n i * Y ((i : ℤ) + 1) ω) / trendDesignSum n
  ((∑ i ∈ Finset.range n, Y ((i : ℤ) + 1) ω) / n - trendCenter n * b, b)

private lemma trend_design_lower {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ 3 / 16 ≤ trendDesignSum n := by
  unfold trendDesignSum
  have hN : (2 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith only [mul_nonneg (show 0 ≤ (n : ℝ) by positivity) (show 0 ≤ (n : ℝ) ^ 2 - 4 by nlinarith)]

private lemma normalized_trend_weights {n : ℕ} (hn : 2 ≤ n) {i : ℕ} (hi : i < n) :
    |1 - (n : ℝ) * trendCenter n * centeredTrend n i / trendDesignSum n| ≤ 17 ∧
    |(n : ℝ) ^ 2 * centeredTrend n i / trendDesignSum n| ≤ 17 := by
  have hN : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hPos : (0 : ℝ) < n := by linarith
  have hD : 0 < trendDesignSum n := (by positivity : 0 < (n : ℝ) ^ 3 / 16) |>.trans_le (trend_design_lower hn)
  have hiU : (i : ℝ) + 1 ≤ n := by exact_mod_cast (show i + 1 ≤ n by omega)
  have hiL : (0 : ℝ) ≤ i := by positivity
  have htC₀ : 0 ≤ trendCenter n := by unfold trendCenter; positivity
  have htC : trendCenter n ≤ (n : ℝ) := by unfold trendCenter; linarith
  have hW : |centeredTrend n i| ≤ (n : ℝ) := by
    rw [abs_le]
    unfold centeredTrend
    constructor <;> linarith
  have hBase : (n : ℝ) ^ 2 * |centeredTrend n i| ≤ 16 * trendDesignSum n := by
    calc (n : ℝ) ^ 2 * |centeredTrend n i| ≤ (n : ℝ) ^ 2 * n :=
          mul_le_mul_of_nonneg_left hW (sq_nonneg _)
      _ ≤ 16 * trendDesignSum n := by linarith only [trend_design_lower hn]
  have hFrac : |(n : ℝ) ^ 2 * centeredTrend n i / trendDesignSum n| ≤ 16 := by
    rw [abs_div, abs_of_pos hD, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact (div_le_iff₀ hD).mpr hBase
  refine ⟨(abs_sub _ _).trans ?_, hFrac.trans (by norm_num)⟩
  rw [abs_one]
  have hOther :
      |(n : ℝ) * trendCenter n * centeredTrend n i / trendDesignSum n| ≤ 16 := by
    rw [abs_div, abs_of_pos hD, abs_mul, abs_of_nonneg (mul_nonneg hPos.le htC₀)]
    apply (div_le_iff₀ hD).mpr
    refine (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)).trans hBase
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left htC hPos.le
  linarith

/-- ECON Result (14.42 consistency and convergence rates of linear trend OLS).
With mean-zero covariance-stationary errors and absolutely summable
autocovariances, the centered trend intercept and slope are jointly
stochastically bounded at the square-root and three-halves rates. -/
theorem result_14_42_consistency_convergence_rates_linear {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {u : ℤ → Ω → ℝ}
    (h : CovarianceStationary P u) (hZero : ∀ t, (∫ ω, u t ω ∂P) = 0)
    (hAbs : Summable (fun k : ℤ => |autocovariance P u k|)) (β₀ β₁ : ℝ) :
    let Y := fun (t : ℤ) ω => β₀ + β₁ * (t : ℝ) + u t ω
    BoundedInProbability (Ω := fun _ : ℕ => Ω) (fun _ => P)
      (fun n ω => (Real.sqrt (n : ℝ) * ((trendOLS Y n ω).1 - β₀),
        (n : ℝ) * Real.sqrt (n : ℝ) * ((trendOLS Y n ω).2 - β₁)))
      atTop (fun _ => 1) := by
  intro Y ε hε
  let C := 17 ^ 2 * ∑' k : ℤ, |autocovariance P u k|
  have hC : 0 ≤ C := mul_nonneg (by norm_num) (tsum_nonneg fun _ => abs_nonneg _)
  let M := Real.sqrt ((2 * C + 1) / ε)
  have hMPos : 0 < M := Real.sqrt_pos_of_pos (div_pos (by linarith) hε)
  refine ⟨M, hMPos.le, limsup_le_of_le (h := (eventually_ge_atTop (2 : ℕ) |>.mono fun n hn => ?_))⟩
  change P {ω | M * |(1 : ℝ)| < ‖(_, _)‖} ≤ ENNReal.ofReal ε
  have hnPos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hdPos : 0 < trendDesignSum n :=
    (by positivity : 0 < (n : ℝ) ^ 3 / 16) |>.trans_le (trend_design_lower hn)
  let s := Real.sqrt (n : ℝ)
  have hs : 0 < s := Real.sqrt_pos_of_pos hnPos
  have hsSq : s ^ 2 = (n : ℝ) := Real.sq_sqrt hnPos.le
  let w₀ := fun i : ℕ => (1 - (n : ℝ) * trendCenter n * centeredTrend n i / trendDesignSum n) / s
  let w₁ := fun i : ℕ => ((n : ℝ) ^ 2 * centeredTrend n i / trendDesignSum n) / s
  let U₀ := fun ω => ∑ i ∈ Finset.range n, w₀ i * u ((i : ℤ) + 1) ω
  let U₁ := fun ω => ∑ i ∈ Finset.range n, w₁ i * u ((i : ℤ) + 1) ω
  have hw₀ (i : ℕ) (hi : i < n) : |w₀ i| ≤ 17 / s := by
    simp only [w₀, abs_div, abs_of_pos hs]
    exact div_le_div_of_nonneg_right (normalized_trend_weights hn hi).1 hs.le
  have hw₁ (i : ℕ) (hi : i < n) : |w₁ i| ≤ 17 / s := by
    change |((n : ℝ) ^ 2 * centeredTrend n i / trendDesignSum n) / s| ≤ _
    rw [abs_div, abs_of_pos hs]
    exact div_le_div_of_nonneg_right (normalized_trend_weights hn hi).2 hs.le
  have hScale : (n : ℝ) * (17 / s) ^ 2 * ∑' k : ℤ, |autocovariance P u k| = C := by
    unfold C
    rw [div_pow, ← hsSq]
    field_simp [hs.ne']
  have hFits (ω : Ω) :
      (s * ((trendOLS Y n ω).1 - β₀),
        (n : ℝ) * s * ((trendOLS Y n ω).2 - β₁)) = (U₀ ω, U₁ ω) := by
    let D := trendDesignSum n
    have hD : D ≠ 0 := hdPos.ne'
    let S₀ := ∑ i ∈ Finset.range n, u ((i : ℤ) + 1) ω
    let S₁ := ∑ i ∈ Finset.range n, centeredTrend n i * u ((i : ℤ) + 1) ω
    have hSumY : (∑ i ∈ Finset.range n, Y ((i : ℤ) + 1) ω) =
        (n : ℝ) * β₀ + β₁ * ((n : ℝ) * trendCenter n) + S₀ := by
      simp only [Y, Int.cast_add, Int.cast_natCast, Int.cast_one, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, S₀, trendCenter]
      rw [← Finset.mul_sum, trend_sum_dates]
      ring
    have hSumWY : (∑ i ∈ Finset.range n, centeredTrend n i * Y ((i : ℤ) + 1) ω) = β₁ * D + S₁ := by
      have hAlgebra (i : ℕ) : centeredTrend n i * Y ((i : ℤ) + 1) ω =
          centeredTrend n i * β₀ + β₁ * (centeredTrend n i * ((i : ℝ) + 1)) +
            centeredTrend n i * u ((i : ℤ) + 1) ω := by
        simp only [Y, Int.cast_add, Int.cast_natCast, Int.cast_one]
        ring
      simp_rw [hAlgebra, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      rw [sum_centered_trend, sum_centered_trend_sq, zero_mul, zero_add]
    have hW₀ : U₀ ω = (S₀ - (n : ℝ) * trendCenter n * S₁ / D) / s := by
      have hAlgebra (i : ℕ) : w₀ i * u ((i : ℤ) + 1) ω =
          (u ((i : ℤ) + 1) ω -
            ((n : ℝ) * trendCenter n / D) * (centeredTrend n i * u ((i : ℤ) + 1) ω)) / s := by
        unfold w₀ D
        ring
      simp_rw [U₀, hAlgebra, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum]
      change (S₀ - ((n : ℝ) * trendCenter n / D) * S₁) / s = _
      ring
    have hW₁ : U₁ ω = (n : ℝ) ^ 2 * S₁ / D / s := by
      have hAlgebra (i : ℕ) : w₁ i * u ((i : ℤ) + 1) ω =
          (n : ℝ) ^ 2 / D * (centeredTrend n i * u ((i : ℤ) + 1) ω) / s := by
        unfold w₁ D
        ring
      simp_rw [U₁, hAlgebra, ← Finset.sum_div, ← Finset.mul_sum]
      change ((n : ℝ) ^ 2 / D * S₁) / s = _
      ring
    unfold trendOLS
    rw [hSumY, hSumWY, hW₀, hW₁]
    change (s * (((n : ℝ) * β₀ + β₁ * ((n : ℝ) * trendCenter n) + S₀) / n -
      trendCenter n * ((β₁ * D + S₁) / D) - β₀),
      (n : ℝ) * s * ((β₁ * D + S₁) / D - β₁)) = _
    apply Prod.ext
    · rw [← hsSq]
      field_simp [hs.ne', hD]
      ring
    · rw [← hsSq]
      field_simp [hs.ne', hD]
      ring
  obtain ⟨hU₀, hMean₀, hVar₀⟩ := trend_weighted_sum h hZero hAbs n w₀ (by positivity) hw₀
  obtain ⟨hU₁, hMean₁, hVar₁⟩ := trend_weighted_sum h hZero hAbs n w₁ (by positivity) hw₁
  rw [hScale] at hVar₀ hVar₁
  have hTail (V : Ω → ℝ) (hV : MemLp V 2 P) (hMean : (∫ ω, V ω ∂P) = 0)
      (hVar : variance V P ≤ C) : P {ω | M ≤ |V ω|} ≤ ENNReal.ofReal (ε / 2) := by
    have hc := meas_ge_le_variance_div_sq hV hMPos
    rw [hMean] at hc
    simp only [sub_zero] at hc
    refine hc.trans (ENNReal.ofReal_le_ofReal ?_)
    apply (div_le_iff₀ (sq_pos_of_ne_zero hMPos.ne')).mpr
    have hMSq : M ^ 2 = (2 * C + 1) / ε :=
      Real.sq_sqrt (div_nonneg (by linarith) hε.le)
    rw [hMSq]
    calc variance V P ≤ C := hVar
      _ ≤ ε / 2 * ((2 * C + 1) / ε) := by field_simp; linarith
  have hSet : {ω : Ω | M * |(1 : ℝ)| <
      ‖(s * ((trendOLS Y n ω).1 - β₀), (n : ℝ) * s * ((trendOLS Y n ω).2 - β₁))‖} ⊆
      {ω | M ≤ |U₀ ω|} ∪ {ω | M ≤ |U₁ ω|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, abs_one, mul_one, hFits, Prod.norm_def, Real.norm_eq_abs, lt_max_iff] at hω
    exact hω.elim (fun h => Or.inl h.le) fun h => Or.inr h.le
  exact (measure_mono hSet).trans ((measure_union_le _ _).trans
    ((add_le_add (hTail U₀ hU₀ hMean₀ hVar₀) (hTail U₁ hU₁ hMean₁ hVar₁)).trans
      (by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; exact ENNReal.ofReal_le_ofReal (by linarith))))

end Hansen_METRICS.Ch14
