import Hansen_METRICS.Ch16.ADFLagMoments

/-! # ECON Theorem 16.14: lag, intercept, trend and level cross moments are bounded

For the stationary causal solution, the cross moments of the lagged differences with the
intercept, the trend and the corrected level are bounded in probability. The proof uses
summation by parts and second moments only. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter ProbabilityTheory Set StatLean.TimeSeries Hansen_METRICS.Ch14
open scoped Topology ENNReal Matrix

namespace Hansen_METRICS.Ch16

variable {Ω : Type*}

/-- ECON Theorem 16.14. A random walk level equals its start plus later increments. -/
theorem adf_seq_level_sum (J ε : ℕ → ℝ) (hJ : ∀ k, J (k+1) - J k = ε (k+1)) (n j : ℕ) :
    J (n + j) = J n + ∑ l ∈ Finset.range j, ε (n + 1 + l) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := hJ (n + j)
    rw [Finset.sum_range_succ, show n + 1 + j = n + j + 1 by omega,
      show n + (j+1) = n + j + 1 by omega]
    linarith

/-- ECON Theorem 16.14. Summed lagged differences telescope. -/
theorem adf_seq_sum_identity (a : ℝ) (y τ ε : ℕ → ℝ)
    (h : ∀ k, a * (y (k+1) - y k) = ε (k+1) - (τ (k+1) - τ k)) (n : ℕ) :
    a * ∑ i ∈ Finset.range n, (y (i+1) - y i) =
      ∑ i ∈ Finset.range n, ε (i+1) - τ n + τ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih, h n]
    ring

/-- ECON Theorem 16.14. Trend-weighted lagged differences by summation by parts. -/
theorem adf_seq_trend_identity (a : ℝ) (y τ ε : ℕ → ℝ)
    (h : ∀ k, a * (y (k+1) - y k) = ε (k+1) - (τ (k+1) - τ k)) (n : ℕ) :
    a * ∑ i ∈ Finset.range n, ((i : ℝ) + 1) * (y (i+1) - y i) =
      ∑ i ∈ Finset.range n, ((i : ℝ) + 1) * ε (i+1) - (n : ℝ) * τ n +
        ∑ i ∈ Finset.range n, τ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h' : a * (((n : ℝ) + 1) * (y (n+1) - y n)) =
        ((n : ℝ) + 1) * (ε (n+1) - (τ (n+1) - τ n)) := by
      rw [← h n]
      ring
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih, h']
    push_cast
    ring

/-- ECON Theorem 16.14. Level-weighted lagged differences by summation by parts. -/
theorem adf_seq_level_identity (a : ℝ) (y τ ε J : ℕ → ℝ)
    (h : ∀ k, a * (y (k+1) - y k) = ε (k+1) - (τ (k+1) - τ k))
    (hJ : ∀ k, J (k+1) - J k = ε (k+1)) (j n : ℕ) :
    a * ∑ i ∈ Finset.range n, (y (i+1) - y i) * J (i+1+j) =
      ((J n)^2 - (J 0)^2)/2 - (∑ i ∈ Finset.range n, (ε (i+1))^2)/2 +
        ∑ i ∈ Finset.range n, ε (i+1) * ∑ l ∈ Finset.range (j+1), ε (i+1+l) -
        τ n * J (n+j) + τ 0 * J j + ∑ i ∈ Finset.range n, τ i * ε (i+1+j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e4 : J (n+1+j) = J n + ∑ l ∈ Finset.range (j+1), ε (n+1+l) := by
      rw [show n + 1 + j = n + (j+1) by omega]
      exact adf_seq_level_sum J ε hJ n (j+1)
    have e5 : J (n+1+j) = J (n+j) + ε (n+1+j) := by
      have := hJ (n+j)
      rw [show n + j + 1 = n + 1 + j by omega] at this
      linarith
    have e6 : J (n+1) = J n + ε (n+1) := by linarith [hJ n]
    have e7 : a * ((y (n+1) - y n) * J (n+1+j)) =
        (ε (n+1) - (τ (n+1) - τ n)) * J (n+1+j) := by
      rw [← h n]
      ring
    rw [Finset.sum_range_succ (fun i => (y (i+1) - y i) * J (i+1+j)), mul_add, ih, e7,
      Finset.sum_range_succ (fun i => (ε (i+1))^2),
      Finset.sum_range_succ (fun i => ε (i+1) * ∑ l ∈ Finset.range (j+1), ε (i+1+l)),
      Finset.sum_range_succ (fun i => τ i * ε (i+1+j)), e6]
    linear_combination ε (n+1) * e4 + τ n * e5

/-- ECON Theorem 16.14. Weighted innovation sums with bounded normalized weights are bounded
in probability. -/
theorem adf_boundedInProb_weighted_innovation [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e : ℤ → Ω → ℝ} {F : Filtration ℤ mΩ}
    (hM : StationaryErgodicMDS P (scalarAsVector e) F) (s : ℤ) (N : ℕ → ℕ) (κ c : ℕ → ℝ)
    {K : ℝ} (hK : ∀ᶠ n in atTop, (κ n)^2 * ∑ i ∈ Finset.range (N n), (c i)^2 ≤ K) :
    ADFBoundedInProb P (fun n ω => κ n * ∑ i ∈ Finset.range (N n), c i * e (s + i) ω) := by
  obtain ⟨_, _, h₂⟩ := adf_scalar_innovations hM
  have hMem (n : ℕ) : MemLp (fun ω => κ n * ∑ i ∈ Finset.range (N n), c i * e (s + i) ω) 2 P :=
    (memLp_finsetSum _ fun (i : ℕ) _ => (h₂ (s + (i : ℤ))).const_mul (c i)).const_mul (κ n)
  have hσ : 0 ≤ ∫ ω, (e 0 ω)^2 ∂P := integral_nonneg fun ω => sq_nonneg _
  refine adf_boundedInProb_of_sq_integral_le (K := K * ∫ ω, (e 0 ω)^2 ∂P)
    (Eventually.of_forall fun n => (hMem n).integrable_sq) ?_
  filter_upwards [hK] with n hn
  simp_rw [mul_pow]
  rw [integral_const_mul, adf_weighted_innovation_sq_integral hM s (N n) c, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hn hσ

/-- ECON Theorem 16.14. Uniformly square-integrable variables with bounded scale factors are
bounded in probability. -/
theorem adf_boundedInProb_scaled [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {f : ℕ → Ω → ℝ} {κ : ℕ → ℝ} (hf : ∀ n, MemLp (f n) 2 P) {A : ℝ}
    (hA : ∀ n, ∫ ω, (f n ω)^2 ∂P ≤ A) (hκ : ∀ᶠ n in atTop, |κ n| ≤ 1) :
    ADFBoundedInProb P (fun n ω => κ n * f n ω) := by
  refine adf_boundedInProb_of_sq_integral_le (K := A)
    (Eventually.of_forall fun n => ((hf n).const_mul (κ n)).integrable_sq) ?_
  filter_upwards [hκ] with n hn
  simp_rw [mul_pow]
  rw [integral_const_mul]
  have h1 : (κ n)^2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (κ n)]
  have h0 : 0 ≤ ∫ ω, (f n ω)^2 ∂P := integral_nonneg fun ω => sq_nonneg _
  nlinarith [hA n, sq_nonneg (κ n)]

/-- ECON Theorem 16.14. A constant multiple of a statistic bounded in probability. -/
theorem ADFBoundedInProb.const_mul [MeasurableSpace Ω] {P : Measure Ω} {Z : ℕ → Ω → ℝ}
    (h : ADFBoundedInProb P Z) (c : ℝ) : ADFBoundedInProb P (fun n ω => c * Z n ω) :=
  (adf_boundedInProb_const c).mul h

/-- ECON Theorem 16.14. Differences of statistics bounded in probability. -/
theorem ADFBoundedInProb.sub [MeasurableSpace Ω] {P : Measure Ω} {Z W : ℕ → Ω → ℝ}
    (hZ : ADFBoundedInProb P Z) (hW : ADFBoundedInProb P W) :
    ADFBoundedInProb P (fun n ω => Z n ω - W n ω) := by
  refine (hZ.add (hW.const_mul (-1))).mono (Eventually.of_forall fun n =>
    Eventually.of_forall fun ω => le_of_eq ?_)
  ring_nf

private theorem adf_inv_sqrt_le_one {n : ℕ} (hn : 0 < n) : |(Real.sqrt n)⁻¹| ≤ 1 := by
  have h1 : (1 : ℝ) ≤ Real.sqrt n := by
    rw [Real.one_le_sqrt]
    exact_mod_cast hn
  rw [abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
  exact inv_le_one_of_one_le₀ h1

private theorem adf_inv_sqrt_sq {n : ℕ} : ((Real.sqrt n)⁻¹)^2 = (n : ℝ)⁻¹ := by
  rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

/-- ECON Theorem 16.14. For the causal solution the lag cross moments with the intercept,
the trend and the corrected level are bounded in probability. -/
theorem adf_causal_lag_cross_bounded [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {q : ℕ} {β : Fin q → ℝ} {Y e : ℤ → Ω → ℝ} {F : Filtration ℤ mΩ}
    (hM : StationaryErgodicMDS P (scalarAsVector e) F)
    (hY : ∀ t, Measurable (Y t)) (hD : stableDifferenceAR P β Y e)
    (hCausal : StationaryCausalDifferenceAR P β Y e) (j : Fin q) :
    ADFBoundedInProb P (fun n ω => adfLagSum q n (fun t => Y t ω) j) ∧
    ADFBoundedInProb P (fun n ω => adfLagTrend q n (fun t => Y t ω) j) ∧
    ADFBoundedInProb P (fun n ω => adfLagLevel q n (fun t => Y t ω)
      (fun t => (1 - ∑ l, β l) * Y t ω + adfLevelCorrection β Y t ω) j) := by
  have ha : 0 < 1 - ∑ l, β l := adf_long_run_denominator_pos hD
  obtain ⟨a, ha_def⟩ : ∃ a : ℝ, a = 1 - ∑ l, β l := ⟨_, rfl⟩
  rw [← ha_def] at ha ⊢
  let T := adfLevelCorrection β Y
  let J : ℤ → Ω → ℝ := fun t ω => a * Y t ω + T t ω
  obtain ⟨hEm, _, he₂⟩ := adf_scalar_innovations hM
  obtain ⟨hT, _⟩ := adf_levelCorrection_moments hM hY hD hCausal
  obtain ⟨c, hc⟩ : ∃ c : ℤ, c = (q : ℤ) - (j.val : ℤ) := ⟨_, rfl⟩
  let ε (k : ℕ) (ω : Ω) := e (c - 1 + k) ω
  let τ (k : ℕ) (ω : Ω) := T (c - 1 + k) ω
  let Jr (k : ℕ) (ω : Ω) := J (c - 1 + k) ω
  let yr (k : ℕ) (ω : Ω) := Y (c - 1 + k) ω
  have hinc : ∀ᵐ ω ∂P, ∀ t : ℤ, J t ω - J (t-1) ω = e t ω := by
    have h := ae_all_iff.mpr (adfLevelCorrection_increment hD)
    filter_upwards [h] with ω hω t
    simp only [J, T]
    rw [ha_def]
    exact hω t
  have hpath : ∀ᵐ ω ∂P, (∀ k, a * (yr (k+1) ω - yr k ω) = ε (k+1) ω - (τ (k+1) ω - τ k ω)) ∧
      (∀ k, Jr (k+1) ω - Jr k ω = ε (k+1) ω) := by
    filter_upwards [hinc] with ω hω
    have hk (k : ℕ) : J (c - 1 + ((k+1 : ℕ) : ℤ)) ω - J (c - 1 + (k : ℤ)) ω =
        e (c - 1 + ((k+1 : ℕ) : ℤ)) ω := by
      have := hω (c - 1 + ((k+1 : ℕ) : ℤ))
      rwa [show c - 1 + ((k+1 : ℕ) : ℤ) - 1 = c - 1 + (k : ℤ) by push_cast; ring] at this
    refine ⟨fun k => ?_, fun k => hk k⟩
    have := hk k
    simp only [J] at this
    simp only [yr, ε, τ]
    linarith
  have hεidx (i : ℕ) (ω : Ω) : ε (i+1) ω = e (c + (i : ℤ)) ω := by
    simp only [ε]
    congr 1
    push_cast
    ring
  have hXidx (n : ℕ) (ω : Ω) (i : Fin n) :
      adfLagMatrix q n (fun t => Y t ω) i j = yr (i.val+1) ω - yr i.val ω := by
    simp only [adfLagMatrix, yr]
    rw [show (i.val : ℤ) + q + 1 - ((j.val + 1 : ℕ) : ℤ) = c - 1 + ((i.val + 1 : ℕ) : ℤ) by
      rw [hc]; push_cast; ring,
      show c - 1 + ((i.val + 1 : ℕ) : ℤ) - 1 = c - 1 + (i.val : ℤ) by push_cast; ring]
  have hJidx (ω : Ω) (i : ℕ) : J ((i : ℤ) + q) ω = Jr (i+1+j.val) ω := by
    simp only [Jr]
    congr 1
    rw [hc]
    push_cast
    ring
  have hσ := adf_innovation_sq_integral hM
  have hε₂ (k : ℕ) : MemLp (ε k) 2 P := he₂ _
  have hεsq (k : ℕ) : ∫ ω, (ε k ω)^2 ∂P ≤ ∫ ω, (e 0 ω)^2 ∂P := le_of_eq (hσ _)
  have hτ₂ (k : ℕ) : MemLp (τ k) 2 P := (hT _).2.1
  have hτsq (k : ℕ) : ∫ ω, (τ k ω)^2 ∂P ≤ ∫ ω, (T 0 ω)^2 ∂P := by
    have h := ((hT (c - 1 + k)).2.2.comp (measurable_id.pow_const (2 : ℕ))).integral_eq
    exact le_of_eq h
  have hJm (t : ℤ) : Measurable (J t) := ((hY t).const_mul a).add (hT t).1
  -- normalized innovation sums
  have hW (j' : ℕ) : ADFBoundedInProb P (fun n ω => (Real.sqrt n)⁻¹ *
      ∑ i ∈ Finset.range (n + j'), ε (i+1) ω) := by
    have h := adf_boundedInProb_weighted_innovation hM c (fun n => n + j')
      (fun n => (Real.sqrt n)⁻¹) (fun _ => 1) (K := 1 + j') (by
        filter_upwards [eventually_gt_atTop 0] with n hn
        have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn
        simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
          adf_inv_sqrt_sq]
        push_cast
        rw [inv_mul_le_iff₀ hnR]
        have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith [mul_nonneg (sub_nonneg.2 h1) (Nat.cast_nonneg (α := ℝ) j')])
    refine h.mono (Eventually.of_forall fun n => Eventually.of_forall fun ω => le_of_eq ?_)
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [one_mul, hεidx]
  -- squared levels over n
  have hU (j' : ℕ) : ADFBoundedInProb P (fun (n : ℕ) ω => (n : ℝ)⁻¹ * (Jr (n + j') ω)^2) := by
    have hfix : ADFBoundedInProb P (fun (_ : ℕ) ω => 2 * (Jr 0 ω)^2) :=
      adf_boundedInProb_fixed (((hJm _).pow_const 2).const_mul 2)
    have hG := ((hW j').mul (hW j')).const_mul 2
    refine (hfix.add hG).mono ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    filter_upwards [hpath] with ω hω
    have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hlev := adf_seq_level_sum (fun k => Jr k ω) (fun k => ε k ω) hω.2 0 (n + j')
    simp only [zero_add] at hlev
    rw [hlev]
    set x := Jr 0 ω
    set y := ∑ l ∈ Finset.range (n + j'), ε (1 + l) ω
    have hy : ∑ i ∈ Finset.range (n + j'), ε (i+1) ω = y := by
      simp only [y, add_comm 1]
    rw [hy]
    have hinv : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn)
    have hsq : (Real.sqrt n)⁻¹ * y * ((Real.sqrt n)⁻¹ * y) = (n : ℝ)⁻¹ * y^2 := by
      rw [← adf_inv_sqrt_sq]
      ring
    rw [hsq, abs_of_nonneg (mul_nonneg (inv_nonneg.2 hnR.le) (sq_nonneg _)),
      abs_of_nonneg (by positivity)]
    have h1 : (x + y)^2 ≤ 2 * x^2 + 2 * y^2 := by nlinarith [sq_nonneg (x - y)]
    have h2 : (n : ℝ)⁻¹ * x^2 ≤ x^2 := by nlinarith [sq_nonneg x, inv_pos.2 hnR]
    calc (n : ℝ)⁻¹ * (x + y)^2 ≤ (n : ℝ)⁻¹ * (2 * x^2 + 2 * y^2) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hnR.le)
      _ = 2 * ((n : ℝ)⁻¹ * x^2) + 2 * ((n : ℝ)⁻¹ * y^2) := by ring
      _ ≤ 2 * x^2 + 2 * ((n : ℝ)⁻¹ * y^2) := by linarith
  have hτb (k : ℕ → ℕ) : ADFBoundedInProb P (fun n ω => (Real.sqrt n)⁻¹ * τ (k n) ω) :=
    adf_boundedInProb_scaled (f := fun n => τ (k n)) (κ := fun n => (Real.sqrt n)⁻¹)
      (fun n => hτ₂ _) (fun n => hτsq _)
      (by filter_upwards [eventually_gt_atTop 0] with n hn; exact adf_inv_sqrt_le_one hn)
  have hinvnn (n : ℕ) : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  refine ⟨?_, ?_, ?_⟩
  · -- the intercept cross moment
    have hB := (((hW 0).sub (hτb id)).add (hτb (fun _ => 0))).const_mul a⁻¹
    refine hB.mono (Eventually.of_forall fun n => ?_)
    filter_upwards [hpath] with ω hω
    apply le_of_eq
    congr 1
    have hid := adf_seq_sum_identity a (fun k => yr k ω) (fun k => τ k ω) (fun k => ε k ω) hω.1 n
    have hS : ∑ i ∈ Finset.range n, (yr (i+1) ω - yr i ω) =
        a⁻¹ * (∑ i ∈ Finset.range n, ε (i+1) ω - τ n ω + τ 0 ω) := by
      rw [← hid, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
    simp only [adfLagSum, hXidx, id, add_zero]
    rw [Fin.sum_univ_eq_sum_range (fun i => yr (i+1) ω - yr i ω), hS]
    ring
  · -- the trend cross moment
    have hV1 := adf_boundedInProb_weighted_innovation hM c (fun n => n)
      (fun n => (Real.sqrt n)⁻¹ * (n : ℝ)⁻¹) (fun i => (i : ℝ) + 1) (K := 1) (by
        filter_upwards [eventually_gt_atTop 0] with n hn
        have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn
        have hsum : ∑ i ∈ Finset.range n, ((i : ℝ) + 1)^2 ≤ (n : ℝ) * (n : ℝ)^2 := by
          calc ∑ i ∈ Finset.range n, ((i : ℝ) + 1)^2 ≤ ∑ _i ∈ Finset.range n, (n : ℝ)^2 := by
                refine Finset.sum_le_sum fun i hi => ?_
                have : (i : ℝ) + 1 ≤ n := by
                  have := Finset.mem_range.1 hi
                  exact_mod_cast this
                nlinarith
            _ = (n : ℝ) * (n : ℝ)^2 := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [mul_pow, adf_inv_sqrt_sq]
        calc (n : ℝ)⁻¹ * ((n : ℝ)⁻¹)^2 * ∑ i ∈ Finset.range n, ((i : ℝ) + 1)^2 ≤
              (n : ℝ)⁻¹ * ((n : ℝ)⁻¹)^2 * ((n : ℝ) * (n : ℝ)^2) :=
              mul_le_mul_of_nonneg_left hsum (by positivity)
          _ = 1 := by field_simp)
    have hV2 := adf_boundedInProb_scaled (f := fun n => τ n)
      (κ := fun n => (Real.sqrt n)⁻¹ * ((n : ℝ)⁻¹ * n)) (fun n => hτ₂ _) (fun n => hτsq _) (by
        filter_upwards [eventually_gt_atTop 0] with n hn
        have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn
        rw [inv_mul_cancel₀ hnR.ne', mul_one]
        exact adf_inv_sqrt_le_one hn)
    have hV3 : ADFBoundedInProb P (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ *
        ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, τ i ω)) := by
      have h := adf_boundedInProb_avg_mul (f := τ) (g := fun _ _ => 1) hτ₂
        (fun _ => memLp_const 1) hτsq (B := 1) (fun _ => by simp)
      refine h.mono ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      refine Eventually.of_forall fun ω => ?_
      simp only [mul_one]
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (adf_inv_sqrt_le_one hn)
    have hB := ((hV1.sub hV2).add hV3).const_mul a⁻¹
    refine hB.mono (Eventually.of_forall fun n => ?_)
    filter_upwards [hpath] with ω hω
    apply le_of_eq
    congr 1
    have hid := adf_seq_trend_identity a (fun k => yr k ω) (fun k => τ k ω) (fun k => ε k ω)
      hω.1 n
    have hS : ∑ i ∈ Finset.range n, ((i : ℝ) + 1) * (yr (i+1) ω - yr i ω) =
        a⁻¹ * (∑ i ∈ Finset.range n, ((i : ℝ) + 1) * ε (i+1) ω - (n : ℝ) * τ n ω +
          ∑ i ∈ Finset.range n, τ i ω) := by
      rw [← hid, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
    have hE : ∑ i ∈ Finset.range n, ((i : ℝ) + 1) * e (c + (i : ℤ)) ω =
        ∑ i ∈ Finset.range n, ((i : ℝ) + 1) * ε (i+1) ω :=
      Finset.sum_congr rfl fun i _ => by rw [hεidx]
    simp only [adfLagTrend, hXidx]
    rw [Fin.sum_univ_eq_sum_range (fun i => ((i : ℝ) + 1) * (yr (i+1) ω - yr i ω)), hS, hE]
    ring
  · -- the corrected level cross moment
    have hP1 := hU 0
    simp only [add_zero] at hP1
    have hP2 : ADFBoundedInProb P (fun (n : ℕ) ω => (n : ℝ)⁻¹ * (Jr 0 ω)^2) := by
      refine (adf_boundedInProb_fixed (f := fun ω => (Jr 0 ω)^2) ((hJm _).pow_const 2)).mono ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      refine Eventually.of_forall fun ω => ?_
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (by
        rw [abs_of_nonneg (hinvnn n)]; exact inv_le_one_of_one_le₀ (by exact_mod_cast hn))
    have hP3 := adf_boundedInProb_avg_mul (f := fun i => ε (i+1)) (g := fun i => ε (i+1))
      (fun _ => hε₂ _) (fun _ => hε₂ _) (fun _ => hεsq _) (fun _ => hεsq _)
    have hP4 : ADFBoundedInProb P (fun (n : ℕ) ω => (n : ℝ)⁻¹ *
        ∑ i ∈ Finset.range n, ε (i+1) ω * ∑ l ∈ Finset.range (j.val+1), ε (i+1+l) ω) := by
      have h := adf_boundedInProb_sum (Finset.range (j.val+1)) (fun l (n : ℕ) ω => (n : ℝ)⁻¹ *
        ∑ i ∈ Finset.range n, ε (i+1) ω * ε (i+1+l) ω) fun l _ =>
          adf_boundedInProb_avg_mul (f := fun i => ε (i+1)) (g := fun i => ε (i+1+l))
            (fun _ => hε₂ _) (fun _ => hε₂ _) (fun _ => hεsq _) (fun _ => hεsq _)
      refine h.mono (Eventually.of_forall fun n => Eventually.of_forall fun ω => le_of_eq ?_)
      congr 1
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    have hτsq' : ADFBoundedInProb P (fun (n : ℕ) ω => (τ n ω)^2) :=
      adf_boundedInProb_of_integral_le (K := ∫ ω, (T 0 ω)^2 ∂P)
        (Eventually.of_forall fun n => (hτ₂ n).integrable_sq)
        (Eventually.of_forall fun n => by simpa only [abs_sq] using hτsq n)
    have hP5 : ADFBoundedInProb P (fun (n : ℕ) ω => (n : ℝ)⁻¹ * (τ n ω * Jr (n + j.val) ω)) := by
      refine ((hτsq'.const_mul (1/2)).add ((hU j.val).const_mul (1/2))).mono ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      refine Eventually.of_forall fun ω => ?_
      have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn
      have hw1 : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn)
      set u := τ n ω
      set v := Jr (n + j.val) ω
      set w := (n : ℝ)⁻¹
      have hw0 : 0 < w := inv_pos.2 hnR
      have hrhs : 0 ≤ 1/2 * u^2 + 1/2 * (w * v^2) := by positivity
      rw [abs_of_nonneg hrhs, abs_mul, abs_of_pos hw0, abs_mul]
      have k1 := sq_nonneg (|u| - w * |v|)
      have k2 : (w * |v|)^2 = w^2 * v^2 := by rw [mul_pow, sq_abs]
      have k3 : w^2 * v^2 ≤ w * v^2 := by
        have := mul_le_mul_of_nonneg_right hw1 (mul_nonneg hw0.le (sq_nonneg v))
        nlinarith
      have k4 : |u|^2 = u^2 := sq_abs u
      nlinarith [k1, k2, k3, k4]
    have hP6 : ADFBoundedInProb P (fun (n : ℕ) ω => (n : ℝ)⁻¹ * (τ 0 ω * Jr j.val ω)) := by
      refine (adf_boundedInProb_fixed (f := fun ω => τ 0 ω * Jr j.val ω)
        ((hT _).1.mul (hJm _))).mono ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      refine Eventually.of_forall fun ω => ?_
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (by
        rw [abs_of_nonneg (hinvnn n)]; exact inv_le_one_of_one_le₀ (by exact_mod_cast hn))
    have hP7 := adf_boundedInProb_avg_mul (f := τ) (g := fun i => ε (i+1+j.val))
      hτ₂ (fun _ => hε₂ _) hτsq (fun _ => hεsq _)
    have hB := (((((((hP1.const_mul (1/2)).sub (hP2.const_mul (1/2))).sub
      (hP3.const_mul (1/2))).add hP4).sub hP5).add hP6).add hP7).const_mul a⁻¹
    refine hB.mono (Eventually.of_forall fun n => ?_)
    filter_upwards [hpath] with ω hω
    apply le_of_eq
    congr 1
    have hid := adf_seq_level_identity a (fun k => yr k ω) (fun k => τ k ω) (fun k => ε k ω)
      (fun k => Jr k ω) hω.1 hω.2 j.val n
    have hS : ∑ i ∈ Finset.range n, (yr (i+1) ω - yr i ω) * Jr (i+1+j.val) ω =
        a⁻¹ * (((Jr n ω)^2 - (Jr 0 ω)^2)/2 - (∑ i ∈ Finset.range n, (ε (i+1) ω)^2)/2 +
          ∑ i ∈ Finset.range n, ε (i+1) ω * ∑ l ∈ Finset.range (j.val+1), ε (i+1+l) ω -
          τ n ω * Jr (n+j.val) ω + τ 0 ω * Jr j.val ω +
          ∑ i ∈ Finset.range n, τ i ω * ε (i+1+j.val) ω) := by
      rw [← hid, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
    simp only [adfLagLevel, hXidx]
    have hJ' (i : Fin n) : a * Y ((i.val : ℤ) + q) ω + adfLevelCorrection β Y ((i.val : ℤ) + q) ω =
        Jr (i.val+1+j.val) ω := hJidx ω i.val
    simp only [hJ']
    rw [Fin.sum_univ_eq_sum_range (fun i => (yr (i+1) ω - yr i ω) * Jr (i+1+j.val) ω), hS]
    simp only [sq]
    ring

end Hansen_METRICS.Ch16
