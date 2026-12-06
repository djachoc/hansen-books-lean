import Hansen_METRICS.Ch14.SecondMoments

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set

namespace Hansen_METRICS.Ch14

/-- ECON Result (14.20 moments of MA(1) and MA(q) processes).
A finite moving average with a constant mean and common innovation coefficients. -/
def movingAverage {Ω : Type*} (q : ℕ) (θ : ℕ → ℝ) (μ : ℝ)
    (e : ℤ → Ω → ℝ) (t : ℤ) (ω : Ω) : ℝ :=
  μ + ∑ j ∈ Finset.range (q + 1), θ j * e (t - j) ω

private theorem covariance_finiteMovingAverage {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {e : ℤ → Ω → ℝ} {σ₂ : ℝ}
    (hW : WhiteNoise P e σ₂) (q : ℕ) (θ : ℕ → ℝ) (μ : ℝ) (t : ℤ) (k : ℕ) :
    cov[movingAverage q θ μ e t, movingAverage q θ μ e (t + k); P] =
      σ₂ * ∑ i ∈ Finset.range (q + 1 - k), θ (i + k) * θ i := by
  let F := fun (s : ℤ) (j : ℕ) ω => θ j * e (s - j) ω
  let S := fun s ω => ∑ j ∈ Finset.range (q + 1), F s j ω
  have hF (s : ℤ) (j : ℕ) : MemLp (F s j) 2 P := (hW.memLp (s - j)).const_mul _
  have hS (s : ℤ) : MemLp (S s) 2 P := memLp_finsetSum _ fun j _ => hF s j
  change cov[fun ω => μ + S t ω, fun ω => μ + S (t + k) ω; P] = _
  rw [covariance_const_add_left ((hS t).integrable one_le_two) μ,
    covariance_const_add_right ((hS (t + k)).integrable one_le_two) μ]
  have hcov : cov[S t, S (t + k); P] =
      ∑ i ∈ Finset.range (q + 1), ∑ j ∈ Finset.range (q + 1), cov[F t i, F (t + k) j; P] :=
    covariance_fun_sum_fun_sum' (fun i _ => hF t i) (fun j _ => hF (t + k) j)
  rw [hcov]
  have hcell (i j : ℕ) : cov[F t i, F (t + k) j; P] =
      if j = i + k then σ₂ * (θ (i + k) * θ i) else 0 := by
    dsimp only [F]
    rw [covariance_const_mul_left, covariance_const_mul_right, hW.covariance]
    by_cases h : j = i + k
    · have hj : t - (i : ℤ) = t + (k : ℤ) - (j : ℤ) := by omega
      simp only [h, hj, ↓reduceIte]
      ring
    · have hj : t - (i : ℤ) ≠ t + (k : ℤ) - (j : ℤ) := by omega
      simp [h, hj]
  have hrow (i : ℕ) : (∑ j ∈ Finset.range (q + 1), cov[F t i, F (t + k) j; P]) =
      if i + k < q + 1 then σ₂ * (θ (i + k) * θ i) else 0 := by
    simp_rw [hcell]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_range]
  simp_rw [hrow]
  rw [← Finset.sum_filter]
  have hRange : (Finset.range (q + 1)).filter (fun i => i + k < q + 1) = Finset.range (q + 1 - k) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hRange, Finset.mul_sum]

set_option maxHeartbeats 1000000 in
/-- ECON Result (14.20 moments of MA(1) and MA(q) processes).
The mean, variance and entire autocovariance and autocorrelation sequences of
an MA(q) process. If the innovation process is stationary or ergodic, those
properties pass to its moving average. -/
theorem result_14_20_moments_ma_1_ma {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {e : ℤ → Ω → ℝ} {σ₂ : ℝ}
    (hW : WhiteNoise P e σ₂) (q : ℕ) (θ : ℕ → ℝ) (hθ : θ 0 = 1) (μ : ℝ) :
    let Y := movingAverage q θ μ e
    (∀ t, (∫ ω, Y t ω ∂P) = μ) ∧
    (∀ t, variance (Y t) P = σ₂ * ∑ i ∈ Finset.range (q + 1), θ i ^ 2) ∧
    (∀ (t : ℤ) (k : ℕ), cov[Y t, Y (t + k); P] =
      σ₂ * ∑ i ∈ Finset.range (q + 1 - k), θ (i + k) * θ i) ∧
    (∀ (t : ℤ) (k : ℕ), q < k → cov[Y t, Y (t + k); P] = 0) ∧
    (0 < σ₂ → ∀ t : ℤ, 0 < variance (Y t) P ∧
      ∀ k : ℕ, cov[Y t, Y (t + k); P] / variance (Y t) P =
        (∑ i ∈ Finset.range (q + 1 - k), θ (i + k) * θ i) / ∑ i ∈ Finset.range (q + 1), θ i ^ 2) ∧
    (StrictlyStationary P e → StrictlyStationary P Y) ∧
    (ErgodicProcess P e → ErgodicProcess P Y) := by
  intro Y
  have hI (t : ℤ) (j : ℕ) : Integrable (fun ω => θ j * e (t - j) ω) P :=
    ((hW.memLp (t - j)).integrable one_le_two).const_mul _
  have hM (t : ℤ) : (∫ ω, Y t ω ∂P) = μ := by
    change (∫ ω, μ + ∑ j ∈ Finset.range (q + 1), θ j * e (t - j) ω ∂P) = _
    have hi := integrable_finsetSum (Finset.range (q + 1)) (fun j _ => hI t j)
    have hEq := integral_add (integrable_const (μ := P) μ) hi
    change (∫ ω, μ + ∑ j ∈ Finset.range (q + 1), θ j * e (t - j) ω ∂P) = _ at hEq
    rw [hEq, integral_const, integral_finsetSum _ (fun j _ => hI t j)]
    simp [integral_const_mul, hW.mean_zero]
  have hC (t : ℤ) (k : ℕ) := covariance_finiteMovingAverage hW q θ μ t k
  have hV (t : ℤ) : variance (Y t) P = σ₂ * ∑ i ∈ Finset.range (q + 1), θ i ^ 2 := by
    have hMeas : Measurable (Y t) := by
      change Measurable (fun ω => μ + ∑ j ∈ Finset.range (q + 1), θ j * e (t - j) ω)
      exact measurable_const.add (Finset.measurable_fun_sum _ fun j _ =>
        measurable_const.mul (hW.measurable (t - j)))
    rw [← covariance_self hMeas.aemeasurable]
    simpa only [Y, Nat.cast_zero, add_zero, Nat.sub_zero, pow_two] using hC t 0
  refine ⟨hM, hV, hC, ?_, ?_, ?_, ?_⟩
  · intro t k hk
    rw [hC t k, Nat.sub_eq_zero_of_le (by omega), Finset.range_zero, Finset.sum_empty, mul_zero]
  · intro hσ t
    constructor
    · rw [hV t]
      have hpos : θ 0 ^ 2 ≤ ∑ i ∈ Finset.range (q + 1), θ i ^ 2 := by
        exact Finset.single_le_sum (f := fun i => θ i ^ 2) (fun i _ => sq_nonneg (θ i)) (by simp)
      rw [hθ, one_pow] at hpos
      exact mul_pos hσ (zero_lt_one.trans_le hpos)
    · intro k
      rw [hC t k, hV t, mul_comm σ₂, mul_comm σ₂, mul_div_mul_right _ _ hσ.ne']
  · intro hs
    let φ := fun y : ℕ → ℝ => μ + ∑ j ∈ Finset.range (q + 1), θ j * y j
    have hφ : Measurable φ := by dsimp [φ]; fun_prop
    exact theorem_14_2 hW.measurable hs hφ
  · intro he
    let φ := fun y : ℕ → ℝ => μ + ∑ j ∈ Finset.range (q + 1), θ j * y j
    have hφ : Measurable φ := by dsimp [φ]; fun_prop
    exact theorem_14_5 hW.measurable he hφ

end Hansen_METRICS.Ch14
