/-
ECON Theorem 29.6 support: the fold score and Gram events hold with
probability tending to one, and the summed per-fold bounds are of the sparse rate.
-/
import Hansen_METRICS.Ch29.PartialLinearCrossFitRates

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set StatLean.HighDimensionalStatistics
open scoped ENNReal NNReal Topology InnerProductSpace

namespace Hansen_METRICS.Ch29

/-- ECON Theorem 29.6. Helper: a union-bound tail with exponent above one in the log dimension vanishes. -/
theorem pl_rate_tendsto {P : ℕ → ℕ} (hP : Tendsto P atTop atTop) {κ : ℝ} (hκ : 1 < κ) :
    Tendsto (fun m => ENNReal.ofReal (2 * (P m : ℝ) * Real.exp (-κ * Real.log (P m))))
      atTop (𝓝 0) := by
  have hp : Tendsto (fun n => (P n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hP
  have hlog : Tendsto (fun n => Real.log (P n)) atTop atTop := Real.tendsto_log_atTop.comp hp
  have hrate : Tendsto (fun n => 2 * (P n : ℝ) * Real.exp (-κ * Real.log (P n)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => (1 - κ) * Real.log (P n)) atTop atBot :=
      hlog.const_mul_atTop_of_neg (by linarith)
    have h2 := (Real.tendsto_exp_atBot.comp h1).const_mul 2
    rw [mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards [hp.eventually_gt_atTop 0] with n hn
    simp only [Function.comp]
    rw [show (1 - κ) * Real.log (P n) = Real.log (P n) + (-κ * Real.log (P n)) by ring,
      Real.exp_add, Real.exp_log hn]
    ring
  simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hrate

/-- ECON Theorem 29.6. Helper: the sub-sample score events of a fold hold with probability tending to one. -/
theorem pl_sub_score_tendsto {Ω Ζ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ζ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p : ℕ → ℕ} {Z : ℕ → Ω → Ζ}
    {e V : Ζ → ℝ} {x : ∀ n, Ζ → EuclideanSpace ℝ (Fin (p n))}
    {β γ : ∀ n, EuclideanSpace ℝ (Fin (p n))} {θ c : ℝ} {σ2 : ℝ≥0}
    (hModel : PartialLinearSample μ p Z e V x β γ θ c σ2) (hσ : 0 < σ2) {K : ℕ} (hK : 0 < K)
    {q : ℕ → ℕ} (hq : ∀ m, 0 < m → 0 < q m) (idx : ∀ m, Fin (q m) → Fin (K * m))
    (hidx : ∀ m, Function.Injective (idx m)) (a b C : ℝ) (hC : 0 < C)
    (hab : 0 < a ^ 2 + b ^ 2) (hCab : 32 * ((a ^ 2 + b ^ 2) * σ2) < C ^ 2) :
    Tendsto (fun m => μ {ω | C * Real.sqrt ((q m : ℝ) * Real.log (p (K * m))) / 4 <
      linfNorm (designMap (Matrix.of fun (r : Fin (q m)) (j : Fin (p (K * m))) =>
          (x (K * m) (Z (idx m r).val ω)).ofLp j)ᵀ
        (a • WithLp.toLp 2 (fun r : Fin (q m) => e (Z (idx m r).val ω)) +
          b • WithLp.toLp 2 (fun r : Fin (q m) => V (Z (idx m r).val ω))))}) atTop (𝓝 0) := by
  have hKm : Tendsto (fun m => K * m) atTop atTop := by
    refine tendsto_atTop.2 (fun a => ?_)
    filter_upwards [eventually_ge_atTop a] with m hm
    exact hm.trans (Nat.le_mul_of_pos_left _ hK)
  have hP : Tendsto (fun m => p (K * m)) atTop atTop := hModel.dimension_grows.comp hKm
  have hs : 0 < (a ^ 2 + b ^ 2) * (σ2 : ℝ) := mul_pos hab (by exact_mod_cast hσ)
  have hκ1 : 1 < C ^ 2 / (32 * ((a ^ 2 + b ^ 2) * σ2)) := by
    rw [lt_div_iff₀ (by positivity)]; linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (pl_rate_tendsto hP hκ1) (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_gt_atTop 0, hP.eventually_ge_atTop 1] with m hm hpm
  have hKm0 : 0 < K * m := Nat.mul_pos hK hm
  have hbd : ∀ᵐ ω ∂μ, ∀ i : Fin (K * m), ∀ j : Fin (p (K * m)),
      |(x (K * m) (Z i.val ω)).ofLp j| ≤ 1 :=
    ae_all_iff.2 fun i => pl_covariate_bounded hModel hKm0 i.val
  exact pl_sub_score_event_bound hModel hσ hpm hbd (hq m hm) (idx m) (hidx m) a b C hC hab

/-- ECON Theorem 29.6. Helper: the entrywise Gram deviation of a fold of size at least the fold length is eventually below the Gram threshold with probability tending to one. -/
theorem pl_gram_event_tendsto {Ω Ζ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ζ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p : ℕ → ℕ} {Z : ℕ → Ω → Ζ}
    {e V : Ζ → ℝ} {x : ∀ n, Ζ → EuclideanSpace ℝ (Fin (p n))}
    {β γ : ∀ n, EuclideanSpace ℝ (Fin (p n))} {θ c : ℝ} {σ2 : ℝ≥0}
    (hModel : PartialLinearSample μ p Z e V x β γ θ c σ2) {K : ℕ} (hK : 0 < K)
    {q : ℕ → ℕ} (hq : ∀ m, m ≤ q m) (idx : ∀ m, Fin (q m) → ℕ)
    (hidx : ∀ m, Function.Injective (idx m)) :
    Tendsto (fun m => μ {ω | ∃ j l : Fin (p (K * m)),
      Real.sqrt (6 * Real.log (p (K * m)) / m) < |(q m : ℝ)⁻¹ * ∑ r : Fin (q m),
        (x (K * m) (Z (idx m r) ω)).ofLp j * (x (K * m) (Z (idx m r) ω)).ofLp l -
        ∫ ω', (x (K * m) (Z 0 ω')).ofLp j * (x (K * m) (Z 0 ω')).ofLp l ∂μ|}) atTop (𝓝 0) := by
  have hKm : Tendsto (fun m => K * m) atTop atTop := by
    refine tendsto_atTop.2 (fun a => ?_)
    filter_upwards [eventually_ge_atTop a] with m hm
    exact hm.trans (Nat.le_mul_of_pos_left _ hK)
  have hP : Tendsto (fun m => p (K * m)) atTop atTop := hModel.dimension_grows.comp hKm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (pl_rate_tendsto hP (κ := 2) one_lt_two) (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_gt_atTop 0, hP.eventually_ge_atTop 1] with m hm hpm
  have hKm0 : 0 < K * m := Nat.mul_pos hK hm
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hqR : (m : ℝ) ≤ q m := by exact_mod_cast hq m
  have hq0 : 0 < q m := lt_of_lt_of_le hm (hq m)
  have hPR : (0 : ℝ) < p (K * m) := by exact_mod_cast hpm
  have hL : 0 ≤ Real.log (p (K * m)) := Real.log_nonneg (by exact_mod_cast hpm)
  set τ := Real.sqrt (6 * Real.log (p (K * m)) / m) with hτ
  have hτ2 : τ ^ 2 = 6 * Real.log (p (K * m)) / m := Real.sq_sqrt (by positivity)
  refine (pl_gram_deviation_tail hModel hKm0 hq0 (idx m) (hidx m) (Real.sqrt_nonneg _)).trans ?_
  apply ENNReal.ofReal_le_ofReal
  have hexp : Real.exp (-(q m : ℝ) * τ ^ 2 / 2) ≤ Real.exp (-3 * Real.log (p (K * m))) := by
    apply Real.exp_le_exp.2
    rw [hτ2]
    have h1 : (m : ℝ) * (6 * Real.log (p (K * m)) / m) = 6 * Real.log (p (K * m)) := by
      field_simp
    have h2 : (m : ℝ) * (6 * Real.log (p (K * m)) / m) ≤
        (q m : ℝ) * (6 * Real.log (p (K * m)) / m) :=
      mul_le_mul_of_nonneg_right hqR (by positivity)
    linarith
  calc 2 * (p (K * m) : ℝ) ^ 2 * Real.exp (-(q m : ℝ) * τ ^ 2 / 2) ≤
        2 * (p (K * m) : ℝ) ^ 2 * Real.exp (-3 * Real.log (p (K * m))) :=
      mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = 2 * (p (K * m) : ℝ) * Real.exp (-2 * Real.log (p (K * m))) := by
      rw [show (-3 : ℝ) * Real.log (p (K * m)) =
          Real.log (p (K * m)) + -2 * Real.log (p (K * m)) - 2 * Real.log (p (K * m)) +
            Real.log (p (K * m)) - Real.log (p (K * m)) by ring]
      rw [show Real.log (p (K * m)) + -2 * Real.log (p (K * m)) - 2 * Real.log (p (K * m)) +
            Real.log (p (K * m)) - Real.log (p (K * m)) =
          -2 * Real.log (p (K * m)) - Real.log (p (K * m)) by ring]
      rw [Real.exp_sub, Real.exp_log hPR]
      field_simp

/-- ECON Theorem 29.6. Helper: the Gram threshold times the sparsity is at most a constant multiple of the sparse rate along the equal-fold sample sizes. -/
theorem pl_cf_tau_le {K m : ℕ} (hK : 0 < K) (hm : 0 < m) {s L : ℝ} (hs : 0 ≤ s) (hL : 1 ≤ L) :
    Real.sqrt (6 * L / m) * s ≤ Real.sqrt (6 * K) * (s * L / Real.sqrt ((K * m : ℕ) : ℝ)) := by
  have hKR : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hL0 : 0 ≤ L := by linarith
  have hN : (0 : ℝ) < ((K * m : ℕ) : ℝ) := by push_cast; positivity
  have h6 : 0 ≤ 6 * L / m := by positivity
  rw [← pow_le_pow_iff_left₀ (mul_nonneg (Real.sqrt_nonneg _) hs)
    (mul_nonneg (Real.sqrt_nonneg _) (by positivity)) two_ne_zero]
  rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt h6, Real.sq_sqrt (by positivity),
    Real.sq_sqrt hN.le]
  push_cast
  rw [show 6 * (K : ℝ) * ((s * L) ^ 2 / (K * m)) = 6 * s ^ 2 * L * L / m by
      field_simp]
  rw [show 6 * L / (m : ℝ) * s ^ 2 = 6 * s ^ 2 * L * 1 / m by ring]
  apply div_le_div_of_nonneg_right _ hmR.le
  exact mul_le_mul_of_nonneg_left hL (by positivity)

/-- ECON Theorem 29.6. Helper: the per-fold bounds, summed and normalized, are of the sparse rate plus its square. -/
theorem pl_cf_rate {K m : ℕ} (hK : 0 < K) (hm : 0 < m) {s L A B : ℝ} (hs : 0 ≤ s)
    (hL : 1 ≤ L) (hB : 0 ≤ B) :
    (Real.sqrt ((K * m : ℕ) : ℝ))⁻¹ *
        ((K : ℝ) * (A * (s * L) + B * (Real.sqrt (6 * L / m) * s ^ 2 * L))) ≤
      (K : ℝ) * (A * (s * L / Real.sqrt ((K * m : ℕ) : ℝ)) +
        B * Real.sqrt (6 * K) * (s * L / Real.sqrt ((K * m : ℕ) : ℝ)) ^ 2) := by
  have ht := pl_cf_tau_le hK hm hs hL
  have hL0 : 0 ≤ L := by linarith
  have hr0 : 0 ≤ s * L / Real.sqrt ((K * m : ℕ) : ℝ) := by positivity
  have hKR : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  calc _ = (K : ℝ) * (A * (s * L / Real.sqrt ((K * m : ℕ) : ℝ)) +
        B * ((Real.sqrt (6 * L / m) * s) * (s * L / Real.sqrt ((K * m : ℕ) : ℝ)))) := by ring
    _ ≤ (K : ℝ) * (A * (s * L / Real.sqrt ((K * m : ℕ) : ℝ)) +
        B * ((Real.sqrt (6 * K) * (s * L / Real.sqrt ((K * m : ℕ) : ℝ))) *
          (s * L / Real.sqrt ((K * m : ℕ) : ℝ)))) := by gcongr
    _ = _ := by ring

/-- ECON Theorem 29.6. Helper: per-fold bounds sum over the folds. -/
theorem pl_cf_sum_bounds {K : ℕ} (Q P VV VE : Fin K → ℝ) (θ Bd Bn : ℝ)
    (hd : ∀ k, |Q k - VV k| ≤ Bd) (hn : ∀ k, |P k - θ * Q k - VE k| ≤ Bn) :
    |∑ k, Q k - ∑ k, VV k| ≤ K * Bd ∧ |∑ k, P k - θ * ∑ k, Q k - ∑ k, VE k| ≤ K * Bn := by
  constructor
  · rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k, |Q k - VV k| ≤ ∑ _k : Fin K, Bd := Finset.sum_le_sum fun k _ => hd k
      _ = K * Bd := by simp
  · rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k, |P k - θ * Q k - VE k| ≤ ∑ _k : Fin K, Bn := Finset.sum_le_sum fun k _ => hn k
      _ = K * Bn := by simp

/-- ECON Theorem 29.6. Helper: a fold design matrix is measurable. -/
theorem pl_fold_design_measurable {Ω Ζ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ζ]
    {p : ℕ → ℕ} {Z : ℕ → Ω → Ζ} {x : ∀ n, Ζ → EuclideanSpace ℝ (Fin (p n))}
    (hZ : ∀ i, Measurable (Z i)) (hx : ∀ n, Measurable (x n)) (N q : ℕ) (index : Fin q → ℕ) :
    Measurable (fun ω : Ω => Matrix.of fun (i : Fin q) (j : Fin (p N)) =>
      (x N (Z (index i) ω)).ofLp j) :=
  Measurable.of_eval_matrix _ fun i j =>
    (measurable_pi_apply j).comp ((WithLp.measurable_ofLp 2 _).comp ((hx N).comp (hZ (index i))))

/-- ECON Theorem 29.6. Helper: a fold vector of scalar observations is measurable. -/
theorem pl_fold_vec_measurable {Ω Ζ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ζ]
    {Z : ℕ → Ω → Ζ} {f : Ζ → ℝ} (hf : Measurable f) (hZ : ∀ i, Measurable (Z i)) (q : ℕ)
    (index : Fin q → ℕ) :
    Measurable (fun ω : Ω =>
      (WithLp.toLp 2 (fun i : Fin q => f (Z (index i) ω)) : EuclideanSpace ℝ (Fin q))) :=
  (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun i => hf.comp (hZ (index i)))

/-- ECON Theorem 29.6. Helper: the log dimension is at least one once the dimension is at least four. -/
theorem pl_log_ge_one {d : ℕ} (hd : 4 ≤ d) : 1 ≤ Real.log d := by
  have h4 : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2)) := by linarith [Real.add_one_le_exp (-(1 / 2))]
  have h2 : Real.exp 1 * Real.exp (-(1 / 2)) * Real.exp (-(1 / 2)) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]; norm_num
  have h3 : Real.exp 1 * (1 / 4) ≤ Real.exp 1 * (Real.exp (-(1 / 2)) * Real.exp (-(1 / 2))) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (Real.exp_pos 1).le
  have he : Real.exp 1 ≤ d := by nlinarith
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ _ := Real.log_le_log (Real.exp_pos 1) he

end Hansen_METRICS.Ch29
