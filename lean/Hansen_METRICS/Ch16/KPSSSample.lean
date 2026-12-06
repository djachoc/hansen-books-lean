import Hansen_METRICS.Ch16.UnitRootLinearTrend
import Hansen_METRICS.Ch16.DickeyFullerStepIntegral

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal Matrix

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.15. Cumulative observed innovations at integer dates. -/
def kpssCumulative (e : ℕ → ℝ) (k : ℕ) : ℝ := ∑ i ∈ Finset.range k, e (i+1)

private theorem kpssCumulative_succ (e : ℕ → ℝ) (k : ℕ) :
    kpssCumulative e (k+1) = kpssCumulative e k + e (k+1) :=
  Finset.sum_range_succ _ _

private theorem kpss_summation_by_parts (e : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, (↑i+1 : ℝ) * e (i+1)) =
       (n : ℝ) * kpssCumulative e n - ∑ i ∈ Finset.range n, kpssCumulative e i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ (kpssCumulative e), kpssCumulative_succ,
      Nat.cast_succ, ih]
    ring

private theorem kpss_sum_dates (k : ℕ) :
    (∑ i ∈ Finset.range k, ((i : ℝ)+1)) = (k : ℝ)*((k : ℝ)+1)/2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ, ih]
    ring

private def kpssColumn {n : ℕ} (e : ℕ → ℝ) : Matrix (Fin n) (Fin 1) ℝ :=
  fun i _ => e (i.val+1)

/-- ECON Theorem 16.15. The normalized score for fitting the short-run
innovations to an intercept and time. -/
def kpssScaledScore (n : ℕ) (e : ℕ → ℝ) : Matrix (Fin 2) (Fin 1) ℝ :=
  (Real.sqrt n)⁻¹ • ((trendDesignMatrix n)ᵀ * kpssColumn e)

/-- ECON Theorem 16.15. Summation by parts expresses the two trend scores
using the endpoint and the mean of the normalized partial sums. -/
theorem kpssScaledScore_eq (e : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    kpssScaledScore n e = fun j _ =>
      (Real.sqrt n)⁻¹ * kpssCumulative e n -
        (if j = 0 then 0 else
          (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (Real.sqrt n)⁻¹ * kpssCumulative e i) := by
  ext j i
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hs (j : Fin 2) : kpssScaledScore n e j i =
      (Real.sqrt n)⁻¹ * ∑ k ∈ Finset.range n, linearTrendDesign n (k+1) j * e (k+1) := by
    unfold kpssScaledScore
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
      trendDesignMatrix, kpssColumn]
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => linearTrendDesign n (k+1) j * e (k+1)) n]
  rw [hs]
  have hz : ∀ t, linearTrendDesign n t 0 = 1 := fun _ => rfl
  have ho : ∀ t, linearTrendDesign n t 1 = (t : ℝ)/n := fun _ => rfl
  have hj : j = 0 ∨ j = 1 := by fin_cases j <;> decide
  rcases hj with rfl | rfl
  · simp [hz, kpssCumulative]
  · simp only [ho, Nat.cast_succ, show (1 : Fin 2) ≠ 0 by decide, ite_false]
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div, kpss_summation_by_parts, ← Finset.mul_sum]
    field_simp [hnR]

/-- ECON Theorem 16.15. The normalized two coefficients of the projection. -/
def kpssScaledFit (n : ℕ) (e : ℕ → ℝ) : Matrix (Fin 2) (Fin 1) ℝ :=
  (trendGram n)⁻¹ * kpssScaledScore n e

/-- ECON Theorem 16.15. The deterministic terms plus the observed error
in the KPSS regression. -/
def kpssLevels (d : Bool) (mu beta : ℝ) (e : ℕ → ℝ) (s : ℕ) :
    EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ => mu + (if d then beta*s else 0) + e s)

/-- ECON Theorem 16.15. The fitted error sequence used by the statistic. -/
def kpssFittedResidual (d : Bool) (n : ℕ) (mu beta : ℝ) (e : ℕ → ℝ) (t : ℕ) : ℝ :=
  ((if d then detrendedLevels (kpssLevels d mu beta e) n t
    else demeanedLevels (kpssLevels d mu beta e) n t)).ofLp 0

private theorem kpss_intercept_residual (mu beta : ℝ) (e : ℕ → ℝ) {n : ℕ} (hn : 0 < n) (t : ℕ) :
    kpssFittedResidual false n mu beta e t = e t - (n : ℝ)⁻¹ * kpssCumulative e n := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let L := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have h : (∑ i : Fin n, kpssLevels false mu beta e (0+i.val+1)).ofLp 0 =
      ∑ i : Fin n, (kpssLevels false mu beta e (0+i.val+1)).ofLp 0 :=
    map_sum L _ _
  change mu + 0 + e t - (n : ℝ)⁻¹ *
      (∑ i : Fin n, kpssLevels false mu beta e (0+i.val+1)).ofLp 0 = _
  rw [h]
  simp only [kpssLevels, WithLp.ofLp_toLp, Bool.false_eq_true, ↓reduceIte, add_zero,
    zero_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, kpssCumulative]
  rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ => e (i+1))]
  field_simp [hnR]
  ring

private theorem kpss_linear_residual (mu beta : ℝ) (e : ℕ → ℝ)
    {n : ℕ} (hn : 0 < n) (hG : (trendGram n).det ≠ 0) (t : ℕ) :
    kpssFittedResidual true n mu beta e t =
      e t - ∑ j : Fin 2, linearTrendDesign n t j *
        ((Real.sqrt n)⁻¹ * kpssScaledFit n e j 0) := by
  classical
  let A := trendDesignMatrix n
  let C : Matrix (Fin 2) (Fin 1) ℝ := fun j _ => ![mu, beta*n] j
  let E : Matrix (Fin n) (Fin 1) ℝ := kpssColumn e
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hs : (Real.sqrt n) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  have hA : IsUnit (Aᵀ*A).det := by
    apply isUnit_iff_ne_zero.mpr
    intro h
    apply hG
    rw [trendGram, Matrix.det_smul]
    change _ * (Aᵀ*A).det = 0
    rw [h, mul_zero]
  have hY : (fun i : Fin n => fun j : Fin 1 =>
      (kpssLevels true mu beta e (i.val+1)).ofLp j) = A*C+E := by
    funext i j
    change mu + (beta * ((i.val+1 : ℕ) : ℝ)) + e (i.val+1) = (A*C) i j + e (i.val+1)
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    change mu + beta * ((i.val+1 : ℕ) : ℝ) + e (i.val+1) =
      1 * mu + (((i.val+1 : ℕ) : ℝ)/n)*(beta*n) + e (i.val+1)
    field_simp [hnR]
  have hF : linearTrendCoefficient n (kpssLevels true mu beta e) =
      C + (Real.sqrt n)⁻¹ • kpssScaledFit n e := by
    change (Aᵀ*A)⁻¹ * Aᵀ * _ = _
    rw [hY, Matrix.mul_add, Matrix.mul_assoc, ← Matrix.mul_assoc Aᵀ A C,
      ← Matrix.mul_assoc (Aᵀ*A)⁻¹ (Aᵀ*A) C, Matrix.nonsing_inv_mul _ hA, Matrix.one_mul]
    congr 1
    unfold kpssScaledFit kpssScaledScore trendGram
    change (Aᵀ*A)⁻¹ * Aᵀ * E =
      (Real.sqrt n)⁻¹ • (((n : ℝ)⁻¹ • (Aᵀ*A))⁻¹ * ((Real.sqrt n)⁻¹ • (Aᵀ*E)))
    rw [inverse_smul_trend (inv_ne_zero hnR), inv_inv, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, smul_smul, Matrix.mul_assoc]
    have hσ : Real.sqrt n ≠ 0 := Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hn)
    have h : (Real.sqrt n)⁻¹ * (n : ℝ) * (Real.sqrt n)⁻¹ = 1 := by
      field_simp [hσ]
      nlinarith only [hs]
    rw [h, one_smul]
  have hModel :
      ∑ j : Fin 2, linearTrendDesign n t j * C j 0 = mu + beta*t := by
    simp [Fin.sum_univ_two, linearTrendDesign, C]
    field_simp [hnR]
  simp only [kpssFittedResidual, ↓reduceIte, detrendedLevels, kpssLevels,
    WithLp.ofLp_toLp, hF, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_add,
    Finset.sum_add_distrib, hModel]
  ring

/-- ECON Theorem 16.15. Cumulative residuals use the discrete integrals of
the intercept and time design columns. -/
theorem kpss_cumulative_residual (d : Bool) (mu beta : ℝ) (e : ℕ → ℝ)
    {n : ℕ} (hn : 0 < n) (hG : (trendGram n).det ≠ 0) (k : ℕ) :
    (Real.sqrt n)⁻¹ * kpssCumulative (kpssFittedResidual d n mu beta e) k =
      (Real.sqrt n)⁻¹ * kpssCumulative e k -
      (if d then
        ((k : ℝ)/n) * kpssScaledFit n e 0 0 +
        ((k : ℝ)*((k : ℝ)+1)/(2*(n : ℝ)^2)) * kpssScaledFit n e 1 0
      else ((k : ℝ)/n) * ((Real.sqrt n)⁻¹ * kpssCumulative e n)) := by
  have hInv : ((n : ℝ)⁻¹) = ((Real.sqrt n)⁻¹)^2 := by
    rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  cases d
  · simp only [Bool.false_eq_true, ↓reduceIte, kpssCumulative]
    simp_rw [kpss_intercept_residual mu beta e hn]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    unfold kpssCumulative
    ring
  · simp only [↓reduceIte, kpssCumulative]
    simp_rw [kpss_linear_residual mu beta e hn hG, Fin.sum_univ_two]
    simp only [linearTrendDesign, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    simp_rw [Nat.cast_succ, div_mul_eq_mul_div]
    rw [← Finset.sum_div, ← Finset.sum_mul, kpss_sum_dates]
    simp only [div_eq_mul_inv, mul_inv_rev, ← inv_pow, hInv]
    ring

private theorem kpss_score_fitted_column (e : ℕ → ℝ) {n : ℕ} (hn : 0 < n)
    (hG : (trendGram n).det ≠ 0) :
    (trendDesignMatrix n)ᵀ * (kpssColumn e -
      (trendDesignMatrix n) * ((Real.sqrt n)⁻¹ • kpssScaledFit n e)) = 0 := by
  let A := trendDesignMatrix n
  let E : Matrix (Fin n) (Fin 1) ℝ := kpssColumn e
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hσ : Real.sqrt n ≠ 0 := Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hn)
  have hG' : IsUnit (trendGram n).det := isUnit_iff_ne_zero.mpr hG
  have hFit : trendGram n * kpssScaledFit n e = kpssScaledScore n e := by
    unfold kpssScaledFit
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hG', Matrix.one_mul]
  have hGram : Aᵀ * A = (n : ℝ) • trendGram n := by
    change _ = (n : ℝ) • ((n : ℝ)⁻¹ • (Aᵀ * A))
    rw [smul_smul, mul_inv_cancel₀ hnR, one_smul]
  change Aᵀ * (E - A * ((Real.sqrt n)⁻¹ • kpssScaledFit n e)) = 0
  rw [Matrix.mul_sub, ← Matrix.mul_assoc, Matrix.mul_smul, hGram, Matrix.smul_mul, hFit]
  unfold kpssScaledScore
  rw [smul_smul, smul_smul]
  have h : (Real.sqrt n)⁻¹ * (n : ℝ) * (Real.sqrt n)⁻¹ = 1 := by
    field_simp [hσ]
    nlinarith only [Real.sq_sqrt (Nat.cast_nonneg n)]
  rw [h, one_smul, sub_self]

/-- ECON Theorem 16.15. The fitted intercept ensures that the residuals
sum to zero in both regressions. -/
theorem kpss_terminal_zero (d : Bool) (mu beta : ℝ) (e : ℕ → ℝ)
    {n : ℕ} (hn : 0 < n) (hG : (trendGram n).det ≠ 0) :
    kpssCumulative (kpssFittedResidual d n mu beta e) n = 0 := by
  cases d
  · unfold kpssCumulative
    simp_rw [kpss_intercept_residual mu beta e hn]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    unfold kpssCumulative
    rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_mul, sub_self]
  · let A := trendDesignMatrix n
    let E : Matrix (Fin n) (Fin 1) ℝ := kpssColumn e
    let B : Matrix (Fin 2) (Fin 1) ℝ := (Real.sqrt n)⁻¹ • kpssScaledFit n e
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 1) ℝ => M 0 0)
      (kpss_score_fitted_column e hn hG)
    change (Aᵀ * (E - A*B)) 0 0 = 0 at h
    rw [Matrix.mul_apply] at h
    change (∑ i : Fin n, 1 * (E - A*B) i 0) = 0 at h
    simp only [one_mul] at h
    have he (i : Fin n) : (E - A*B) i 0 = kpssFittedResidual true n mu beta e (i.val+1) := by
      rw [kpss_linear_residual mu beta e hn hG, Matrix.sub_apply, Matrix.mul_apply]
      rfl
    simp_rw [he] at h
    simpa only [kpssCumulative, Fin.sum_univ_eq_sum_range
      (fun i : ℕ => kpssFittedResidual true n mu beta e (i+1)) n] using h

/-- ECON Theorem 16.15. The left-grid square integral is the KPSS
numerator when the terminal residual sum is zero. -/
theorem kpss_step_squareIntegral (e : ℕ → ℝ) {n : ℕ} (hn : 0 < n)
    (he : kpssCumulative e n = 0) (c : ℝ) :
    scalarPathSquareIntegral (seriesStepPath n (fun i => WithLp.toLp 2
      (fun _ : Fin 1 => c * ((Real.sqrt n)⁻¹ * kpssCumulative e i)))) = c^2 * kpssNumerator n e := by
  rw [scalarPathSquareIntegral_seriesStepPath n hn]
  let f (k : ℕ) := (kpssCumulative e k)^2
  have hsum : (∑ i ∈ Finset.range n, f i) = ∑ i ∈ Finset.range n, f (i+1) := by
    have h1 := Finset.sum_range_succ f n
    have h2 := Finset.sum_range_succ' f n
    have h0 : f 0 = 0 := by simp [f,kpssCumulative]
    have hn' : f n = 0 := by simp [f,he]
    rw [h0,add_zero] at h2
    rw [hn',add_zero] at h1
    exact h1.symm.trans h2
  have hpow : ((Real.sqrt n)⁻¹)^2 = (n : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  simp_rw [mul_pow, hpow, ← mul_assoc, ← Finset.mul_sum]
  have hNum : kpssNumerator n e = ((n : ℝ)^2)⁻¹ * ∑ i ∈ Finset.range n, f (i+1) := by
    unfold kpssNumerator f kpssCumulative
    simp_rw [Fin.sum_univ_eq_sum_range (fun t : ℕ => e (t+1))]
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (∑ t ∈ Finset.range (i+1), e (t+1))^2) n]
  change (n : ℝ)⁻¹ * (c^2 * (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f i) = _
  rw [hNum, hsum, ← inv_pow]
  ring

end Hansen_METRICS.Ch16
