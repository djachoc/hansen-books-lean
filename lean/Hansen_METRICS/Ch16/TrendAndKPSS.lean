import Hansen_METRICS.Ch16.TimeSeriesModels

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Matrix

namespace Hansen_METRICS.Ch16

/-- ECON Result (16.6 sample mean and linear trend regression under a unit root).
A sample mean over times first+1 through first+count. -/
def levelIntervalMean {m : ℕ} (Y : ℕ → EuclideanSpace ℝ (Fin m))
    (first count : ℕ) : EuclideanSpace ℝ (Fin m) :=
  (count : ℝ)⁻¹ • ∑ j : Fin count, Y (first + j.val + 1)

/-- ECON Result (16.6 sample mean and linear trend regression under a unit root).
The intercept and scaled deterministic time regressors. -/
def linearTrendDesign (n t : ℕ) : Fin 2 → ℝ :=
  ![1, (t : ℝ)/n]

/-- ECON Result (16.6 sample mean and linear trend regression under a unit root).
The sample trend Gram and coefficient matrices with time scaled by n. -/
def linearTrendCoefficient {m : ℕ} (n : ℕ) (Y : ℕ → EuclideanSpace ℝ (Fin m)) :
    Matrix (Fin 2) (Fin m) ℝ :=
  let A : Matrix (Fin n) (Fin 2) ℝ := fun i j => linearTrendDesign n (i.val+1) j
  let B : Matrix (Fin n) (Fin m) ℝ := fun i j => (Y (i.val+1)).ofLp j
  (Aᵀ * A)⁻¹ * Aᵀ * B

/-- ECON Result (16.6 sample mean and linear trend regression under a unit root).
The limiting trend coefficients are the continuous projection on one and time. -/
def brownianTrendCoefficient {m : ℕ} (p : UnitPath m) : Matrix (Fin 2) (Fin m) ℝ :=
  let a := unitPathIntegral (fun _ => 1) 0 1 p
  let b := unitPathIntegral id 0 1 p
  fun i j => if i = 0 then 4*a.ofLp j - 6*b.ofLp j else -6*a.ofLp j + 12*b.ofLp j

/-- ECON Theorem 16.5. Subtracting any affine vector-valued path preserves
boundedness in the uniform path space. -/
def removeAffinePath {m : ℕ} (p : UnitPath m) (a b : Fin m → ℝ) : UnitPath m := by
  refine ⟨fun z => p z - a z.2 - (z.1 : ℝ)*b z.2, memℓp_infty ?_⟩
  let A := ∑ j, |a j|
  let B := ∑ j, |b j|
  refine ⟨‖p‖ + A+B, ?_⟩
  rintro _ ⟨⟨r,j⟩,rfl⟩
  have hp : |p (r,j)| ≤ ‖p‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero p (r,j)
  have ha : |a j| ≤ A := Finset.single_le_sum (f := fun j => |a j|)
    (fun j _ => abs_nonneg (a j)) (Finset.mem_univ _)
  have hb : |b j| ≤ B := Finset.single_le_sum (f := fun j => |b j|)
    (fun j _ => abs_nonneg (b j)) (Finset.mem_univ _)
  have hr : |(r : ℝ)| ≤ 1 := by rw [abs_of_nonneg r.property.1]; exact r.property.2
  have hprod : |(r : ℝ)*b j| ≤ B := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hr (abs_nonneg _)).trans (by simpa only [one_mul] using hb)
  change |p (r,j) - a j - (r : ℝ)*b j| ≤ ‖p‖+A+B
  exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hp ha)) hprod)

/-- ECON Theorem 16.5. The demeaned path subtracts the time integral. -/
def demeanedBrownianPath {m : ℕ} (p : UnitPath m) : UnitPath m :=
  removeAffinePath p (unitPathIntegral (fun _ => 1) 0 1 p).ofLp 0

/-- ECON Theorem 16.5. The detrended path removes the population linear projection. -/
def detrendedBrownianPath {m : ℕ} (p : UnitPath m) : UnitPath m :=
  removeAffinePath p (brownianTrendCoefficient p 0) (brownianTrendCoefficient p 1)

/-- ECON Theorem 16.5. The bridge subtracts the affine interpolant of the
initial and terminal values. -/
def brownianBridgePath {m : ℕ} (p : UnitPath m) : UnitPath m :=
  let a (j : Fin m) := p (⟨0,by norm_num [UnitTime]⟩,j)
  let b (j : Fin m) := p (⟨1,by norm_num [UnitTime]⟩,j) - a j
  removeAffinePath p a b

/-- ECON Theorem 16.5. Sample demeaning in the original levels. -/
def demeanedLevels {m : ℕ} (Y : ℕ → EuclideanSpace ℝ (Fin m)) (n t : ℕ) :
    EuclideanSpace ℝ (Fin m) :=
  Y t - levelIntervalMean Y 0 n

/-- ECON Theorem 16.5. Linear trend residuals in the original levels. -/
def detrendedLevels {m : ℕ} (Y : ℕ → EuclideanSpace ℝ (Fin m)) (n t : ℕ) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun j => (Y t).ofLp j - ∑ i : Fin 2, linearTrendDesign n t i * linearTrendCoefficient n Y i j)

/-- ECON Theorem 16.5. First-difference detrending subtracts estimated drift
and the initial level. -/
def differenceDetrendedLevels {m : ℕ} (Y : ℕ → EuclideanSpace ℝ (Fin m)) (n t : ℕ) :
    EuclideanSpace ℝ (Fin m) :=
  Y t - Y 0 - ((t : ℝ)/n) • (Y n - Y 0)

/-- ECON Theorem 16.5. Scale and interpolate finite-sample residuals as a step path. -/
def normalizedGridResiduals {m : ℕ} (n : ℕ) (f : ℕ → EuclideanSpace ℝ (Fin m)) : UnitPath m :=
  seriesStepPath n (fun t => (Real.sqrt n)⁻¹ • f t)

/-- ECON Theorem 16.15. The numerator of the KPSS statistic. -/
def kpssNumerator (n : ℕ) (e : ℕ → ℝ) : ℝ :=
  ((n : ℝ)^2)⁻¹ * ∑ i : Fin n, (∑ t : Fin (i.val+1), e (t.val+1))^2

/-- ECON Theorem 16.15. The Bartlett-weighted long-run variance estimate. -/
def kpssBartlett (n M : ℕ) (e : ℕ → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ((∑ t : Fin n, e (t.val+1)^2) +
    2 * ∑ l : Fin M, (1-((l.val+1 : ℕ) : ℝ)/(M+1)) *
      ∑ t : Fin (n-(l.val+1)), e (t.val+1)*e (t.val+l.val+2))

/-- ECON Theorem 16.15. The exact deterministic upper bound for the KPSS
numerator at the unit-root scale is quadratic in sample size. -/
theorem kpss_numerator_unit_root_bound (n : ℕ) (e : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i : Fin n, |e (i.val+1)| ≤ C * Real.sqrt (n : ℝ)) :
    kpssNumerator n e ≤ (n : ℝ)^2 * C^2 := by
  by_cases hn : n = 0
  · subst n
    simp [kpssNumerator]
  have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hpt (i : Fin n) : (∑ t : Fin (i.val+1), e (t.val+1))^2 ≤
      (n : ℝ)^2 * C^2 * n := by
    have hbound : |∑ t : Fin (i.val+1), e (t.val+1)| ≤ (n : ℝ) * (C * Real.sqrt (n : ℝ)) := by
      calc
        _ ≤ ∑ t : Fin (i.val+1), |e (t.val+1)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin (i.val+1), C * Real.sqrt (n : ℝ) :=
          Finset.sum_le_sum fun t _ => h ⟨t.val, t.isLt.trans_le (Nat.succ_le_of_lt i.isLt)⟩
        _ = ((i.val+1 : ℕ) : ℝ) * (C * Real.sqrt (n : ℝ)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (by exact_mod_cast Nat.succ_le_of_lt i.isLt) (by positivity)
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hbound 2
    rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt hn'.le] at hsq
    convert hsq using 1
    all_goals ring
  have hsum : (∑ i : Fin n, (∑ t : Fin (i.val+1), e (t.val+1))^2) ≤
      (n : ℝ) * ((n : ℝ)^2*C^2*n) := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun i _ => hpt i)
  unfold kpssNumerator
  rw [← div_eq_inv_mul, div_le_iff₀ (sq_pos_of_pos hn')]
  convert hsum using 1
  all_goals ring

end Hansen_METRICS.Ch16
