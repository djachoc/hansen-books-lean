import Hansen_METRICS.Ch16.DickeyFullerTLimit
import Hansen_METRICS.Ch16.EngleGrangerNormalInputs
import Hansen_METRICS.Ch16.CointegratingCovariance

noncomputable section

open Set Filter Function MeasureTheory ProbabilityTheory
open AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped Topology ENNReal NNReal Matrix

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.20. The intercept-only cointegrating slope and the finite projected variance. -/
def engleGrangerP1Direction {m : ℕ} (b : Fin m → ℝ) : Fin (m+1) → ℝ :=
  Fin.cases 1 (fun j => -(b j))

def engleGrangerP1Variance {m : ℕ} (b : Fin m → ℝ) (S : Matrix (Fin (m+1)) (Fin (m+1)) ℝ) : ℝ :=
  let c := engleGrangerP1Direction b
  c ⬝ᵥ (S *ᵥ c)

/-- ECON Theorem 16.20. The residual direction applied to a one-period increment. -/
theorem engleGrangerP1_direction_dot {m : ℕ} (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin (m+1))) :
    engleGrangerP1Direction b ⬝ᵥ x.ofLp = x.ofLp 0 - ∑ j, x.ofLp j.succ*b j := by
  unfold dotProduct
  rw [Fin.sum_univ_succ]
  simp only [engleGrangerP1Direction, Fin.cases_zero, Fin.cases_succ, one_mul, neg_mul,
    Finset.sum_neg_distrib, sub_eq_add_neg]
  congr 2
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

/-- ECON Theorem 16.20. In normalized coordinates the projected quadratic variation is
`1 + ‖β‖²`, with the first coordinate left in the regression residual. -/
theorem engleGrangerP1_variance_identity {m : ℕ} (b : Fin m → ℝ) :
    engleGrangerP1Variance b 1 = 1 + ∑ j, (b j)^2 := by
  dsimp only [engleGrangerP1Variance]
  rw [Matrix.one_mulVec]
  unfold dotProduct
  rw [Fin.sum_univ_succ]
  simp only [engleGrangerP1Direction, Fin.cases_zero, Fin.cases_succ, one_mul, neg_mul_neg, pow_two]

/-- ECON Theorem 16.20. The projected variance depends continuously on the fitted slope and
contemporaneous covariance, even when the latter is singular. -/
theorem continuous_engleGrangerP1_variance {m : ℕ} :
    Continuous (fun z : (Fin m → ℝ) × Matrix (Fin (m+1)) (Fin (m+1)) ℝ =>
      engleGrangerP1Variance z.1 z.2) := by
  have hC (i : Fin (m+1)) : Continuous (fun z : (Fin m → ℝ) ×
      Matrix (Fin (m+1)) (Fin (m+1)) ℝ => engleGrangerP1Direction z.1 i) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact continuous_const
    · exact ((continuous_apply j).comp continuous_fst).neg
  have hM (i j : Fin (m+1)) : Continuous (fun z : (Fin m → ℝ) ×
      Matrix (Fin (m+1)) (Fin (m+1)) ℝ => z.2 i j) := by fun_prop
  change Continuous (fun z : (Fin m → ℝ) × Matrix (Fin (m+1)) (Fin (m+1)) ℝ => ∑ i, engleGrangerP1Direction z.1 i *
    (∑ j, z.2 i j * engleGrangerP1Direction z.1 j))
  exact continuous_finsetSum _ fun i _ => (hC i).mul <|
    continuous_finsetSum _ fun j _ => (hM i j).mul (hC j)

/-- ECON Theorem 16.20. The actual fitted residual quadratic variation
is the empirical contemporaneous covariance in the fitted direction. -/
theorem engleGrangerP1_residual_increment_mean {Ω : Type*} {m : ℕ} (n : ℕ)
    (Y u : VectorSeries Ω (m+1)) (ω : Ω)
    (hInc : ∀ t : ℤ, Y t ω - Y (t-1) ω = u t ω) :
    let R := cointegratingResidual n false (fun t => Y t ω)
    let b (j : Fin m) := cointegratingCoefficient n false (fun t => Y t ω) (Sum.inr j)
    (n : ℝ)⁻¹ * dfIncrementEnergy n R =
      engleGrangerP1Variance b (cointegratingContemporaryProduct u n ω) := by
  intro R b
  let c := engleGrangerP1Direction b
  let X : Matrix (Fin n) (Fin (m+1)) ℝ := fun i j => (u ((i.val : ℤ)+1) ω).ofLp j
  have hR (i : Fin n) : R ((i.val : ℤ)+1)-R i.val = (X *ᵥ c) i := by
    have h := engleGranger_residual_increment_intercept n (fun t => Y t ω) ((i.val:ℤ)+1)
    rw [show (i.val:ℤ)+1-1 = i.val by ring] at h
    have he := hInc ((i.val:ℤ)+1)
    rw [show (i.val:ℤ)+1-1 = i.val by ring] at he
    change R ((i.val:ℤ)+1)-R i.val = (Y ((i.val:ℤ)+1) ω).ofLp 0 - (Y i.val ω).ofLp 0 -
      ∑ j, (((Y ((i.val:ℤ)+1) ω).ofLp j.succ - (Y i.val ω).ofLp j.succ) * b j) at h
    have he' (j : Fin (m+1)) : (Y ((i.val:ℤ)+1) ω).ofLp j - (Y i.val ω).ofLp j =
        (u ((i.val:ℤ)+1) ω).ofLp j := congrArg (fun z => z.ofLp j) he
    simp_rw [he'] at h
    rw [h, ← engleGrangerP1_direction_dot]
    exact dotProduct_comm _ _
  have hGram : cointegratingContemporaryProduct u n ω = (n : ℝ)⁻¹ • (Xᵀ*X) := by
    ext j k
    change (n : ℝ)⁻¹ * (∑ i : Fin n, (u ((i.val:ℤ)+1) ω).ofLp j * (u ((i.val:ℤ)+1) ω).ofLp k) = _
    rfl
  rw [hGram]
  change (n : ℝ)⁻¹ * ∑ i : Fin n, (R ((i.val:ℤ)+1)-R i.val)^2 =
    c ⬝ᵥ (((n : ℝ)⁻¹ • (Xᵀ*X)) *ᵥ c)
  simp_rw [hR]
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec,
    ← Matrix.dotProduct_transpose_mulVec]
  simp only [Matrix.transpose_transpose, dotProduct, pow_two]

/-- ECON Theorem 16.20. The p=1 test readout on normalized endpoints, level energy, residual
quadratic variation and inverse sample size. -/
def engleGrangerP1Readout (l r g q d : ℝ) : ℝ :=
  let s := (r^2-l^2-q)/2
  s / Real.sqrt (q*g-d*s^2)

/-- ECON Theorem 16.20. The p=1 residual ADF statistic has this exact
normalized readout at every positive sample size. -/
theorem engleGrangerP1_statistic_readout {n : ℕ} (hn : 0 < n) (R : ℤ → ℝ) :
    adfStatistic 0 n .none R =
      engleGrangerP1Readout ((Real.sqrt n)⁻¹*R 0) ((Real.sqrt n)⁻¹*R n)
        (((n : ℝ)^2)⁻¹ * dfLevelEnergy n R) ((n : ℝ)⁻¹ * dfIncrementEnergy n R) (n : ℝ)⁻¹ := by
  rw [dickeyFuller_statistic_sample_moments]
  have hnr : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hs (x : ℝ) : ((Real.sqrt n)⁻¹*x)^2 = (n : ℝ)⁻¹*x^2 := by
    rw [mul_pow, inv_pow, Real.sq_sqrt hnr.le]
  have hScore : (((Real.sqrt n)⁻¹ * R n)^2 - ((Real.sqrt n)⁻¹ * R 0)^2 -
      (n : ℝ)⁻¹*dfIncrementEnergy n R)/2 = (n : ℝ)⁻¹*dfLevelScore n R := by
    rw [hs, hs]
    nlinarith only [congrArg ((n : ℝ)⁻¹ * ·) (dfLevelScore_endpoints n R)]
  unfold engleGrangerP1Readout
  dsimp only
  rw [hScore]
  have he : (n : ℝ)⁻¹ * dfIncrementEnergy n R * (((n : ℝ)^2)⁻¹ * dfLevelEnergy n R) -
      (n : ℝ)⁻¹*((n : ℝ)⁻¹*dfLevelScore n R)^2 =
      ((n : ℝ)⁻¹)^2 * ((n : ℝ)⁻¹ * (dfIncrementEnergy n R*dfLevelEnergy n R-(dfLevelScore n R)^2)) := by
    rw [← inv_pow]
    ring
  rw [he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hnr.le)]
  exact (mul_div_mul_left _ _ (inv_ne_zero hnr.ne')).symm

/-- ECON Theorem 16.20. The sample intercept-regression coefficient is a measurable total function. -/
theorem measurable_cointegratingCoefficient_intercept {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (Y : VectorSeries Ω (m+1)) (hY : ∀ t, Measurable (Y t)) (n : ℕ) :
    Measurable (fun ω => cointegratingCoefficient n false (fun t => Y t ω)) := by
  let J := Fin 1 ⊕ Fin m
  let A (ω : Ω) : Matrix (Fin n) J ℝ := fun i => cointegratingDesign false (fun t => Y t ω) ((i.val:ℤ)+1)
  let b (ω : Ω) (i : Fin n) : ℝ := (Y ((i.val:ℤ)+1) ω).ofLp 0
  have hObs (t : ℤ) (j : Fin (m+1)) : Measurable (fun ω => (Y t ω).ofLp j) :=
    (EuclideanSpace.proj j).continuous.measurable.comp (hY t)
  have hDesign (t : ℤ) (j : J) : Measurable (fun ω => cointegratingDesign false (fun t => Y t ω) t j) := by
    cases j with
    | inl k => exact measurable_const
    | inr k => exact hObs t k.succ
  have hAm (i : Fin n) (j : J) : Measurable (fun ω => A ω i j) := hDesign _ _
  have hGram : Measurable (fun ω => (A ω)ᵀ*A ω) := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    change Measurable (fun ω => ∑ k : Fin n, A ω k i * A ω k j)
    exact Finset.measurable_fun_sum _ (fun k _ => (hAm k i).mul (hAm k j))
  have hInv : Measurable (Inv.inv : Matrix J J ℝ → Matrix J J ℝ) := by
    refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
    simp only [Matrix.inv_def, Matrix.smul_apply,Ring.inverse_eq_inv,smul_eq_mul]
    exact continuous_id.matrix_det.measurable.inv.mul
      ((continuous_apply j).comp ((continuous_apply i).comp continuous_id.matrix_adjugate)).measurable
  have hG (i j : J) : Measurable (fun ω => ((A ω)ᵀ*A ω)⁻¹ i j) :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (hInv.comp hGram))
  have hS (j : J) : Measurable (fun ω => ((A ω)ᵀ *ᵥ b ω) j) := by
    change Measurable (fun ω => ∑ i : Fin n, A ω i j * b ω i)
    exact Finset.measurable_fun_sum _ (fun i _ => (hAm i j).mul (hObs ((i.val:ℤ)+1) 0))
  have hCoef (j : J) : Measurable (fun ω => cointegratingCoefficient n false (fun t => Y t ω) j) := by
    change Measurable (fun ω => ∑ k : J, ((A ω)ᵀ*A ω)⁻¹ j k * ((A ω)ᵀ *ᵥ b ω) k)
    exact Finset.measurable_fun_sum _ (fun k _ => (hG j k).mul (hS k))
  exact Measurable.of_eval hCoef

/-- ECON Theorem 16.20. Each sample fitted residual in the intercept regression is measurable. -/
theorem measurable_cointegratingResidual_intercept {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (Y : VectorSeries Ω (m+1)) (hY : ∀ t, Measurable (Y t)) (n : ℕ) (t : ℤ) :
    Measurable (fun ω => cointegratingResidual n false (fun s => Y s ω) t) := by
  have hObs (j : Fin (m+1)) : Measurable (fun ω => (Y t ω).ofLp j) :=
    (EuclideanSpace.proj j).continuous.measurable.comp (hY t)
  have hDesign (j : Fin 1 ⊕ Fin m) : Measurable (fun ω => cointegratingDesign false (fun s => Y s ω) t j) := by
    cases j with
    | inl k => exact measurable_const
    | inr k => exact hObs k.succ
  have hCoef (j : Fin 1 ⊕ Fin m) : Measurable (fun ω => cointegratingCoefficient n false (fun s => Y s ω) j) :=
    (measurable_pi_apply j).comp (measurable_cointegratingCoefficient_intercept Y hY n)
  exact (hObs 0).sub (Finset.measurable_fun_sum _ (fun j _ => (hDesign j).mul (hCoef j)))

/-- ECON Theorem 16.20. The actual residual statistic is measurable in the finite sample. -/
theorem measurable_engleGrangerP1_statistic {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (Y : VectorSeries Ω (m+1)) (hY : ∀ t, Measurable (Y t)) (n : ℕ) :
    Measurable (fun ω => adfStatistic 0 n .none (cointegratingResidual n false (fun t => Y t ω))) := by
  have hR (t : ℤ) := measurable_cointegratingResidual_intercept Y hY n t
  let R (ω : Ω) := cointegratingResidual n false (fun t => Y t ω)
  have hLev : Measurable (fun ω => ∑ i : Fin n, (R ω i.val)^2) :=
    Finset.measurable_fun_sum _ (fun i _ => (hR i.val).pow_const _)
  have hStep (i : Fin n) : Measurable (fun ω => R ω ((i.val:ℤ)+1)-R ω i.val) :=
    (hR _).sub (hR _)
  have hQV : Measurable (fun ω => ∑ i : Fin n, (R ω ((i.val:ℤ)+1)-R ω i.val)^2) :=
    Finset.measurable_fun_sum _ (fun i _ => (hStep i).pow_const _)
  have hScore : Measurable (fun ω => ∑ i : Fin n, R ω i.val*(R ω ((i.val:ℤ)+1)-R ω i.val)) :=
    Finset.measurable_fun_sum _ (fun i _ => (hR i.val).mul (hStep i))
  simp_rw [dickeyFuller_statistic_sample_moments]
  exact hScore.div (Real.continuous_sqrt.measurable.comp
    (((hQV.mul hLev).sub (hScore.pow_const 2)).const_mul _))
end Hansen_METRICS.Ch16
