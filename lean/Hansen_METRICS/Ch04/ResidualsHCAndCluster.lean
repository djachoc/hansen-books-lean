import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Covariance
import Hansen_PSE.Common.MultivariateGaussian
import Hansen_PSE.Ch05
import Hansen_METRICS.Ch03

/-!
ECON Chapter 4, Part B: Residuals, Variance Estimation, HC0-HC3 and Clustered Inference.

Lean 4 formalization of the 23 results covering Sections 4.10-4.23 of
Bruce E. Hansen (2022), *Econometrics*, Chapter 4.
Section 4.10: Conditional moments of residuals, leave-one-out prediction errors, and standardized
  residuals (`result_4_10_*`).
Section 4.11: Bias of `σ̂²`, conditional and unconditional unbiasedness of `s²`, and unbiasedness
  and Gaussian variance comparison of `σ̄²` (`result_4_11_*`).
Section 4.12: Out-of-sample mean-squared forecast error and leave-one-out MSPE (`theorem_4_6`).
Sections 4.13-4.15: Homoskedastic, ideal, and HC0/HC2/HC3 covariance estimators and coefficient
  standard errors (`result_4_13_*`, `result_4_14_*`, `result_4_15_*`).
Section 4.18: Monotonicity of `R²`, `t`-statistic criterion for `R̄²`, and non-monotonicity /
  negativity of `R̃²` (`result_4_18_r_squared_additional_regressors`).
Sections 4.21-4.23: Clustered sampling (`Assumption4_4`), clustered OLS unbiasedness and
  variance (`theorem_4_7`, `result_4_21_*`), Moulton formula, leave-one-cluster-out identities,
  conservative CR3 estimator, finite-sample rank ceiling and Lindeberg negligibility condition
  (`result_4_22_*`), and nested fine-versus-coarse clustering decomposition (`result_4_23_*`).
-/

noncomputable section

open Finset Function Filter Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MatrixOrder

namespace Hansen_METRICS.Ch04

/-! ### Internal Linear-Transformation, Quadratic-Form & Loewner Helpers -/

/-- ECON Result (4.10 conditional moments of residuals).
Bridge from `X.rank = card κ` to positive definiteness of `Xᵀ * X`. -/
private theorem ch04b_posDef_of_rank {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {X : Matrix ι κ ℝ} (hX : X.rank = Fintype.card κ) : (Xᵀ * X).PosDef :=
  (Ch03.posDef_transpose_mul_self_iff_rank X).mpr hX

/-- ECON Result (4.10 conditional moments of residuals).
Symmetry of `(Xᵀ * X)⁻¹` for any real design matrix `X`. -/
private theorem ch04b_gram_inv_transpose {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (X : Matrix ι κ ℝ) : ((Xᵀ * X)⁻¹)ᵀ = (Xᵀ * X)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- ECON Result (4.10 conditional moments of residuals).
Expectation of a matrix-vector linear transformation `A *ᵥ y` under coordinate integrability. -/
private theorem ch04b_integral_mulVec {Ω ι α : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [Fintype ι] {y : Ω → ι → ℝ} (hint : ∀ i, Integrable (fun ω => y ω i) Q)
    (A : Matrix α ι ℝ) (a : α) :
    Integrable (fun ω => (A *ᵥ y ω) a) Q ∧
      ∫ ω, (A *ᵥ y ω) a ∂Q = (A *ᵥ fun i => ∫ ω, y ω i ∂Q) a := by
  have heq : (fun ω => (A *ᵥ y ω) a) = fun ω => ∑ i : ι, A a i * y ω i := by
    ext ω; simp [Matrix.mulVec, dotProduct]
  rw [heq]
  refine ⟨integrable_finsetSum Finset.univ fun i _ => (hint i).const_mul (A a i), ?_⟩
  rw [integral_finsetSum Finset.univ fun i _ => (hint i).const_mul (A a i)]
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun i _ => integral_const_mul (A a i) _

/-- ECON Result (4.10 conditional moments of residuals).
Cross-covariance of two matrix-vector linear transformations `A *ᵥ y` and `B *ᵥ y` under `L²(Q)`. -/
private theorem ch04b_covariance_mulVec {Ω ι α β : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] [Fintype ι] {y : Ω → ι → ℝ}
    (hL2 : ∀ i, MemLp (fun ω => y ω i) 2 Q)
    {D : Matrix ι ι ℝ} (hcov : ∀ i j, covariance (fun ω => y ω i) (fun ω => y ω j) Q = D i j)
    (A : Matrix α ι ℝ) (B : Matrix β ι ℝ) (a : α) (b : β) :
    MemLp (fun ω => (A *ᵥ y ω) a) 2 Q ∧
      covariance (fun ω => (A *ᵥ y ω) a) (fun ω => (B *ᵥ y ω) b) Q = (A * D * Bᵀ) a b := by
  have hA_eq : (fun ω => (A *ᵥ y ω) a) = fun ω => ∑ i : ι, A a i * y ω i := by
    ext ω; simp [Matrix.mulVec, dotProduct]
  have hB_eq : (fun ω => (B *ᵥ y ω) b) = fun ω => ∑ j : ι, B b j * y ω j := by
    ext ω; simp [Matrix.mulVec, dotProduct]
  have hA_L2 : MemLp (fun ω => (A *ᵥ y ω) a) 2 Q := by
    rw [hA_eq]; exact memLp_finsetSum Finset.univ fun i _ => (hL2 i).const_mul (A a i)
  refine ⟨hA_L2, ?_⟩
  rw [hA_eq, hB_eq,
    covariance_fun_sum_fun_sum (fun i => (hL2 i).const_mul (A a i))
      (fun j => (hL2 j).const_mul (B b j))]
  have hrhs : (A * D * Bᵀ) a b = ∑ i : ι, ∑ j : ι, A a i * D i j * B b j := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hrhs]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [covariance_const_mul_left, covariance_const_mul_right, hcov i j]
  ring

/-- ECON Result (4.10 conditional moments of residuals).
For a mean-zero `L²(Q)` random variable `f`, `∫ (f ω)² ∂Q = variance f Q`. -/
private theorem ch04b_integral_sq_of_mean_zero {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {f : Ω → ℝ} (hf : MemLp f 2 Q) (h0 : ∫ ω, f ω ∂Q = 0) :
    ∫ ω, (f ω) ^ 2 ∂Q = variance f Q := by
  have hv := variance_eq_sub hf
  simp only [Pi.pow_apply] at hv
  rw [h0] at hv
  linarith

/-- ECON Result (4.11 bias of the residual variance estimator).
Expected quadratic form `E[yᵀ A y] = tr(A D) + μᵀ A μ` for any matrix `A` under `L²(Q)`. -/
private theorem ch04b_integral_quadForm {Ω ι : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] [Fintype ι] {y : Ω → ι → ℝ}
    (hL2 : ∀ i, MemLp (fun ω => y ω i) 2 Q)
    {μ : ι → ℝ} (hmean : ∀ i, ∫ ω, y ω i ∂Q = μ i)
    {D : Matrix ι ι ℝ} (hcov : ∀ i j, covariance (fun ω => y ω i) (fun ω => y ω j) Q = D i j)
    (A : Matrix ι ι ℝ) :
    Integrable (fun ω => y ω ⬝ᵥ (A *ᵥ y ω)) Q ∧
      ∫ ω, y ω ⬝ᵥ (A *ᵥ y ω) ∂Q = (A * D).trace + μ ⬝ᵥ (A *ᵥ μ) := by
  have hexp : (fun ω => y ω ⬝ᵥ (A *ᵥ y ω)) =
      fun ω => ∑ i : ι, ∑ j : ι, A i j * (y ω i * y ω j) := by
    ext ω; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hint_ij : ∀ i j : ι, Integrable (fun ω => A i j * (y ω i * y ω j)) Q :=
    fun i j => ((hL2 i).integrable_mul (hL2 j)).const_mul (A i j)
  have hint_i : ∀ i : ι, Integrable (fun ω => ∑ j : ι, A i j * (y ω i * y ω j)) Q :=
    fun i => integrable_finsetSum Finset.univ fun j _ => hint_ij i j
  rw [hexp]
  refine ⟨integrable_finsetSum Finset.univ fun i _ => hint_i i, ?_⟩
  rw [integral_finsetSum Finset.univ fun i _ => hint_i i]
  have hrow : ∀ i : ι, ∫ ω, (∑ j : ι, A i j * (y ω i * y ω j)) ∂Q =
      ∑ j : ι, A i j * (D j i + μ i * μ j) := by
    intro i
    rw [integral_finsetSum Finset.univ fun j _ => hint_ij i j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul]
    congr 1
    have hcij := hcov j i
    rw [covariance_comm, covariance_eq_sub (hL2 i) (hL2 j), hmean i, hmean j] at hcij
    simp only [Pi.mul_apply] at hcij
    linarith
  simp_rw [hrow]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, dotProduct, Matrix.mulVec,
    mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- ECON Result (4.14 ordering of robust covariance estimators).
Monotonicity of `(Xᵀ * X)⁻¹ * (∑ i, w i • vecMulVec (X i) (X i)) * (Xᵀ * X)⁻¹` in `w : ι → ℝ`
with respect to the Loewner order (`MatrixOrder`). -/
private theorem ch04b_sandwich_weighted_mono {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (X : Matrix ι κ ℝ) {w₁ w₂ : ι → ℝ} (hw : ∀ i, w₁ i ≤ w₂ i) :
    (Xᵀ * X)⁻¹ * (∑ i, w₁ i • Matrix.vecMulVec (X i) (X i)) * (Xᵀ * X)⁻¹ ≤
      (Xᵀ * X)⁻¹ * (∑ i, w₂ i • Matrix.vecMulVec (X i) (X i)) * (Xᵀ * X)⁻¹ := by
  rw [Matrix.le_iff]
  have hdiff :
      (Xᵀ * X)⁻¹ * (∑ i, w₂ i • Matrix.vecMulVec (X i) (X i)) * (Xᵀ * X)⁻¹ -
        (Xᵀ * X)⁻¹ * (∑ i, w₁ i • Matrix.vecMulVec (X i) (X i)) * (Xᵀ * X)⁻¹ =
      ((Xᵀ * X)⁻¹)ᴴ * (∑ i, (w₂ i - w₁ i) • Matrix.vecMulVec (X i) (X i)) * (Xᵀ * X)⁻¹ := by
    rw [conjTranspose_eq_transpose_of_trivial, ch04b_gram_inv_transpose X,
      ← Matrix.sub_mul, ← Matrix.mul_sub, ← Finset.sum_sub_distrib]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    ext a b; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [hdiff]
  refine Matrix.PosSemidef.conjTranspose_mul_mul_same ?_ _
  refine Matrix.posSemidef_sum _ fun i _ => ?_
  have houter : (Matrix.vecMulVec (X i) (X i)).PosSemidef := by
    simpa using Matrix.posSemidef_vecMulVec_self_star (X i)
  exact houter.smul (sub_nonneg.mpr (hw i))

/-- ECON Result (4.10 conditional moments of residuals).
`L²(Q)` membership of each OLS residual coordinate `olsResid X y i` under coordinate `L²(Q)`. -/
private theorem ch04b_memLp_olsResid {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    {Q : Measure (Fin n → ℝ)} [IsProbabilityMeasure Q]
    (hL2 : ∀ i : Fin n, MemLp (fun y => y i) 2 Q) (i : Fin n) :
    MemLp (fun y => Ch03.olsResid X y i) 2 Q := by
  have heq : (fun y : Fin n → ℝ => Ch03.olsResid X y i) =
      fun y => ∑ j : Fin n, Ch03.annih X i j * y j := by
    ext y; rw [← Ch03.annih_mulVec X y]; simp [Matrix.mulVec, dotProduct]
  rw [heq]
  exact memLp_finsetSum Finset.univ fun j _ => (hL2 j).const_mul (Ch03.annih X i j)

/-! ### Reusable Estimators for Sections 4.10-4.15 (Prefixed to Avoid Symbol Collisions) -/

/-- ECON Result (4.11 bias of the residual variance estimator).
Method-of-moments residual variance estimator `σ̂² = n⁻¹ * ∑ i, ê_i²`. -/
def ch04b_sigmaHatSq {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (y : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, (Ch03.olsResid X y i) ^ 2

/-- ECON Result (4.11 unbiasedness of the bias-corrected variance estimator).
Degrees-of-freedom bias-corrected error variance estimator `s² = (n - k)⁻¹ * ∑ i, ê_i²` (4.31). -/
def ch04b_s2 {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (y : Fin n → ℝ) : ℝ :=
  ((n : ℝ) - (k : ℝ))⁻¹ * ∑ i : Fin n, (Ch03.olsResid X y i) ^ 2

/-- ECON Result (4.11 unbiasedness of standardized residual variance estimator).
Standardized-residual error variance estimator `σ̄² = n⁻¹ * ∑ i, (1 - h_{ii})⁻¹ * ê_i²`. -/
def ch04b_sigmaBarSq {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (y : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, (1 - Ch03.lev X i)⁻¹ * (Ch03.olsResid X y i) ^ 2

/-- ECON Result (4.14 ordering of robust covariance estimators).
Baseline Eicker-White heteroskedasticity-consistent covariance estimator `HC0` (4.36). -/
def ch04b_hc0 {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (y : Fin n → ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  (Xᵀ * X)⁻¹ * (∑ i : Fin n, (Ch03.olsResid X y i) ^ 2 • Matrix.vecMulVec (X i) (X i)) *
    (Xᵀ * X)⁻¹

/-- ECON Result (4.14 ordering of robust covariance estimators).
Leverage-standardized heteroskedasticity-consistent covariance estimator `HC2` (4.38). -/
def ch04b_hc2 {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (y : Fin n → ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  (Xᵀ * X)⁻¹ *
    (∑ i : Fin n, ((1 - Ch03.lev X i)⁻¹ * (Ch03.olsResid X y i) ^ 2) •
      Matrix.vecMulVec (X i) (X i)) *
    (Xᵀ * X)⁻¹

/-- ECON Result (4.14 ordering of robust covariance estimators).
Leave-one-out prediction-error heteroskedasticity-consistent covariance estimator `HC3` (4.39). -/
def ch04b_hc3 {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (y : Fin n → ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  (Xᵀ * X)⁻¹ *
    (∑ i : Fin n, ((1 - Ch03.lev X i)⁻¹ ^ 2 * (Ch03.olsResid X y i) ^ 2) •
      Matrix.vecMulVec (X i) (X i)) *
    (Xᵀ * X)⁻¹

/-! ### Section 4.10 (Residuals, Prediction Errors and Standardized Residuals) -/

/-- ECON Result (4.10 conditional moments of residuals).
For fixed design `X : Matrix (Fin n) (Fin k) ℝ` of full column rank `X.rank = k` and conditional
law `Q` with mean `X *ᵥ β` and covariance `D`:
(1) `∫ ê_i ∂Q = 0`,
(2) `cov(ê_i, ê_j) = (M * D * M)_{ij}` where `M = annih X` (4.25), and
(3) under homoskedasticity `D = σ² I_n`, `cov(ê_i, ê_j) = σ² M_{ij}` (4.26) and
`var(ê_i) = ∫ ê_i² ∂Q = (1 - lev X i) * σ²` (4.27). -/
theorem result_4_10_conditional_moments_residuals {n k : ℕ}
    {X : Matrix (Fin n) (Fin k) ℝ} (hX : X.rank = k)
    {Q : Measure (Fin n → ℝ)} [IsProbabilityMeasure Q]
    (hL2 : ∀ i : Fin n, MemLp (fun y => y i) 2 Q)
    {β : Fin k → ℝ} (hmean : ∀ i : Fin n, ∫ y, y i ∂Q = (X *ᵥ β) i)
    {D : Matrix (Fin n) (Fin n) ℝ}
    (hcov : ∀ i j : Fin n, covariance (fun y => y i) (fun y => y j) Q = D i j) :
    (∀ i : Fin n, ∫ y, Ch03.olsResid X y i ∂Q = 0) ∧
      (∀ i j : Fin n,
        covariance (fun y => Ch03.olsResid X y i) (fun y => Ch03.olsResid X y j) Q =
          (Ch03.annih X * D * Ch03.annih X) i j) ∧
      (∀ σ2 : ℝ, D = σ2 • (1 : Matrix (Fin n) (Fin n) ℝ) →
        (∀ i j : Fin n,
          covariance (fun y => Ch03.olsResid X y i) (fun y => Ch03.olsResid X y j) Q =
            σ2 * Ch03.annih X i j) ∧
        (∀ i : Fin n,
          variance (fun y => Ch03.olsResid X y i) Q = (1 - Ch03.lev X i) * σ2 ∧
            ∫ y, (Ch03.olsResid X y i) ^ 2 ∂Q = (1 - Ch03.lev X i) * σ2)) := by
  have hXpd : (Xᵀ * X).PosDef := ch04b_posDef_of_rank (by simpa using hX)
  have hint : ∀ i : Fin n, Integrable (fun y : Fin n → ℝ => y i) Q :=
    fun i => (hL2 i).integrable one_le_two
  have hres_eq : ∀ y : Fin n → ℝ, Ch03.olsResid X y = Ch03.annih X *ᵥ y :=
    fun y => (Ch03.annih_mulVec X y).symm
  have hmean_res : ∀ i : Fin n, ∫ y, Ch03.olsResid X y i ∂Q = 0 := by
    intro i
    simp_rw [hres_eq]
    rw [(ch04b_integral_mulVec hint (Ch03.annih X) i).2,
      show (fun r : Fin n => ∫ y, y r ∂Q) = X *ᵥ β from funext hmean,
      Matrix.mulVec_mulVec, Ch03.annih_mul_self_design hXpd, Matrix.zero_mulVec, Pi.zero_apply]
  have hcov_res : ∀ i j : Fin n,
      covariance (fun y => Ch03.olsResid X y i) (fun y => Ch03.olsResid X y j) Q =
        (Ch03.annih X * D * Ch03.annih X) i j := by
    intro i j
    simp_rw [hres_eq]
    rw [(ch04b_covariance_mulVec hL2 hcov (Ch03.annih X) (Ch03.annih X) i j).2,
      Ch03.annih_transpose X]
  have hL2_res : ∀ i : Fin n, MemLp (fun y => Ch03.olsResid X y i) 2 Q := by
    intro i; simp_rw [hres_eq]
    exact (ch04b_covariance_mulVec hL2 hcov (Ch03.annih X) (Ch03.annih X) i i).1
  refine ⟨hmean_res, hcov_res, fun σ2 hD => ?_⟩
  have hMDM : Ch03.annih X * D * Ch03.annih X = σ2 • Ch03.annih X := by
    rw [hD, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Ch03.annih_idempotent hXpd]
  have hcov_homo : ∀ i j : Fin n,
      covariance (fun y => Ch03.olsResid X y i) (fun y => Ch03.olsResid X y j) Q =
        σ2 * Ch03.annih X i j := by
    intro i j; rw [hcov_res i j, hMDM, Matrix.smul_apply, smul_eq_mul]
  refine ⟨hcov_homo, fun i => ?_⟩
  have hvar : variance (fun y => Ch03.olsResid X y i) Q = (1 - Ch03.lev X i) * σ2 := by
    rw [← covariance_self (hL2_res i).aemeasurable, hcov_homo i i]
    simp [Ch03.annih, Ch03.lev, mul_comm]
  exact ⟨hvar, (ch04b_integral_sq_of_mean_zero (hL2_res i) (hmean_res i)).trans hvar⟩

/-- ECON Result (4.10 conditional moments of prediction errors).
Under `X.rank = k` and `∀ i, lev X i < 1`, the leave-one-out prediction errors
`ẽ_i = looError X y i` satisfy `ẽ_i = (1 - lev X i)⁻¹ * ê_i`, have mean `0` and covariance
`M* * M * D * M * M*` where `M* = diagonal (fun i => (1 - lev X i)⁻¹)`, and under homoskedasticity
`D = σ² I_n` satisfy `var(ẽ_i) = ∫ ẽ_i² ∂Q = σ² / (1 - lev X i)`. -/
theorem result_4_10_conditional_moments_prediction_errors {n k : ℕ}
    {X : Matrix (Fin n) (Fin k) ℝ} (hX : X.rank = k)
    (hlev : ∀ i : Fin n, Ch03.lev X i < 1)
    {Q : Measure (Fin n → ℝ)} [IsProbabilityMeasure Q]
    (hL2 : ∀ i : Fin n, MemLp (fun y => y i) 2 Q)
    {β : Fin k → ℝ} (hmean : ∀ i : Fin n, ∫ y, y i ∂Q = (X *ᵥ β) i)
    {D : Matrix (Fin n) (Fin n) ℝ}
    (hcov : ∀ i j : Fin n, covariance (fun y => y i) (fun y => y j) Q = D i j) :
    let Mstar : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun i => (1 - Ch03.lev X i)⁻¹
    (∀ (y : Fin n → ℝ) (i : Fin n),
        Ch03.looError X y i = (1 - Ch03.lev X i)⁻¹ * Ch03.olsResid X y i) ∧
      (∀ i : Fin n, ∫ y, Ch03.looError X y i ∂Q = 0) ∧
      (∀ i j : Fin n,
        covariance (fun y => Ch03.looError X y i) (fun y => Ch03.looError X y j) Q =
          (Mstar * Ch03.annih X * D * Ch03.annih X * Mstar) i j) ∧
      (∀ σ2 : ℝ, D = σ2 • (1 : Matrix (Fin n) (Fin n) ℝ) →
        (∀ i j : Fin n,
          covariance (fun y => Ch03.looError X y i) (fun y => Ch03.looError X y j) Q =
            σ2 * (Mstar * Ch03.annih X * Mstar) i j) ∧
        (∀ i : Fin n,
          variance (fun y => Ch03.looError X y i) Q = σ2 / (1 - Ch03.lev X i) ∧
            ∫ y, (Ch03.looError X y i) ^ 2 ∂Q = σ2 / (1 - Ch03.lev X i))) := by
  intro Mstar
  have hXpd : (Xᵀ * X).PosDef := ch04b_posDef_of_rank (by simpa using hX)
  obtain ⟨hmean_res, hcov_res, hhomo_res⟩ :=
    result_4_10_conditional_moments_residuals hX hL2 hmean hcov
  have hloo_eq : ∀ (y : Fin n → ℝ) (i : Fin n),
      Ch03.looError X y i = (1 - Ch03.lev X i)⁻¹ * Ch03.olsResid X y i :=
    fun y i => (Ch03.theorem_3_7 hXpd (hlev i) y).2
  have hmean_loo : ∀ i : Fin n, ∫ y, Ch03.looError X y i ∂Q = 0 := by
    intro i; simp_rw [hloo_eq _ i]; rw [integral_const_mul, hmean_res i, mul_zero]
  have hcov_loo : ∀ i j : Fin n,
      covariance (fun y => Ch03.looError X y i) (fun y => Ch03.looError X y j) Q =
        (Mstar * Ch03.annih X * D * Ch03.annih X * Mstar) i j := by
    intro i j
    simp_rw [hloo_eq _ i, hloo_eq _ j]
    rw [covariance_const_mul_left, covariance_const_mul_right, hcov_res i j]
    simp only [Mstar, Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal]
    ring
  have hL2_res : ∀ i : Fin n, MemLp (fun y => Ch03.olsResid X y i) 2 Q :=
    fun i => ch04b_memLp_olsResid X hL2 i
  have hL2_loo : ∀ i : Fin n, MemLp (fun y => Ch03.looError X y i) 2 Q := by
    intro i; simp_rw [hloo_eq _ i]; exact (hL2_res i).const_mul _
  refine ⟨hloo_eq, hmean_loo, hcov_loo, fun σ2 hD => ?_⟩
  have hMDM : Ch03.annih X * D * Ch03.annih X = σ2 • Ch03.annih X := by
    rw [hD, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Ch03.annih_idempotent hXpd]
  have hmat_homo : Mstar * Ch03.annih X * D * Ch03.annih X * Mstar =
      σ2 • (Mstar * Ch03.annih X * Mstar) := by
    calc Mstar * Ch03.annih X * D * Ch03.annih X * Mstar
      _ = Mstar * (Ch03.annih X * D * Ch03.annih X) * Mstar := by simp only [Matrix.mul_assoc]
      _ = Mstar * (σ2 • Ch03.annih X) * Mstar := by rw [hMDM]
      _ = σ2 • (Mstar * Ch03.annih X * Mstar) := by rw [Matrix.mul_smul, Matrix.smul_mul]
  have hcov_homo : ∀ i j : Fin n,
      covariance (fun y => Ch03.looError X y i) (fun y => Ch03.looError X y j) Q =
        σ2 * (Mstar * Ch03.annih X * Mstar) i j := by
    intro i j; rw [hcov_loo i j, hmat_homo, Matrix.smul_apply, smul_eq_mul]
  refine ⟨hcov_homo, fun i => ?_⟩
  have h1h : 1 - Ch03.lev X i ≠ 0 := sub_ne_zero.mpr (hlev i).ne'
  have hvar : variance (fun y => Ch03.looError X y i) Q = σ2 / (1 - Ch03.lev X i) := by
    rw [← covariance_self (hL2_loo i).aemeasurable, hcov_homo i i]
    simp only [Mstar, Matrix.diagonal_mul, Matrix.mul_diagonal, Ch03.annih, Matrix.sub_apply,
      Matrix.one_apply_eq, Ch03.lev]
    field_simp [h1h]
  exact ⟨hvar, (ch04b_integral_sq_of_mean_zero (hL2_loo i) (hmean_loo i)).trans hvar⟩

/-- ECON Result (4.10 conditional variance of standardized residuals).
Under `X.rank = k`, `∀ i, lev X i < 1`, and homoskedastic errors `cov(y) = σ² I_n`, the
standardized residuals `ē_i = (1 - lev X i)^(-1/2) * ê_i` (4.28) have mean `0`, covariance matrix
`(M^{*1/2} * M * M^{*1/2}) * σ²`, and constant conditional variance and second moment
`var(ē_i) = ∫ ē_i² ∂Q = σ²`. -/
theorem result_4_10_conditional_variance_standardized_residuals {n k : ℕ}
    {X : Matrix (Fin n) (Fin k) ℝ} (hX : X.rank = k)
    (hlev : ∀ i : Fin n, Ch03.lev X i < 1)
    {Q : Measure (Fin n → ℝ)} [IsProbabilityMeasure Q]
    (hL2 : ∀ i : Fin n, MemLp (fun y => y i) 2 Q)
    {β : Fin k → ℝ} (hmean : ∀ i : Fin n, ∫ y, y i ∂Q = (X *ᵥ β) i)
    {σ2 : ℝ}
    (hcov : ∀ i j : Fin n,
      covariance (fun y => y i) (fun y => y j) Q = (σ2 • (1 : Matrix (Fin n) (Fin n) ℝ)) i j) :
    let ebar : (Fin n → ℝ) → Fin n → ℝ :=
      fun y i => (1 - Ch03.lev X i) ^ (-(1 / 2 : ℝ)) * Ch03.olsResid X y i
    let MstarHalf : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.diagonal fun i => (1 - Ch03.lev X i) ^ (-(1 / 2 : ℝ))
    (∀ i : Fin n, ∫ y, ebar y i ∂Q = 0) ∧
      (∀ i j : Fin n,
        covariance (fun y => ebar y i) (fun y => ebar y j) Q =
          (MstarHalf * Ch03.annih X * MstarHalf) i j * σ2) ∧
      (∀ i : Fin n,
        variance (fun y => ebar y i) Q = σ2 ∧ ∫ y, (ebar y i) ^ 2 ∂Q = σ2) := by
  intro ebar MstarHalf
  obtain ⟨hmean_res, _, hhomo_res⟩ :=
    result_4_10_conditional_moments_residuals hX hL2 hmean hcov
  obtain ⟨hcov_res_homo, hvar_res_homo⟩ := hhomo_res σ2 rfl
  have hmean_ebar : ∀ i : Fin n, ∫ y, ebar y i ∂Q = 0 := by
    intro i; dsimp [ebar]; rw [integral_const_mul, hmean_res i, mul_zero]
  have hcov_ebar : ∀ i j : Fin n,
      covariance (fun y => ebar y i) (fun y => ebar y j) Q =
        (MstarHalf * Ch03.annih X * MstarHalf) i j * σ2 := by
    intro i j
    dsimp [ebar]
    rw [covariance_const_mul_left, covariance_const_mul_right, hcov_res_homo i j]
    simp only [MstarHalf, Matrix.diagonal_mul, Matrix.mul_diagonal]
    ring
  refine ⟨hmean_ebar, hcov_ebar, fun i => ?_⟩
  have h1h_pos : 0 < 1 - Ch03.lev X i := sub_pos.mpr (hlev i)
  have hrpow_sq : ((1 - Ch03.lev X i) ^ (-(1 / 2 : ℝ))) ^ 2 = (1 - Ch03.lev X i)⁻¹ := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul h1h_pos.le]
    norm_num
    exact Real.rpow_neg_one (1 - Ch03.lev X i)
  have hvar : variance (fun y => ebar y i) Q = σ2 := by
    dsimp [ebar]
    rw [variance_const_mul, (hvar_res_homo i).1, hrpow_sq, inv_mul_cancel_left₀ h1h_pos.ne']
  have hsq : ∫ y, (ebar y i) ^ 2 ∂Q = σ2 := by
    have hpt : (fun y : Fin n → ℝ => (ebar y i) ^ 2) =
        fun y => (1 - Ch03.lev X i)⁻¹ * (Ch03.olsResid X y i) ^ 2 := by
      ext y; dsimp [ebar]; rw [mul_pow, hrpow_sq]
    rw [hpt, integral_const_mul, (hvar_res_homo i).2, inv_mul_cancel_left₀ h1h_pos.ne']
  exact ⟨hvar, hsq⟩

/-! ### Section 4.11 (Residual Variance Estimation: `σ̂²`, `s²`, `σ̄²`) -/

/-- ECON Result (4.11 bias of the residual variance estimator).
Under `0 < n` and `X.rank = k`, the residual variance estimator `σ̂² = ch04b_sigmaHatSq X y`
satisfies `∫ σ̂² ∂Q = n⁻¹ * tr(annih X * D)` (4.30), which equals `n⁻¹ * ∑ i, (1 - lev X i) * D_{ii}`
for diagonal `D` and `σ² * (n - k) / n` under homoskedasticity `D = σ² I_n`. -/
theorem result_4_11_bias_residual_variance_estimator {n k : ℕ} (hn : 0 < n)
    {X : Matrix (Fin n) (Fin k) ℝ} (hX : X.rank = k)
    {Q : Measure (Fin n → ℝ)} [IsProbabilityMeasure Q]
    (hL2 : ∀ i : Fin n, MemLp (fun y => y i) 2 Q)
    {β : Fin k → ℝ} (hmean : ∀ i : Fin n, ∫ y, y i ∂Q = (X *ᵥ β) i)
    {D : Matrix (Fin n) (Fin n) ℝ}
    (hcov : ∀ i j : Fin n, covariance (fun y => y i) (fun y => y j) Q = D i j) :
    ∫ y, ch04b_sigmaHatSq X y ∂Q = (n : ℝ)⁻¹ * (Ch03.annih X * D).trace ∧
      ((∀ i j : Fin n, i ≠ j → D i j = 0) →
        ∫ y, ch04b_sigmaHatSq X y ∂Q =
          (n : ℝ)⁻¹ * ∑ i : Fin n, (1 - Ch03.lev X i) * D i i) ∧
      (∀ σ2 : ℝ, D = σ2 • (1 : Matrix (Fin n) (Fin n) ℝ) →
        ∫ y, ch04b_sigmaHatSq X y ∂Q = σ2 * ((n : ℝ) - (k : ℝ)) / (n : ℝ)) := by
  have hXpd : (Xᵀ * X).PosDef := ch04b_posDef_of_rank (by simpa using hX)
  obtain ⟨hmean_res, hcov_res, _⟩ :=
    result_4_10_conditional_moments_residuals hX hL2 hmean hcov
  have hL2_res : ∀ i : Fin n, MemLp (fun y => Ch03.olsResid X y i) 2 Q :=
    fun i => ch04b_memLp_olsResid X hL2 i
  have hsq_res : ∀ i : Fin n,
      ∫ y, (Ch03.olsResid X y i) ^ 2 ∂Q = (Ch03.annih X * D * Ch03.annih X) i i := by
    intro i
    rw [ch04b_integral_sq_of_mean_zero (hL2_res i) (hmean_res i),
      ← covariance_self (hL2_res i).aemeasurable, hcov_res i i]
  have htr_eq : (Ch03.annih X * D * Ch03.annih X).trace = (Ch03.annih X * D).trace := by
    rw [Matrix.trace_mul_comm (Ch03.annih X * D) (Ch03.annih X), ← Matrix.mul_assoc,
      Ch03.annih_idempotent hXpd]
  have hmain : ∫ y, ch04b_sigmaHatSq X y ∂Q = (n : ℝ)⁻¹ * (Ch03.annih X * D).trace := by
    unfold ch04b_sigmaHatSq
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ => (hL2_res i).integrable_sq]
    simp_rw [hsq_res]
    rw [show (∑ i : Fin n, (Ch03.annih X * D * Ch03.annih X) i i) =
      (Ch03.annih X * D * Ch03.annih X).trace from rfl, htr_eq]
  refine ⟨hmain, fun hdiag => ?_, fun σ2 hD => ?_⟩
  · rw [hmain]; congr 1
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp [Ch03.annih, Ch03.lev]
    · intro j _ hji; rw [hdiag j i hji, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    rw [hmain, hD, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
      (Ch03.result_3_12_annihilator_properties_trace hXpd).2.2.1, Fintype.card_fin,
      Fintype.card_fin, smul_eq_mul]
    field_simp [hn_ne]

/-- ECON Result (4.11 unbiasedness of the bias-corrected variance estimator).
Uniform entrywise bound `|annih X i j| ≤ 2` for any real design matrix `X` (regardless of rank),
enabling integrability of `s²` under `MemLp e 2` alone without moment assumptions on `(Xᵀ * X)⁻¹`. -/
private theorem ch04b_abs_annih_le_two {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    (i j : Fin n) : |Ch03.annih X i j| ≤ 2 := by
  by_cases hdet : (Xᵀ * X).det = 0
  · have hnu : ¬ IsUnit (Xᵀ * X).det := fun hu => hu.ne_zero hdet
    have hinv0 : (Xᵀ * X)⁻¹ = 0 := Matrix.nonsing_inv_apply_not_isUnit _ hnu
    have hhat0 : Ch03.hat X = 0 := by simp [Ch03.hat, hinv0]
    rw [Ch03.annih, hhat0, sub_zero]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  · have hXpd : (Xᵀ * X).PosDef := by
      rw [Ch03.posDef_transpose_mul_self_iff]
      intro u v huv
      by_contra hne
      have hker : X *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
      exact hdet ((Ch03.result_3_24_collinearity_nonuniqueness X).1 ⟨u - v, sub_ne_zero.mpr hne, hker⟩).1
    have hlev1 : Ch03.lev X i ≤ 1 := ((Ch03.theorem_3_6 hXpd).1 i).2
    have hsq : (Ch03.hat X i j) ^ 2 ≤ 1 := by
      calc (Ch03.hat X i j) ^ 2
        _ ≤ ∑ m : Fin n, (Ch03.hat X i m) ^ 2 :=
            Finset.single_le_sum (fun m _ => sq_nonneg (Ch03.hat X i m)) (Finset.mem_univ j)
        _ = Ch03.lev X i := (Ch03.lev_eq_sum_sq hXpd i).symm
        _ ≤ 1 := hlev1
    have habs_hat : |Ch03.hat X i j| ≤ 1 := by
      nlinarith [sq_abs (Ch03.hat X i j), abs_nonneg (Ch03.hat X i j)]
    have h1 : |(1 : Matrix (Fin n) (Fin n) ℝ) i j| ≤ 1 := by
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    calc |Ch03.annih X i j|
      _ = |(1 : Matrix (Fin n) (Fin n) ℝ) i j - Ch03.hat X i j| := rfl
      _ ≤ |(1 : Matrix (Fin n) (Fin n) ℝ) i j| + |Ch03.hat X i j| := abs_sub _ _
      _ ≤ 2 := by linarith

/-- ECON Result (4.11 unbiasedness of the bias-corrected variance estimator).
Under `k < n`:
(1) Fixed-design conditional unbiasedness: if `X.rank = k` and `cov(y) = σ² I_n`, then
`∫ ch04b_s2 X y ∂Q = σ²`.
(2) Random-design conditional and unconditional unbiasedness: on `(Ω, m₀, P)` with `mX ≤ m₀`, if
`Xmat` has `mX`-measurable entries, `(Xmat ω).rank = k` a.s., `e ω = Yvec ω - Xmat ω *ᵥ β` is in
`L²(P)` with `P[e_i * e_j | mX] =ᵐ (if i = j then σ² else 0)`, then `ch04b_s2 (Xmat ω) (Yvec ω)`
is integrable, `P[s² | mX] =ᵐ σ²`, and `∫ s² ∂P = σ²`. -/
theorem result_4_11_unbiasedness_bias_corrected_variance {n k : ℕ} (hkn : k < n) :
    (∀ {X : Matrix (Fin n) (Fin k) ℝ} (_hX : X.rank = k)
      {Q : Measure (Fin n → ℝ)} [IsProbabilityMeasure Q]
      (_hL2 : ∀ i : Fin n, MemLp (fun y => y i) 2 Q)
      {β : Fin k → ℝ} (_hmean : ∀ i : Fin n, ∫ y, y i ∂Q = (X *ᵥ β) i)
      {σ2 : ℝ}
      (_hcov : ∀ i j : Fin n,
        covariance (fun y => y i) (fun y => y j) Q = (σ2 • (1 : Matrix (Fin n) (Fin n) ℝ)) i j),
      ∫ y, ch04b_s2 X y ∂Q = σ2) ∧
    (∀ {Ω : Type*} [m₀ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {mX : MeasurableSpace Ω} (_hmX : mX ≤ m₀)
      {Xmat : Ω → Matrix (Fin n) (Fin k) ℝ}
      (_hXm : ∀ (i : Fin n) (j : Fin k), @Measurable Ω ℝ mX _ (fun ω => Xmat ω i j))
      (_hrank : ∀ᵐ ω ∂P, (Xmat ω).rank = k)
      {Yvec : Ω → Fin n → ℝ} {β : Fin k → ℝ} {σ2 : ℝ}
      (_he_L2 : ∀ i : Fin n, MemLp (fun ω => Yvec ω i - (Xmat ω *ᵥ β) i) 2 P)
      (_he_cov : ∀ i j : Fin n,
        P[fun ω => (Yvec ω i - (Xmat ω *ᵥ β) i) * (Yvec ω j - (Xmat ω *ᵥ β) j) | mX] =ᵐ[P]
          fun _ => if i = j then σ2 else 0),
      Integrable (fun ω => ch04b_s2 (Xmat ω) (Yvec ω)) P ∧
        P[fun ω => ch04b_s2 (Xmat ω) (Yvec ω) | mX] =ᵐ[P] (fun _ => σ2) ∧
        ∫ ω, ch04b_s2 (Xmat ω) (Yvec ω) ∂P = σ2) := by
  have hn : 0 < n := Nat.zero_lt_of_lt hkn
  have hnk_pos : (0 : ℝ) < (n : ℝ) - (k : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hkn)
  have hnk_ne : (n : ℝ) - (k : ℝ) ≠ 0 := hnk_pos.ne'
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  refine ⟨?_, ?_⟩
  · intro X hX Q _ hL2 β hmean σ2 hcov
    have hbias := (result_4_11_bias_residual_variance_estimator hn hX hL2 hmean hcov).2.2 σ2 rfl
    have hrel : (fun y => ch04b_s2 X y) = fun y => ((n : ℝ) / ((n : ℝ) - (k : ℝ))) * ch04b_sigmaHatSq X y := by
      ext y; unfold ch04b_s2 ch04b_sigmaHatSq; field_simp [hn_ne, hnk_ne]
    rw [hrel, integral_const_mul, hbias]
    field_simp [hn_ne, hnk_ne]
  · intro Ω m₀ P _ mX hmX Xmat hXm hrank Yvec β σ2 he_L2 he_cov
    set e : Ω → Fin n → ℝ := fun ω i => Yvec ω i - (Xmat ω *ᵥ β) i
    -- Measurability of `(Xmat ω)ᵀ * Xmat ω`, its inverse, `hat`, and `annih` wrt `mX`
    have hGm : ∀ a b : Fin k, @Measurable Ω ℝ mX _ (fun ω => ((Xmat ω)ᵀ * Xmat ω) a b) := by
      intro a b
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.measurable_sum Finset.univ fun i _ => (hXm i a).mul (hXm i b)
    have hdetm : @Measurable Ω ℝ mX _ (fun ω => ((Xmat ω)ᵀ * Xmat ω).det) := by
      simp only [Matrix.det_apply']
      refine Finset.measurable_sum Finset.univ fun σ _ => ?_
      exact Measurable.const_mul (Finset.measurable_prod Finset.univ fun a _ => hGm (σ a) a) _
    have hadjm : ∀ a b : Fin k, @Measurable Ω ℝ mX _ (fun ω => ((Xmat ω)ᵀ * Xmat ω).adjugate a b) := by
      intro a b
      simp only [Matrix.adjugate_apply, Matrix.det_apply']
      refine Finset.measurable_sum Finset.univ fun σ _ => ?_
      refine Measurable.const_mul (Finset.measurable_prod Finset.univ fun c _ => ?_) _
      by_cases hcb : σ c = b
      · have hup : ∀ ω, (((Xmat ω)ᵀ * Xmat ω).updateRow b (Pi.single a 1)) (σ c) c =
            (Pi.single a (1 : ℝ) : Fin k → ℝ) c := fun ω => by
          rw [hcb, Matrix.updateRow_self]
        simp_rw [hup]; exact measurable_const
      · have hup : ∀ ω, (((Xmat ω)ᵀ * Xmat ω).updateRow b (Pi.single a 1)) (σ c) c =
            ((Xmat ω)ᵀ * Xmat ω) (σ c) c := fun ω => congr_fun (Matrix.updateRow_ne hcb) c
        simp_rw [hup]; exact hGm (σ c) c
    have hinvm : ∀ a b : Fin k, @Measurable Ω ℝ mX _ (fun ω => ((Xmat ω)ᵀ * Xmat ω)⁻¹ a b) := by
      intro a b
      have hring : ∀ d : ℝ, Ring.inverse d = d⁻¹ := Ring.inverse_eq_inv
      have hexpr : (fun ω => ((Xmat ω)ᵀ * Xmat ω)⁻¹ a b) =
          fun ω => (((Xmat ω)ᵀ * Xmat ω).det)⁻¹ * ((Xmat ω)ᵀ * Xmat ω).adjugate a b := by
        ext ω; simp [Matrix.inv_def, hring]
      rw [hexpr]; exact hdetm.inv.mul (hadjm a b)
    have hhatm : ∀ i j : Fin n, @Measurable Ω ℝ mX _ (fun ω => Ch03.hat (Xmat ω) i j) := by
      intro i j
      simp only [Ch03.hat, Matrix.mul_apply, Matrix.transpose_apply]
      refine Finset.measurable_sum Finset.univ fun b _ => ?_
      exact (Finset.measurable_sum Finset.univ fun a _ => (hXm i a).mul (hinvm a b)).mul (hXm j b)
    have hannihm : ∀ i j : Fin n, @Measurable Ω ℝ mX _ (fun ω => Ch03.annih (Xmat ω) i j) := by
      intro i j
      simp only [Ch03.annih, Matrix.sub_apply]
      exact measurable_const.sub (hhatm i j)
    -- Define `s2_e ω := (n - k)⁻¹ * ∑ i, ((annih (Xmat ω) *ᵥ e ω) i) ^ 2`, which agrees a.e. with `s2`
    set s2_e : Ω → ℝ := fun ω =>
      ((n : ℝ) - (k : ℝ))⁻¹ * ∑ i : Fin n, ((Ch03.annih (Xmat ω) *ᵥ e ω) i) ^ 2
    have hs2_ae : (fun ω => ch04b_s2 (Xmat ω) (Yvec ω)) =ᵐ[P] s2_e := by
      filter_upwards [hrank] with ω hω
      have hXpd : ((Xmat ω)ᵀ * Xmat ω).PosDef := ch04b_posDef_of_rank (by simpa using hω)
      have hY_eq : Yvec ω = Xmat ω *ᵥ β + e ω := by ext i; simp [e]
      have hres := ((Ch03.result_3_12_residuals_transformed_errors hXpd (Yvec ω)).2 β (e ω) hY_eq).2
      simp [ch04b_s2, s2_e, hres]
    -- Expand `s2_e` into a finite sum of `mX`-measurable bounded coefficients times `e j₁ * e j₂`
    have hs2_expand : s2_e = fun ω =>
        ((n : ℝ) - (k : ℝ))⁻¹ * ∑ i : Fin n, ∑ j₁ : Fin n, ∑ j₂ : Fin n,
          (Ch03.annih (Xmat ω) i j₁ * Ch03.annih (Xmat ω) i j₂) * (e ω j₁ * e ω j₂) := by
      ext ω; dsimp only [s2_e]
      congr 1; refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.mulVec, dotProduct, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j₁ _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j₂ _ => by ring
    have hterm_int : ∀ i j₁ j₂ : Fin n,
        Integrable (fun ω =>
          (Ch03.annih (Xmat ω) i j₁ * Ch03.annih (Xmat ω) i j₂) * (e ω j₁ * e ω j₂)) P := by
      intro i j₁ j₂
      have he_int : Integrable (fun ω => e ω j₁ * e ω j₂) P := (he_L2 j₁).integrable_mul (he_L2 j₂)
      have hcoef_sm : StronglyMeasurable[m₀]
          (fun ω => Ch03.annih (Xmat ω) i j₁ * Ch03.annih (Xmat ω) i j₂) :=
        (((hannihm i j₁).mul (hannihm i j₂)).stronglyMeasurable).mono hmX
      refine (he_int.norm.const_mul 4).mono'
        (hcoef_sm.aestronglyMeasurable.mul he_int.aestronglyMeasurable) (ae_of_all P fun ω => ?_)
      rw [norm_mul, norm_mul, Real.norm_eq_abs (Ch03.annih _ _ _),
        Real.norm_eq_abs (Ch03.annih _ _ _)]
      have hb1 := ch04b_abs_annih_le_two (Xmat ω) i j₁
      have hb2 := ch04b_abs_annih_le_two (Xmat ω) i j₂
      have hc4 : |Ch03.annih (Xmat ω) i j₁| * |Ch03.annih (Xmat ω) i j₂| ≤ 4 := by
        nlinarith [abs_nonneg (Ch03.annih (Xmat ω) i j₁), abs_nonneg (Ch03.annih (Xmat ω) i j₂)]
      calc |Ch03.annih (Xmat ω) i j₁| * |Ch03.annih (Xmat ω) i j₂| * ‖e ω j₁ * e ω j₂‖
        _ ≤ 4 * ‖e ω j₁ * e ω j₂‖ :=
            mul_le_mul_of_nonneg_right hc4 (norm_nonneg _)
    have hs2_e_int : Integrable s2_e P := by
      rw [hs2_expand]
      exact (integrable_finsetSum Finset.univ fun i _ =>
        integrable_finsetSum Finset.univ fun j₁ _ =>
          integrable_finsetSum Finset.univ fun j₂ _ => hterm_int i j₁ j₂).const_mul _
    have hs2_int : Integrable (fun ω => ch04b_s2 (Xmat ω) (Yvec ω)) P :=
      hs2_e_int.congr hs2_ae.symm
    -- Pull `mX`-measurable coefficients out of `P[ · | mX]` term by term
    have hterm_ce : ∀ i j₁ j₂ : Fin n,
        P[fun ω =>
          (Ch03.annih (Xmat ω) i j₁ * Ch03.annih (Xmat ω) i j₂) * (e ω j₁ * e ω j₂) | mX] =ᵐ[P]
        fun ω =>
          (Ch03.annih (Xmat ω) i j₁ * Ch03.annih (Xmat ω) i j₂) * (if j₁ = j₂ then σ2 else 0) := by
      intro i j₁ j₂
      have hsm : StronglyMeasurable[mX]
          (fun ω => Ch03.annih (Xmat ω) i j₁ * Ch03.annih (Xmat ω) i j₂) :=
        ((hannihm i j₁).mul (hannihm i j₂)).stronglyMeasurable
      have hpull := condExp_mul_of_stronglyMeasurable_left hsm (hterm_int i j₁ j₂)
        ((he_L2 j₁).integrable_mul (he_L2 j₂))
      filter_upwards [hpull, he_cov j₁ j₂] with ω h1 h2
      change P[((fun ω' => Ch03.annih (Xmat ω') i j₁ * Ch03.annih (Xmat ω') i j₂) *
          fun ω' => e ω' j₁ * e ω' j₂) | mX] ω = _
      rw [h1, Pi.mul_apply, h2]
    have hsum_j2 : ∀ i j₁ : Fin n,
        P[fun ω => ∑ j₂ : Fin n,
          (Ch03.annih (Xmat ω) i j₁ * Ch03.annih (Xmat ω) i j₂) * (e ω j₁ * e ω j₂) | mX] =ᵐ[P]
        fun ω => (Ch03.annih (Xmat ω) i j₁) ^ 2 * σ2 := by
      intro i j₁
      have hcs := condExp_finsetSum (s := Finset.univ) (μ := P) (m := mX)
        (fun j₂ _ => hterm_int i j₁ j₂)
      have hall : ∀ᵐ ω ∂P, ∀ j₂ : Fin n,
          P[fun ω' =>
            (Ch03.annih (Xmat ω') i j₁ * Ch03.annih (Xmat ω') i j₂) *
              (e ω' j₁ * e ω' j₂) | mX] ω =
          (Ch03.annih (Xmat ω) i j₁ * Ch03.annih (Xmat ω) i j₂) *
            (if j₁ = j₂ then σ2 else 0) :=
        ae_all_iff.mpr (fun j₂ => hterm_ce i j₁ j₂)
      filter_upwards [hcs, hall] with ω h1 h2
      have hfn : (fun ω' => ∑ j₂ : Fin n,
          (Ch03.annih (Xmat ω') i j₁ * Ch03.annih (Xmat ω') i j₂) * (e ω' j₁ * e ω' j₂)) =
          ∑ j₂ : Fin n, fun ω' =>
            (Ch03.annih (Xmat ω') i j₁ * Ch03.annih (Xmat ω') i j₂) * (e ω' j₁ * e ω' j₂) := by
        ext ω'; simp [Finset.sum_apply]
      rw [hfn, h1, Finset.sum_apply]
      simp_rw [h2]
      rw [Finset.sum_eq_single j₁]
      · simp [sq]
      · intro j₂ _ hj₂; have hne : j₁ ≠ j₂ := Ne.symm hj₂; simp [hne]
      · intro hj₁; exact absurd (Finset.mem_univ j₁) hj₁
    have hsum_j1 : ∀ i : Fin n,
        P[fun ω => ∑ j₁ : Fin n, ∑ j₂ : Fin n,
          (Ch03.annih (Xmat ω) i j₁ * Ch03.annih (Xmat ω) i j₂) * (e ω j₁ * e ω j₂) | mX] =ᵐ[P]
        fun ω => ∑ j₁ : Fin n, (Ch03.annih (Xmat ω) i j₁) ^ 2 * σ2 := by
      intro i
      have hcs := condExp_finsetSum (s := Finset.univ) (μ := P) (m := mX)
        (fun j₁ _ => integrable_finsetSum Finset.univ fun j₂ _ => hterm_int i j₁ j₂)
      have hall := ae_all_iff.mpr (fun j₁ => hsum_j2 i j₁)
      filter_upwards [hcs, hall] with ω h1 h2
      have hfn : (fun ω' => ∑ j₁ : Fin n, ∑ j₂ : Fin n,
          (Ch03.annih (Xmat ω') i j₁ * Ch03.annih (Xmat ω') i j₂) * (e ω' j₁ * e ω' j₂)) =
          ∑ j₁ : Fin n, fun ω' => ∑ j₂ : Fin n,
            (Ch03.annih (Xmat ω') i j₁ * Ch03.annih (Xmat ω') i j₂) * (e ω' j₁ * e ω' j₂) := by
        ext ω'; simp [Finset.sum_apply]
      rw [hfn, h1, Finset.sum_apply]; exact Finset.sum_congr rfl fun j₁ _ => h2 j₁
    have hsum_i :
        P[fun ω => ∑ i : Fin n, ∑ j₁ : Fin n, ∑ j₂ : Fin n,
          (Ch03.annih (Xmat ω) i j₁ * Ch03.annih (Xmat ω) i j₂) * (e ω j₁ * e ω j₂) | mX] =ᵐ[P]
        fun ω => ∑ i : Fin n, ∑ j₁ : Fin n, (Ch03.annih (Xmat ω) i j₁) ^ 2 * σ2 := by
      have hcs := condExp_finsetSum (s := Finset.univ) (μ := P) (m := mX)
        (fun i _ => integrable_finsetSum Finset.univ fun j₁ _ =>
          integrable_finsetSum Finset.univ fun j₂ _ => hterm_int i j₁ j₂)
      have hall := ae_all_iff.mpr hsum_j1
      filter_upwards [hcs, hall] with ω h1 h2
      have hfn : (fun ω' => ∑ i : Fin n, ∑ j₁ : Fin n, ∑ j₂ : Fin n,
          (Ch03.annih (Xmat ω') i j₁ * Ch03.annih (Xmat ω') i j₂) * (e ω' j₁ * e ω' j₂)) =
          ∑ i : Fin n, fun ω' => ∑ j₁ : Fin n, ∑ j₂ : Fin n,
            (Ch03.annih (Xmat ω') i j₁ * Ch03.annih (Xmat ω') i j₂) * (e ω' j₁ * e ω' j₂) := by
        ext ω'; simp [Finset.sum_apply]
      rw [hfn, h1, Finset.sum_apply]; exact Finset.sum_congr rfl fun i _ => h2 i
    have hce_s2_e : P[s2_e | mX] =ᵐ[P] (fun _ => σ2) := by
      rw [hs2_expand]
      have hsmul := condExp_smul (μ := P) (m := mX) (((n : ℝ) - (k : ℝ))⁻¹)
        (fun ω => ∑ i : Fin n, ∑ j₁ : Fin n, ∑ j₂ : Fin n,
          (Ch03.annih (Xmat ω) i j₁ * Ch03.annih (Xmat ω) i j₂) * (e ω j₁ * e ω j₂))
      filter_upwards [hsmul, hsum_i, hrank] with ω h1 h2 hω
      have hXpd : ((Xmat ω)ᵀ * Xmat ω).PosDef := ch04b_posDef_of_rank (by simpa using hω)
      have hidem : Ch03.annih (Xmat ω) * Ch03.annih (Xmat ω) = Ch03.annih (Xmat ω) :=
        Ch03.annih_idempotent hXpd
      have hsymm : (Ch03.annih (Xmat ω))ᵀ = Ch03.annih (Xmat ω) := Ch03.annih_transpose (Xmat ω)
      have hsq_tr : (∑ i : Fin n, ∑ j₁ : Fin n, (Ch03.annih (Xmat ω) i j₁) ^ 2) =
          (n : ℝ) - (k : ℝ) := by
        have hdiag_i : ∀ i : Fin n,
            (∑ j₁ : Fin n, (Ch03.annih (Xmat ω) i j₁) ^ 2) = Ch03.annih (Xmat ω) i i := by
          intro i
          calc ∑ j₁ : Fin n, (Ch03.annih (Xmat ω) i j₁) ^ 2
            _ = ∑ j₁ : Fin n, Ch03.annih (Xmat ω) i j₁ * Ch03.annih (Xmat ω) j₁ i :=
                Finset.sum_congr rfl fun j₁ _ => by
                  have hji : Ch03.annih (Xmat ω) j₁ i = Ch03.annih (Xmat ω) i j₁ := by
                    simpa [Matrix.transpose_apply] using congr_fun (congr_fun hsymm i) j₁
                  rw [hji, sq]
            _ = (Ch03.annih (Xmat ω) * Ch03.annih (Xmat ω)) i i := by simp [Matrix.mul_apply]
            _ = Ch03.annih (Xmat ω) i i := by rw [hidem]
        simp_rw [hdiag_i]
        change (Ch03.annih (Xmat ω)).trace = (n : ℝ) - (k : ℝ)
        simpa [Fintype.card_fin] using (Ch03.result_3_12_annihilator_properties_trace hXpd).2.2.1
      change P[((n : ℝ) - (k : ℝ))⁻¹ • _ | mX] ω = σ2
      rw [h1, Pi.smul_apply, smul_eq_mul, h2]
      simp_rw [← Finset.sum_mul]
      rw [hsq_tr, inv_mul_cancel_left₀ hnk_ne]
    have hce_s2 : P[fun ω => ch04b_s2 (Xmat ω) (Yvec ω) | mX] =ᵐ[P] (fun _ => σ2) :=
      (condExp_congr_ae hs2_ae).trans hce_s2_e
    have hint_eq : ∫ ω, ch04b_s2 (Xmat ω) (Yvec ω) ∂P = σ2 := by
      rw [← integral_condExp hmX (f := fun ω => ch04b_s2 (Xmat ω) (Yvec ω)),
        integral_congr_ae hce_s2, integral_const, probReal_univ, one_smul]
    exact ⟨hs2_int, hce_s2, hint_eq⟩

/-- ECON Result (4.11 unbiasedness of standardized residual variance estimator).
Moments `E[Z] = 0`, `E[Z²] = v`, `E[Z³] = 0`, and `E[Z⁴] = 3 v²` for `Z ~ N(0, v)` (`v : ℝ≥0`),
reusing `Hansen_PSE.Ch05.theorem_5_6`. -/
private theorem ch04b_gaussianReal_moments (v : ℝ≥0) :
    (∫ x : ℝ, x ∂(gaussianReal 0 v) = 0) ∧
      (∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 v) = (v : ℝ)) ∧
      (∫ x : ℝ, x ^ 3 ∂(gaussianReal 0 v) = 0) ∧
      (∫ x : ℝ, x ^ 4 ∂(gaussianReal 0 v) = 3 * (v : ℝ) ^ 2) := by
  have hm1 : ∫ x : ℝ, x ∂(gaussianReal 0 v) = 0 := integral_id_gaussianReal
  have hm2 : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 v) = (v : ℝ) := by
    have hv := variance_id_gaussianReal (μ := 0) (v := v)
    rw [variance_eq_sub (memLp_id_gaussianReal 2)] at hv
    simpa [hm1] using hv
  have hm3 : ∫ x : ℝ, x ^ 3 ∂(gaussianReal 0 v) = 0 := by
    have hsym : (gaussianReal 0 v).map (fun u : ℝ => -u) = gaussianReal 0 v := by
      simpa using gaussianReal_map_neg (μ := 0) (v := v)
    have hmap : ∫ x : ℝ, x ^ 3 ∂((gaussianReal 0 v).map (fun u : ℝ => -u)) =
        ∫ u : ℝ, (-u) ^ 3 ∂(gaussianReal 0 v) :=
      integral_map measurable_neg.aemeasurable
        (by rw [hsym]; exact (continuous_pow 3).aestronglyMeasurable)
    rw [hsym] at hmap
    have hneg : (fun u : ℝ => (-u) ^ 3) = fun u : ℝ => -(u ^ 3) := by ext u; ring
    rw [hneg, integral_neg] at hmap
    linarith
  have hm4 : ∫ x : ℝ, x ^ 4 ∂(gaussianReal 0 v) = 3 * (v : ℝ) ^ 2 := by
    have hscale : (gaussianReal 0 1).map (fun x : ℝ => Real.sqrt (v : ℝ) * x) = gaussianReal 0 v := by
      rw [gaussianReal_map_const_mul, mul_zero]
      congr 1; apply NNReal.coe_injective; simp [Real.sq_sqrt (NNReal.coe_nonneg v)]
    rw [← hscale, integral_map (measurable_const_mul _).aemeasurable
      (continuous_pow 4).aestronglyMeasurable]
    have hpow : (fun x : ℝ => (Real.sqrt (v : ℝ) * x) ^ 4) =
        fun x => (v : ℝ) ^ 2 * x ^ (2 * 2) := by
      ext x
      calc (Real.sqrt (v : ℝ) * x) ^ 4 = ((Real.sqrt (v : ℝ)) ^ 2) ^ 2 * x ^ (2 * 2) := by ring
        _ = (v : ℝ) ^ 2 * x ^ (2 * 2) := by rw [Real.sq_sqrt (NNReal.coe_nonneg v)]
    rw [hpow, integral_const_mul, Hansen_PSE.Ch05.theorem_5_6 2]
    norm_num; ring
  exact ⟨hm1, hm2, hm3, hm4⟩

/-- ECON Result (4.11 unbiasedness of standardized residual variance estimator).
Four-index Wick / Isserlis moment identity for independent `N(0, v)` coordinates. -/
private theorem ch04b_wick_four {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {n : ℕ} {z : Fin n → Ω → ℝ} {v : ℝ≥0}
    (hind : iIndepFun z Q) (hlaw : ∀ i, HasLaw (z i) (gaussianReal 0 v) Q)
    (a b c d : Fin n) :
    Integrable (fun ω => z a ω * z b ω * z c ω * z d ω) Q ∧
      ∫ ω, z a ω * z b ω * z c ω * z d ω ∂Q =
        (v : ℝ) ^ 2 * ((if a = b ∧ c = d then 1 else 0) +
          (if a = c ∧ b = d then 1 else 0) +
          (if a = d ∧ b = c then 1 else 0)) := by
  obtain ⟨hm1, hm2, _, hm4⟩ := ch04b_gaussianReal_moments v
  have hz_L4 : ∀ i, MemLp (z i) 4 Q := fun i => by
    have h0 : MemLp (id : ℝ → ℝ) (4 : ℝ≥0) (Q.map (z i)) := by
      rw [(hlaw i).map_eq]; exact memLp_id_gaussianReal 4
    exact (memLp_map_measure_iff h0.aestronglyMeasurable (hlaw i).aemeasurable).mp h0
  have hz_L2 : ∀ i, MemLp (z i) 2 Q := fun i => (hz_L4 i).mono_exponent (by norm_num)
  have hz_pow4_int : ∀ i, Integrable (fun ω => (z i ω) ^ 4) Q := fun i => by
    have h := (hz_L4 i).integrable_norm_rpow (by norm_num : (4 : ℝ≥0∞) ≠ 0) (ENNReal.natCast_ne_top 4)
    have habs : (fun ω => ‖z i ω‖ ^ ENNReal.toReal 4) = fun ω => (z i ω) ^ 4 := by
      ext ω; norm_num [Real.norm_eq_abs, Even.pow_abs (by decide : Even 4)]
    rwa [habs] at h
  have hz_int1 : ∀ i, ∫ ω, z i ω ∂Q = 0 := fun i => by
    have h := integral_map (hlaw i).aemeasurable (f := fun x : ℝ => x)
      (by rw [(hlaw i).map_eq]; exact continuous_id.aestronglyMeasurable)
    rw [(hlaw i).map_eq, hm1] at h; exact h.symm
  have hz_int2 : ∀ i, ∫ ω, (z i ω) ^ 2 ∂Q = (v : ℝ) := fun i => by
    have h := integral_map (hlaw i).aemeasurable (f := fun x : ℝ => x ^ 2)
      (by rw [(hlaw i).map_eq]; exact (continuous_pow 2).aestronglyMeasurable)
    rw [(hlaw i).map_eq, hm2] at h; exact h.symm
  have hz_int4 : ∀ i, ∫ ω, (z i ω) ^ 4 ∂Q = 3 * (v : ℝ) ^ 2 := fun i => by
    have h := integral_map (hlaw i).aemeasurable (f := fun x : ℝ => x ^ 4)
      (by rw [(hlaw i).map_eq]; exact (continuous_pow 4).aestronglyMeasurable)
    rw [(hlaw i).map_eq, hm4] at h; exact h.symm
  have hint_prod : Integrable (fun ω => z a ω * z b ω * z c ω * z d ω) Q := by
    have hdom : Integrable (fun ω =>
        ((z a ω) ^ 4 + (z b ω) ^ 4 + (z c ω) ^ 4 + (z d ω) ^ 4) / 4) Q :=
      ((((hz_pow4_int a).add (hz_pow4_int b)).add (hz_pow4_int c)).add (hz_pow4_int d)).div_const 4
    refine hdom.mono'
      ((((hz_L4 a).aestronglyMeasurable.mul (hz_L4 b).aestronglyMeasurable).mul
        (hz_L4 c).aestronglyMeasurable).mul (hz_L4 d).aestronglyMeasurable)
      (ae_of_all Q fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
    have h1 := sq_nonneg ((z a ω) ^ 2 - (z b ω) ^ 2)
    have h2 := sq_nonneg ((z c ω) ^ 2 - (z d ω) ^ 2)
    have h3 := sq_nonneg (|z a ω| * |z b ω| - |z c ω| * |z d ω|)
    have ha2 : |z a ω| ^ 2 = (z a ω) ^ 2 := sq_abs _
    have hb2 : |z b ω| ^ 2 = (z b ω) ^ 2 := sq_abs _
    have hc2 : |z c ω| ^ 2 = (z c ω) ^ 2 := sq_abs _
    have hd2 : |z d ω| ^ 2 = (z d ω) ^ 2 := sq_abs _
    nlinarith
  refine ⟨hint_prod, ?_⟩
  have hsingle : ∀ (k₀ r₁ r₂ r₃ : Fin n), k₀ ≠ r₁ → k₀ ≠ r₂ → k₀ ≠ r₃ →
      ∫ ω, z k₀ ω * (z r₁ ω * z r₂ ω * z r₃ ω) ∂Q = 0 := by
    intro k₀ r₁ r₂ r₃ h1 h2 h3
    let T : Finset (Fin n) := {r₁, r₂, r₃}
    have hdisj : Disjoint ({k₀} : Finset (Fin n)) T := by simp [T, h1, h2, h3]
    have hind_ST := hind.indepFun_finset₀ {k₀} T hdisj (fun i => (hz_L4 i).aemeasurable)
    let φ1 : (({k₀} : Finset (Fin n)) → ℝ) → ℝ :=
      fun u => u (⟨k₀, by simp⟩ : ({k₀} : Finset (Fin n)))
    let φ2 : (T → ℝ) → ℝ := fun u =>
      u (⟨r₁, by simp [T]⟩ : T) * u (⟨r₂, by simp [T]⟩ : T) * u (⟨r₃, by simp [T]⟩ : T)
    have hφ1 : Measurable φ1 :=
      measurable_pi_apply (⟨k₀, by simp⟩ : ({k₀} : Finset (Fin n)))
    have hφ2 : Measurable φ2 :=
      ((measurable_pi_apply (⟨r₁, by simp [T]⟩ : T)).mul
        (measurable_pi_apply (⟨r₂, by simp [T]⟩ : T))).mul
        (measurable_pi_apply (⟨r₃, by simp [T]⟩ : T))
    have hind12 := hind_ST.comp hφ1 hφ2
    have hr_asm : AEStronglyMeasurable (fun ω => z r₁ ω * z r₂ ω * z r₃ ω) Q :=
      (((hz_L4 r₁).aestronglyMeasurable.mul (hz_L4 r₂).aestronglyMeasurable).mul
        (hz_L4 r₃).aestronglyMeasurable)
    have hind_zr : IndepFun (z k₀) (fun ω => z r₁ ω * z r₂ ω * z r₃ ω) Q := hind12
    rw [hind_zr.integral_fun_mul_eq_mul_integral (hz_L4 k₀).aestronglyMeasurable hr_asm,
      hz_int1 k₀, zero_mul]
  have hpair : ∀ (i j : Fin n), i ≠ j → ∫ ω, (z i ω) ^ 2 * (z j ω) ^ 2 ∂Q = (v : ℝ) ^ 2 := by
    intro i j hij
    have hind_ij : IndepFun (z i) (z j) Q := hind.indepFun hij
    have hind_sq : IndepFun (fun ω => (z i ω) ^ 2) (fun ω => (z j ω) ^ 2) Q :=
      hind_ij.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
    rw [hind_sq.integral_fun_mul_eq_mul_integral ((hz_L2 i).integrable_sq.aestronglyMeasurable)
      ((hz_L2 j).integrable_sq.aestronglyMeasurable), hz_int2 i, hz_int2 j, sq]
  by_cases hab : a = b
  · subst hab
    by_cases hcd : c = d
    · subst hcd
      by_cases hac : a = c
      · subst hac
        simp only [and_self, ↓reduceIte]
        have heq : (fun ω => z a ω * z a ω * z a ω * z a ω) = fun ω => (z a ω) ^ 4 := by
          ext ω; ring
        rw [heq, hz_int4 a]; ring
      · simp only [true_and, hac, false_and, ↓reduceIte, add_zero]
        have heq : (fun ω => z a ω * z a ω * z c ω * z c ω) =
            fun ω => (z a ω) ^ 2 * (z c ω) ^ 2 := by ext ω; ring
        rw [heq, hpair a c hac, mul_one]
    · by_cases hac : a = c
      · subst hac
        simp only [hcd, and_false, false_and, ↓reduceIte, add_zero, mul_zero]
        have heq : (fun ω => z a ω * z a ω * z a ω * z d ω) =
            fun ω => z d ω * (z a ω * z a ω * z a ω) := by ext ω; ring
        rw [heq]
        exact hsingle d a a a (Ne.symm hcd) (Ne.symm hcd) (Ne.symm hcd)
      · simp only [hcd, hac, and_false, false_and, ↓reduceIte, add_zero, mul_zero]
        have heq : (fun ω => z a ω * z a ω * z c ω * z d ω) =
            fun ω => z c ω * (z a ω * z a ω * z d ω) := by ext ω; ring
        rw [heq]
        exact hsingle c a a d (Ne.symm hac) (Ne.symm hac) hcd
  · by_cases hac : a = c
    · subst hac
      by_cases hbd : b = d
      · subst hbd
        simp only [hab, Ne.symm hab, true_and, false_and, ↓reduceIte, zero_add, add_zero, mul_one]
        have heq : (fun ω => z a ω * z b ω * z a ω * z b ω) =
            fun ω => (z a ω) ^ 2 * (z b ω) ^ 2 := by ext ω; ring
        rw [heq, hpair a b hab]
      · simp only [hab, Ne.symm hab, hbd, and_false, false_and, ↓reduceIte, add_zero, mul_zero]
        have heq : (fun ω => z a ω * z b ω * z a ω * z d ω) =
            fun ω => z b ω * (z a ω * z a ω * z d ω) := by ext ω; ring
        rw [heq]
        exact hsingle b a a d (Ne.symm hab) (Ne.symm hab) hbd
    · by_cases had : a = d
      · subst had
        by_cases hbc : b = c
        · subst hbc
          simp only [hab, true_and, false_and, ↓reduceIte, zero_add, mul_one]
          have heq : (fun ω => z a ω * z b ω * z b ω * z a ω) =
              fun ω => (z a ω) ^ 2 * (z b ω) ^ 2 := by ext ω; ring
          rw [heq, hpair a b hab]
        · simp only [hab, hac, hbc, and_false, false_and, ↓reduceIte, add_zero, mul_zero]
          have heq : (fun ω => z a ω * z b ω * z c ω * z a ω) =
              fun ω => z b ω * (z a ω * z c ω * z a ω) := by ext ω; ring
          rw [heq]
          exact hsingle b a c a (Ne.symm hab) hbc (Ne.symm hab)
      · simp only [hab, hac, had, false_and, ↓reduceIte, add_zero, mul_zero]
        have heq : (fun ω => z a ω * z b ω * z c ω * z d ω) =
            fun ω => z a ω * (z b ω * z c ω * z d ω) := by ext ω; ring
        rw [heq]
        exact hsingle a b c d hab hac had

/-- ECON Result (4.11 unbiasedness of standardized residual variance estimator).
Variance of a symmetric quadratic form `z ⬝ᵥ (A *ᵥ z)` under independent `N(0, v)` coordinates:
`Var[zᵀ A z] = 2 * v² * tr(A²)`. -/
private theorem ch04b_variance_quadForm_gaussian {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {n : ℕ} {z : Fin n → Ω → ℝ} {v : ℝ≥0}
    (hind : iIndepFun z Q) (hlaw : ∀ i, HasLaw (z i) (gaussianReal 0 v) Q)
    {A : Matrix (Fin n) (Fin n) ℝ} (hAsymm : Aᵀ = A) :
    MemLp (fun ω => (fun r => z r ω) ⬝ᵥ (A *ᵥ fun r => z r ω)) 2 Q ∧
      variance (fun ω => (fun r => z r ω) ⬝ᵥ (A *ᵥ fun r => z r ω)) Q =
        2 * (v : ℝ) ^ 2 * (A * A).trace := by
  obtain ⟨hm1, hm2, _, _⟩ := ch04b_gaussianReal_moments v
  have hz_L4 : ∀ i, MemLp (z i) 4 Q := fun i => by
    have h0 : MemLp (id : ℝ → ℝ) (4 : ℝ≥0) (Q.map (z i)) := by
      rw [(hlaw i).map_eq]; exact memLp_id_gaussianReal 4
    exact (memLp_map_measure_iff h0.aestronglyMeasurable (hlaw i).aemeasurable).mp h0
  have hz_L2 : ∀ i, MemLp (z i) 2 Q := fun i => (hz_L4 i).mono_exponent (by norm_num)
  have hz_mean : ∀ i, ∫ ω, z i ω ∂Q = 0 := fun i => by
    have h := integral_map (hlaw i).aemeasurable (f := fun x : ℝ => x)
      (by rw [(hlaw i).map_eq]; exact continuous_id.aestronglyMeasurable)
    rw [(hlaw i).map_eq, hm1] at h; exact h.symm
  have hz_cov : ∀ i j : Fin n,
      covariance (z i) (z j) Q = ((v : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) i j := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [covariance_self (hz_L2 i).aemeasurable]
      have hv : variance (z i) Q = variance id (gaussianReal 0 v) := by
        rw [← (hlaw i).map_eq, variance_id_map (hlaw i).aemeasurable]
      simp [hv]
    · simp [hij, (hind.indepFun hij).covariance_eq_zero (hz_L2 i) (hz_L2 j)]
  have hmean_qf : ∫ ω, (fun r => z r ω) ⬝ᵥ (A *ᵥ fun r => z r ω) ∂Q = (v : ℝ) * A.trace := by
    rw [(ch04b_integral_quadForm (y := fun ω r => z r ω) hz_L2 hz_mean hz_cov A).2]
    simp [Matrix.trace_smul]
  -- `MemLp` of quadratic form via `∑_{a,b} A a b * z a * z b`, since `z a * z b ∈ L²`
  have hprod_L2 : ∀ a b : Fin n, MemLp (fun ω => A a b * (z a ω * z b ω)) 2 Q := by
    intro a b
    have hint_sq : Integrable (fun ω => (z a ω * z b ω) ^ 2) Q := by
      simpa [sq, mul_assoc, mul_left_comm, mul_comm] using (ch04b_wick_four hind hlaw a b a b).1
    have h_l2 : MemLp (fun ω => z a ω * z b ω) 2 Q :=
      (memLp_two_iff_integrable_sq ((hz_L4 a).aestronglyMeasurable.mul
        (hz_L4 b).aestronglyMeasurable)).mpr hint_sq
    exact h_l2.const_mul (A a b)
  have hqf_pt : ∀ ω : Ω, (fun r => z r ω) ⬝ᵥ (A *ᵥ fun r => z r ω) =
      ∑ p : Fin n × Fin n, A p.1 p.2 * (z p.1 ω * z p.2 ω) := by
    intro ω; rw [Fintype.sum_prod_type]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hqf_L2 : MemLp (fun ω => (fun r => z r ω) ⬝ᵥ (A *ᵥ fun r => z r ω)) 2 Q := by
    have hqf_fn : (fun ω => (fun r => z r ω) ⬝ᵥ (A *ᵥ fun r => z r ω)) =
        fun ω => ∑ p : Fin n × Fin n, A p.1 p.2 * (z p.1 ω * z p.2 ω) := funext hqf_pt
    rw [hqf_fn]; exact memLp_finsetSum Finset.univ fun p _ => hprod_L2 p.1 p.2
  refine ⟨hqf_L2, ?_⟩
  rw [variance_eq_sub hqf_L2, hmean_qf]
  simp only [Pi.pow_apply]
  have hsq_expand : (fun ω => ((fun r => z r ω) ⬝ᵥ (A *ᵥ fun r => z r ω)) ^ 2) =
      fun ω => ∑ p : (Fin n × Fin n) × (Fin n × Fin n),
        (A p.1.1 p.1.2 * A p.2.1 p.2.2) *
          (z p.1.1 ω * z p.1.2 ω * z p.2.1 ω * z p.2.2 ω) := by
    ext ω
    rw [hqf_pt ω, sq,
      Fintype.sum_prod_type (f := fun p : (Fin n × Fin n) × (Fin n × Fin n) =>
        (A p.1.1 p.1.2 * A p.2.1 p.2.2) * (z p.1.1 ω * z p.1.2 ω * z p.2.1 ω * z p.2.2 ω)),
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun p₁ _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p₂ _ => by ring
  rw [hsq_expand, integral_finsetSum Finset.univ fun p _ =>
    ((ch04b_wick_four hind hlaw p.1.1 p.1.2 p.2.1 p.2.2).1).const_mul _]
  have hterm : ∀ p : (Fin n × Fin n) × (Fin n × Fin n),
      ∫ ω, (A p.1.1 p.1.2 * A p.2.1 p.2.2) *
        (z p.1.1 ω * z p.1.2 ω * z p.2.1 ω * z p.2.2 ω) ∂Q =
      (v : ℝ) ^ 2 * ((if p.1.1 = p.1.2 ∧ p.2.1 = p.2.2 then A p.1.1 p.1.2 * A p.2.1 p.2.2 else 0) +
        (if p.1.1 = p.2.1 ∧ p.1.2 = p.2.2 then A p.1.1 p.1.2 * A p.2.1 p.2.2 else 0) +
        (if p.1.1 = p.2.2 ∧ p.1.2 = p.2.1 then A p.1.1 p.1.2 * A p.2.1 p.2.2 else 0)) := by
    intro p
    rw [integral_const_mul, (ch04b_wick_four hind hlaw p.1.1 p.1.2 p.2.1 p.2.2).2]
    split_ifs <;> ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
  have hs1 : (∑ p : (Fin n × Fin n) × (Fin n × Fin n),
      if p.1.1 = p.1.2 ∧ p.2.1 = p.2.2 then A p.1.1 p.1.2 * A p.2.1 p.2.2 else 0) =
      A.trace ^ 2 := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hinner : ∀ a b : Fin n,
        (∑ c : Fin n, ∑ d : Fin n, if a = b ∧ c = d then A a b * A c d else 0) =
        if a = b then A a b * A.trace else 0 := by
      intro a b
      by_cases hab : a = b
      · subst hab; simp [Matrix.trace, Finset.mul_sum]
      · simp [hab]
    simp_rw [hinner]
    have houter : ∀ a : Fin n, (∑ b : Fin n, if a = b then A a b * A.trace else 0) =
        A a a * A.trace := by intro a; simp
    simp_rw [houter, ← Finset.sum_mul]; simp [Matrix.trace, sq]
  have hs2 : (∑ p : (Fin n × Fin n) × (Fin n × Fin n),
      if p.1.1 = p.2.1 ∧ p.1.2 = p.2.2 then A p.1.1 p.1.2 * A p.2.1 p.2.2 else 0) =
      (A * A).trace := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ p₁ : Fin n × Fin n,
        (∑ p₂ : Fin n × Fin n,
          if p₁.1 = p₂.1 ∧ p₁.2 = p₂.2 then A p₁.1 p₁.2 * A p₂.1 p₂.2 else 0) =
        A p₁.1 p₁.2 * A p₁.2 p₁.1 := by
      intro ⟨a, b⟩
      rw [Finset.sum_eq_single (a, b)]
      · simp only [and_self, ↓reduceIte]
        have hba : A b a = A a b := by
          simpa [Matrix.transpose_apply] using congr_fun (congr_fun hAsymm a) b
        rw [hba]
      · rintro ⟨c, d⟩ _ hne
        have hnot : ¬ (a = c ∧ b = d) := fun ⟨rfl, rfl⟩ => hne rfl
        simp [hnot]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner]
    rw [Fintype.sum_prod_type]
    simp [Matrix.trace, Matrix.mul_apply]
  have hs3 : (∑ p : (Fin n × Fin n) × (Fin n × Fin n),
      if p.1.1 = p.2.2 ∧ p.1.2 = p.2.1 then A p.1.1 p.1.2 * A p.2.1 p.2.2 else 0) =
      (A * A).trace := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ p₁ : Fin n × Fin n,
        (∑ p₂ : Fin n × Fin n,
          if p₁.1 = p₂.2 ∧ p₁.2 = p₂.1 then A p₁.1 p₁.2 * A p₂.1 p₂.2 else 0) =
        A p₁.1 p₁.2 * A p₁.2 p₁.1 := by
      intro ⟨a, b⟩
      rw [Finset.sum_eq_single (b, a)]
      · simp
      · rintro ⟨c, d⟩ _ hne
        have hnot : ¬ (a = d ∧ b = c) := fun ⟨rfl, rfl⟩ => hne rfl
        simp [hnot]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner]
    rw [Fintype.sum_prod_type]
    simp [Matrix.trace, Matrix.mul_apply]
  rw [hs1, hs2, hs3]; ring

/-- ECON Result (4.11 unbiasedness of standardized residual variance estimator).
Under `k < n`, `X.rank = k`, and `∀ i, lev X i < 1`:
(1) Homoskedastic unbiasedness (4.32): `∫ ch04b_sigmaBarSq X y ∂Q = σ²`.
(2) Under homoskedastic normal errors `e_i = y_i - (X *ᵥ β)_i ~ i.i.d. N(0, σ²)` (`0 < σ²`),
`Var[s²] = 2 * σ²² / (n - k) ≤ Var[σ̄²]`, with exact difference
`Var[σ̄²] - Var[s²] = 2 * σ²² * ∑_{i,j} ((M * D₀ * M)_{ij})²` where
`D₀ = diagonal (fun i => n⁻¹ * (1 - lev X i)⁻¹ - (n - k)⁻¹)`, and equality
`Var[s²] = Var[σ̄²] ↔ M * D₀ * M = 0`. -/
theorem result_4_11_unbiasedness_standardized_residual_variance {n k : ℕ} (hkn : k < n)
    {X : Matrix (Fin n) (Fin k) ℝ} (hX : X.rank = k)
    (hlev : ∀ i : Fin n, Ch03.lev X i < 1) :
    let M : Matrix (Fin n) (Fin n) ℝ := Ch03.annih X
    let D0 : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.diagonal fun i => (n : ℝ)⁻¹ * (1 - Ch03.lev X i)⁻¹ - ((n : ℝ) - (k : ℝ))⁻¹
    (∀ {Q : Measure (Fin n → ℝ)} [IsProbabilityMeasure Q]
      (_hL2 : ∀ i : Fin n, MemLp (fun y => y i) 2 Q)
      {β : Fin k → ℝ} (_hmean : ∀ i : Fin n, ∫ y, y i ∂Q = (X *ᵥ β) i)
      {σ2 : ℝ}
      (_hcov : ∀ i j : Fin n,
        covariance (fun y => y i) (fun y => y j) Q = (σ2 • (1 : Matrix (Fin n) (Fin n) ℝ)) i j),
      ∫ y, ch04b_sigmaBarSq X y ∂Q = σ2) ∧
    (∀ {Q : Measure (Fin n → ℝ)} [IsProbabilityMeasure Q]
      {β : Fin k → ℝ} {σ2 : ℝ} (hσ2 : 0 < σ2)
      (_hind : iIndepFun (fun (i : Fin n) (y : Fin n → ℝ) => y i - (X *ᵥ β) i) Q)
      (_hlaw : ∀ i : Fin n,
        HasLaw (fun y : Fin n → ℝ => y i - (X *ᵥ β) i) (gaussianReal 0 ⟨σ2, hσ2.le⟩) Q),
      variance (fun y => ch04b_s2 X y) Q = 2 * σ2 ^ 2 / ((n : ℝ) - (k : ℝ)) ∧
        variance (fun y => ch04b_sigmaBarSq X y) Q - variance (fun y => ch04b_s2 X y) Q =
          2 * σ2 ^ 2 * ∑ i : Fin n, ∑ j : Fin n, ((M * D0 * M) i j) ^ 2 ∧
        variance (fun y => ch04b_s2 X y) Q ≤ variance (fun y => ch04b_sigmaBarSq X y) Q ∧
        (variance (fun y => ch04b_s2 X y) Q = variance (fun y => ch04b_sigmaBarSq X y) Q ↔
          M * D0 * M = 0)) := by
  intro M D0
  have hn : 0 < n := Nat.zero_lt_of_lt hkn
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hnk_pos : (0 : ℝ) < (n : ℝ) - (k : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hkn)
  have hnk_ne : (n : ℝ) - (k : ℝ) ≠ 0 := hnk_pos.ne'
  have hXpd : (Xᵀ * X).PosDef := ch04b_posDef_of_rank (by simpa using hX)
  refine ⟨?_, ?_⟩
  · intro Q _ hL2 β hmean σ2 hcov
    obtain ⟨_, _, hhomo⟩ := result_4_10_conditional_moments_residuals hX hL2 hmean hcov
    obtain ⟨_, hvar_res⟩ := hhomo σ2 rfl
    have hL2_res : ∀ i : Fin n, MemLp (fun y => Ch03.olsResid X y i) 2 Q :=
      fun i => ch04b_memLp_olsResid X hL2 i
    unfold ch04b_sigmaBarSq
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ =>
      (hL2_res i).integrable_sq.const_mul _]
    have hterm : ∀ i : Fin n,
        ∫ y, (1 - Ch03.lev X i)⁻¹ * (Ch03.olsResid X y i) ^ 2 ∂Q = σ2 := by
      intro i
      have h1h : 1 - Ch03.lev X i ≠ 0 := (sub_pos.mpr (hlev i)).ne'
      rw [integral_const_mul, (hvar_res i).2, inv_mul_cancel_left₀ h1h]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      inv_mul_cancel_left₀ hn_ne]
  · intro Q _ β σ2 hσ2 hind hlaw
    set z : Fin n → (Fin n → ℝ) → ℝ := fun i y => y i - (X *ᵥ β) i
    set W : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.diagonal fun i => (n : ℝ)⁻¹ * (1 - Ch03.lev X i)⁻¹
    set A0 : Matrix (Fin n) (Fin n) ℝ := ((n : ℝ) - (k : ℝ))⁻¹ • M
    set A : Matrix (Fin n) (Fin n) ℝ := M * W * M
    set B : Matrix (Fin n) (Fin n) ℝ := M * D0 * M
    have hM_symm : Mᵀ = M := Ch03.annih_transpose X
    have hM_idem : M * M = M := Ch03.annih_idempotent hXpd
    have hM_tr : M.trace = (n : ℝ) - (k : ℝ) := by
      simpa [M, Fintype.card_fin] using (Ch03.result_3_12_annihilator_properties_trace hXpd).2.2.1
    have hA0_symm : A0ᵀ = A0 := by
      ext r s
      have hrs : M s r = M r s := congr_fun (congr_fun hM_symm r) s
      simp only [A0, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, hrs]
    have hA_symm : Aᵀ = A := by
      simp [A, W, Matrix.transpose_mul, hM_symm, Matrix.diagonal_transpose, Matrix.mul_assoc]
    have hB_symm : Bᵀ = B := by
      simp [B, D0, Matrix.transpose_mul, hM_symm, Matrix.diagonal_transpose, Matrix.mul_assoc]
    have hres_z : ∀ y : Fin n → ℝ, Ch03.olsResid X y = M *ᵥ (fun i => z i y) := by
      intro y
      have hy : y = X *ᵥ β + fun i => z i y := by ext i; simp [z]
      exact ((Ch03.result_3_12_residuals_transformed_errors hXpd y).2 β _ hy).2
    have hs2_qf : (fun y => ch04b_s2 X y) = fun y => (fun i => z i y) ⬝ᵥ (A0 *ᵥ fun i => z i y) := by
      ext y; unfold ch04b_s2; rw [hres_z y]
      have h1 : (∑ i : Fin n, ((M *ᵥ fun r => z r y) i) ^ 2) =
          (M *ᵥ fun r => z r y) ⬝ᵥ (M *ᵥ fun r => z r y) := by simp [dotProduct, sq]
      rw [h1, Matrix.dotProduct_mulVec,
        show (M *ᵥ fun r => z r y) ᵥ* M = Mᵀ *ᵥ (M *ᵥ fun r => z r y) from
          (Matrix.mulVec_transpose M _).symm,
        hM_symm, Matrix.mulVec_mulVec, hM_idem]
      simp [A0, Matrix.smul_mulVec, dotProduct_smul, dotProduct_comm]
    have hbar_qf : (fun y => ch04b_sigmaBarSq X y) =
        fun y => (fun i => z i y) ⬝ᵥ (A *ᵥ fun i => z i y) := by
      ext y; unfold ch04b_sigmaBarSq; rw [hres_z y, Finset.mul_sum]
      set u := M *ᵥ fun r => z r y
      have h1 : (∑ i : Fin n, (n : ℝ)⁻¹ * ((1 - Ch03.lev X i)⁻¹ * (u i) ^ 2)) =
          u ⬝ᵥ (W *ᵥ u) := by
        simp only [W, Matrix.mulVec_diagonal, dotProduct, sq]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [h1]
      dsimp [u, A]
      rw [Matrix.dotProduct_mulVec,
        show (M *ᵥ fun r => z r y) ᵥ* W = Wᵀ *ᵥ (M *ᵥ fun r => z r y) from
          (Matrix.mulVec_transpose W _).symm,
        Matrix.diagonal_transpose, Matrix.dotProduct_mulVec,
        show (W *ᵥ (M *ᵥ fun r => z r y)) ᵥ* M = Mᵀ *ᵥ (W *ᵥ (M *ᵥ fun r => z r y)) from
          (Matrix.mulVec_transpose M _).symm,
        hM_symm, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, dotProduct_comm]
    have hvar_s2_raw : variance (fun y => ch04b_s2 X y) Q = 2 * σ2 ^ 2 * (A0 * A0).trace := by
      rw [hs2_qf]
      exact (ch04b_variance_quadForm_gaussian hind hlaw hA0_symm).2
    have hvar_bar_raw : variance (fun y => ch04b_sigmaBarSq X y) Q = 2 * σ2 ^ 2 * (A * A).trace := by
      rw [hbar_qf]
      exact (ch04b_variance_quadForm_gaussian hind hlaw hA_symm).2
    have hA0_tr : (A0 * A0).trace = ((n : ℝ) - (k : ℝ))⁻¹ := by
      dsimp [A0]
      rw [smul_mul_smul_comm, hM_idem, Matrix.trace_smul, hM_tr, smul_eq_mul]
      field_simp [hnk_ne]
    have hvar_s2 : variance (fun y => ch04b_s2 X y) Q = 2 * σ2 ^ 2 / ((n : ℝ) - (k : ℝ)) := by
      rw [hvar_s2_raw, hA0_tr, div_eq_mul_inv]
    -- Decompose `A = A0 + B` with `tr(A0 * B) = 0` and `tr(B * B) = ∑_{i,j} (B_{ij})²`
    have hA_decomp : A = A0 + B := by
      have hWD : W = ((n : ℝ) - (k : ℝ))⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) + D0 := by
        ext i j; by_cases hij : i = j <;> simp [W, D0, hij]
      dsimp [A, A0, B]
      rw [hWD, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one,
        Matrix.smul_mul, hM_idem]
    have hB_tr : B.trace = 0 := by
      have htr1 : B.trace = (M * D0).trace := by
        dsimp [B]
        rw [Matrix.trace_mul_comm (M * D0) M, ← Matrix.mul_assoc, hM_idem]
      rw [htr1]
      simp only [D0, Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]
      have hpt : ∀ i : Fin n, M i i * ((n : ℝ)⁻¹ * (1 - Ch03.lev X i)⁻¹ - ((n : ℝ) - (k : ℝ))⁻¹) =
          (n : ℝ)⁻¹ - ((n : ℝ) - (k : ℝ))⁻¹ * M i i := by
        intro i
        have hMii : M i i = 1 - Ch03.lev X i := by simp [M, Ch03.annih, Ch03.lev]
        have h1h : 1 - Ch03.lev X i ≠ 0 := (sub_pos.mpr (hlev i)).ne'
        rw [hMii]; field_simp [h1h, hn_ne, hnk_ne]
      simp_rw [hpt]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_inv_cancel₀ hn_ne, ← Finset.mul_sum,
        show (∑ i : Fin n, M i i) = M.trace from rfl, hM_tr, inv_mul_cancel₀ hnk_ne, sub_self]
    have hMB : M * B = B := by
      dsimp [B]; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hM_idem]
    have hA0B_tr : (A0 * B).trace = 0 := by
      dsimp [A0]; rw [Matrix.smul_mul, hMB, Matrix.trace_smul, hB_tr, smul_zero]
    have hBA0_tr : (B * A0).trace = 0 := by rw [Matrix.trace_mul_comm, hA0B_tr]
    have hBB_tr : (B * B).trace = ∑ i : Fin n, ∑ j : Fin n, (B i j) ^ 2 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hji : B j i = B i j := by
        simpa [Matrix.transpose_apply] using congr_fun (congr_fun hB_symm i) j
      rw [hji, sq]
    have hAA_tr : (A * A).trace = (A0 * A0).trace + ∑ i : Fin n, ∑ j : Fin n, (B i j) ^ 2 := by
      rw [hA_decomp, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.trace_add,
        Matrix.trace_add, Matrix.trace_add, hA0B_tr, hBA0_tr, hBB_tr]
      ring
    have hdiff : variance (fun y => ch04b_sigmaBarSq X y) Q -
        variance (fun y => ch04b_s2 X y) Q =
        2 * σ2 ^ 2 * ∑ i : Fin n, ∑ j : Fin n, (B i j) ^ 2 := by
      rw [hvar_bar_raw, hvar_s2_raw, hAA_tr]; ring
    have hsum_nn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (B i j) ^ 2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (B i j)
    have hle : variance (fun y => ch04b_s2 X y) Q ≤
        variance (fun y => ch04b_sigmaBarSq X y) Q := by
      have hnn : 0 ≤ 2 * σ2 ^ 2 * ∑ i : Fin n, ∑ j : Fin n, (B i j) ^ 2 :=
        mul_nonneg (by positivity) hsum_nn
      linarith
    refine ⟨hvar_s2, hdiff, hle, ?_⟩
    have h2pos : 0 < 2 * σ2 ^ 2 := by positivity
    constructor
    · intro heq
      have hsum0 : ∑ i : Fin n, ∑ j : Fin n, (B i j) ^ 2 = 0 := by nlinarith
      ext i j
      have hi0 : ∑ m : Fin n, (B i m) ^ 2 = 0 :=
        le_antisymm
          ((Finset.single_le_sum (fun r _ => Finset.sum_nonneg fun m _ => sq_nonneg (B r m))
            (Finset.mem_univ i)).trans_eq hsum0)
          (Finset.sum_nonneg fun m _ => sq_nonneg _)
      have hj0 : (B i j) ^ 2 = 0 :=
        le_antisymm
          ((Finset.single_le_sum (fun m _ => sq_nonneg (B i m)) (Finset.mem_univ j)).trans_eq hi0)
          (sq_nonneg _)
      exact sq_eq_zero_iff.mp hj0
    · intro hB0
      have hsum0 : ∑ i : Fin n, ∑ j : Fin n, (B i j) ^ 2 = 0 := by simp [hB0]
      rw [hsum0] at hdiff; linarith

/-! ### Section 4.12, Theorem 4.6 (Mean-Squared Forecast Error) -/

/-- ECON Theorem 4.6.
Identical joint distribution of any two `M`-sub-tuples extracted along injections `f, g : Fin M → Fin N`
from an i.i.d. sample `Z : Fin N → Ω → E`. -/
private theorem ch04b_iid_tuple_identDistrib {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {N M : ℕ} [NeZero N]
    {Z : Fin N → Ω → E} (hmeas : ∀ i, Measurable (Z i))
    (hind : iIndepFun Z P) (hid : ∀ i, IdentDistrib (Z i) (Z 0) P P)
    {f g : Fin M → Fin N} (hf : Function.Injective f) (hg : Function.Injective g) :
    IdentDistrib (fun ω r => Z (f r) ω) (fun ω r => Z (g r) ω) P P := by
  have hmf : Measurable (fun ω r => Z (f r) ω) := Measurable.of_eval fun r => hmeas (f r)
  have hmg : Measurable (fun ω r => Z (g r) ω) := Measurable.of_eval fun r => hmeas (g r)
  have hind_pre : ∀ {h : Fin M → Fin N}, Function.Injective h →
      iIndepFun (fun r ω => Z (h r) ω) P := by
    intro h hh
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    classical
    let setsN : Fin N → Set E := fun idx =>
      if hmem : ∃ r ∈ S, h r = idx then sets (Classical.choose hmem) else Set.univ
    have hsetsN_eq : ∀ r ∈ S, setsN (h r) = sets r := by
      intro r hr
      have hex : ∃ r' ∈ S, h r' = h r := ⟨r, hr, rfl⟩
      simp only [setsN, hex, ↓reduceDIte]
      congr 1; exact hh (Classical.choose_spec hex).2
    have hmeasN : ∀ idx ∈ S.image h, MeasurableSet (setsN idx) := by
      intro idx hidx
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hidx
      rw [hsetsN_eq r hr]; exact hsets r hr
    have hkey := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind) (S.image h) hmeasN
    have hinter : (⋂ idx ∈ S.image h, Z idx ⁻¹' setsN idx) = ⋂ r ∈ S, Z (h r) ⁻¹' sets r := by
      ext ω
      simp only [Set.mem_iInter, Finset.mem_image, Set.mem_preimage]
      constructor
      · intro H r hr; rw [← hsetsN_eq r hr]; exact H (h r) ⟨r, hr, rfl⟩
      · rintro H idx ⟨r, hr, rfl⟩; rw [hsetsN_eq r hr]; exact H r hr
    have hprod : (∏ idx ∈ S.image h, P (Z idx ⁻¹' setsN idx)) =
        ∏ r ∈ S, P (Z (h r) ⁻¹' sets r) := by
      rw [Finset.prod_image fun a _ b _ hab => hh hab]
      exact Finset.prod_congr rfl fun r hr => by rw [hsetsN_eq r hr]
    rwa [hinter, hprod] at hkey
  have hind_f : iIndepFun (fun r ω => Z (f r) ω) P := hind_pre hf
  have hind_g : iIndepFun (fun r ω => Z (g r) ω) P := hind_pre hg
  have hmap_f : P.map (fun ω r => Z (f r) ω) = Measure.pi (fun _ : Fin M => P.map (Z 0)) := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun r => (hmeas (f r)).aemeasurable).mp hind_f]
    congr 1; funext r; exact (hid (f r)).map_eq
  have hmap_g : P.map (fun ω r => Z (g r) ω) = Measure.pi (fun _ : Fin M => P.map (Z 0)) := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun r => (hmeas (g r)).aemeasurable).mp hind_g]
    congr 1; funext r; exact (hid (g r)).map_eq
  exact ⟨hmf.aemeasurable, hmg.aemeasurable, hmap_f.trans hmap_g.symm⟩

/-- ECON Theorem 4.6.
Mean-squared forecast error (`MSFE`) in the i.i.d. linear regression model on `n + 1` observations
`Z : Fin (n + 1) → Ω → ℝ × (Fin k → ℝ)` (`1 ≤ n`):
(1) Out-of-sample MSFE decomposition (4.33)-(4.34):
`MSFE_n = ∫ (Y_{n+1} - X_{n+1} ⬝ᵥ β̂_n)² ∂P = σ² + ∫ X_{n+1} ⬝ᵥ (V_{β̂} *ᵥ X_{n+1}) ∂P`,
where `σ² = ∫ e₀² ∂P` and `V_{β̂}` is the conditional second-moment / covariance matrix
`P[(β̂_n - β)(β̂_n - β)ᵀ | σ(X_1, ..., X_n)]`.
(2) Leave-one-out MSPE unbiasedness for `MSFE_{n-1}` (3.46): for every `i : Fin n`,
`∫ (looError X_n Y_n i)² ∂P = MSFE_{n-1}`, and `∫ (n⁻¹ * ∑ i, (looError X_n Y_n i)²) ∂P = MSFE_{n-1}`. -/
theorem theorem_4_6 {Ω : Type*} [m₀ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n k : ℕ} (hn : 1 ≤ n)
    {Z : Fin (n + 1) → Ω → ℝ × (Fin k → ℝ)}
    (hmeas : ∀ r : Fin (n + 1), Measurable (Z r))
    (hind : iIndepFun Z P)
    (hid : ∀ r : Fin (n + 1), IdentDistrib (Z r) (Z 0) P P)
    {β : Fin k → ℝ}
    (he_L2 : MemLp (fun ω => (Z 0 ω).1 - (Z 0 ω).2 ⬝ᵥ β) 2 P)
    (hX_L2 : ∀ j : Fin k, MemLp (fun ω => (Z 0 ω).2 j) 2 P)
    (he_ce : P[fun ω => (Z 0 ω).1 - (Z 0 ω).2 ⬝ᵥ β |
        MeasurableSpace.comap (fun ω => (Z 0 ω).2) inferInstance] =ᵐ[P] 0)
    (hβhat_n_L2 : ∀ j : Fin k,
      MemLp (fun ω =>
        Ch03.olsCoef (Matrix.of fun (i : Fin n) (a : Fin k) => (Z (Fin.castSucc i) ω).2 a)
          (fun i : Fin n => (Z (Fin.castSucc i) ω).1) j) 2 P)
    (hβhat_sub_L2 : ∀ j : Fin k,
      MemLp (fun ω =>
        Ch03.olsCoef
          (Matrix.of fun (r : Fin (n - 1)) (a : Fin k) => (Z ⟨r.1, by omega⟩ ω).2 a)
          (fun r : Fin (n - 1) => (Z ⟨r.1, by omega⟩ ω).1) j) 2 P) :
    let Xn : Ω → Matrix (Fin n) (Fin k) ℝ :=
      fun ω => Matrix.of fun i a => (Z (Fin.castSucc i) ω).2 a
    let Yn : Ω → Fin n → ℝ := fun ω i => (Z (Fin.castSucc i) ω).1
    let βhat_n : Ω → Fin k → ℝ := fun ω => Ch03.olsCoef (Xn ω) (Yn ω)
    let V_βhat : Ω → Matrix (Fin k) (Fin k) ℝ := fun ω =>
      Matrix.of fun a b =>
        P[fun ω' => (βhat_n ω' a - β a) * (βhat_n ω' b - β b) |
          MeasurableSpace.comap (fun ω'' (i : Fin n) (c : Fin k) => (Z (Fin.castSucc i) ω'').2 c)
            inferInstance] ω
    let σ2 : ℝ := ∫ ω, ((Z 0 ω).1 - (Z 0 ω).2 ⬝ᵥ β) ^ 2 ∂P
    let msfe_n : ℝ := ∫ ω, ((Z (Fin.last n) ω).1 - (Z (Fin.last n) ω).2 ⬝ᵥ βhat_n ω) ^ 2 ∂P
    let Xsub : Ω → Matrix (Fin (n - 1)) (Fin k) ℝ :=
      fun ω => Matrix.of fun r a => (Z ⟨r.1, by omega⟩ ω).2 a
    let Ysub : Ω → Fin (n - 1) → ℝ := fun ω r => (Z ⟨r.1, by omega⟩ ω).1
    let msfe_sub : ℝ :=
      ∫ ω, ((Z ⟨n - 1, by omega⟩ ω).1 -
        (Z ⟨n - 1, by omega⟩ ω).2 ⬝ᵥ Ch03.olsCoef (Xsub ω) (Ysub ω)) ^ 2 ∂P
    msfe_n = σ2 + ∫ ω, (Z (Fin.last n) ω).2 ⬝ᵥ (V_βhat ω *ᵥ (Z (Fin.last n) ω).2) ∂P ∧
      (∀ i : Fin n, ∫ ω, (Ch03.looError (Xn ω) (Yn ω) i) ^ 2 ∂P = msfe_sub) ∧
      ∫ ω, (n : ℝ)⁻¹ * (∑ i : Fin n, (Ch03.looError (Xn ω) (Yn ω) i) ^ 2) ∂P = msfe_sub := by
  intro Xn Yn βhat_n V_βhat σ2 msfe_n Xsub Ysub msfe_sub
  -- Orthogonality `∫ e_0 * X_0_j ∂P = 0` from `P[e_0 | σ(X_0)] =ᵐ 0`
  have horth0 : ∀ j : Fin k, ∫ ω, ((Z 0 ω).1 - (Z 0 ω).2 ⬝ᵥ β) * (Z 0 ω).2 j ∂P = 0 := by
    intro j
    let mX0 := MeasurableSpace.comap (fun ω => (Z 0 ω).2) inferInstance
    have hmX0 : mX0 ≤ m₀ := (measurable_snd.comp (hmeas 0)).comap_le
    have hX0j_sm : StronglyMeasurable[mX0] (fun ω => (Z 0 ω).2 j) :=
      ((measurable_pi_apply j).comp
        (@comap_measurable Ω (Fin k → ℝ) inferInstance (fun ω => (Z 0 ω).2))).stronglyMeasurable
    have hprod_int : Integrable (fun ω => (Z 0 ω).2 j * ((Z 0 ω).1 - (Z 0 ω).2 ⬝ᵥ β)) P :=
      (hX_L2 j).integrable_mul he_L2
    have hpull := condExp_mul_of_stronglyMeasurable_left hX0j_sm hprod_int (he_L2.integrable one_le_two)
    have hce0 : P[fun ω => (Z 0 ω).2 j * ((Z 0 ω).1 - (Z 0 ω).2 ⬝ᵥ β) | mX0] =ᵐ[P] 0 := by
      filter_upwards [hpull, he_ce] with ω h1 h2
      change P[((fun ω' => (Z 0 ω').2 j) * fun ω' => (Z 0 ω').1 - (Z 0 ω').2 ⬝ᵥ β) | mX0] ω = 0
      rw [h1, Pi.mul_apply]
      have h2' : P[fun ω' => (Z 0 ω').1 - (Z 0 ω').2 ⬝ᵥ β | mX0] ω = 0 := h2
      rw [h2', mul_zero]
    have hcomm : (fun ω => ((Z 0 ω).1 - (Z 0 ω).2 ⬝ᵥ β) * (Z 0 ω).2 j) =
        fun ω => (Z 0 ω).2 j * ((Z 0 ω).1 - (Z 0 ω).2 ⬝ᵥ β) := by ext ω; ring
    rw [hcomm, ← integral_condExp hmX0, integral_congr_ae hce0]
    simp
  -- Transport `L²` and orthogonality to `Fin.last n` via `IdentDistrib`
  let e_last : Ω → ℝ := fun ω => (Z (Fin.last n) ω).1 - (Z (Fin.last n) ω).2 ⬝ᵥ β
  let X_last : Ω → Fin k → ℝ := fun ω => (Z (Fin.last n) ω).2
  have h_err_fn_meas : Measurable (fun p : ℝ × (Fin k → ℝ) => p.1 - p.2 ⬝ᵥ β) :=
    measurable_fst.sub (Finset.measurable_sum Finset.univ fun j _ =>
      ((measurable_pi_apply j).comp measurable_snd).mul measurable_const)
  have hid_e_last : IdentDistrib e_last (fun ω => (Z 0 ω).1 - (Z 0 ω).2 ⬝ᵥ β) P P :=
    (hid (Fin.last n)).comp h_err_fn_meas
  have he_last_L2 : MemLp e_last 2 P := hid_e_last.symm.memLp_snd he_L2
  have hX_last_L2 : ∀ j : Fin k, MemLp (fun ω => X_last ω j) 2 P := fun j =>
    ((hid (Fin.last n)).comp ((measurable_pi_apply j).comp measurable_snd)).symm.memLp_snd (hX_L2 j)
  have he_last_sq : ∫ ω, (e_last ω) ^ 2 ∂P = σ2 :=
    (hid_e_last.comp (measurable_id.pow_const 2)).integral_eq
  have horth_last : ∀ j : Fin k, ∫ ω, e_last ω * X_last ω j ∂P = 0 := by
    intro j
    have hm : Measurable (fun p : ℝ × (Fin k → ℝ) => (p.1 - p.2 ⬝ᵥ β) * p.2 j) :=
      h_err_fn_meas.mul ((measurable_pi_apply j).comp measurable_snd)
    exact ((hid (Fin.last n)).comp hm).integral_eq.trans (horth0 j)
  -- Independence between `Z (Fin.last n)` and the training sample `(Z (Fin.castSucc i))_{i : Fin n}`
  let S_tr : Finset (Fin (n + 1)) := Finset.univ.image Fin.castSucc
  have hdisj_oos : Disjoint ({Fin.last n} : Finset (Fin (n + 1))) S_tr := by
    rw [Finset.disjoint_singleton_left]
    intro hmem
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
    exact Fin.castSucc_ne_last i hi
  have hind_oos_raw := hind.indepFun_finset {Fin.last n} S_tr hdisj_oos hmeas
  let emb_tr : (S_tr → ℝ × (Fin k → ℝ)) → (Fin n → ℝ × (Fin k → ℝ)) :=
    fun u i => u ⟨Fin.castSucc i, Finset.mem_image_of_mem Fin.castSucc (Finset.mem_univ i)⟩
  have hemb_tr_meas : Measurable emb_tr :=
    Measurable.of_eval fun i =>
      measurable_pi_apply
        (⟨Fin.castSucc i, Finset.mem_image_of_mem Fin.castSucc (Finset.mem_univ i)⟩ : S_tr)
  have hind_oos : IndepFun (Z (Fin.last n)) (fun ω (i : Fin n) => Z (Fin.castSucc i) ω) P :=
    hind_oos_raw.comp
      (measurable_pi_apply
        (⟨Fin.last n, Finset.mem_singleton_self (Fin.last n)⟩ :
          ({Fin.last n} : Finset (Fin (n + 1)))))
      hemb_tr_meas
  -- Measurability of `olsCoef` as a function of a finite sample `(Fin m → ℝ × (Fin k → ℝ))`
  have hols_meas : ∀ (m : ℕ),
      Measurable (fun (w : Fin m → ℝ × (Fin k → ℝ)) =>
        Ch03.olsCoef (Matrix.of fun (i : Fin m) (a : Fin k) => (w i).2 a) (fun i => (w i).1)) := by
    intro m
    let Xw : (Fin m → ℝ × (Fin k → ℝ)) → Matrix (Fin m) (Fin k) ℝ :=
      fun w => Matrix.of fun i a => (w i).2 a
    have hXw_m : ∀ (i : Fin m) (a : Fin k), Measurable (fun w => Xw w i a) :=
      fun i a => (measurable_pi_apply a).comp (measurable_snd.comp (measurable_pi_apply i))
    have hYw_m : ∀ (i : Fin m), Measurable (fun w : Fin m → ℝ × (Fin k → ℝ) => (w i).1) :=
      fun i => measurable_fst.comp (measurable_pi_apply i)
    have hGw_m : ∀ a b : Fin k, Measurable (fun w => ((Xw w)ᵀ * Xw w) a b) := by
      intro a b; simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.measurable_sum Finset.univ fun i _ => (hXw_m i a).mul (hXw_m i b)
    have hdetw_m : Measurable (fun w => ((Xw w)ᵀ * Xw w).det) := by
      simp only [Matrix.det_apply']
      refine Finset.measurable_sum Finset.univ fun σ _ => ?_
      exact Measurable.const_mul (Finset.measurable_prod Finset.univ fun a _ => hGw_m (σ a) a) _
    have hadjw_m : ∀ a b : Fin k, Measurable (fun w => ((Xw w)ᵀ * Xw w).adjugate a b) := by
      intro a b; simp only [Matrix.adjugate_apply, Matrix.det_apply']
      refine Finset.measurable_sum Finset.univ fun σ _ => ?_
      refine Measurable.const_mul (Finset.measurable_prod Finset.univ fun c _ => ?_) _
      by_cases hcb : σ c = b
      · have hup : ∀ w, (((Xw w)ᵀ * Xw w).updateRow b (Pi.single a 1)) (σ c) c =
            (Pi.single a (1 : ℝ) : Fin k → ℝ) c := fun w => by
          rw [hcb, Matrix.updateRow_self]
        simp_rw [hup]; exact measurable_const
      · have hup : ∀ w, (((Xw w)ᵀ * Xw w).updateRow b (Pi.single a 1)) (σ c) c =
            ((Xw w)ᵀ * Xw w) (σ c) c := fun w => congr_fun (Matrix.updateRow_ne hcb) c
        simp_rw [hup]; exact hGw_m (σ c) c
    have hinvw_m : ∀ a b : Fin k, Measurable (fun w => ((Xw w)ᵀ * Xw w)⁻¹ a b) := by
      intro a b
      have hring : ∀ d : ℝ, Ring.inverse d = d⁻¹ := Ring.inverse_eq_inv
      have hexpr : (fun w => ((Xw w)ᵀ * Xw w)⁻¹ a b) =
          fun w => (((Xw w)ᵀ * Xw w).det)⁻¹ * ((Xw w)ᵀ * Xw w).adjugate a b := by
        ext w; simp [Matrix.inv_def, hring]
      rw [hexpr]; exact hdetw_m.inv.mul (hadjw_m a b)
    refine Measurable.of_eval fun a => ?_
    simp only [Ch03.olsCoef, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    refine Finset.measurable_sum Finset.univ fun b _ => (hinvw_m a b).mul ?_
    exact Finset.measurable_sum Finset.univ fun i _ => (hXw_m i b).mul (hYw_m i)
  -- Prove Part 1: `msfe_n = σ2 + ∫ X_last ⬝ᵥ (V_βhat *ᵥ X_last) ∂P`
  have hδ_L2 : ∀ j : Fin k, MemLp (fun ω => βhat_n ω j - β j) 2 P :=
    fun j => (hβhat_n_L2 j).sub (memLp_const (β j))
  have hcross_j : ∀ j : Fin k,
      Integrable (fun ω => (e_last ω * X_last ω j) * (βhat_n ω j - β j)) P ∧
        ∫ ω, (e_last ω * X_last ω j) * (βhat_n ω j - β j) ∂P = 0 := by
    intro j
    let φ1 : ℝ × (Fin k → ℝ) → ℝ := fun p => (p.1 - p.2 ⬝ᵥ β) * p.2 j
    let φ2 : (Fin n → ℝ × (Fin k → ℝ)) → ℝ :=
      fun w => Ch03.olsCoef (Matrix.of fun i a => (w i).2 a) (fun i => (w i).1) j - β j
    have hφ1 : Measurable φ1 := h_err_fn_meas.mul ((measurable_pi_apply j).comp measurable_snd)
    have hφ2 : Measurable φ2 := ((measurable_pi_apply j).comp (hols_meas n)).sub_const (β j)
    have hind_j : IndepFun (fun ω => e_last ω * X_last ω j) (fun ω => βhat_n ω j - β j) P :=
      hind_oos.comp hφ1 hφ2
    have h1_int : Integrable (fun ω => e_last ω * X_last ω j) P :=
      he_last_L2.integrable_mul (hX_last_L2 j)
    have h2_int : Integrable (fun ω => βhat_n ω j - β j) P := (hδ_L2 j).integrable one_le_two
    refine ⟨hind_j.integrable_mul h1_int h2_int, ?_⟩
    rw [hind_j.integral_fun_mul_eq_mul_integral h1_int.aestronglyMeasurable
      h2_int.aestronglyMeasurable, horth_last j, zero_mul]
  have hmXn_le :
      MeasurableSpace.comap (fun ω (i : Fin n) (c : Fin k) => (Z (Fin.castSucc i) ω).2 c)
        inferInstance ≤ m₀ :=
    (Measurable.of_eval fun i => Measurable.of_eval fun a =>
      (measurable_pi_apply a).comp (measurable_snd.comp (hmeas (Fin.castSucc i)))).comap_le
  have hquad_ab : ∀ a b : Fin k,
      Integrable (fun ω => (X_last ω a * X_last ω b) * ((βhat_n ω a - β a) * (βhat_n ω b - β b))) P ∧
      Integrable (fun ω => (X_last ω a * X_last ω b) * V_βhat ω a b) P ∧
      ∫ ω, (X_last ω a * X_last ω b) * ((βhat_n ω a - β a) * (βhat_n ω b - β b)) ∂P =
        ∫ ω, (X_last ω a * X_last ω b) * V_βhat ω a b ∂P := by
    intro a b
    let φX : ℝ × (Fin k → ℝ) → ℝ := fun p => p.2 a * p.2 b
    let φδ : (Fin n → ℝ × (Fin k → ℝ)) → ℝ := fun w =>
      (Ch03.olsCoef (Matrix.of fun i c => (w i).2 c) (fun i => (w i).1) a - β a) *
        (Ch03.olsCoef (Matrix.of fun i c => (w i).2 c) (fun i => (w i).1) b - β b)
    have hφX : Measurable φX :=
      ((measurable_pi_apply a).comp measurable_snd).mul ((measurable_pi_apply b).comp measurable_snd)
    have hφδ : Measurable φδ :=
      (((measurable_pi_apply a).comp (hols_meas n)).sub_const (β a)).mul
        (((measurable_pi_apply b).comp (hols_meas n)).sub_const (β b))
    have hind_δ : IndepFun (fun ω => X_last ω a * X_last ω b)
        (fun ω => (βhat_n ω a - β a) * (βhat_n ω b - β b)) P := hind_oos.comp hφX hφδ
    -- `V_βhat · a b` is `σ(X_1, ..., X_n)`-measurable, hence factors through `(Z (castSucc i))_i`
    have hV_sm : StronglyMeasurable[
        MeasurableSpace.comap (fun ω (i : Fin n) (c : Fin k) => (Z (Fin.castSucc i) ω).2 c)
          inferInstance] (fun ω => V_βhat ω a b) := stronglyMeasurable_condExp
    obtain ⟨v_fn, hv_fn_meas, hv_fn_eq⟩ := hV_sm.measurable.exists_eq_measurable_comp
    let projX : (Fin n → ℝ × (Fin k → ℝ)) → (Fin n → Fin k → ℝ) := fun w i c => (w i).2 c
    have hprojX : Measurable projX :=
      Measurable.of_eval fun i => Measurable.of_eval fun c =>
        (measurable_pi_apply c).comp (measurable_snd.comp (measurable_pi_apply i))
    have hind_V_raw := hind_oos.comp hφX (hv_fn_meas.comp hprojX)
    have hX_comp : φX ∘ Z (Fin.last n) = fun ω => X_last ω a * X_last ω b := rfl
    have hV_comp : (v_fn ∘ projX) ∘ (fun ω (i : Fin n) => Z (Fin.castSucc i) ω) =
        fun ω => V_βhat ω a b := by
      ext ω; exact (congr_fun hv_fn_eq ω).symm
    have hind_V : IndepFun (fun ω => X_last ω a * X_last ω b) (fun ω => V_βhat ω a b) P :=
      hX_comp ▸ hV_comp ▸ hind_V_raw
    have hXX_int : Integrable (fun ω => X_last ω a * X_last ω b) P :=
      (hX_last_L2 a).integrable_mul (hX_last_L2 b)
    have hδδ_int : Integrable (fun ω => (βhat_n ω a - β a) * (βhat_n ω b - β b)) P :=
      (hδ_L2 a).integrable_mul (hδ_L2 b)
    have hV_int : Integrable (fun ω => V_βhat ω a b) P := integrable_condExp
    refine ⟨hind_δ.integrable_mul hXX_int hδδ_int, hind_V.integrable_mul hXX_int hV_int, ?_⟩
    rw [hind_δ.integral_fun_mul_eq_mul_integral hXX_int.aestronglyMeasurable
        hδδ_int.aestronglyMeasurable,
      hind_V.integral_fun_mul_eq_mul_integral hXX_int.aestronglyMeasurable
        hV_int.aestronglyMeasurable]
    congr 1
    exact (integral_condExp hmXn_le).symm
  have hpart1 : msfe_n = σ2 + ∫ ω, (Z (Fin.last n) ω).2 ⬝ᵥ (V_βhat ω *ᵥ (Z (Fin.last n) ω).2) ∂P := by
    have hdecomp : ∀ ω : Ω,
        ((Z (Fin.last n) ω).1 - (Z (Fin.last n) ω).2 ⬝ᵥ βhat_n ω) ^ 2 =
          ((e_last ω) ^ 2 -
            2 * ∑ j : Fin k, (e_last ω * X_last ω j) * (βhat_n ω j - β j)) +
            ∑ p : Fin k × Fin k,
              (X_last ω p.1 * X_last ω p.2) *
                ((βhat_n ω p.1 - β p.1) * (βhat_n ω p.2 - β p.2)) := by
      intro ω
      have hlin : (Z (Fin.last n) ω).1 - (Z (Fin.last n) ω).2 ⬝ᵥ βhat_n ω =
          e_last ω - ∑ j : Fin k, X_last ω j * (βhat_n ω j - β j) := by
        dsimp [e_last, X_last, dotProduct]
        rw [sub_sub, ← Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hlin, sub_sq]
      congr 1
      · congr 1; rw [mul_assoc, Finset.mul_sum]
        refine congr_arg (2 * ·) (Finset.sum_congr rfl fun j _ => by ring)
      · rw [sq,
          Fintype.sum_prod_type (f := fun p : Fin k × Fin k =>
            (X_last ω p.1 * X_last ω p.2) *
              ((βhat_n ω p.1 - β p.1) * (βhat_n ω p.2 - β p.2))),
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
    dsimp [msfe_n]
    simp_rw [hdecomp]
    let f_e2 : Ω → ℝ := fun ω => (e_last ω) ^ 2
    let f_cr : Ω → ℝ := fun ω => 2 * ∑ j : Fin k, (e_last ω * X_last ω j) * (βhat_n ω j - β j)
    let f_qd : Ω → ℝ := fun ω =>
      ∑ p : Fin k × Fin k,
        (X_last ω p.1 * X_last ω p.2) * ((βhat_n ω p.1 - β p.1) * (βhat_n ω p.2 - β p.2))
    have hcross_sum_int : Integrable
        (fun ω => ∑ j : Fin k, (e_last ω * X_last ω j) * (βhat_n ω j - β j)) P :=
      integrable_finsetSum Finset.univ fun j _ => (hcross_j j).1
    have hf_e2_int : Integrable f_e2 P := he_last_L2.integrable_sq
    have hf_cr_int : Integrable f_cr P := hcross_sum_int.const_mul 2
    have hf_qd_int : Integrable f_qd P :=
      integrable_finsetSum Finset.univ fun p _ => (hquad_ab p.1 p.2).1
    change ∫ ω, (f_e2 - f_cr) ω + f_qd ω ∂P = _
    rw [integral_add (hf_e2_int.sub hf_cr_int) hf_qd_int]
    change (∫ ω, f_e2 ω - f_cr ω ∂P) + ∫ ω, f_qd ω ∂P = _
    rw [integral_sub hf_e2_int hf_cr_int]
    dsimp only [f_e2, f_cr, f_qd]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ => (hcross_j j).1,
      integral_finsetSum Finset.univ fun p _ => (hquad_ab p.1 p.2).1]
    simp_rw [(hcross_j _).2, (hquad_ab _ _).2.2]
    rw [Finset.sum_const_zero, mul_zero, sub_zero, he_last_sq]
    congr 1
    rw [← integral_finsetSum Finset.univ fun p _ => (hquad_ab p.1 p.2).2.1]
    congr 1; ext ω
    rw [Fintype.sum_prod_type]
    simp only [X_last, dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  -- Prove Parts 2 & 3: `∫ (looError Xn Yn i)^2 ∂P = msfe_sub` via `ch04b_iid_tuple_identDistrib`
  have hloo_each : ∀ i : Fin n,
      Integrable (fun ω => (Ch03.looError (Xn ω) (Yn ω) i) ^ 2) P ∧
        ∫ ω, (Ch03.looError (Xn ω) (Yn ω) i) ^ 2 ∂P = msfe_sub := by
    rcases n with _ | m
    · omega
    intro i
    -- Injection `f_i : Fin (m + 1) → Fin (m + 2)` sending `castSucc r ↦ castSucc (i.succAbove r)`
    -- and `last m ↦ castSucc i`, and `g_0 : Fin (m + 1) → Fin (m + 2)` sending `s ↦ castSucc s`.
    let f_i : Fin (m + 1) → Fin (m + 2) :=
      Fin.lastCases (Fin.castSucc i) (fun r => Fin.castSucc (i.succAbove r))
    let g_0 : Fin (m + 1) → Fin (m + 2) := Fin.castSucc
    have hf_inj : Function.Injective f_i := by
      intro a b
      refine Fin.lastCases ?_ (fun ra => ?_) a <;>
        refine Fin.lastCases ?_ (fun rb => ?_) b <;> intro hab
      · rfl
      · exfalso
        simp only [f_i, Fin.lastCases_last, Fin.lastCases_castSucc] at hab
        exact (Fin.succAbove_ne i rb) (Fin.castSucc_injective _ hab).symm
      · exfalso
        simp only [f_i, Fin.lastCases_last, Fin.lastCases_castSucc] at hab
        exact (Fin.succAbove_ne i ra) (Fin.castSucc_injective _ hab)
      · simp only [f_i, Fin.lastCases_castSucc] at hab
        exact congr_arg Fin.castSucc
          (Fin.succAbove_right_injective (Fin.castSucc_injective _ hab))
    have hg_inj : Function.Injective g_0 := Fin.castSucc_injective (m + 1)
    have hid_fg := ch04b_iid_tuple_identDistrib hmeas hind hid hf_inj hg_inj
    let sqErrFn : (Fin (m + 1) → ℝ × (Fin k → ℝ)) → ℝ := fun w =>
      ((w (Fin.last m)).1 -
        (w (Fin.last m)).2 ⬝ᵥ
          Ch03.olsCoef (Matrix.of fun (r : Fin m) (a : Fin k) => (w (Fin.castSucc r)).2 a)
            (fun r : Fin m => (w (Fin.castSucc r)).1)) ^ 2
    have hsqErr_meas : Measurable sqErrFn := by
      let sub_w : (Fin (m + 1) → ℝ × (Fin k → ℝ)) → (Fin m → ℝ × (Fin k → ℝ)) :=
        fun w r => w (Fin.castSucc r)
      have hsub_m : Measurable sub_w :=
        Measurable.of_eval fun r => measurable_pi_apply (Fin.castSucc r)
      have hcoef_m : Measurable (fun w : Fin (m + 1) → ℝ × (Fin k → ℝ) => Ch03.olsCoef
          (Matrix.of fun (r : Fin m) (a : Fin k) => (w (Fin.castSucc r)).2 a)
          (fun r : Fin m => (w (Fin.castSucc r)).1)) := (hols_meas m).comp hsub_m
      have hdot_m : Measurable (fun w : Fin (m + 1) → ℝ × (Fin k → ℝ) =>
          (w (Fin.last m)).2 ⬝ᵥ
            Ch03.olsCoef (Matrix.of fun (r : Fin m) (a : Fin k) => (w (Fin.castSucc r)).2 a)
              (fun r : Fin m => (w (Fin.castSucc r)).1)) :=
        Finset.measurable_sum Finset.univ fun j _ =>
          ((measurable_pi_apply j).comp (measurable_snd.comp (measurable_pi_apply (Fin.last m)))).mul
            ((measurable_pi_apply j).comp hcoef_m)
      exact ((measurable_fst.comp (measurable_pi_apply (Fin.last m))).sub hdot_m).pow_const 2
    -- Pointwise identity `sqErrFn (fun s => Z (f_i s) ω) = (looError (Xn ω) (Yn ω) i) ^ 2`
    have hf_eq : (fun ω => sqErrFn (fun s => Z (f_i s) ω)) =
        fun ω => (Ch03.looError (Xn ω) (Yn ω) i) ^ 2 := by
      ext ω
      dsimp only [sqErrFn, f_i]
      rw [Fin.lastCases_last]
      simp only [Fin.lastCases_castSucc]
      dsimp only [Ch03.looError, Ch03.looCoef, Ch03.olsCoef]
      congr 2; congr 1
      have hgram : (Matrix.of fun (r : Fin m) (a : Fin k) => (Z (Fin.castSucc (i.succAbove r)) ω).2 a)ᵀ *
          (Matrix.of fun (r : Fin m) (a : Fin k) => (Z (Fin.castSucc (i.succAbove r)) ω).2 a) =
          (Xn ω)ᵀ * Xn ω - Matrix.vecMulVec (Xn ω i) (Xn ω i) := by
        ext a b
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply,
          Matrix.vecMulVec_apply, Matrix.of_apply, Xn]
        rw [Fin.sum_univ_succAbove (fun s : Fin (m + 1) =>
          (Z (Fin.castSucc s) ω).2 a * (Z (Fin.castSucc s) ω).2 b) i]
        ring
      have hrhs : (Matrix.of fun (r : Fin m) (a : Fin k) => (Z (Fin.castSucc (i.succAbove r)) ω).2 a)ᵀ *ᵥ
          (fun r : Fin m => (Z (Fin.castSucc (i.succAbove r)) ω).1) =
          (Xn ω)ᵀ *ᵥ Yn ω - Yn ω i • Xn ω i := by
        ext a
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
          Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Xn, Yn]
        rw [Fin.sum_univ_succAbove (fun s : Fin (m + 1) =>
          (Z (Fin.castSucc s) ω).2 a * (Z (Fin.castSucc s) ω).1) i]
        ring
      rw [hgram, hrhs]
    have hg_eq : (fun ω => sqErrFn (fun s => Z (g_0 s) ω)) =
        fun ω => ((Z ⟨m, by omega⟩ ω).1 -
          (Z ⟨m, by omega⟩ ω).2 ⬝ᵥ Ch03.olsCoef (Xsub ω) (Ysub ω)) ^ 2 := by
      ext ω
      dsimp only [sqErrFn, g_0]
      have hX_eq :
          (Matrix.of fun (r : Fin m) (a : Fin k) => (Z (Fin.castSucc (Fin.castSucc r)) ω).2 a) =
            Xsub ω := by ext r a; rfl
      have hY_eq :
          (fun r : Fin m => (Z (Fin.castSucc (Fin.castSucc r)) ω).1) = Ysub ω := by ext r; rfl
      have hZ_last : Z (Fin.castSucc (Fin.last m)) ω = Z ⟨m, by omega⟩ ω := rfl
      rw [hX_eq, hY_eq, hZ_last]
    -- Show `sqErrFn (Z ∘ g_0)` is integrable under `P` using `hβhat_sub_L2` and independence!
    have hg_int : Integrable (fun ω => sqErrFn (fun s => Z (g_0 s) ω)) P := by
      rw [hg_eq]
      let e_m : Ω → ℝ := fun ω => (Z ⟨m, by omega⟩ ω).1 - (Z ⟨m, by omega⟩ ω).2 ⬝ᵥ β
      let X_m : Ω → Fin k → ℝ := fun ω => (Z ⟨m, by omega⟩ ω).2
      have hid_m := hid ⟨m, by omega⟩
      have he_m_L2 : MemLp e_m 2 P := (hid_m.comp h_err_fn_meas).symm.memLp_snd he_L2
      have hX_m_L2 : ∀ j : Fin k, MemLp (fun ω => X_m ω j) 2 P := fun j =>
        (hid_m.comp ((measurable_pi_apply j).comp measurable_snd)).symm.memLp_snd (hX_L2 j)
      -- Independence of `Z idx_m` from `(Z (idx_sub r))_{r : Fin m}`
      let idx_m : Fin (m + 2) := ⟨m, by omega⟩
      let idx_sub : Fin m → Fin (m + 2) := fun r => ⟨r.1, by omega⟩
      let S_m : Finset (Fin (m + 2)) := Finset.univ.image idx_sub
      have hdisj_m : Disjoint ({idx_m} : Finset (Fin (m + 2))) S_m := by
        rw [Finset.disjoint_singleton_left]
        intro hmem; obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hmem
        have hval := congr_arg Fin.val hr; dsimp [idx_sub, idx_m] at hval; omega
      have hind_m_raw := hind.indepFun_finset {idx_m} S_m hdisj_m hmeas
      let emb_m : (S_m → ℝ × (Fin k → ℝ)) → (Fin m → ℝ × (Fin k → ℝ)) :=
        fun u r => u ⟨idx_sub r, Finset.mem_image_of_mem idx_sub (Finset.mem_univ r)⟩
      have hemb_m_meas : Measurable emb_m :=
        Measurable.of_eval fun r =>
          measurable_pi_apply (⟨idx_sub r, Finset.mem_image_of_mem idx_sub (Finset.mem_univ r)⟩ : S_m)
      have hind_m : IndepFun (Z idx_m) (fun ω (r : Fin m) => Z (idx_sub r) ω) P :=
        hind_m_raw.comp
          (measurable_pi_apply (⟨idx_m, Finset.mem_singleton_self idx_m⟩ :
            ({idx_m} : Finset (Fin (m + 2)))))
          hemb_m_meas
      -- `X_m j * (olsCoef Xsub Ysub j - β j)` is in `L²` by independence of `X_m j` and `olsCoef - β`!
      have hdot_L2 : MemLp (fun ω =>
          X_m ω ⬝ᵥ (Ch03.olsCoef (Xsub ω) (Ysub ω) - β)) 2 P := by
        have hsum_eq : (fun ω => X_m ω ⬝ᵥ (Ch03.olsCoef (Xsub ω) (Ysub ω) - β)) =
            fun ω => ∑ j : Fin k, X_m ω j * (Ch03.olsCoef (Xsub ω) (Ysub ω) j - β j) := by
          ext ω; simp [dotProduct]
        rw [hsum_eq]
        refine memLp_finsetSum Finset.univ fun j _ => ?_
        have hind_xj : IndepFun (fun ω => (X_m ω j) ^ 2)
            (fun ω => (Ch03.olsCoef (Xsub ω) (Ysub ω) j - β j) ^ 2) P :=
          hind_m.comp (((measurable_pi_apply j).comp measurable_snd).pow_const 2)
            ((((measurable_pi_apply j).comp (hols_meas m)).sub_const (β j)).pow_const 2)
        have hsq_int : Integrable (fun ω =>
            (X_m ω j * (Ch03.olsCoef (Xsub ω) (Ysub ω) j - β j)) ^ 2) P := by
          have hmul_sq : (fun ω => (X_m ω j * (Ch03.olsCoef (Xsub ω) (Ysub ω) j - β j)) ^ 2) =
              fun ω => (X_m ω j) ^ 2 * (Ch03.olsCoef (Xsub ω) (Ysub ω) j - β j) ^ 2 := by
            ext ω; ring
          rw [hmul_sq]
          exact hind_xj.integrable_mul (hX_m_L2 j).integrable_sq
            ((hβhat_sub_L2 j).sub (memLp_const (β j))).integrable_sq
        exact (memLp_two_iff_integrable_sq
          ((hX_m_L2 j).aestronglyMeasurable.mul
            ((hβhat_sub_L2 j).sub (memLp_const (β j))).aestronglyMeasurable)).mpr hsq_int
      have hdiff_eq : (fun ω =>
          ((Z ⟨m, by omega⟩ ω).1 - (Z ⟨m, by omega⟩ ω).2 ⬝ᵥ Ch03.olsCoef (Xsub ω) (Ysub ω)) ^ 2) =
          fun ω => (e_m ω - X_m ω ⬝ᵥ (Ch03.olsCoef (Xsub ω) (Ysub ω) - β)) ^ 2 := by
        ext ω; dsimp [e_m, X_m]; simp only [dotProduct_sub]; ring
      rw [hdiff_eq]
      exact (he_m_L2.sub hdot_L2).integrable_sq
    have hid_sq := hid_fg.comp hsqErr_meas
    have hf_int : Integrable (fun ω => (Ch03.looError (Xn ω) (Yn ω) i) ^ 2) P := by
      rw [← hf_eq]; exact hid_sq.symm.integrable_snd hg_int
    have hf_val : ∫ ω, (Ch03.looError (Xn ω) (Yn ω) i) ^ 2 ∂P = msfe_sub := by
      rw [← hf_eq]
      refine hid_sq.integral_eq.trans ?_
      change ∫ ω, sqErrFn (fun s => Z (g_0 s) ω) ∂P = msfe_sub
      rw [hg_eq]; rfl
    exact ⟨hf_int, hf_val⟩
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  refine ⟨hpart1, fun i => (hloo_each i).2, ?_⟩
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ => (hloo_each i).1]
  simp_rw [(hloo_each _).2]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    inv_mul_cancel_left₀ hn_ne]

/-! ### Sections 4.13-4.15 (Covariance Matrix Estimators and Standard Errors) -/

/-- ECON Result (4.13 unbiasedness of homoskedastic covariance matrix estimator).
Under `k < n`, `X.rank = k`, and homoskedastic errors `cov(y) = σ² I_n`, the classical OLS
covariance matrix estimator `V̂⁰ = s² • (Xᵀ * X)⁻¹` (4.35) satisfies
`∫ (s² * (Xᵀ * X)⁻¹_{ab}) ∂Q = σ² * (Xᵀ * X)⁻¹_{ab} = cov(olsCoef X · a, olsCoef X · b)`. -/
theorem result_4_13_unbiasedness_homoskedastic_covariance_matrix {n k : ℕ} (hkn : k < n)
    {X : Matrix (Fin n) (Fin k) ℝ} (hX : X.rank = k)
    {Q : Measure (Fin n → ℝ)} [IsProbabilityMeasure Q]
    (hL2 : ∀ i : Fin n, MemLp (fun y => y i) 2 Q)
    {β : Fin k → ℝ} (hmean : ∀ i : Fin n, ∫ y, y i ∂Q = (X *ᵥ β) i)
    {σ2 : ℝ}
    (hcov : ∀ i j : Fin n,
      covariance (fun y => y i) (fun y => y j) Q = (σ2 • (1 : Matrix (Fin n) (Fin n) ℝ)) i j)
    (a b : Fin k) :
    ∫ y, ch04b_s2 X y * (Xᵀ * X)⁻¹ a b ∂Q = σ2 * (Xᵀ * X)⁻¹ a b ∧
      covariance (fun y => Ch03.olsCoef X y a) (fun y => Ch03.olsCoef X y b) Q =
        σ2 * (Xᵀ * X)⁻¹ a b := by
  have hs2 := (result_4_11_unbiasedness_bias_corrected_variance.{0} hkn).1 hX hL2 hmean hcov
  have h1 : ∫ y, ch04b_s2 X y * (Xᵀ * X)⁻¹ a b ∂Q = σ2 * (Xᵀ * X)⁻¹ a b := by
    rw [integral_mul_const, hs2]
  refine ⟨h1, ?_⟩
  have hXpd : (Xᵀ * X).PosDef := ch04b_posDef_of_rank (by simpa using hX)
  have hudet : IsUnit (Xᵀ * X).det := (Matrix.isUnit_iff_isUnit_det _).mp hXpd.isUnit
  let A : Matrix (Fin k) (Fin n) ℝ := (Xᵀ * X)⁻¹ * Xᵀ
  have hcoef : ∀ y : Fin n → ℝ, Ch03.olsCoef X y = A *ᵥ y :=
    fun y => by simp [Ch03.olsCoef, A, Matrix.mulVec_mulVec]
  simp_rw [hcoef]
  rw [(ch04b_covariance_mulVec hL2 hcov A A a b).2]
  have hADA : A * (σ2 • (1 : Matrix (Fin n) (Fin n) ℝ)) * Aᵀ = σ2 • (Xᵀ * X)⁻¹ := by
    dsimp [A]
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, ch04b_gram_inv_transpose X,
      Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    congr 1
    calc (Xᵀ * X)⁻¹ * Xᵀ * (X * (Xᵀ * X)⁻¹)
      _ = (Xᵀ * X)⁻¹ * (Xᵀ * X) * (Xᵀ * X)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 1 * (Xᵀ * X)⁻¹ := by rw [Matrix.nonsing_inv_mul _ hudet]
      _ = (Xᵀ * X)⁻¹ := Matrix.one_mul _
  rw [hADA, Matrix.smul_apply, smul_eq_mul]

/-- ECON Result (4.14 ideal covariance matrix estimator).
Under `X.rank = k` and heteroskedastic uncorrelated errors `cov(y) = diagonal σ2_vec`, the
infeasible ideal covariance estimator
`V̂_ideal(y) = (Xᵀ * X)⁻¹ * (∑ i, (y_i - (X *ᵥ β)_i)² • vecMulVec (X i) (X i)) * (Xᵀ * X)⁻¹`
is unbiased for `V = (Xᵀ * X)⁻¹ * (Xᵀ * diagonal σ2_vec * X) * (Xᵀ * X)⁻¹`, which equals the
exact OLS covariance matrix `cov(olsCoef X · a, olsCoef X · b)`. -/
theorem result_4_14_ideal_covariance_matrix_estimator {n k : ℕ}
    {X : Matrix (Fin n) (Fin k) ℝ} (_hX : X.rank = k)
    {Q : Measure (Fin n → ℝ)} [IsProbabilityMeasure Q]
    (hL2 : ∀ i : Fin n, MemLp (fun y => y i) 2 Q)
    {β : Fin k → ℝ} (hmean : ∀ i : Fin n, ∫ y, y i ∂Q = (X *ᵥ β) i)
    {σ2_vec : Fin n → ℝ}
    (hcov : ∀ i j : Fin n,
      covariance (fun y => y i) (fun y => y j) Q = Matrix.diagonal σ2_vec i j)
    (a b : Fin k) :
    let V : Matrix (Fin k) (Fin k) ℝ :=
      (Xᵀ * X)⁻¹ * (Xᵀ * Matrix.diagonal σ2_vec * X) * (Xᵀ * X)⁻¹
    ∫ y,
        ((Xᵀ * X)⁻¹ *
          (∑ i : Fin n, ((y i - (X *ᵥ β) i) ^ 2) • Matrix.vecMulVec (X i) (X i)) *
          (Xᵀ * X)⁻¹) a b ∂Q = V a b ∧
      covariance (fun y => Ch03.olsCoef X y a) (fun y => Ch03.olsCoef X y b) Q = V a b := by
  intro V
  have he_L2 : ∀ i : Fin n, MemLp (fun y : Fin n → ℝ => y i - (X *ᵥ β) i) 2 Q :=
    fun i => (hL2 i).sub (memLp_const _)
  have he_sq : ∀ i : Fin n, ∫ y, (y i - (X *ᵥ β) i) ^ 2 ∂Q = σ2_vec i := by
    intro i
    have hm0 : ∫ y : Fin n → ℝ, (y i - (X *ᵥ β) i) ∂Q = 0 := by
      rw [integral_sub ((hL2 i).integrable one_le_two) (integrable_const _), hmean i,
        integral_const, probReal_univ, one_smul, sub_self]
    rw [ch04b_integral_sq_of_mean_zero (he_L2 i) hm0,
      variance_sub_const (hL2 i).aestronglyMeasurable _,
      ← covariance_self (hL2 i).aemeasurable, hcov i i, Matrix.diagonal_apply_eq]
  have hsum_eq : ∀ y : Fin n → ℝ,
      ((Xᵀ * X)⁻¹ *
        (∑ i : Fin n, ((y i - (X *ᵥ β) i) ^ 2) • Matrix.vecMulVec (X i) (X i)) *
        (Xᵀ * X)⁻¹) a b =
      ∑ i : Fin n, ((y i - (X *ᵥ β) i) ^ 2) *
        ((Xᵀ * X)⁻¹ * Matrix.vecMulVec (X i) (X i) * (Xᵀ * X)⁻¹) a b := by
    intro y
    rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
  have hmid_eq : (∑ i : Fin n, σ2_vec i • Matrix.vecMulVec (X i) (X i)) =
      Xᵀ * Matrix.diagonal σ2_vec * X := by
    ext r s
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
      Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp [Matrix.diagonal_apply_eq]; ring
    · intro x _ hxi; rw [Matrix.diagonal_apply_ne _ hxi, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  refine ⟨?_, ?_⟩
  · simp_rw [hsum_eq]
    rw [integral_finsetSum Finset.univ fun i _ => (he_L2 i).integrable_sq.mul_const _]
    have hterm : ∀ i : Fin n,
        ∫ y, ((y i - (X *ᵥ β) i) ^ 2) *
          ((Xᵀ * X)⁻¹ * Matrix.vecMulVec (X i) (X i) * (Xᵀ * X)⁻¹) a b ∂Q =
        ((Xᵀ * X)⁻¹ * (σ2_vec i • Matrix.vecMulVec (X i) (X i)) * (Xᵀ * X)⁻¹) a b := by
      intro i
      rw [integral_mul_const, he_sq i, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
        smul_eq_mul]
    simp_rw [hterm]
    rw [← Matrix.sum_apply, ← Matrix.sum_mul, ← Matrix.mul_sum, hmid_eq]
  · let A : Matrix (Fin k) (Fin n) ℝ := (Xᵀ * X)⁻¹ * Xᵀ
    have hcoef : ∀ y : Fin n → ℝ, Ch03.olsCoef X y = A *ᵥ y :=
      fun y => by simp [Ch03.olsCoef, A, Matrix.mulVec_mulVec]
    simp_rw [hcoef]
    rw [(ch04b_covariance_mulVec hL2 hcov A A a b).2]
    dsimp [A, V]
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, ch04b_gram_inv_transpose X]
    simp only [Matrix.mul_assoc]

/-- ECON Result (4.14 ordering of robust covariance estimators).
Under `X.rank = k` and `∀ i, lev X i < 1`, the robust covariance matrix estimators satisfy the
deterministic weak Loewner ordering `ch04b_hc0 X y ≤ ch04b_hc2 X y ∧ ch04b_hc2 X y ≤ ch04b_hc3 X y`
(4.40) for every outcome vector `y : Fin n → ℝ`. -/
theorem result_4_14_ordering_robust_covariance_estimators {n k : ℕ}
    {X : Matrix (Fin n) (Fin k) ℝ} (hX : X.rank = k)
    (hlev : ∀ i : Fin n, Ch03.lev X i < 1) (y : Fin n → ℝ) :
    ch04b_hc0 X y ≤ ch04b_hc2 X y ∧ ch04b_hc2 X y ≤ ch04b_hc3 X y := by
  have hXpd : (Xᵀ * X).PosDef := ch04b_posDef_of_rank (by simpa using hX)
  have h1le : ∀ i : Fin n, 1 ≤ (1 - Ch03.lev X i)⁻¹ := by
    intro i
    have h0 : 0 ≤ Ch03.lev X i := ((Ch03.theorem_3_6 hXpd).1 i).1
    have hpos : 0 < 1 - Ch03.lev X i := sub_pos.mpr (hlev i)
    exact one_le_inv₀ hpos |>.mpr (by linarith)
  refine ⟨?_, ?_⟩
  · exact ch04b_sandwich_weighted_mono X fun i =>
      le_mul_of_one_le_left (sq_nonneg _) (h1le i)
  · refine ch04b_sandwich_weighted_mono X fun i => ?_
    have hge1 := h1le i
    have hinv_nn : 0 ≤ (1 - Ch03.lev X i)⁻¹ := by linarith
    have hinv_le : (1 - Ch03.lev X i)⁻¹ ≤ (1 - Ch03.lev X i)⁻¹ ^ 2 := by
      rw [sq]; exact le_mul_of_one_le_left hinv_nn hge1
    exact mul_le_mul_of_nonneg_right hinv_le (sq_nonneg _)

/-- ECON Result (4.14 downward bias of HC0).
Under `X.rank = k`, homoskedasticity `cov(y) = σ² I_n`, and `0 < σ²`, the conditional expectation
of `HC0` equals `σ² • (Xᵀ * X)⁻¹ - σ² • ((Xᵀ * X)⁻¹ * (∑ i, lev X i • X_i X_iᵀ) * (Xᵀ * X)⁻¹)`,
and the downward-bias matrix `σ² • (Xᵀ * X)⁻¹ - E[HC0]` is strictly positive definite (`PosDef`). -/
theorem result_4_14_downward_bias_hc0 {n k : ℕ}
    {X : Matrix (Fin n) (Fin k) ℝ} (hX : X.rank = k)
    {Q : Measure (Fin n → ℝ)} [IsProbabilityMeasure Q]
    (hL2 : ∀ i : Fin n, MemLp (fun y => y i) 2 Q)
    {β : Fin k → ℝ} (hmean : ∀ i : Fin n, ∫ y, y i ∂Q = (X *ᵥ β) i)
    {σ2 : ℝ} (hσ2 : 0 < σ2)
    (hcov : ∀ i j : Fin n,
      covariance (fun y => y i) (fun y => y j) Q = (σ2 • (1 : Matrix (Fin n) (Fin n) ℝ)) i j) :
    let E_hc0 : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun a b => ∫ y, ch04b_hc0 X y a b ∂Q
    let V : Matrix (Fin k) (Fin k) ℝ := σ2 • (Xᵀ * X)⁻¹
    let B : Matrix (Fin k) (Fin k) ℝ :=
      σ2 • ((Xᵀ * X)⁻¹ * (∑ i : Fin n, Ch03.lev X i • Matrix.vecMulVec (X i) (X i)) * (Xᵀ * X)⁻¹)
    E_hc0 = V - B ∧ (V - E_hc0).PosDef := by
  intro E_hc0 V B
  have hXpd : (Xᵀ * X).PosDef := ch04b_posDef_of_rank (by simpa using hX)
  have hudet : IsUnit (Xᵀ * X).det := (Matrix.isUnit_iff_isUnit_det _).mp hXpd.isUnit
  obtain ⟨_, _, hhomo⟩ := result_4_10_conditional_moments_residuals hX hL2 hmean hcov
  obtain ⟨_, hvar_res⟩ := hhomo σ2 rfl
  have hL2_res : ∀ i : Fin n, MemLp (fun y => Ch03.olsResid X y i) 2 Q :=
    fun i => ch04b_memLp_olsResid X hL2 i
  have heq : E_hc0 = V - B := by
    ext a b
    dsimp [E_hc0]
    have hsum_y : ∀ y : Fin n → ℝ,
        ch04b_hc0 X y a b =
          ∑ i : Fin n, (Ch03.olsResid X y i) ^ 2 *
            ((Xᵀ * X)⁻¹ * Matrix.vecMulVec (X i) (X i) * (Xᵀ * X)⁻¹) a b := by
      intro y; unfold ch04b_hc0
      rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    simp_rw [hsum_y]
    rw [integral_finsetSum Finset.univ fun i _ => (hL2_res i).integrable_sq.mul_const _]
    have hterm : ∀ i : Fin n,
        ∫ y, (Ch03.olsResid X y i) ^ 2 *
          ((Xᵀ * X)⁻¹ * Matrix.vecMulVec (X i) (X i) * (Xᵀ * X)⁻¹) a b ∂Q =
        σ2 * ((Xᵀ * X)⁻¹ * Matrix.vecMulVec (X i) (X i) * (Xᵀ * X)⁻¹) a b -
          σ2 * (Ch03.lev X i * ((Xᵀ * X)⁻¹ * Matrix.vecMulVec (X i) (X i) * (Xᵀ * X)⁻¹) a b) := by
      intro i; rw [integral_mul_const, (hvar_res i).2]; ring
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hsum1 : (∑ i : Fin n, ((Xᵀ * X)⁻¹ * Matrix.vecMulVec (X i) (X i) * (Xᵀ * X)⁻¹) a b) =
        (Xᵀ * X)⁻¹ a b := by
      rw [← Matrix.sum_apply, ← Matrix.sum_mul, ← Matrix.mul_sum,
        ← Ch03.transpose_mul_self_eq_sum_vecMulVec X, Matrix.nonsing_inv_mul _ hudet,
        Matrix.one_mul]
    have hsum2 : (∑ i : Fin n,
        Ch03.lev X i * ((Xᵀ * X)⁻¹ * Matrix.vecMulVec (X i) (X i) * (Xᵀ * X)⁻¹) a b) =
        ((Xᵀ * X)⁻¹ * (∑ i : Fin n, Ch03.lev X i • Matrix.vecMulVec (X i) (X i)) *
          (Xᵀ * X)⁻¹) a b := by
      rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    rw [hsum1, hsum2]; simp [V, B]
  refine ⟨heq, ?_⟩
  rw [heq, sub_sub_cancel]
  -- Prove `B.PosDef`
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv => ?_⟩
  · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    have hsum_symm : (∑ i : Fin n, (Ch03.lev X i • Matrix.vecMulVec (X i) (X i)))ᵀ =
        ∑ i : Fin n, Ch03.lev X i • Matrix.vecMulVec (X i) (X i) := by
      rw [Matrix.transpose_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ext r s; simp [Matrix.vecMulVec_apply, mul_comm]
    have hcore_symm :
        ((Xᵀ * X)⁻¹ * (∑ i : Fin n, Ch03.lev X i • Matrix.vecMulVec (X i) (X i)) *
          (Xᵀ * X)⁻¹)ᵀ =
        (Xᵀ * X)⁻¹ * (∑ i : Fin n, Ch03.lev X i • Matrix.vecMulVec (X i) (X i)) *
          (Xᵀ * X)⁻¹ := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, ch04b_gram_inv_transpose X,
        hsum_symm, Matrix.mul_assoc]
    ext r s; dsimp [B]
    have hrs := congr_fun (congr_fun hcore_symm r) s
    simp only [Matrix.transpose_apply] at hrs ⊢
    rw [hrs]
  · rw [star_trivial]
    set u : Fin k → ℝ := (Xᵀ * X)⁻¹ *ᵥ v
    have hu_ne : u ≠ 0 := by
      intro hu0
      have hv_eq : (Xᵀ * X) *ᵥ u = v := by
        dsimp [u]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hudet, Matrix.one_mulVec]
      rw [hu0, Matrix.mulVec_zero] at hv_eq
      exact hv hv_eq.symm
    have hinj : Function.Injective X.mulVec := (Ch03.posDef_transpose_mul_self_iff X).mp hXpd
    have hXu_ne : X *ᵥ u ≠ 0 := fun h0 => hu_ne (hinj (by rw [h0, Matrix.mulVec_zero]))
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, X i₀ ⬝ᵥ u ≠ 0 := by
      by_contra hall; push Not at hall
      exact hXu_ne (funext fun i => hall i)
    have hXi₀_ne : X i₀ ≠ 0 := fun h0 => hi₀ (by rw [h0, zero_dotProduct])
    have hinv_pd : (Xᵀ * X)⁻¹.PosDef := hXpd.inv
    have hlev_pos : 0 < Ch03.lev X i₀ := by
      rw [Ch03.lev_eq_quadForm]
      simpa only [star_trivial] using hinv_pd.dotProduct_mulVec_pos hXi₀_ne
    have hquad_B : v ⬝ᵥ (B *ᵥ v) = σ2 * ∑ i : Fin n, Ch03.lev X i * (X i ⬝ᵥ u) ^ 2 := by
      dsimp [B]
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      congr 1
      have hmid : ((Xᵀ * X)⁻¹ * (∑ i : Fin n, Ch03.lev X i • Matrix.vecMulVec (X i) (X i)) *
          (Xᵀ * X)⁻¹) *ᵥ v =
          (Xᵀ * X)⁻¹ *ᵥ ((∑ i : Fin n, Ch03.lev X i • Matrix.vecMulVec (X i) (X i)) *ᵥ u) := by
        dsimp [u]; rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      rw [hmid, Matrix.dotProduct_mulVec,
        show v ᵥ* (Xᵀ * X)⁻¹ = ((Xᵀ * X)⁻¹)ᵀ *ᵥ v from (Matrix.mulVec_transpose _ v).symm,
        ch04b_gram_inv_transpose X, show (Xᵀ * X)⁻¹ *ᵥ v = u from rfl, Matrix.sum_mulVec,
        dotProduct_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul,
        dotProduct_smul, smul_eq_mul, smul_eq_mul, dotProduct_comm u (X i)]
      ring
    rw [hquad_B]
    refine mul_pos hσ2 ?_
    have hterm_pos : 0 < Ch03.lev X i₀ * (X i₀ ⬝ᵥ u) ^ 2 :=
      mul_pos hlev_pos (sq_pos_of_ne_zero hi₀)
    have hterm_le : Ch03.lev X i₀ * (X i₀ ⬝ᵥ u) ^ 2 ≤
        ∑ i : Fin n, Ch03.lev X i * (X i ⬝ᵥ u) ^ 2 :=
      Finset.single_le_sum (f := fun i => Ch03.lev X i * (X i ⬝ᵥ u) ^ 2)
        (fun i _ => mul_nonneg (((Ch03.theorem_3_6 hXpd).1 i).1) (sq_nonneg _))
        (Finset.mem_univ i₀)
    linarith

/-- ECON Result (4.14 unbiasedness of HC2).
Under `X.rank = k`, `∀ i, lev X i < 1`, and homoskedasticity `cov(y) = σ² I_n`, `HC2` is
conditionally unbiased: `∫ ch04b_hc2 X y a b ∂Q = (σ² • (Xᵀ * X)⁻¹) a b` (4.41). -/
theorem result_4_14_unbiasedness_hc2 {n k : ℕ}
    {X : Matrix (Fin n) (Fin k) ℝ} (hX : X.rank = k)
    (hlev : ∀ i : Fin n, Ch03.lev X i < 1)
    {Q : Measure (Fin n → ℝ)} [IsProbabilityMeasure Q]
    (hL2 : ∀ i : Fin n, MemLp (fun y => y i) 2 Q)
    {β : Fin k → ℝ} (hmean : ∀ i : Fin n, ∫ y, y i ∂Q = (X *ᵥ β) i)
    {σ2 : ℝ}
    (hcov : ∀ i j : Fin n,
      covariance (fun y => y i) (fun y => y j) Q = (σ2 • (1 : Matrix (Fin n) (Fin n) ℝ)) i j)
    (a b : Fin k) :
    ∫ y, ch04b_hc2 X y a b ∂Q = (σ2 • (Xᵀ * X)⁻¹) a b := by
  have hXpd : (Xᵀ * X).PosDef := ch04b_posDef_of_rank (by simpa using hX)
  have hudet : IsUnit (Xᵀ * X).det := (Matrix.isUnit_iff_isUnit_det _).mp hXpd.isUnit
  obtain ⟨_, _, hhomo⟩ := result_4_10_conditional_moments_residuals hX hL2 hmean hcov
  obtain ⟨_, hvar_res⟩ := hhomo σ2 rfl
  have hL2_res : ∀ i : Fin n, MemLp (fun y => Ch03.olsResid X y i) 2 Q :=
    fun i => ch04b_memLp_olsResid X hL2 i
  have hsum_y : ∀ y : Fin n → ℝ,
      ch04b_hc2 X y a b =
        ∑ i : Fin n, (1 - Ch03.lev X i)⁻¹ * (Ch03.olsResid X y i) ^ 2 *
          ((Xᵀ * X)⁻¹ * Matrix.vecMulVec (X i) (X i) * (Xᵀ * X)⁻¹) a b := by
    intro y; unfold ch04b_hc2
    rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
  simp_rw [hsum_y]
  rw [integral_finsetSum Finset.univ fun i _ =>
    ((hL2_res i).integrable_sq.const_mul _).mul_const _]
  have hterm : ∀ i : Fin n,
      ∫ y, (1 - Ch03.lev X i)⁻¹ * (Ch03.olsResid X y i) ^ 2 *
        ((Xᵀ * X)⁻¹ * Matrix.vecMulVec (X i) (X i) * (Xᵀ * X)⁻¹) a b ∂Q =
      σ2 * ((Xᵀ * X)⁻¹ * Matrix.vecMulVec (X i) (X i) * (Xᵀ * X)⁻¹) a b := by
    intro i
    have h1h : 1 - Ch03.lev X i ≠ 0 := (sub_pos.mpr (hlev i)).ne'
    rw [integral_mul_const, integral_const_mul, (hvar_res i).2, inv_mul_cancel_left₀ h1h]
  simp_rw [hterm]
  rw [← Finset.mul_sum, ← Matrix.sum_apply, ← Matrix.sum_mul, ← Matrix.mul_sum,
    ← Ch03.transpose_mul_self_eq_sum_vecMulVec X, Matrix.nonsing_inv_mul _ hudet, Matrix.one_mul,
    Matrix.smul_apply, smul_eq_mul]

/-- ECON Result (4.14 conservativeness of HC3).
Under `X.rank = k`, `∀ i, lev X i < 1`, and arbitrary heteroskedasticity
`cov(y) = diagonal σ2_vec`, `HC3` equals the uncentered leave-one-out outer-product sum and its
expectation exceeds `V = (Xᵀ * X)⁻¹ * (Xᵀ * diagonal σ2_vec * X) * (Xᵀ * X)⁻¹` in the Loewner
order (`V ≤ E[HC3]`), with exact upward bias
`(Xᵀ * X)⁻¹ * (∑ i, ((1 - lev X i)⁻¹² * ∑_{j ≠ i} P_{ij}² * σ2_vec j) • X_i X_iᵀ) * (Xᵀ * X)⁻¹`. -/
theorem result_4_14_conservativeness_hc3 {n k : ℕ}
    {X : Matrix (Fin n) (Fin k) ℝ} (hX : X.rank = k)
    (hlev : ∀ i : Fin n, Ch03.lev X i < 1)
    {Q : Measure (Fin n → ℝ)} [IsProbabilityMeasure Q]
    (hL2 : ∀ i : Fin n, MemLp (fun y => y i) 2 Q)
    {β : Fin k → ℝ} (hmean : ∀ i : Fin n, ∫ y, y i ∂Q = (X *ᵥ β) i)
    {σ2_vec : Fin n → ℝ}
    (hcov : ∀ i j : Fin n,
      covariance (fun y => y i) (fun y => y j) Q = Matrix.diagonal σ2_vec i j) :
    let V : Matrix (Fin k) (Fin k) ℝ :=
      (Xᵀ * X)⁻¹ * (Xᵀ * Matrix.diagonal σ2_vec * X) * (Xᵀ * X)⁻¹
    let E_hc3 : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun a b => ∫ y, ch04b_hc3 X y a b ∂Q
    let Excess : Matrix (Fin k) (Fin k) ℝ :=
      (Xᵀ * X)⁻¹ *
        (∑ i : Fin n,
          ((1 - Ch03.lev X i)⁻¹ ^ 2 *
            ∑ j ∈ Finset.univ.erase i, (Ch03.hat X i j) ^ 2 * σ2_vec j) •
          Matrix.vecMulVec (X i) (X i)) *
        (Xᵀ * X)⁻¹
    (∀ y : Fin n → ℝ,
        ch04b_hc3 X y =
          (Xᵀ * X)⁻¹ *
            (∑ i : Fin n, (Ch03.looError X y i) ^ 2 • Matrix.vecMulVec (X i) (X i)) *
            (Xᵀ * X)⁻¹) ∧
      E_hc3 = V + Excess ∧
      V ≤ E_hc3 := by
  intro V E_hc3 Excess
  have hXpd : (Xᵀ * X).PosDef := ch04b_posDef_of_rank (by simpa using hX)
  obtain ⟨hmean_res, hcov_res, _⟩ :=
    result_4_10_conditional_moments_residuals hX hL2 hmean hcov
  have hL2_res : ∀ i : Fin n, MemLp (fun y => Ch03.olsResid X y i) 2 Q :=
    fun i => ch04b_memLp_olsResid X hL2 i
  have hhc3_loo : ∀ y : Fin n → ℝ,
      ch04b_hc3 X y =
        (Xᵀ * X)⁻¹ *
          (∑ i : Fin n, (Ch03.looError X y i) ^ 2 • Matrix.vecMulVec (X i) (X i)) *
          (Xᵀ * X)⁻¹ := by
    intro y; unfold ch04b_hc3; congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(Ch03.theorem_3_7 hXpd (hlev i) y).2, mul_pow]
  -- Evaluate `∫ (olsResid X y i)² ∂Q = (1 - lev X i)² * σ2_vec i + ∑_{j ≠ i} (hat X i j)² * σ2_vec j`
  have hres_sq : ∀ i : Fin n,
      ∫ y, (Ch03.olsResid X y i) ^ 2 ∂Q =
        (1 - Ch03.lev X i) ^ 2 * σ2_vec i +
          ∑ j ∈ Finset.univ.erase i, (Ch03.hat X i j) ^ 2 * σ2_vec j := by
    intro i
    rw [ch04b_integral_sq_of_mean_zero (hL2_res i) (hmean_res i),
      ← covariance_self (hL2_res i).aemeasurable, hcov_res i i]
    have hsymm : (Ch03.annih X)ᵀ = Ch03.annih X := Ch03.annih_transpose X
    have hdiag_expand : (Ch03.annih X * Matrix.diagonal σ2_vec * Ch03.annih X) i i =
        ∑ j : Fin n, (Ch03.annih X i j) ^ 2 * σ2_vec j := by
      simp only [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hji : Ch03.annih X j i = Ch03.annih X i j := by
        simpa [Matrix.transpose_apply] using congr_fun (congr_fun hsymm i) j
      rw [Finset.sum_eq_single j]
      · simp [Matrix.diagonal_apply_eq, hji]; ring
      · intro x _ hxj; rw [Matrix.diagonal_apply_ne _ hxj, mul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hdiag_expand, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    · simp [Ch03.annih, Ch03.lev]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hji : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      simp [Ch03.annih, hji]
  have hloo_sq : ∀ i : Fin n,
      (1 - Ch03.lev X i)⁻¹ ^ 2 * (∫ y, (Ch03.olsResid X y i) ^ 2 ∂Q) =
        σ2_vec i +
          (1 - Ch03.lev X i)⁻¹ ^ 2 *
            ∑ j ∈ Finset.univ.erase i, (Ch03.hat X i j) ^ 2 * σ2_vec j := by
    intro i
    have h1h : 1 - Ch03.lev X i ≠ 0 := (sub_pos.mpr (hlev i)).ne'
    rw [hres_sq i, mul_add]; congr 1; field_simp [h1h]
  have hV_sum : V = (Xᵀ * X)⁻¹ *
      (∑ i : Fin n, σ2_vec i • Matrix.vecMulVec (X i) (X i)) * (Xᵀ * X)⁻¹ := by
    dsimp [V]; congr 2
    ext r s
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp [Matrix.diagonal_apply_eq]; ring
    · intro x _ hxi; rw [Matrix.diagonal_apply_ne _ hxi, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hE_eq : E_hc3 = V + Excess := by
    ext a b
    dsimp [E_hc3]
    have hsum_y : ∀ y : Fin n → ℝ,
        ch04b_hc3 X y a b =
          ∑ i : Fin n, (1 - Ch03.lev X i)⁻¹ ^ 2 * (Ch03.olsResid X y i) ^ 2 *
            ((Xᵀ * X)⁻¹ * Matrix.vecMulVec (X i) (X i) * (Xᵀ * X)⁻¹) a b := by
      intro y; unfold ch04b_hc3
      rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    simp_rw [hsum_y]
    rw [integral_finsetSum Finset.univ fun i _ =>
      ((hL2_res i).integrable_sq.const_mul _).mul_const _]
    have hterm : ∀ i : Fin n,
        ∫ y, (1 - Ch03.lev X i)⁻¹ ^ 2 * (Ch03.olsResid X y i) ^ 2 *
          ((Xᵀ * X)⁻¹ * Matrix.vecMulVec (X i) (X i) * (Xᵀ * X)⁻¹) a b ∂Q =
        ((Xᵀ * X)⁻¹ * (σ2_vec i • Matrix.vecMulVec (X i) (X i)) * (Xᵀ * X)⁻¹) a b +
          ((Xᵀ * X)⁻¹ *
            (((1 - Ch03.lev X i)⁻¹ ^ 2 *
              ∑ j ∈ Finset.univ.erase i, (Ch03.hat X i j) ^ 2 * σ2_vec j) •
              Matrix.vecMulVec (X i) (X i)) * (Xᵀ * X)⁻¹) a b := by
      intro i
      rw [integral_mul_const, integral_const_mul, hloo_sq i, add_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.smul_apply, smul_eq_mul]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, ← Matrix.sum_apply, ← Matrix.sum_mul, ← Matrix.mul_sum,
      ← Matrix.sum_apply, ← Matrix.sum_mul, ← Matrix.mul_sum, ← hV_sum]
  refine ⟨hhc3_loo, hE_eq, ?_⟩
  rw [hE_eq]
  have hσ_nn : ∀ j : Fin n, 0 ≤ σ2_vec j := by
    intro j
    have hv := hcov j j
    rw [Matrix.diagonal_apply_eq, covariance_self (hL2 j).aemeasurable] at hv
    exact hv ▸ variance_nonneg _ Q
  have hex_ge : V + Excess =
      (Xᵀ * X)⁻¹ *
        (∑ i : Fin n,
          (σ2_vec i + (1 - Ch03.lev X i)⁻¹ ^ 2 *
            ∑ j ∈ Finset.univ.erase i, (Ch03.hat X i j) ^ 2 * σ2_vec j) •
          Matrix.vecMulVec (X i) (X i)) * (Xᵀ * X)⁻¹ := by
    rw [hV_sum]; dsimp [Excess]
    rw [← Matrix.add_mul, ← Matrix.mul_add, ← Finset.sum_add_distrib]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    ext r s; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [hex_ge, hV_sum]
  refine ch04b_sandwich_weighted_mono X fun i => ?_
  have hnn : 0 ≤ (1 - Ch03.lev X i)⁻¹ ^ 2 *
      ∑ j ∈ Finset.univ.erase i, (Ch03.hat X i j) ^ 2 * σ2_vec j :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (hσ_nn j))
  linarith

/-- ECON Result (4.15 coefficient standard errors).
Under `k < n` and `X.rank = k`, `0 ≤ ch04b_s2 X y` and `0 < (Xᵀ * X)⁻¹ j j`, and the `j`-th
classical OLS standard error `√((s² • (Xᵀ * X)⁻¹) j j)` equals both `√(s² * (Xᵀ * X)⁻¹ j j)` and
`√s² * √((Xᵀ * X)⁻¹ j j)` (4.42). -/
theorem result_4_15_coefficient_standard_errors {n k : ℕ} (hkn : k < n)
    {X : Matrix (Fin n) (Fin k) ℝ} (hX : X.rank = k) (y : Fin n → ℝ) (j : Fin k) :
    0 ≤ ch04b_s2 X y ∧
      0 < (Xᵀ * X)⁻¹ j j ∧
      Real.sqrt ((ch04b_s2 X y • (Xᵀ * X)⁻¹) j j) = Real.sqrt (ch04b_s2 X y * (Xᵀ * X)⁻¹ j j) ∧
      Real.sqrt ((ch04b_s2 X y • (Xᵀ * X)⁻¹) j j) =
        Real.sqrt (ch04b_s2 X y) * Real.sqrt ((Xᵀ * X)⁻¹ j j) := by
  have hnk_pos : (0 : ℝ) < (n : ℝ) - (k : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hkn)
  have hs2_nn : 0 ≤ ch04b_s2 X y :=
    mul_nonneg (inv_nonneg.mpr hnk_pos.le) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hXpd : (Xᵀ * X).PosDef := ch04b_posDef_of_rank (by simpa using hX)
  have hinv_pd : (Xᵀ * X)⁻¹.PosDef := hXpd.inv
  have hej_ne : (Pi.single j (1 : ℝ) : Fin k → ℝ) ≠ 0 := by
    intro h0; have h1 := congr_fun h0 j; simp at h1
  have hdiag_pos : 0 < (Xᵀ * X)⁻¹ j j := by
    have hq := hinv_pd.dotProduct_mulVec_pos hej_ne
    simpa [star_trivial, Matrix.mulVec_single_one] using hq
  refine ⟨hs2_nn, hdiag_pos, by simp, ?_⟩
  rw [Matrix.smul_apply, smul_eq_mul, Real.sqrt_mul hs2_nn]

/-! ### Section 4.18 (R-Squared, Adjusted R-Squared and LOO Cross-Validation) -/

/-- ECON Result (4.18 R-squared and additional regressors).
Adjusted R-squared `R̄² = 1 - ((n - k)⁻¹ * SSE) / ((n - 1)⁻¹ * SST)` (with the degree-of-freedom
print transposition corrected). -/
def ch04b_adjRSquared {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (Y : Fin n → ℝ) : ℝ :=
  1 - (((n : ℝ) - (k : ℝ))⁻¹ * Ch03.olsSSE X Y (Ch03.olsCoef X Y)) /
    (((n : ℝ) - 1)⁻¹ * Ch03.olsSST Y)

/-- ECON Result (4.18 R-squared and additional regressors).
Leave-one-out cross-validation `R̃² = 1 - (∑ i, ẽ_i²) / SST`. -/
def ch04b_looRSquared {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (Y : Fin n → ℝ) : ℝ :=
  1 - (∑ i : Fin n, (Ch03.looError X Y i) ^ 2) / Ch03.olsSST Y

/-- ECON Result (4.18 R-squared and additional regressors).
Behavior of `R²`, `R̄²`, and `R̃²` as regressors are added:
(1) Monotonicity of `R²`: when `col(X₁) ≤ col(X)`, full column ranks hold, and `0 < olsSST Y`,
`olsRSquared X₁ Y ≤ olsRSquared X Y`.
(2) Exact `t`-ratio criterion for `R̄²` with `k₂ = 1` added regressor: for
`X = (fromCols X₁ X₂) ∘ finSumFinEquiv.symm` (`1 < n`, `k₁ + 1 < n`, `X.rank = k₁ + 1`,
`0 < olsSST Y`, `0 < olsSSE X Y (olsCoef X Y)`), `R̄²` falls (`adjRSquared X Y < adjRSquared X₁ Y`)
if and only if `|T₂| < 1`, where `T₂ = β̂₂ / √(s²(X) * (Xᵀ * X)⁻¹_{last,last})`.
(3) Explicit `n = 4` witness where adding an orthogonal regressor strictly decreases `R̃²` and
drives `R̃² < 0` (`R̃²(X₁) = -7/9`, `R̃²(X) = -3`). -/
theorem result_4_18_r_squared_additional_regressors :
    (∀ {n k₁ k : ℕ} {X₁ : Matrix (Fin n) (Fin k₁) ℝ} {X : Matrix (Fin n) (Fin k) ℝ}
      {Y : Fin n → ℝ},
      X₁.rank = k₁ → X.rank = k →
      LinearMap.range X₁.mulVecLin ≤ LinearMap.range X.mulVecLin →
      0 < Ch03.olsSST Y →
      Ch03.olsRSquared X₁ Y ≤ Ch03.olsRSquared X Y) ∧
    (∀ {n k₁ : ℕ} (_hn1 : 1 < n) (_hkn : k₁ + 1 < n)
      {X₁ : Matrix (Fin n) (Fin k₁) ℝ} {X₂ : Matrix (Fin n) (Fin 1) ℝ} {Y : Fin n → ℝ},
      let X : Matrix (Fin n) (Fin (k₁ + 1)) ℝ :=
        Matrix.of fun i j => Matrix.fromCols X₁ X₂ i (finSumFinEquiv.symm j)
      X.rank = k₁ + 1 →
      0 < Ch03.olsSST Y →
      0 < Ch03.olsSSE X Y (Ch03.olsCoef X Y) →
      let j₂ : Fin (k₁ + 1) := finSumFinEquiv (Sum.inr 0)
      let T₂ : ℝ := Ch03.olsCoef X Y j₂ /
        Real.sqrt (ch04b_s2 X Y * (Xᵀ * X)⁻¹ j₂ j₂)
      (ch04b_adjRSquared X Y < ch04b_adjRSquared X₁ Y ↔ |T₂| < 1)) ∧
    (∃ (X₁ : Matrix (Fin 4) (Fin 1) ℝ) (X : Matrix (Fin 4) (Fin 2) ℝ) (Y : Fin 4 → ℝ),
      X₁.rank = 1 ∧ X.rank = 2 ∧
      LinearMap.range X₁.mulVecLin ≤ LinearMap.range X.mulVecLin ∧
      (∀ i : Fin 4, Ch03.lev X₁ i < 1 ∧ Ch03.lev X i < 1) ∧
      0 < Ch03.olsSST Y ∧
      ch04b_looRSquared X Y < ch04b_looRSquared X₁ Y ∧
      ch04b_looRSquared X Y < 0) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part (1): `col X₁ ≤ col X` implies `SSE(X) ≤ SSE(X₁)` and `R²(X₁) ≤ R²(X)`
    intro n k₁ k X₁ X Y _ hX hcol hSST
    have hXpd : (Xᵀ * X).PosDef := ch04b_posDef_of_rank (by simpa using hX)
    have hmem : X₁ *ᵥ Ch03.olsCoef X₁ Y ∈ LinearMap.range X.mulVecLin :=
      hcol ⟨Ch03.olsCoef X₁ Y, rfl⟩
    obtain ⟨b, hb⟩ := hmem
    have hb' : X *ᵥ b = X₁ *ᵥ Ch03.olsCoef X₁ Y := hb
    have hsse_le : Ch03.olsSSE X Y (Ch03.olsCoef X Y) ≤ Ch03.olsSSE X₁ Y (Ch03.olsCoef X₁ Y) := by
      have hmin := Ch03.isMinOn_olsSSE_olsCoef hXpd Y (Set.mem_univ b)
      change Ch03.olsSSE X Y (Ch03.olsCoef X Y) ≤ Ch03.olsSSE X Y b at hmin
      exact hmin.trans_eq (by simp [Ch03.olsSSE, hb'])
    have hdiv : Ch03.olsSSE X Y (Ch03.olsCoef X Y) / Ch03.olsSST Y ≤
        Ch03.olsSSE X₁ Y (Ch03.olsCoef X₁ Y) / Ch03.olsSST Y :=
      div_le_div_of_nonneg_right hsse_le hSST.le
    exact sub_le_sub_left hdiv 1
  · -- Part (2): `R̄²(X) < R̄²(X₁) ↔ |T₂| < 1` via FWL (`Ch03.theorem_3_4` & `Ch03.theorem_3_5`)
    intro n k₁ hn1 hkn X₁ X₂ Y X hX hSST hsse_pos j₂ T₂
    let Xf := Matrix.fromCols X₁ X₂
    let ev := finSumFinEquiv (m := k₁) (n := 1)
    have hXpd : (Xᵀ * X).PosDef := ch04b_posDef_of_rank (by simpa using hX)
    have hXf_pd : (Xfᵀ * Xf).PosDef := by
      rw [Ch03.posDef_transpose_mul_self_iff]
      have hinj := (Ch03.posDef_transpose_mul_self_iff X).mp hXpd
      intro u v huv
      have hmul : ∀ w : Fin k₁ ⊕ Fin 1 → ℝ, Xf *ᵥ w = X *ᵥ (w ∘ ev.symm) := by
        intro w; ext i
        simp only [X, Matrix.mulVec, dotProduct, Matrix.of_apply, Function.comp_apply]
        exact ev.symm.sum_comp (fun s => Xf i s * w s) |>.symm
      have heq : u ∘ ev.symm = v ∘ ev.symm := hinj (by rw [← hmul u, ← hmul v, huv])
      ext s
      have hs := congr_fun heq (ev s)
      simpa [Function.comp_apply] using hs
    obtain ⟨hX₁_pd, hS2_pd⟩ := (Ch03.posDef_fromCols_iff X₁ X₂).mp hXf_pd
    -- Relating `olsCoef X` and `olsCoef Xf` for any vector `Z : Fin n → ℝ`
    have hcoef_equiv : ∀ Z : Fin n → ℝ, Ch03.olsCoef X Z = Ch03.olsCoef Xf Z ∘ ev.symm := by
      intro Z
      have hnorm : (Xᵀ * X) *ᵥ (Ch03.olsCoef Xf Z ∘ ev.symm) = Xᵀ *ᵥ Z := by
        have hXf_norm := Ch03.normal_eq_olsCoef hXf_pd Z
        rw [← Matrix.mulVec_mulVec] at hXf_norm
        have hfit : X *ᵥ (Ch03.olsCoef Xf Z ∘ ev.symm) = Xf *ᵥ Ch03.olsCoef Xf Z := by
          ext i; simp only [X, Matrix.mulVec, dotProduct, Matrix.of_apply, Function.comp_apply]
          exact ev.symm.sum_comp (fun s => Xf i s * Ch03.olsCoef Xf Z s)
        ext j
        have hj := congr_fun hXf_norm (ev.symm j)
        rw [← Matrix.mulVec_mulVec, hfit]
        simpa [X, Xf, ev, Matrix.mulVec, dotProduct, Matrix.transpose_apply] using hj
      have hudet : IsUnit (Xᵀ * X).det := (Matrix.isUnit_iff_isUnit_det _).mp hXpd.isUnit
      rw [Ch03.olsCoef, ← hnorm, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hudet,
        Matrix.one_mulVec]
    have hfit_eq : X *ᵥ Ch03.olsCoef X Y = Xf *ᵥ Ch03.olsCoef Xf Y := by
      rw [hcoef_equiv Y]; ext i
      simp only [X, Matrix.mulVec, dotProduct, Matrix.of_apply, Function.comp_apply]
      exact ev.symm.sum_comp (fun s => Xf i s * Ch03.olsCoef Xf Y s)
    -- FWL decomposition: `olsResid X₁ Y = olsResid X Y + βhat₂ • xtilde`
    let xtilde : Fin n → ℝ := fun i => (Ch03.annih X₁ * X₂) i 0
    let q₂ : ℝ := (X₂ᵀ * Ch03.annih X₁ * X₂) 0 0
    have hq₂_eq_sum : q₂ = ∑ i : Fin n, (xtilde i) ^ 2 := by
      have h1 : ((Ch03.annih X₁ * X₂)ᵀ * (Ch03.annih X₁ * X₂)) 0 0 =
          ∑ i : Fin n, (xtilde i) ^ 2 := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, sq]; rfl
      have h2 : (Ch03.annih X₁ * X₂)ᵀ * (Ch03.annih X₁ * X₂) = X₂ᵀ * Ch03.annih X₁ * X₂ := by
        rw [Matrix.transpose_mul, Ch03.annih_transpose X₁, Matrix.mul_assoc,
          ← Matrix.mul_assoc (Ch03.annih X₁) (Ch03.annih X₁) X₂, Ch03.annih_idempotent hX₁_pd,
          ← Matrix.mul_assoc]
      rw [← h1, h2]
    have hq₂_pos : 0 < q₂ := by
      have h1ne : (fun _ : Fin 1 => (1 : ℝ)) ≠ 0 := fun h => by
        have := congr_fun h 0; norm_num at this
      have hp := hS2_pd.dotProduct_mulVec_pos h1ne
      simpa [q₂, star_trivial, Matrix.mulVec, dotProduct] using hp
    have hfwl := Ch03.theorem_3_5 hXf_pd Y
    set βhat₂ : ℝ := Ch03.olsCoef X Y j₂
    have hβhat₂_eq : βhat₂ = Ch03.olsCoef Xf Y (Sum.inr 0) := by
      dsimp [βhat₂, j₂]; rw [hcoef_equiv Y]; simp [ev]
    have hres_decomp : Ch03.olsResid X₁ Y =
        (Y - X *ᵥ Ch03.olsCoef X Y) + βhat₂ • xtilde := by
      have hfwl_res := hfwl.2.2
      have hfwl_coef := hfwl.2.1
      rw [hfwl_coef] at hfwl_res
      have hmul1 : (Ch03.annih X₁ * X₂) *ᵥ (Ch03.olsCoef Xf Y ∘ Sum.inr) = βhat₂ • xtilde := by
        ext i; simp [Matrix.mulVec, dotProduct, xtilde, hβhat₂_eq, mul_comm]
      rw [hmul1, ← hfit_eq, Ch03.annih_mulVec X₁ Y] at hfwl_res
      ext i; have hi := congr_fun hfwl_res i; simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢
      linarith
    -- Orthogonality `(Y - X *ᵥ olsCoef X Y) ⬝ᵥ xtilde = 0` since `xtilde ∈ col(X)`
    have hxtilde_orth : (Y - X *ᵥ Ch03.olsCoef X Y) ⬝ᵥ xtilde = 0 := by
      have horth := Ch03.theorem_3_2 hXf_pd Y
      rw [← hfit_eq] at horth
      let c_xt : Fin k₁ ⊕ Fin 1 → ℝ :=
        Sum.elim (-((X₁ᵀ * X₁)⁻¹ *ᵥ (X₁ᵀ *ᵥ fun i => X₂ i 0))) (fun _ => 1)
      have hXf_c : Xf *ᵥ c_xt = xtilde := by
        rw [Matrix.fromCols_mulVec_sumElim, Matrix.mulVec_neg]
        ext i
        have h1 : (X₂ *ᵥ fun _ : Fin 1 => (1 : ℝ)) i = X₂ i 0 := by
          simp [Matrix.mulVec, dotProduct]
        have h2 : (X₁ *ᵥ ((X₁ᵀ * X₁)⁻¹ *ᵥ (X₁ᵀ *ᵥ fun r => X₂ r 0))) i =
            (Ch03.hat X₁ *ᵥ fun r => X₂ r 0) i := by
          rw [Ch03.hat_mulVec, Ch03.olsFitted, Ch03.olsCoef]
        have h3 : xtilde i = X₂ i 0 - (Ch03.hat X₁ *ᵥ fun r => X₂ r 0) i := by
          have hm : xtilde = (Ch03.annih X₁) *ᵥ fun r => X₂ r 0 := by
            ext r; simp [xtilde, Matrix.mul_apply, Matrix.mulVec, dotProduct]
          rw [hm, Ch03.annih, Matrix.sub_mulVec, Matrix.one_mulVec]; rfl
        rw [Pi.add_apply, Pi.neg_apply, h1, h2, h3]; ring
      rw [← hXf_c]
      have hdot_adj : (Y - X *ᵥ Ch03.olsCoef X Y) ⬝ᵥ (Xf *ᵥ c_xt) =
          c_xt ⬝ᵥ (Xfᵀ *ᵥ (Y - X *ᵥ Ch03.olsCoef X Y)) := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => by ring
      rw [hdot_adj, horth, dotProduct_zero]
    have hsse_diff : Ch03.olsSSE X₁ Y (Ch03.olsCoef X₁ Y) =
        Ch03.olsSSE X Y (Ch03.olsCoef X Y) + βhat₂ ^ 2 * q₂ := by
      have hs1 : Ch03.olsSSE X₁ Y (Ch03.olsCoef X₁ Y) = ∑ i : Fin n, (Ch03.olsResid X₁ Y i) ^ 2 :=
        rfl
      have hs : Ch03.olsSSE X Y (Ch03.olsCoef X Y) =
          ∑ i : Fin n, ((Y - X *ᵥ Ch03.olsCoef X Y) i) ^ 2 := rfl
      rw [hs1, hs, hres_decomp]
      set ehat := Y - X *ᵥ Ch03.olsCoef X Y
      have hpt : ∀ i : Fin n, ((ehat + βhat₂ • xtilde) i) ^ 2 =
          ((ehat i) ^ 2 + βhat₂ ^ 2 * (xtilde i) ^ 2) + 2 * βhat₂ * (ehat i * xtilde i) := by
        intro i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      simp_rw [hpt]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hdot0 : ∑ i : Fin n, ehat i * xtilde i = 0 := hxtilde_orth
      rw [hdot0, mul_zero, add_zero, hq₂_eq_sum]
    -- Show `(Xᵀ * X)⁻¹ j₂ j₂ = q₂⁻¹` by evaluating `olsCoef X xtilde j₂` in two ways
    have hinv_j2 : (Xᵀ * X)⁻¹ j₂ j₂ = q₂⁻¹ := by
      have hXt_xt : Xᵀ *ᵥ xtilde = q₂ • Pi.single j₂ 1 := by
        ext j
        obtain ⟨s, rfl⟩ : ∃ s, ev s = j := ⟨ev.symm j, ev.apply_symm_apply j⟩
        cases s with
        | inl a =>
          have hne : ev (Sum.inl a) ≠ j₂ := fun h => Sum.inl_ne_inr (ev.injective h)
          rw [Pi.smul_apply, Pi.single_eq_of_ne hne, smul_zero]
          have hX1_xt : (X₁ᵀ *ᵥ xtilde) a = 0 := by
            have h0 : X₁ᵀ * (Ch03.annih X₁ * X₂) = 0 := by
              rw [← Matrix.mul_assoc]
              have ht : X₁ᵀ * Ch03.annih X₁ = (Ch03.annih X₁ * X₁)ᵀ := by
                rw [Matrix.transpose_mul, Ch03.annih_transpose X₁]
              rw [ht, Ch03.annih_mul_self_design hX₁_pd, Matrix.transpose_zero, Matrix.zero_mul]
            have h0a := congr_fun (congr_fun h0 a) 0
            simpa [xtilde, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
              using h0a
          simpa [X, ev, Matrix.mulVec, dotProduct, Matrix.transpose_apply] using hX1_xt
        | inr b =>
          fin_cases b
          change (Xᵀ *ᵥ xtilde) j₂ = (q₂ • Pi.single j₂ (1 : ℝ)) j₂
          simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
          have hq2_assoc : q₂ = (X₂ᵀ * (Ch03.annih X₁ * X₂)) 0 0 := by
            simp only [q₂, Matrix.mul_assoc]
          have hX2_xt : (X₂ᵀ *ᵥ xtilde) 0 = q₂ := by
            rw [hq2_assoc]
            simp [xtilde, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
          simpa [X, j₂, ev, Matrix.mulVec, dotProduct, Matrix.transpose_apply] using hX2_xt
      have hway1 : Ch03.olsCoef X xtilde j₂ = q₂ * (Xᵀ * X)⁻¹ j₂ j₂ := by
        rw [Ch03.olsCoef, hXt_xt, Matrix.mulVec_smul, Matrix.mulVec_single_one, Pi.smul_apply,
          Matrix.col_apply, smul_eq_mul]
      have hway2 : Ch03.olsCoef X xtilde j₂ = 1 := by
        rw [hcoef_equiv xtilde]
        dsimp only [j₂, ev]
        simp only [Function.comp_apply, Equiv.symm_apply_apply]
        change (Ch03.olsCoef Xf xtilde ∘ Sum.inr) 0 = 1
        rw [((Ch03.theorem_3_4 hXf_pd xtilde).2).2]
        have hM1_xt : Ch03.annih X₁ *ᵥ xtilde = xtilde := by
          have hidem : Ch03.annih X₁ * (Ch03.annih X₁ * X₂) = Ch03.annih X₁ * X₂ := by
            rw [← Matrix.mul_assoc, Ch03.annih_idempotent hX₁_pd]
          ext i
          simpa [xtilde, Matrix.mul_apply, Matrix.mulVec, dotProduct] using
            congr_fun (congr_fun hidem i) 0
        have hrhs_q : ((X₂ᵀ * Ch03.annih X₁) *ᵥ xtilde) 0 = q₂ := by
          rw [← Matrix.mulVec_mulVec, hM1_xt]
          have hq2_assoc : q₂ = (X₂ᵀ * (Ch03.annih X₁ * X₂)) 0 0 := by
            simp only [q₂, Matrix.mul_assoc]
          rw [hq2_assoc]
          simp [xtilde, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        have hinv1 : (X₂ᵀ * Ch03.annih X₁ * X₂)⁻¹ 0 0 = q₂⁻¹ := by
          have h1x1 : X₂ᵀ * Ch03.annih X₁ * X₂ = q₂ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
            ext a b; fin_cases a; fin_cases b; simp [q₂]
          have hinv_mat : (X₂ᵀ * Ch03.annih X₁ * X₂)⁻¹ = q₂⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
            Matrix.inv_eq_right_inv (by
              rw [h1x1, smul_mul_smul_comm, mul_inv_cancel₀ hq₂_pos.ne', one_mul, one_smul])
          simp [hinv_mat]
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one, hinv1, hrhs_q,
          inv_mul_cancel₀ hq₂_pos.ne']
      rw [hway2] at hway1
      exact eq_inv_of_mul_eq_one_right hway1.symm
    -- Relate `adjRSquared X Y < adjRSquared X₁ Y` to `|T₂| < 1`
    have hdf_pos : (0 : ℝ) < (n : ℝ) - ((k₁ + 1 : ℕ) : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hkn)
    have hdf1_pos : (0 : ℝ) < (n : ℝ) - (k₁ : ℝ) := by push_cast at hdf_pos; linarith
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr hn1)
    have hdenom_pos : 0 < ((n : ℝ) - 1)⁻¹ * Ch03.olsSST Y :=
      mul_pos (inv_pos.mpr hn1_pos) hSST
    have hs2_pos : 0 < ch04b_s2 X Y := mul_pos (inv_pos.mpr hdf_pos) hsse_pos
    have hprod_pos : 0 < ch04b_s2 X Y * (Xᵀ * X)⁻¹ j₂ j₂ := by
      rw [hinv_j2]; exact mul_pos hs2_pos (inv_pos.mpr hq₂_pos)
    have hT2_sq : ch04b_s2 X Y * T₂ ^ 2 = βhat₂ ^ 2 * q₂ := by
      dsimp [T₂, βhat₂]
      rw [div_pow, Real.sq_sqrt hprod_pos.le, hinv_j2]
      field_simp [hs2_pos.ne', hq₂_pos.ne']
    have hsse_X : Ch03.olsSSE X Y (Ch03.olsCoef X Y) =
        ((n : ℝ) - ((k₁ + 1 : ℕ) : ℝ)) * ch04b_s2 X Y := by
      unfold ch04b_s2 Ch03.olsSSE Ch03.olsResid Ch03.olsFitted
      field_simp [hdf_pos.ne']
      rfl
    have hs2_X1 : ((n : ℝ) - (k₁ : ℝ))⁻¹ * Ch03.olsSSE X₁ Y (Ch03.olsCoef X₁ Y) =
        ((n : ℝ) - (k₁ : ℝ))⁻¹ * (((n : ℝ) - ((k₁ + 1 : ℕ) : ℝ)) + T₂ ^ 2) * ch04b_s2 X Y := by
      rw [hsse_diff, ← hT2_sq, hsse_X]; ring
    unfold ch04b_adjRSquared
    rw [show ((n : ℝ) - ((k₁ + 1 : ℕ) : ℝ))⁻¹ * Ch03.olsSSE X Y (Ch03.olsCoef X Y) =
      ch04b_s2 X Y from by rw [hsse_X, inv_mul_cancel_left₀ hdf_pos.ne'], hs2_X1]
    have hlt_iff :
        1 - ch04b_s2 X Y / (((n : ℝ) - 1)⁻¹ * Ch03.olsSST Y) <
          1 - (((n : ℝ) - (k₁ : ℝ))⁻¹ * (((n : ℝ) - ((k₁ + 1 : ℕ) : ℝ)) + T₂ ^ 2) *
            ch04b_s2 X Y) / (((n : ℝ) - 1)⁻¹ * Ch03.olsSST Y) ↔
        (((n : ℝ) - (k₁ : ℝ))⁻¹ * (((n : ℝ) - ((k₁ + 1 : ℕ) : ℝ)) + T₂ ^ 2) * ch04b_s2 X Y) <
          ch04b_s2 X Y := by
      constructor
      · intro h
        have hdiv_lt :
            (((n : ℝ) - (k₁ : ℝ))⁻¹ * (((n : ℝ) - ((k₁ + 1 : ℕ) : ℝ)) + T₂ ^ 2) *
              ch04b_s2 X Y) / (((n : ℝ) - 1)⁻¹ * Ch03.olsSST Y) <
            ch04b_s2 X Y / (((n : ℝ) - 1)⁻¹ * Ch03.olsSST Y) := by linarith
        exact (div_lt_div_iff_of_pos_right hdenom_pos).mp hdiv_lt
      · intro h
        have hdiv_lt := (div_lt_div_iff_of_pos_right hdenom_pos).mpr h
        linarith
    rw [hlt_iff]
    have hsq_iff :
        ((n : ℝ) - (k₁ : ℝ))⁻¹ * (((n : ℝ) - ((k₁ + 1 : ℕ) : ℝ)) + T₂ ^ 2) * ch04b_s2 X Y <
          ch04b_s2 X Y ↔ T₂ ^ 2 < 1 := by
      have h1 : (n : ℝ) - ((k₁ + 1 : ℕ) : ℝ) = (n : ℝ) - (k₁ : ℝ) - 1 := by push_cast; ring
      rw [h1]
      constructor
      · intro h
        have hm : ((n : ℝ) - (k₁ : ℝ))⁻¹ * ((n : ℝ) - (k₁ : ℝ) - 1 + T₂ ^ 2) < 1 := by
          nlinarith [hs2_pos]
        have hm2 := (inv_mul_lt_iff₀ hdf1_pos).mp hm
        linarith
      · intro h
        have hm2 : ((n : ℝ) - (k₁ : ℝ) - 1 + T₂ ^ 2) < (n : ℝ) - (k₁ : ℝ) * 1 := by linarith
        have hm : ((n : ℝ) - (k₁ : ℝ))⁻¹ * ((n : ℝ) - (k₁ : ℝ) - 1 + T₂ ^ 2) < 1 := by
          rw [inv_mul_lt_iff₀ hdf1_pos]; linarith
        nlinarith [hs2_pos]
    rw [hsq_iff, sq_lt_one_iff_abs_lt_one]
  · -- Part (3): Explicit `n = 4` witness
    let Y : Fin 4 → ℝ := ![1, -1, 0, 0]
    let X₁ : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun _ _ => 1
    let w₂ : Fin 4 → ℝ := ![1, 1, -1, -1]
    let X : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of fun i j => if j = 0 then 1 else w₂ i
    refine ⟨X₁, X, Y, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- `X₁.rank = 1`
      have hpd1 : (X₁ᵀ * X₁).PosDef := by
        rw [Ch03.posDef_transpose_mul_self_iff]
        intro u v huv
        have h0 := congr_fun huv 0
        simp only [X₁, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply, one_mul] at h0
        ext a; fin_cases a; exact h0
      simpa using (Ch03.posDef_transpose_mul_self_iff_rank X₁).mp hpd1
    · -- `X.rank = 2` via `Xᵀ * X = 4 • 1`
      have hXtX : Xᵀ * X = (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        ext a b; fin_cases a <;> fin_cases b <;>
          norm_num [X, w₂, Matrix.mul_apply, Fin.sum_univ_four]
      have hpd : (Xᵀ * X).PosDef := by
        rw [hXtX]; exact Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 4)
      simpa using (Ch03.posDef_transpose_mul_self_iff_rank X).mp hpd
    · -- `col X₁ ≤ col X`
      rintro _ ⟨c, rfl⟩
      refine ⟨![c 0, 0], ?_⟩
      ext i; simp [X, X₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · -- `∀ i, lev X₁ i < 1 ∧ lev X i < 1`
      have hXtX₁ : X₁ᵀ * X₁ = (4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        ext a b; fin_cases a; fin_cases b
        simp [X₁, Matrix.mul_apply]
      have hinv₁ : (X₁ᵀ * X₁)⁻¹ = (4 : ℝ)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
        Matrix.inv_eq_right_inv (by rw [hXtX₁, smul_mul_smul_comm]; norm_num)
      have hXtX : Xᵀ * X = (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        ext a b; fin_cases a <;> fin_cases b <;>
          norm_num [X, w₂, Matrix.mul_apply, Fin.sum_univ_four]
      have hinv : (Xᵀ * X)⁻¹ = (4 : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
        Matrix.inv_eq_right_inv (by rw [hXtX, smul_mul_smul_comm]; norm_num)
      intro i
      have hl1 : Ch03.lev X₁ i = 1 / 4 := by
        simp [Ch03.lev, Ch03.hat, hinv₁, X₁, Matrix.mul_apply]
      have hl2 : Ch03.lev X i = 1 / 2 := by
        fin_cases i <;>
          simp [Ch03.lev, Ch03.hat, hinv, X, w₂, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
      rw [hl1, hl2]; constructor <;> norm_num
    · -- `0 < olsSST Y` (`olsSST Y = 2`)
      have hsst : Ch03.olsSST Y = 2 := by
        simp [Ch03.olsSST, Y, Fin.sum_univ_four]; norm_num
      rw [hsst]; norm_num
    · -- `ch04b_looRSquared X Y < ch04b_looRSquared X₁ Y` (`-3 < -7/9`)
      have hXtX₁ : X₁ᵀ * X₁ = (4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        ext a b; fin_cases a; fin_cases b
        simp [X₁, Matrix.mul_apply]
      have hinv₁ : (X₁ᵀ * X₁)⁻¹ = (4 : ℝ)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
        Matrix.inv_eq_right_inv (by rw [hXtX₁, smul_mul_smul_comm]; norm_num)
      have hpd₁ : (X₁ᵀ * X₁).PosDef := by
        rw [hXtX₁]; exact Matrix.PosDef.one.smul (by norm_num)
      have hXtX : Xᵀ * X = (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        ext a b; fin_cases a <;> fin_cases b <;>
          norm_num [X, w₂, Matrix.mul_apply, Fin.sum_univ_four]
      have hinv : (Xᵀ * X)⁻¹ = (4 : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
        Matrix.inv_eq_right_inv (by rw [hXtX, smul_mul_smul_comm]; norm_num)
      have hpd : (Xᵀ * X).PosDef := by
        rw [hXtX]; exact Matrix.PosDef.one.smul (by norm_num)
      have hXtY₁ : X₁ᵀ *ᵥ Y = 0 := by
        ext a; fin_cases a; simp [X₁, Y, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      have hXtY : Xᵀ *ᵥ Y = 0 := by
        ext a; fin_cases a <;> simp [X, w₂, Y, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      have hres₁ : Ch03.olsResid X₁ Y = Y := by
        simp [Ch03.olsResid, Ch03.olsFitted, Ch03.olsCoef, hXtY₁]
      have hres : Ch03.olsResid X Y = Y := by
        simp [Ch03.olsResid, Ch03.olsFitted, Ch03.olsCoef, hXtY]
      have hl1 : ∀ i : Fin 4, Ch03.lev X₁ i = 1 / 4 := fun i => by
        simp [Ch03.lev, Ch03.hat, hinv₁, X₁, Matrix.mul_apply]
      have hl2 : ∀ i : Fin 4, Ch03.lev X i = 1 / 2 := fun i => by
        fin_cases i <;>
          simp [Ch03.lev, Ch03.hat, hinv, X, w₂, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
      have hloo₁ : ∀ i : Fin 4, Ch03.looError X₁ Y i = (4 / 3 : ℝ) * Y i := fun i => by
        rw [(Ch03.theorem_3_7 hpd₁ (by rw [hl1 i]; norm_num) Y).2, hl1 i, hres₁]; ring
      have hloo : ∀ i : Fin 4, Ch03.looError X Y i = 2 * Y i := fun i => by
        rw [(Ch03.theorem_3_7 hpd (by rw [hl2 i]; norm_num) Y).2, hl2 i, hres]; ring
      have hsst : Ch03.olsSST Y = 2 := by
        simp [Ch03.olsSST, Y, Fin.sum_univ_four]; norm_num
      have hr1 : ch04b_looRSquared X₁ Y = -7 / 9 := by
        unfold ch04b_looRSquared
        simp_rw [hloo₁]; rw [hsst]; simp [Y, Fin.sum_univ_four]; norm_num
      have hr2 : ch04b_looRSquared X Y = -3 := by
        unfold ch04b_looRSquared
        simp_rw [hloo]; rw [hsst]; simp [Y, Fin.sum_univ_four]; norm_num
      rw [hr1, hr2]; norm_num
    · -- `ch04b_looRSquared X Y < 0`
      have hXtX : Xᵀ * X = (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        ext a b; fin_cases a <;> fin_cases b <;>
          norm_num [X, w₂, Matrix.mul_apply, Fin.sum_univ_four]
      have hinv : (Xᵀ * X)⁻¹ = (4 : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
        Matrix.inv_eq_right_inv (by rw [hXtX, smul_mul_smul_comm]; norm_num)
      have hpd : (Xᵀ * X).PosDef := by
        rw [hXtX]; exact Matrix.PosDef.one.smul (by norm_num)
      have hXtY : Xᵀ *ᵥ Y = 0 := by
        ext a; fin_cases a <;> simp [X, w₂, Y, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      have hres : Ch03.olsResid X Y = Y := by
        simp [Ch03.olsResid, Ch03.olsFitted, Ch03.olsCoef, hXtY]
      have hl2 : ∀ i : Fin 4, Ch03.lev X i = 1 / 2 := fun i => by
        fin_cases i <;>
          simp [Ch03.lev, Ch03.hat, hinv, X, w₂, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
      have hloo : ∀ i : Fin 4, Ch03.looError X Y i = 2 * Y i := fun i => by
        rw [(Ch03.theorem_3_7 hpd (by rw [hl2 i]; norm_num) Y).2, hl2 i, hres]; ring
      have hsst : Ch03.olsSST Y = 2 := by
        simp [Ch03.olsSST, Y, Fin.sum_univ_four]; norm_num
      unfold ch04b_looRSquared
      simp_rw [hloo]; rw [hsst]; simp [Y, Fin.sum_univ_four]

/-- ECON Theorem 4.7.
Independent-join lemma for `comap` conditional expectations: if `(f, φ₁)` is independent of `φ₂`,
then `P[f | σ(φ₁, φ₂)] =ᵐ[P] P[f | σ(φ₁)]`. -/
private theorem ch04b_condExp_comap_indep {Ω α β : Type*} [m₀ : MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {φ₁ : Ω → α} {φ₂ : Ω → β} (hφ₁ : Measurable φ₁) (hφ₂ : Measurable φ₂)
    {f : Ω → ℝ} (hf : Integrable f P)
    (hind : IndepFun (fun ω => (f ω, φ₁ ω)) φ₂ P) :
    P[f | MeasurableSpace.comap (fun ω => (φ₁ ω, φ₂ ω)) inferInstance] =ᵐ[P]
      P[f | MeasurableSpace.comap φ₁ inferInstance] := by
  let m₁ : MeasurableSpace Ω := MeasurableSpace.comap φ₁ inferInstance
  let m₂ : MeasurableSpace Ω := MeasurableSpace.comap φ₂ inferInstance
  let m₁₂ : MeasurableSpace Ω := MeasurableSpace.comap (fun ω => (φ₁ ω, φ₂ ω)) inferInstance
  have hm₁ : m₁ ≤ m₀ := hφ₁.comap_le
  have hm₂ : m₂ ≤ m₀ := hφ₂.comap_le
  have hm₁₂_eq : m₁₂ = m₁ ⊔ m₂ := MeasurableSpace.comap_prodMk φ₁ φ₂
  have hm₁₂ : m₁₂ ≤ m₀ := hm₁₂_eq ▸ sup_le hm₁ hm₂
  set g : Ω → ℝ := P[f | m₁]
  have hg_sm1 : StronglyMeasurable[m₁] g := stronglyMeasurable_condExp
  have hg_sm12 : StronglyMeasurable[m₁₂] g :=
    hg_sm1.mono (hm₁₂_eq ▸ (le_sup_left : m₁ ≤ m₁ ⊔ m₂))
  have hg_int : Integrable g P := integrable_condExp
  obtain ⟨g_fn, hg_fn_meas, hg_fn_eq⟩ := hg_sm1.measurable.exists_eq_measurable_comp
  let R : Set (Set Ω) := {s | ∃ (t₁ : Set α) (t₂ : Set β),
    MeasurableSet t₁ ∧ MeasurableSet t₂ ∧ s = (φ₁ ⁻¹' t₁) ∩ (φ₂ ⁻¹' t₂)}
  have hR_pi : IsPiSystem R := by
    rintro _ ⟨a₁, a₂, ha₁, ha₂, rfl⟩ _ ⟨b₁, b₂, hb₁, hb₂, rfl⟩ _
    refine ⟨a₁ ∩ b₁, a₂ ∩ b₂, ha₁.inter hb₁, ha₂.inter hb₂, ?_⟩
    ext ω; simp [and_assoc, and_left_comm]
  have hgen : m₁₂ = MeasurableSpace.generateFrom R := by
    rw [hm₁₂_eq]
    apply le_antisymm
    · refine sup_le ?_ ?_
      · rintro _ ⟨t₁, ht₁, rfl⟩
        exact MeasurableSpace.measurableSet_generateFrom
          ⟨t₁, Set.univ, ht₁, MeasurableSet.univ, by simp⟩
      · rintro _ ⟨t₂, ht₂, rfl⟩
        exact MeasurableSpace.measurableSet_generateFrom
          ⟨Set.univ, t₂, MeasurableSet.univ, ht₂, by simp⟩
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨t₁, t₂, ht₁, ht₂, rfl⟩
      exact MeasurableSet.inter
        ((le_sup_left : m₁ ≤ m₁ ⊔ m₂) _ ⟨t₁, ht₁, rfl⟩)
        ((le_sup_right : m₂ ≤ m₁ ⊔ m₂) _ ⟨t₂, ht₂, rfl⟩)
  have hrect : ∀ s ∈ R, ∫ ω in s, g ω ∂P = ∫ ω in s, f ω ∂P := by
    rintro _ ⟨t₁, t₂, ht₁, ht₂, rfl⟩
    set s₁ := φ₁ ⁻¹' t₁
    set s₂ := φ₂ ⁻¹' t₂
    have hs₁_m1 : MeasurableSet[m₁] s₁ := ⟨t₁, ht₁, rfl⟩
    have hs₁₀ : MeasurableSet[m₀] s₁ := hm₁ _ hs₁_m1
    have hs₂₀ : MeasurableSet[m₀] s₂ := hm₂ _ ⟨t₂, ht₂, rfl⟩
    let ψ_f : ℝ × α → ℝ := (Prod.snd ⁻¹' t₁).indicator Prod.fst
    let ψ_g : ℝ × α → ℝ := (Prod.snd ⁻¹' t₁).indicator (g_fn ∘ Prod.snd)
    let ψ₂ : β → ℝ := t₂.indicator 1
    have hψ_f : Measurable ψ_f := measurable_fst.indicator (ht₁.preimage measurable_snd)
    have hψ_g : Measurable ψ_g :=
      (hg_fn_meas.comp measurable_snd).indicator (ht₁.preimage measurable_snd)
    have hψ₂ : Measurable ψ₂ := measurable_const.indicator ht₂
    have hind_f : IndepFun (s₁.indicator f) (s₂.indicator (1 : Ω → ℝ)) P := by
      have hc := hind.comp hψ_f hψ₂
      have he1 : ψ_f ∘ (fun ω => (f ω, φ₁ ω)) = s₁.indicator f := by
        ext ω; by_cases h : φ₁ ω ∈ t₁ <;> simp [ψ_f, s₁, Set.indicator, h]
      have he2 : ψ₂ ∘ φ₂ = s₂.indicator (1 : Ω → ℝ) := by
        ext ω; by_cases h : φ₂ ω ∈ t₂ <;> simp [ψ₂, s₂, Set.indicator, h]
      rwa [he1, he2] at hc
    have hind_g : IndepFun (s₁.indicator g) (s₂.indicator (1 : Ω → ℝ)) P := by
      have hc := hind.comp hψ_g hψ₂
      have he1 : ψ_g ∘ (fun ω => (f ω, φ₁ ω)) = s₁.indicator g := by
        ext ω
        have hgw : g ω = g_fn (φ₁ ω) := congr_fun hg_fn_eq ω
        by_cases h : φ₁ ω ∈ t₁ <;> simp [ψ_g, s₁, Set.indicator, h, hgw]
      have he2 : ψ₂ ∘ φ₂ = s₂.indicator (1 : Ω → ℝ) := by
        ext ω; by_cases h : φ₂ ω ∈ t₂ <;> simp [ψ₂, s₂, Set.indicator, h]
      rwa [he1, he2] at hc
    have hmul_eq : ∀ h : Ω → ℝ,
        (∫ ω in s₁ ∩ s₂, h ω ∂P) = ∫ ω, s₁.indicator h ω * s₂.indicator (1 : Ω → ℝ) ω ∂P := by
      intro h
      rw [← integral_indicator (hs₁₀.inter hs₂₀)]
      congr 1; ext ω
      by_cases h1 : ω ∈ s₁ <;> by_cases h2 : ω ∈ s₂ <;> simp [h1, h2]
    rw [hmul_eq g, hmul_eq f,
      hind_g.integral_fun_mul_eq_mul_integral (hg_int.indicator hs₁₀).aestronglyMeasurable
        ((integrable_const (1 : ℝ)).indicator hs₂₀).aestronglyMeasurable,
      hind_f.integral_fun_mul_eq_mul_integral (hf.indicator hs₁₀).aestronglyMeasurable
        ((integrable_const (1 : ℝ)).indicator hs₂₀).aestronglyMeasurable,
      integral_indicator hs₁₀, integral_indicator hs₁₀, setIntegral_condExp hm₁ hf hs₁_m1]
  have hall : ∀ (s : Set Ω), MeasurableSet[m₁₂] s → ∫ ω in s, g ω ∂P = ∫ ω in s, f ω ∂P := by
    intro s hs
    refine MeasurableSpace.induction_on_inter hgen hR_pi ?_ ?_ ?_ ?_ s hs
    · simp
    · intro t ht; exact hrect t ht
    · intro t htm h_eq
      have ht₀ : MeasurableSet[m₀] t := hm₁₂ _ htm
      have htot_g := integral_add_compl ht₀ hg_int
      have htot_f := integral_add_compl ht₀ hf
      have huniv : ∫ ω, g ω ∂P = ∫ ω, f ω ∂P := integral_condExp hm₁
      linarith
    · intro seq hdisj hmeas ih
      have hmeas₀ : ∀ n, MeasurableSet[m₀] (seq n) := fun n => hm₁₂ _ (hmeas n)
      rw [integral_iUnion hmeas₀ hdisj hg_int.integrableOn,
        integral_iUnion hmeas₀ hdisj hf.integrableOn]
      simp_rw [ih]
  exact (ae_eq_condExp_of_forall_setIntegral_eq hm₁₂ hf
    (fun _ _ _ => hg_int.integrableOn)
    (fun s hs _ => hall s hs)
    hg_sm12.aestronglyMeasurable).symm

/-! ### Clustered Regression Stacking & Definitions (Sections 4.21-4.23) -/

/-- ECON Assumption 4.4.
Block-stacked regressor matrix `X : Matrix (Σ g : Fin G, Fin (ng g)) (Fin k) ℝ` built from
cluster design blocks `Xg g : Matrix (Fin (ng g)) (Fin k) ℝ` (4.48). -/
def ch04b_clusterDesign {G k : ℕ} {ng : Fin G → ℕ}
    (Xg : ∀ g : Fin G, Matrix (Fin (ng g)) (Fin k) ℝ) :
    Matrix (Σ g : Fin G, Fin (ng g)) (Fin k) ℝ :=
  Matrix.of fun p j => Xg p.1 p.2 j

/-- ECON Assumption 4.4.
Block-stacked outcome / error vector `Y : (Σ g : Fin G, Fin (ng g)) → ℝ` built from cluster vectors
`Yg g : Fin (ng g) → ℝ` (4.48). -/
def ch04b_clusterVec {G : ℕ} {ng : Fin G → ℕ}
    (Yg : ∀ g : Fin G, Fin (ng g) → ℝ) : (Σ g : Fin G, Fin (ng g)) → ℝ :=
  fun p => Yg p.1 p.2

/-- ECON Result (4.21 leave-one-cluster-out identities).
Cluster leverage block `H_{gg} = X_g * (Xᵀ * X)⁻¹ * X_gᵀ`. -/
def ch04b_clusterLevBlock {G k : ℕ} {ng : Fin G → ℕ}
    (Xg : ∀ g : Fin G, Matrix (Fin (ng g)) (Fin k) ℝ) (g : Fin G) :
    Matrix (Fin (ng g)) (Fin (ng g)) ℝ :=
  Xg g * ((ch04b_clusterDesign Xg)ᵀ * ch04b_clusterDesign Xg)⁻¹ * (Xg g)ᵀ

/-- ECON Result (4.21 leave-one-cluster-out identities).
Cluster-level OLS residual vector `ê_g = Y_g - X_g *ᵥ olsCoef X Y`. -/
def ch04b_clusterResid {G k : ℕ} {ng : Fin G → ℕ}
    (Xg : ∀ g : Fin G, Matrix (Fin (ng g)) (Fin k) ℝ)
    (Yg : ∀ g : Fin G, Fin (ng g) → ℝ) (g : Fin G) : Fin (ng g) → ℝ :=
  Yg g - Xg g *ᵥ Ch03.olsCoef (ch04b_clusterDesign Xg) (ch04b_clusterVec Yg)

/-- ECON Result (4.21 leave-one-cluster-out identities).
Leave-one-cluster-out OLS estimator `β̂_{(-g)} = (XᵀX - X_gᵀX_g)⁻¹ *ᵥ (XᵀY - X_gᵀY_g)`. -/
def ch04b_locoCoef {G k : ℕ} {ng : Fin G → ℕ}
    (Xg : ∀ g : Fin G, Matrix (Fin (ng g)) (Fin k) ℝ)
    (Yg : ∀ g : Fin G, Fin (ng g) → ℝ) (g : Fin G) : Fin k → ℝ :=
  (((ch04b_clusterDesign Xg)ᵀ * ch04b_clusterDesign Xg) - (Xg g)ᵀ * Xg g)⁻¹ *ᵥ
    ((ch04b_clusterDesign Xg)ᵀ *ᵥ ch04b_clusterVec Yg - (Xg g)ᵀ *ᵥ Yg g)

/-- ECON Result (4.21 leave-one-cluster-out identities).
Leave-one-cluster-out prediction error vector `ẽ_g = Y_g - X_g *ᵥ β̂_{(-g)}`. -/
def ch04b_locoError {G k : ℕ} {ng : Fin G → ℕ}
    (Xg : ∀ g : Fin G, Matrix (Fin (ng g)) (Fin k) ℝ)
    (Yg : ∀ g : Fin G, Fin (ng g) → ℝ) (g : Fin G) : Fin (ng g) → ℝ :=
  Yg g - Xg g *ᵥ ch04b_locoCoef Xg Yg g

/-- ECON Result (4.21 conservative CR3 covariance estimator).
Deleted-cluster stacked design matrix `X_{(-g)}` omitting cluster `g`. -/
def ch04b_deletedClusterDesign {G k : ℕ} {ng : Fin G → ℕ}
    (Xg : ∀ g : Fin G, Matrix (Fin (ng g)) (Fin k) ℝ) (g : Fin G) :
    Matrix (Σ h : {h : Fin G // h ≠ g}, Fin (ng h.1)) (Fin k) ℝ :=
  Matrix.of fun p j => Xg p.1.1 p.2 j

/-- ECON Result (4.21 conservative CR3 covariance estimator).
Cluster-robust jackknife-type covariance matrix estimator `CR3` (4.59). -/
def ch04b_cr3 {G k : ℕ} {ng : Fin G → ℕ}
    (Xg : ∀ g : Fin G, Matrix (Fin (ng g)) (Fin k) ℝ)
    (Yg : ∀ g : Fin G, Fin (ng g) → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  let X := ch04b_clusterDesign Xg
  (Xᵀ * X)⁻¹ *
    (∑ g : Fin G, (Xg g)ᵀ * Matrix.vecMulVec (ch04b_locoError Xg Yg g) (ch04b_locoError Xg Yg g) *
      Xg g) *
    (Xᵀ * X)⁻¹

/-- ECON Result (4.22 inference with few heterogeneous clusters).
Arellano cluster-score outer-product matrix `Ω̂_n = ∑ g, vecMulVec (X_gᵀ *ᵥ ê_g) (X_gᵀ *ᵥ ê_g)` (4.54). -/
def ch04b_clusterOmegaHat {G k : ℕ} {ng : Fin G → ℕ}
    (Xg : ∀ g : Fin G, Matrix (Fin (ng g)) (Fin k) ℝ)
    (Yg : ∀ g : Fin G, Fin (ng g) → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  ∑ g : Fin G,
    Matrix.vecMulVec ((Xg g)ᵀ *ᵥ ch04b_clusterResid Xg Yg g)
      ((Xg g)ᵀ *ᵥ ch04b_clusterResid Xg Yg g)

/-- ECON Theorem 4.7.
Block-sum identities `(ch04b_clusterDesign Xg)ᵀ * ch04b_clusterDesign Xg = ∑ g, Xg gᵀ * Xg g` and
`(ch04b_clusterDesign Xg)ᵀ *ᵥ ch04b_clusterVec Yg = ∑ g, Xg gᵀ *ᵥ Yg g` (4.49). -/
private theorem ch04b_cluster_gram_and_rhs {G k : ℕ} {ng : Fin G → ℕ}
    (Xg : ∀ g : Fin G, Matrix (Fin (ng g)) (Fin k) ℝ)
    (Yg : ∀ g : Fin G, Fin (ng g) → ℝ) :
    (ch04b_clusterDesign Xg)ᵀ * ch04b_clusterDesign Xg = ∑ g : Fin G, (Xg g)ᵀ * Xg g ∧
      (ch04b_clusterDesign Xg)ᵀ *ᵥ ch04b_clusterVec Yg = ∑ g : Fin G, (Xg g)ᵀ *ᵥ Yg g := by
  refine ⟨?_, ?_⟩
  · ext a b
    simp only [ch04b_clusterDesign, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.sum_apply]
    exact Fintype.sum_sigma (f := fun p : Σ g : Fin G, Fin (ng g) => Xg p.1 p.2 a * Xg p.1 p.2 b)
  · ext a
    simp only [ch04b_clusterDesign, ch04b_clusterVec, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Matrix.of_apply, Finset.sum_apply]
    exact Fintype.sum_sigma (f := fun p : Σ g : Fin G, Fin (ng g) => Xg p.1 p.2 a * Yg p.1 p.2)

/-! ### Assumption 4.4, Mutually Independent Clusters -/

/-- ECON Assumption 4.4.
Mutual independence of cluster pairs `(Yg g, Xg g)` across clusters `g : Fin G` with cluster sizes
`ng : Fin G → ℕ`, without requiring identical distributions or equal cluster sizes across `g`. -/
structure Assumption4_4 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {G k : ℕ}
    (ng : Fin G → ℕ) (Yg : ∀ g : Fin G, Ω → Fin (ng g) → ℝ)
    (Xg : ∀ g : Fin G, Ω → Matrix (Fin (ng g)) (Fin k) ℝ) : Prop where
  measurable_Y : ∀ g, Measurable (Yg g)
  measurable_X : ∀ g i j, Measurable (fun ω => Xg g ω i j)
  indep_clusters : iIndepFun (fun g ω => (Yg g ω, fun i j => Xg g ω i j)) P

/-! ### Theorem 4.7, Clustered OLS Unbiasedness -/

/-- ECON Theorem 4.7.
Clustered OLS conditional unbiasedness:
(1) Fixed-design & cluster-sum representation (4.49): under `(ch04b_clusterDesign Xg).rank = k` and
`∫ y ⟨g, i⟩ ∂Q = (Xg g *ᵥ β) i`, `(∑ g, X_gᵀ X_g)⁻¹ *ᵥ (∑ g, X_gᵀ *ᵥ Y_g) = olsCoef X Y` and
`∫ olsCoef X y j ∂Q = β j`.
(2) Random-design independent-cluster conditioning: under `Assumption4_4 P ng Yg Xg` and cluster
strict exogeneity `P[e_{ig} | σ(X_g)] =ᵐ[P] 0` (4.50) with `Integrable e_{ig} P`, conditioning on
the full stacked design `mX = σ(X_1, ..., X_G)` satisfies `P[e_{ig} | mX] =ᵐ[P] 0`. -/
theorem theorem_4_7 {G k : ℕ} {ng : Fin G → ℕ} :
    (∀ {Xg : ∀ g : Fin G, Matrix (Fin (ng g)) (Fin k) ℝ}
      (_hX : (ch04b_clusterDesign Xg).rank = k),
      (∀ Yg : ∀ g : Fin G, Fin (ng g) → ℝ,
        (∑ g : Fin G, (Xg g)ᵀ * Xg g)⁻¹ *ᵥ (∑ g : Fin G, (Xg g)ᵀ *ᵥ Yg g) =
          Ch03.olsCoef (ch04b_clusterDesign Xg) (ch04b_clusterVec Yg)) ∧
      (∀ {Q : Measure ((Σ g : Fin G, Fin (ng g)) → ℝ)}
        (_hint : ∀ p : Σ g : Fin G, Fin (ng g), Integrable (fun y => y p) Q)
        {β : Fin k → ℝ}
        (_hmean : ∀ (g : Fin G) (i : Fin (ng g)), ∫ y, y ⟨g, i⟩ ∂Q = (Xg g *ᵥ β) i)
        (j : Fin k),
        ∫ y, Ch03.olsCoef (ch04b_clusterDesign Xg) y j ∂Q = β j)) ∧
    (∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {Yg : ∀ g : Fin G, Ω → Fin (ng g) → ℝ}
      {Xg : ∀ g : Fin G, Ω → Matrix (Fin (ng g)) (Fin k) ℝ}
      (_hA : Assumption4_4 P ng Yg Xg)
      {β : Fin k → ℝ}
      (_hint_e : ∀ (g : Fin G) (i : Fin (ng g)),
        Integrable (fun ω => Yg g ω i - (Xg g ω *ᵥ β) i) P)
      (_hexog : ∀ (g : Fin G) (i : Fin (ng g)),
        P[fun ω => Yg g ω i - (Xg g ω *ᵥ β) i |
          MeasurableSpace.comap (fun ω r a => Xg g ω r a) inferInstance] =ᵐ[P] 0)
      (g : Fin G) (i : Fin (ng g)),
      P[fun ω => Yg g ω i - (Xg g ω *ᵥ β) i |
        MeasurableSpace.comap (fun ω h r a => Xg h ω r a) inferInstance] =ᵐ[P] 0) := by
  refine ⟨?_, ?_⟩
  · intro Xg hX
    set X := ch04b_clusterDesign Xg
    have hXpd : (Xᵀ * X).PosDef := ch04b_posDef_of_rank (by simpa using hX)
    have hudet : IsUnit (Xᵀ * X).det := (Matrix.isUnit_iff_isUnit_det _).mp hXpd.isUnit
    refine ⟨fun Yg => ?_, fun {Q} hint {β} hmean j => ?_⟩
    · obtain ⟨hG, hR⟩ := ch04b_cluster_gram_and_rhs Xg Yg
      rw [← hG, ← hR, Ch03.olsCoef]
    · let A : Matrix (Fin k) (Σ g : Fin G, Fin (ng g)) ℝ := (Xᵀ * X)⁻¹ * Xᵀ
      have hcoef : ∀ y, Ch03.olsCoef X y = A *ᵥ y :=
        fun y => by simp [Ch03.olsCoef, A, Matrix.mulVec_mulVec]
      simp_rw [hcoef]
      rw [(ch04b_integral_mulVec hint A j).2]
      have hmean_vec : (fun p : Σ g : Fin G, Fin (ng g) => ∫ y, y p ∂Q) = X *ᵥ β := by
        ext ⟨g, i⟩; rw [hmean g i]; rfl
      rw [hmean_vec]
      dsimp [A]
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hudet,
        Matrix.one_mulVec]
  · intro Ω m₀ P _ Yg Xg hA β hint_e hexog g i
    let φ₁ : Ω → Fin (ng g) → Fin k → ℝ := fun ω r a => Xg g ω r a
    let S_other : Finset (Fin G) := Finset.univ.erase g
    let φ₂ : Ω → ∀ h : S_other, Fin (ng h.1) → Fin k → ℝ := fun ω h r a => Xg h.1 ω r a
    have hφ₁ : Measurable φ₁ :=
      Measurable.of_eval fun r => Measurable.of_eval fun a => hA.measurable_X g r a
    have hφ₂ : Measurable φ₂ :=
      Measurable.of_eval fun h => Measurable.of_eval fun r =>
        Measurable.of_eval fun a => hA.measurable_X h.1 r a
    have hZ_meas : ∀ h : Fin G, Measurable (fun ω => (Yg h ω, fun r a => Xg h ω r a)) :=
      fun h => (hA.measurable_Y h).prodMk
        (Measurable.of_eval fun r => Measurable.of_eval fun a => hA.measurable_X h r a)
    have hdisj : Disjoint ({g} : Finset (Fin G)) S_other := Finset.disjoint_singleton_left.mpr
      (Finset.notMem_erase g Finset.univ)
    have hind_raw := hA.indep_clusters.indepFun_finset {g} S_other hdisj hZ_meas
    let Dom_g := ∀ h : ({g} : Finset (Fin G)), (Fin (ng h.1) → ℝ) × (Fin (ng h.1) → Fin k → ℝ)
    let ψ_left : Dom_g → ℝ × (Fin (ng g) → Fin k → ℝ) :=
      fun u =>
        let p := u ⟨g, Finset.mem_singleton_self g⟩
        (p.1 i - ∑ a : Fin k, p.2 i a * β a, p.2)
    let ψ_right : ((∀ h : S_other, (Fin (ng h.1) → ℝ) × (Fin (ng h.1) → Fin k → ℝ)) →
        (∀ h : S_other, Fin (ng h.1) → Fin k → ℝ)) :=
      fun v h => (v h).2
    have hψ_left : Measurable ψ_left := by
      have hp : Measurable (fun u : Dom_g => u ⟨g, Finset.mem_singleton_self g⟩) :=
        measurable_pi_apply (⟨g, Finset.mem_singleton_self g⟩ : ({g} : Finset (Fin G)))
      have hp1 : Measurable (fun u : Dom_g => (u ⟨g, Finset.mem_singleton_self g⟩).1 i) :=
        (measurable_pi_apply i).comp (measurable_fst.comp hp)
      have hp2 : Measurable (fun u : Dom_g => (u ⟨g, Finset.mem_singleton_self g⟩).2) :=
        measurable_snd.comp hp
      have hlin : Measurable (fun u : Dom_g => ∑ a : Fin k,
          (u ⟨g, Finset.mem_singleton_self g⟩).2 i a * β a) :=
        Finset.measurable_sum Finset.univ fun a _ =>
          (((measurable_pi_apply a).comp ((measurable_pi_apply i).comp hp2)).mul measurable_const)
      exact (hp1.sub hlin).prodMk hp2
    have hψ_right : Measurable ψ_right :=
      Measurable.of_eval fun h => measurable_snd.comp (measurable_pi_apply h)
    have hind_ef : IndepFun (fun ω => (Yg g ω i - (Xg g ω *ᵥ β) i, φ₁ ω)) φ₂ P :=
      hind_raw.comp hψ_left hψ_right
    have hmX_eq : MeasurableSpace.comap (fun ω h r a => Xg h ω r a) inferInstance =
        MeasurableSpace.comap (fun ω => (φ₁ ω, φ₂ ω)) inferInstance := by
      -- Mutual measurability of `X_all` and `(φ₁, φ₂)` constructs both `comap` inclusions
      let toPair : (∀ h : Fin G, Fin (ng h) → Fin k → ℝ) →
          (Fin (ng g) → Fin k → ℝ) × (∀ h : S_other, Fin (ng h.1) → Fin k → ℝ) :=
        fun w => (w g, fun h => w h.1)
      let fromPair : (Fin (ng g) → Fin k → ℝ) × (∀ h : S_other, Fin (ng h.1) → Fin k → ℝ) →
          (∀ h : Fin G, Fin (ng h) → Fin k → ℝ) :=
        fun p h => if hh : h = g then hh ▸ p.1 else p.2 ⟨h, Finset.mem_erase.mpr ⟨hh, Finset.mem_univ h⟩⟩
      have hto : Measurable toPair :=
        (measurable_pi_apply g).prodMk (Measurable.of_eval fun h => measurable_pi_apply h.1)
      have hfrom : Measurable fromPair := by
        refine Measurable.of_eval fun h => ?_
        by_cases hh : h = g
        · subst hh
          have hfn : (fun p => fromPair p h) = Prod.fst := by ext p; simp [fromPair]
          rw [hfn]; exact measurable_fst
        · have hfn : (fun p => fromPair p h) =
              (fun f : ∀ s : S_other, Fin (ng s.1) → Fin k → ℝ =>
                f ⟨h, Finset.mem_erase.mpr ⟨hh, Finset.mem_univ h⟩⟩) ∘ Prod.snd := by
            ext p; simp [fromPair, hh]
          rw [hfn]
          exact (measurable_pi_apply
            (⟨h, Finset.mem_erase.mpr ⟨hh, Finset.mem_univ h⟩⟩ : S_other)).comp measurable_snd
      apply le_antisymm
      · have hcomp : (fun ω h r a => Xg h ω r a) = fromPair ∘ (fun ω => (φ₁ ω, φ₂ ω)) := by
          ext ω h r a
          by_cases hh : h = g
          · subst hh; simp [fromPair, φ₁]
          · simp [fromPair, hh, φ₂]
        rw [hcomp, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono hfrom.comap_le
      · have hcomp : (fun ω => (φ₁ ω, φ₂ ω)) = toPair ∘ (fun ω h r a => Xg h ω r a) := rfl
        rw [hcomp, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono hto.comap_le
    rw [hmX_eq]
    exact (ch04b_condExp_comap_indep hφ₁ hφ₂ (hint_e g i) hind_ef).trans (hexog g i)

/-! ### Section 4.21 (Clustered OLS Variance, Moulton, LOCO and CR3) -/

/-- ECON Result (4.21 conditional variance of clustered OLS).
Under full column rank `(ch04b_clusterDesign Xg).rank = k`, `L²(Q)` outcomes, mutual independence
across clusters `iIndepFun (fun g y i => y ⟨g, i⟩) Q`, and within-cluster covariance matrices
`Sg g i ℓ = cov(y ⟨g, i⟩, y ⟨g, ℓ⟩)`:
(1) Cross-cluster covariances vanish: `g₁ ≠ g₂ → cov(y ⟨g₁, i₁⟩, y ⟨g₂, i₂⟩) = 0`.
(2) Clustered score covariance (4.51): `cov((∑ g, X_gᵀ y_g)_a, (∑ g, X_gᵀ y_g)_b) = (∑ g, X_gᵀ S_g X_g)_{ab}`.
(3) Clustered OLS covariance (4.52):
`cov(olsCoef X · a, olsCoef X · b) = ((Xᵀ * X)⁻¹ * (∑ g, X_gᵀ S_g X_g) * (Xᵀ * X)⁻¹) a b`. -/
theorem result_4_21_conditional_variance_clustered_ols {G k : ℕ} {ng : Fin G → ℕ}
    {Xg : ∀ g : Fin G, Matrix (Fin (ng g)) (Fin k) ℝ}
    (_hX : (ch04b_clusterDesign Xg).rank = k)
    {Q : Measure ((Σ g : Fin G, Fin (ng g)) → ℝ)} [IsProbabilityMeasure Q]
    (hL2 : ∀ p : Σ g : Fin G, Fin (ng g), MemLp (fun y => y p) 2 Q)
    (hind : iIndepFun (fun (g : Fin G) (y : (Σ g : Fin G, Fin (ng g)) → ℝ) (i : Fin (ng g)) =>
      y ⟨g, i⟩) Q)
    {Sg : ∀ g : Fin G, Matrix (Fin (ng g)) (Fin (ng g)) ℝ}
    (hSg : ∀ (g : Fin G) (i ℓ : Fin (ng g)),
      covariance (fun y => y ⟨g, i⟩) (fun y => y ⟨g, ℓ⟩) Q = Sg g i ℓ) :
    let X := ch04b_clusterDesign Xg
    (∀ {g₁ g₂ : Fin G}, g₁ ≠ g₂ → ∀ (i₁ : Fin (ng g₁)) (i₂ : Fin (ng g₂)),
        covariance (fun y => y ⟨g₁, i₁⟩) (fun y => y ⟨g₂, i₂⟩) Q = 0) ∧
      (∀ a b : Fin k,
        covariance (fun y => (∑ g : Fin G, (Xg g)ᵀ *ᵥ fun i => y ⟨g, i⟩) a)
          (fun y => (∑ g : Fin G, (Xg g)ᵀ *ᵥ fun i => y ⟨g, i⟩) b) Q =
          (∑ g : Fin G, (Xg g)ᵀ * Sg g * Xg g) a b) ∧
      (∀ a b : Fin k,
        covariance (fun y => Ch03.olsCoef X y a) (fun y => Ch03.olsCoef X y b) Q =
          ((Xᵀ * X)⁻¹ * (∑ g : Fin G, (Xg g)ᵀ * Sg g * Xg g) * (Xᵀ * X)⁻¹) a b) := by
  intro X
  have hcross : ∀ {g₁ g₂ : Fin G}, g₁ ≠ g₂ → ∀ (i₁ : Fin (ng g₁)) (i₂ : Fin (ng g₂)),
      covariance (fun y => y ⟨g₁, i₁⟩) (fun y => y ⟨g₂, i₂⟩) Q = 0 := by
    intro g₁ g₂ hne i₁ i₂
    have hind12 := (hind.indepFun hne).comp (measurable_pi_apply i₁) (measurable_pi_apply i₂)
    exact hind12.covariance_eq_zero (hL2 ⟨g₁, i₁⟩) (hL2 ⟨g₂, i₂⟩)
  let D : Matrix (Σ g : Fin G, Fin (ng g)) (Σ g : Fin G, Fin (ng g)) ℝ :=
    Matrix.of fun p₁ p₂ => if h : p₁.1 = p₂.1 then Sg p₁.1 p₁.2 (h ▸ p₂.2) else 0
  have hcov_D : ∀ p₁ p₂ : Σ g : Fin G, Fin (ng g),
      covariance (fun y => y p₁) (fun y => y p₂) Q = D p₁ p₂ := by
    rintro ⟨g₁, i₁⟩ ⟨g₂, i₂⟩
    by_cases h : g₁ = g₂
    · subst h; simp [D, hSg g₁ i₁ i₂]
    · simp [D, h, hcross h i₁ i₂]
  have hXDX : Xᵀ * D * X = ∑ g : Fin G, (Xg g)ᵀ * Sg g * Xg g := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sum_apply]
    rw [Fintype.sum_sigma (f := fun p₂ : Σ g : Fin G, Fin (ng g) =>
      (∑ p₁ : Σ g : Fin G, Fin (ng g), X p₁ a * D p₁ p₂) * X p₂ b)]
    refine Finset.sum_congr rfl fun g _ => ?_
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    simp only [Finset.sum_mul]
    rw [Fintype.sum_sigma (f := fun p₁ : Σ g' : Fin G, Fin (ng g') =>
      X p₁ a * D p₁ ⟨g, ℓ⟩ * X ⟨g, ℓ⟩ b), Finset.sum_eq_single g]
    · simp only [D, Matrix.of_apply, ↓reduceDIte, X, ch04b_clusterDesign]
    · intro g' _ hg'
      refine Finset.sum_eq_zero fun i' _ => ?_
      have hne : g' ≠ g := hg'
      simp [D, hne]
    · intro hg; exact absurd (Finset.mem_univ g) hg
  refine ⟨hcross, fun a b => ?_, fun a b => ?_⟩
  · have hscore_eq : ∀ y : (Σ g : Fin G, Fin (ng g)) → ℝ,
        (∑ g : Fin G, (Xg g)ᵀ *ᵥ fun i => y ⟨g, i⟩) = Xᵀ *ᵥ y :=
      fun y => (ch04b_cluster_gram_and_rhs Xg (fun g i => y ⟨g, i⟩)).2.symm
    simp_rw [hscore_eq]
    rw [(ch04b_covariance_mulVec hL2 hcov_D Xᵀ Xᵀ a b).2, Matrix.transpose_transpose, hXDX]
  · let A : Matrix (Fin k) (Σ g : Fin G, Fin (ng g)) ℝ := (Xᵀ * X)⁻¹ * Xᵀ
    have hcoef : ∀ y, Ch03.olsCoef X y = A *ᵥ y :=
      fun y => by simp [Ch03.olsCoef, A, Matrix.mulVec_mulVec]
    simp_rw [hcoef]
    rw [(ch04b_covariance_mulVec hL2 hcov_D A A a b).2]
    dsimp [A]
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, ch04b_gram_inv_transpose X]
    calc ((Xᵀ * X)⁻¹ * Xᵀ * D * (X * (Xᵀ * X)⁻¹)) a b
      _ = ((Xᵀ * X)⁻¹ * (Xᵀ * D * X) * (Xᵀ * X)⁻¹) a b := by simp only [Matrix.mul_assoc]
      _ = ((Xᵀ * X)⁻¹ * (∑ g : Fin G, (Xg g)ᵀ * Sg g * Xg g) * (Xᵀ * X)⁻¹) a b := by rw [hXDX]

/-- ECON Result (4.21 conditional variance of clustered OLS).
Uncorrelated-clusters form of `result_4_21_conditional_variance_clustered_ols`: the cross-cluster
independence hypothesis `iIndepFun` is replaced by zero cross-cluster covariances
`cov(y ⟨g₁, i₁⟩, y ⟨g₂, i₂⟩) = 0` for `g₁ ≠ g₂`, the only property that (4.51) and (4.52) use
(compare `result_4_21_conservative_cr3_covariance_estimator`). The full-rank hypothesis is not
needed for the identities, because both sides use the same `(Xᵀ * X)⁻¹`. Conclusions:
(1) clustered score covariance (4.51)
`cov((∑ g, X_gᵀ y_g)_a, (∑ g, X_gᵀ y_g)_b) = (∑ g, X_gᵀ S_g X_g)_{ab}`, and
(2) clustered OLS covariance (4.52)
`cov(olsCoef X · a, olsCoef X · b) = ((Xᵀ * X)⁻¹ * (∑ g, X_gᵀ S_g X_g) * (Xᵀ * X)⁻¹) a b`. -/
theorem result_4_21_conditional_variance_clustered_ols_of_uncorrelated
    {G k : ℕ} {ng : Fin G → ℕ}
    {Xg : ∀ g : Fin G, Matrix (Fin (ng g)) (Fin k) ℝ}
    {Q : Measure ((Σ g : Fin G, Fin (ng g)) → ℝ)} [IsProbabilityMeasure Q]
    (hL2 : ∀ p : Σ g : Fin G, Fin (ng g), MemLp (fun y => y p) 2 Q)
    (hcross : ∀ {g₁ g₂ : Fin G}, g₁ ≠ g₂ → ∀ (i₁ : Fin (ng g₁)) (i₂ : Fin (ng g₂)),
      covariance (fun y => y ⟨g₁, i₁⟩) (fun y => y ⟨g₂, i₂⟩) Q = 0)
    {Sg : ∀ g : Fin G, Matrix (Fin (ng g)) (Fin (ng g)) ℝ}
    (hSg : ∀ (g : Fin G) (i ℓ : Fin (ng g)),
      covariance (fun y => y ⟨g, i⟩) (fun y => y ⟨g, ℓ⟩) Q = Sg g i ℓ) :
    let X := ch04b_clusterDesign Xg
    (∀ a b : Fin k,
        covariance (fun y => (∑ g : Fin G, (Xg g)ᵀ *ᵥ fun i => y ⟨g, i⟩) a)
          (fun y => (∑ g : Fin G, (Xg g)ᵀ *ᵥ fun i => y ⟨g, i⟩) b) Q =
          (∑ g : Fin G, (Xg g)ᵀ * Sg g * Xg g) a b) ∧
      (∀ a b : Fin k,
        covariance (fun y => Ch03.olsCoef X y a) (fun y => Ch03.olsCoef X y b) Q =
          ((Xᵀ * X)⁻¹ * (∑ g : Fin G, (Xg g)ᵀ * Sg g * Xg g) * (Xᵀ * X)⁻¹) a b) := by
  intro X
  -- Covariance of two linear maps of `y` under a covariance matrix `D`
  have hlin : ∀ {D : Matrix (Σ g : Fin G, Fin (ng g)) (Σ g : Fin G, Fin (ng g)) ℝ},
      (∀ p₁ p₂, covariance (fun y => y p₁) (fun y => y p₂) Q = D p₁ p₂) →
      ∀ (A B : Matrix (Fin k) (Σ g : Fin G, Fin (ng g)) ℝ) (a b : Fin k),
        covariance (fun y => (A *ᵥ y) a) (fun y => (B *ᵥ y) b) Q = (A * D * Bᵀ) a b := by
    intro D hcov A B a b
    have hA_eq : (fun y : (Σ g : Fin G, Fin (ng g)) → ℝ => (A *ᵥ y) a) =
        fun y => ∑ p, A a p * y p := by
      ext y; simp [Matrix.mulVec, dotProduct]
    have hB_eq : (fun y : (Σ g : Fin G, Fin (ng g)) → ℝ => (B *ᵥ y) b) =
        fun y => ∑ q, B b q * y q := by
      ext y; simp [Matrix.mulVec, dotProduct]
    rw [hA_eq, hB_eq,
      covariance_fun_sum_fun_sum (fun p => (hL2 p).const_mul (A a p))
        (fun q => (hL2 q).const_mul (B b q))]
    have hrhs : (A * D * Bᵀ) a b = ∑ p, ∑ q, A a p * D p q * B b q := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hrhs]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [covariance_const_mul_left, covariance_const_mul_right, hcov p q]
    ring
  -- Block-diagonal covariance matrix of the stacked outcome vector
  let D : Matrix (Σ g : Fin G, Fin (ng g)) (Σ g : Fin G, Fin (ng g)) ℝ :=
    Matrix.of fun p₁ p₂ => if h : p₁.1 = p₂.1 then Sg p₁.1 p₁.2 (h ▸ p₂.2) else 0
  have hcov_D : ∀ p₁ p₂ : Σ g : Fin G, Fin (ng g),
      covariance (fun y => y p₁) (fun y => y p₂) Q = D p₁ p₂ := by
    rintro ⟨g₁, i₁⟩ ⟨g₂, i₂⟩
    by_cases h : g₁ = g₂
    · subst h; simp [D, hSg g₁ i₁ i₂]
    · simp [D, h, hcross h i₁ i₂]
  have hXDX : Xᵀ * D * X = ∑ g : Fin G, (Xg g)ᵀ * Sg g * Xg g := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sum_apply]
    rw [Fintype.sum_sigma (f := fun p₂ : Σ g : Fin G, Fin (ng g) =>
      (∑ p₁ : Σ g : Fin G, Fin (ng g), X p₁ a * D p₁ p₂) * X p₂ b)]
    refine Finset.sum_congr rfl fun g _ => ?_
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    simp only [Finset.sum_mul]
    rw [Fintype.sum_sigma (f := fun p₁ : Σ g' : Fin G, Fin (ng g') =>
      X p₁ a * D p₁ ⟨g, ℓ⟩ * X ⟨g, ℓ⟩ b), Finset.sum_eq_single g]
    · simp only [D, Matrix.of_apply, ↓reduceDIte, X, ch04b_clusterDesign]
    · intro g' _ hg'
      refine Finset.sum_eq_zero fun i' _ => ?_
      have hne : g' ≠ g := hg'
      simp [D, hne]
    · intro hg; exact absurd (Finset.mem_univ g) hg
  have hsymm : ((Xᵀ * X)⁻¹)ᵀ = (Xᵀ * X)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose]
  refine ⟨fun a b => ?_, fun a b => ?_⟩
  · have hscore_eq : ∀ y : (Σ g : Fin G, Fin (ng g)) → ℝ,
        (∑ g : Fin G, (Xg g)ᵀ *ᵥ fun i => y ⟨g, i⟩) = Xᵀ *ᵥ y := by
      intro y; ext c
      simp only [X, ch04b_clusterDesign, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Matrix.of_apply, Finset.sum_apply]
      exact (Fintype.sum_sigma (f := fun p : Σ g : Fin G, Fin (ng g) => Xg p.1 p.2 c * y p)).symm
    simp_rw [hscore_eq]
    rw [hlin hcov_D Xᵀ Xᵀ a b, Matrix.transpose_transpose, hXDX]
  · let A : Matrix (Fin k) (Σ g : Fin G, Fin (ng g)) ℝ := (Xᵀ * X)⁻¹ * Xᵀ
    have hcoef : ∀ y, Ch03.olsCoef X y = A *ᵥ y :=
      fun y => by simp [Ch03.olsCoef, A, Matrix.mulVec_mulVec]
    simp_rw [hcoef]
    rw [hlin hcov_D A A a b]
    dsimp [A]
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, hsymm]
    calc ((Xᵀ * X)⁻¹ * Xᵀ * D * (X * (Xᵀ * X)⁻¹)) a b
      _ = ((Xᵀ * X)⁻¹ * (Xᵀ * D * X) * (Xᵀ * X)⁻¹) a b := by simp only [Matrix.mul_assoc]
      _ = ((Xᵀ * X)⁻¹ * (∑ g : Fin G, (Xg g)ᵀ * Sg g * Xg g) * (Xᵀ * X)⁻¹) a b := by rw [hXDX]

/-- ECON Result (4.21 Moulton variance formula).
Moulton (1990) variance formula (4.53): for `G` equal-sized clusters (`ng g = N`), equicorrelated
within-cluster covariance `S_g = σ² • ((1 - ρ) • 1 + ρ • J)` where `J = of (fun _ _ => 1)`, and
cluster-invariant regressors `Xg g i j = xg g j` with `(ch04b_clusterDesign Xg).rank = k`:
(1) `J *ᵥ 1 = N • 1`,
(2) `∑ g, X_gᵀ S_g X_g = (σ² * (1 + ρ * (N - 1))) • (Xᵀ * X)`, and
(3) `(Xᵀ * X)⁻¹ * (∑ g, X_gᵀ S_g X_g) * (Xᵀ * X)⁻¹ = (σ² * (1 + ρ * (N - 1))) • (Xᵀ * X)⁻¹`. -/
theorem result_4_21_moulton_variance_formula {G N k : ℕ}
    (xg : Fin G → Fin k → ℝ) (σ2 ρ : ℝ) :
    let J : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun _ _ => 1
    let Sg : Fin G → Matrix (Fin N) (Fin N) ℝ :=
      fun _ => σ2 • ((1 - ρ) • (1 : Matrix (Fin N) (Fin N) ℝ) + ρ • J)
    let Xg : ∀ _ : Fin G, Matrix (Fin N) (Fin k) ℝ := fun g => Matrix.of fun _ j => xg g j
    let X := ch04b_clusterDesign Xg
    J *ᵥ (1 : Fin N → ℝ) = (N : ℝ) • (1 : Fin N → ℝ) ∧
      (∑ g : Fin G, (Xg g)ᵀ * Sg g * Xg g) =
        (σ2 * (1 + ρ * ((N : ℝ) - 1))) • (Xᵀ * X) ∧
      (X.rank = k →
        (Xᵀ * X)⁻¹ * (∑ g : Fin G, (Xg g)ᵀ * Sg g * Xg g) * (Xᵀ * X)⁻¹ =
          (σ2 * (1 + ρ * ((N : ℝ) - 1))) • (Xᵀ * X)⁻¹) := by
  intro J Sg Xg X
  have hJ1 : J *ᵥ (1 : Fin N → ℝ) = (N : ℝ) • (1 : Fin N → ℝ) := by
    ext i; simp [J, Matrix.mulVec, dotProduct]
  have hXtX : Xᵀ * X = (N : ℝ) • ∑ g : Fin G, Matrix.vecMulVec (xg g) (xg g) := by
    rw [(ch04b_cluster_gram_and_rhs Xg (fun _ _ => 0)).1]
    ext a b
    simp only [Xg, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.of_apply, Matrix.vecMulVec_apply, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
  have hcluster_g : ∀ g : Fin G,
      (Xg g)ᵀ * Sg g * Xg g =
        (σ2 * (1 + ρ * ((N : ℝ) - 1)) * (N : ℝ)) • Matrix.vecMulVec (xg g) (xg g) := by
    intro g
    ext a b
    have h1 : ((Xg g)ᵀ * (1 : Matrix (Fin N) (Fin N) ℝ) * Xg g) a b =
        (N : ℝ) * (xg g a * xg g b) := by
      rw [Matrix.mul_one]
      simp [Xg, Matrix.mul_apply]
    have hJ : ((Xg g)ᵀ * J * Xg g) a b = (N : ℝ) ^ 2 * (xg g a * xg g b) := by
      simp only [Xg, J, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
      simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hexp : (Xg g)ᵀ * Sg g * Xg g =
        (σ2 * (1 - ρ)) • ((Xg g)ᵀ * (1 : Matrix (Fin N) (Fin N) ℝ) * Xg g) +
          (σ2 * ρ) • ((Xg g)ᵀ * J * Xg g) := by
      dsimp [Sg]
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
        smul_add, smul_smul, smul_smul]
    rw [hexp, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
      h1, hJ, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]
    ring
  have hOmega : (∑ g : Fin G, (Xg g)ᵀ * Sg g * Xg g) =
      (σ2 * (1 + ρ * ((N : ℝ) - 1))) • (Xᵀ * X) := by
    simp_rw [hcluster_g, ← Finset.smul_sum, hXtX, smul_smul]
  refine ⟨hJ1, hOmega, fun hX => ?_⟩
  have hXpd : (Xᵀ * X).PosDef := ch04b_posDef_of_rank (by simpa using hX)
  have hudet : IsUnit (Xᵀ * X).det := (Matrix.isUnit_iff_isUnit_det _).mp hXpd.isUnit
  rw [hOmega, Matrix.mul_smul, Matrix.smul_mul, Matrix.nonsing_inv_mul _ hudet, Matrix.one_mul]

/-- ECON Result (4.21 leave-one-cluster-out identities).
Cluster-deletion Woodbury / Sherman-Morrison identities (4.57) and (4.58) under
`(ch04b_clusterDesign Xg).rank = k`:
(1) `IsUnit (1 - H_{gg}) ↔ IsUnit (Xᵀ * X - X_gᵀ * X_g)`.
(2) Under `IsUnit (1 - H_{gg})`,
`ch04b_locoError Xg Yg g = (1 - H_{gg})⁻¹ *ᵥ ch04b_clusterResid Xg Yg g` (4.57),
`ch04b_locoCoef Xg Yg g = olsCoef X Y - (Xᵀ * X)⁻¹ *ᵥ (X_gᵀ *ᵥ ch04b_locoError Xg Yg g)` (4.58), and
`olsCoef X Y - ch04b_locoCoef Xg Yg g = (Xᵀ * X)⁻¹ *ᵥ (X_gᵀ *ᵥ ((1 - H_{gg})⁻¹ *ᵥ ê_g))`. -/
theorem result_4_21_leave_one_cluster_out {G k : ℕ} {ng : Fin G → ℕ}
    {Xg : ∀ g : Fin G, Matrix (Fin (ng g)) (Fin k) ℝ}
    (hX : (ch04b_clusterDesign Xg).rank = k)
    (Yg : ∀ g : Fin G, Fin (ng g) → ℝ) (g : Fin G) :
    let X := ch04b_clusterDesign Xg
    let Y := ch04b_clusterVec Yg
    let Hgg := ch04b_clusterLevBlock Xg g
    (IsUnit (1 - Hgg) ↔ IsUnit (Xᵀ * X - (Xg g)ᵀ * Xg g)) ∧
      (IsUnit (1 - Hgg) →
        ch04b_locoError Xg Yg g = (1 - Hgg)⁻¹ *ᵥ ch04b_clusterResid Xg Yg g ∧
        ch04b_locoCoef Xg Yg g =
          Ch03.olsCoef X Y - (Xᵀ * X)⁻¹ *ᵥ ((Xg g)ᵀ *ᵥ ch04b_locoError Xg Yg g) ∧
        Ch03.olsCoef X Y - ch04b_locoCoef Xg Yg g =
          (Xᵀ * X)⁻¹ *ᵥ ((Xg g)ᵀ *ᵥ ((1 - Hgg)⁻¹ *ᵥ ch04b_clusterResid Xg Yg g))) := by
  intro X Y Hgg
  have hXpd : (Xᵀ * X).PosDef := ch04b_posDef_of_rank (by simpa using hX)
  have huG : IsUnit (Xᵀ * X) := hXpd.isUnit
  have hudetG : IsUnit (Xᵀ * X).det := (Matrix.isUnit_iff_isUnit_det _).mp huG
  -- Determinant identity `(XᵀX - XgᵀXg).det = (XᵀX).det * (1 - Hgg).det`
  have hdet_rel : (Xᵀ * X - (Xg g)ᵀ * Xg g).det = (Xᵀ * X).det * (1 - Hgg).det := by
    have hfac : Xᵀ * X - (Xg g)ᵀ * Xg g =
        (Xᵀ * X) * (1 - ((Xᵀ * X)⁻¹ * (Xg g)ᵀ) * Xg g) := by
      rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ hudetG, Matrix.one_mul]
    have hcomm : (1 - ((Xᵀ * X)⁻¹ * (Xg g)ᵀ) * Xg g).det = (1 - Hgg).det := by
      rw [Matrix.det_one_sub_mul_comm ((Xᵀ * X)⁻¹ * (Xg g)ᵀ) (Xg g)]
      dsimp [Hgg, ch04b_clusterLevBlock]
      rw [Matrix.mul_assoc]
    rw [hfac, Matrix.det_mul, hcomm]
  have hunit_iff : IsUnit (1 - Hgg) ↔ IsUnit (Xᵀ * X - (Xg g)ᵀ * Xg g) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, hdet_rel]
    exact ⟨fun h => hudetG.mul h, fun h => isUnit_of_mul_isUnit_right h⟩
  refine ⟨hunit_iff, fun huH => ?_⟩
  have huDel : IsUnit (Xᵀ * X - (Xg g)ᵀ * Xg g) := hunit_iff.mp huH
  have hudetDel : IsUnit (Xᵀ * X - (Xg g)ᵀ * Xg g).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp huDel
  have hudetH : IsUnit (1 - Hgg).det := (Matrix.isUnit_iff_isUnit_det _).mp huH
  -- Algebraic proof of (4.58) without needing explicit Woodbury expansion:
  -- `(XᵀX - XgᵀXg) *ᵥ β̂_{(-g)} = XᵀY - XgᵀYg`
  have hdel_norm : (Xᵀ * X - (Xg g)ᵀ * Xg g) *ᵥ ch04b_locoCoef Xg Yg g =
      Xᵀ *ᵥ Y - (Xg g)ᵀ *ᵥ Yg g := by
    unfold ch04b_locoCoef
    change (Xᵀ * X - (Xg g)ᵀ * Xg g) *ᵥ ((Xᵀ * X - (Xg g)ᵀ * Xg g)⁻¹ *ᵥ _) = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hudetDel, Matrix.one_mulVec]
  -- Expand LHS: `(XᵀX) *ᵥ β̂_{(-g)} = XᵀY - Xgᵀ *ᵥ (Yg - Xg *ᵥ β̂_{(-g)}) = XᵀY - Xgᵀ *ᵥ ẽ_g`
  have hG_loco : (Xᵀ * X) *ᵥ ch04b_locoCoef Xg Yg g =
      Xᵀ *ᵥ Y - (Xg g)ᵀ *ᵥ ch04b_locoError Xg Yg g := by
    have h1 := hdel_norm
    rw [Matrix.sub_mulVec] at h1
    have h2 : (Xᵀ * X) *ᵥ ch04b_locoCoef Xg Yg g =
        Xᵀ *ᵥ Y - (Xg g)ᵀ *ᵥ Yg g + ((Xg g)ᵀ * Xg g) *ᵥ ch04b_locoCoef Xg Yg g :=
      eq_add_of_sub_eq h1
    rw [h2, ← Matrix.mulVec_mulVec (ch04b_locoCoef Xg Yg g) ((Xg g)ᵀ) (Xg g)]
    unfold ch04b_locoError
    rw [Matrix.mulVec_sub]
    abel
  -- Multiply both sides by `(XᵀX)⁻¹` to get (4.58)!
  have h458 : ch04b_locoCoef Xg Yg g =
      Ch03.olsCoef X Y - (Xᵀ * X)⁻¹ *ᵥ ((Xg g)ᵀ *ᵥ ch04b_locoError Xg Yg g) := by
    have hmul := congr_arg ((Xᵀ * X)⁻¹ *ᵥ ·) hG_loco
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hudetG, Matrix.one_mulVec,
      Matrix.mulVec_sub] at hmul
    exact hmul
  -- Pre-multiply (4.58) by `Xg g` and subtract from `Yg g` to get `(1 - Hgg) *ᵥ ẽ_g = ê_g`!
  have hH_etilde : (1 - Hgg) *ᵥ ch04b_locoError Xg Yg g = ch04b_clusterResid Xg Yg g := by
    have hsub : ch04b_locoError Xg Yg g =
        ch04b_clusterResid Xg Yg g + Hgg *ᵥ ch04b_locoError Xg Yg g := by
      nth_rw 1 [ch04b_locoError]
      unfold ch04b_clusterResid
      rw [h458, Matrix.mulVec_sub, sub_sub_eq_add_sub, add_comm]
      dsimp only [Hgg, ch04b_clusterLevBlock, X, Y]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      abel
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    exact sub_eq_of_eq_add hsub
  have h457 : ch04b_locoError Xg Yg g = (1 - Hgg)⁻¹ *ᵥ ch04b_clusterResid Xg Yg g := by
    rw [← hH_etilde, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hudetH, Matrix.one_mulVec]
  have hdiff : Ch03.olsCoef X Y - ch04b_locoCoef Xg Yg g =
      (Xᵀ * X)⁻¹ *ᵥ ((Xg g)ᵀ *ᵥ ((1 - Hgg)⁻¹ *ᵥ ch04b_clusterResid Xg Yg g)) := by
    rw [h458, sub_sub_cancel, h457]
  exact ⟨h457, h458, hdiff⟩

/-- ECON Result (4.21 conservative CR3 covariance estimator).
Under `(ch04b_clusterDesign Xg).rank = k`, `∀ g, (ch04b_deletedClusterDesign Xg g).rank = k`,
`L²(Q)` outcomes with mean `(Xg g *ᵥ β) i`, cross-cluster uncorrelatedness, and within-cluster
covariance `Sg g`:
(1) `CR3` equals the uncentered delete-one-cluster outer-product sum
`∑ g, vecMulVec (olsCoef X Y - locoCoef Xg Yg g) (olsCoef X Y - locoCoef Xg Yg g)`,
(2) `E[CR3] = V + (Xᵀ * X)⁻¹ * (∑ g, (X_gᵀ X_g) * V_{(-g)} * (X_gᵀ X_g)) * (Xᵀ * X)⁻¹`, and
(3) `V ≤ E[CR3]` in the Loewner order (`MatrixOrder`). -/
theorem result_4_21_conservative_cr3_covariance_estimator {G k : ℕ} {ng : Fin G → ℕ}
    {Xg : ∀ g : Fin G, Matrix (Fin (ng g)) (Fin k) ℝ}
    (hX : (ch04b_clusterDesign Xg).rank = k)
    (hXdel : ∀ g : Fin G, (ch04b_deletedClusterDesign Xg g).rank = k)
    {Q : Measure ((Σ g : Fin G, Fin (ng g)) → ℝ)} [IsProbabilityMeasure Q]
    (hL2 : ∀ p : Σ g : Fin G, Fin (ng g), MemLp (fun y => y p) 2 Q)
    {β : Fin k → ℝ}
    (hmean : ∀ (g : Fin G) (i : Fin (ng g)), ∫ y, y ⟨g, i⟩ ∂Q = (Xg g *ᵥ β) i)
    (hcross : ∀ {g₁ g₂ : Fin G}, g₁ ≠ g₂ → ∀ (i₁ : Fin (ng g₁)) (i₂ : Fin (ng g₂)),
      covariance (fun y => y ⟨g₁, i₁⟩) (fun y => y ⟨g₂, i₂⟩) Q = 0)
    {Sg : ∀ g : Fin G, Matrix (Fin (ng g)) (Fin (ng g)) ℝ}
    (hSg : ∀ (g : Fin G) (i ℓ : Fin (ng g)),
      covariance (fun y => y ⟨g, i⟩) (fun y => y ⟨g, ℓ⟩) Q = Sg g i ℓ) :
    let X := ch04b_clusterDesign Xg
    let Gminus : Fin G → Matrix (Fin k) (Fin k) ℝ := fun g => Xᵀ * X - (Xg g)ᵀ * Xg g
    let Vminus : Fin G → Matrix (Fin k) (Fin k) ℝ := fun g =>
      (Gminus g)⁻¹ * (∑ h ∈ Finset.univ.erase g, (Xg h)ᵀ * Sg h * Xg h) * (Gminus g)⁻¹
    let V : Matrix (Fin k) (Fin k) ℝ :=
      (Xᵀ * X)⁻¹ * (∑ g : Fin G, (Xg g)ᵀ * Sg g * Xg g) * (Xᵀ * X)⁻¹
    let E_cr3 : Matrix (Fin k) (Fin k) ℝ :=
      Matrix.of fun a b => ∫ y, ch04b_cr3 Xg (fun g i => y ⟨g, i⟩) a b ∂Q
    (∀ Yg : ∀ g : Fin G, Fin (ng g) → ℝ,
        ch04b_cr3 Xg Yg =
          ∑ g : Fin G,
            Matrix.vecMulVec (Ch03.olsCoef X (ch04b_clusterVec Yg) - ch04b_locoCoef Xg Yg g)
              (Ch03.olsCoef X (ch04b_clusterVec Yg) - ch04b_locoCoef Xg Yg g)) ∧
      E_cr3 = V + (Xᵀ * X)⁻¹ *
        (∑ g : Fin G, ((Xg g)ᵀ * Xg g) * Vminus g * ((Xg g)ᵀ * Xg g)) * (Xᵀ * X)⁻¹ ∧
      V ≤ E_cr3 := by
  intro X Gminus Vminus V E_cr3
  -- Deleted-cluster Gram identity `(X_{(-g)})ᵀ * X_{(-g)} = Gminus g`
  have hdel_gram : ∀ g : Fin G,
      (ch04b_deletedClusterDesign Xg g)ᵀ * ch04b_deletedClusterDesign Xg g = Gminus g := by
    intro g
    have hfull := (ch04b_cluster_gram_and_rhs Xg (fun _ _ => 0)).1
    dsimp [Gminus]; rw [hfull]
    ext a b
    simp only [ch04b_deletedClusterDesign, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, Matrix.sub_apply, Matrix.sum_apply]
    rw [Fintype.sum_sigma (f := fun p : Σ h : {h : Fin G // h ≠ g}, Fin (ng h.1) =>
      Xg p.1.1 p.2 a * Xg p.1.1 p.2 b),
      ← Finset.sum_erase_add Finset.univ
        (fun c : Fin G => ∑ j : Fin (ng c), Xg c j a * Xg c j b) (Finset.mem_univ g),
      add_sub_cancel_right]
    exact (Finset.sum_subtype (Finset.univ.erase g)
      (fun h => by simp [Finset.mem_erase]) (fun h => ∑ i : Fin (ng h), Xg h i a * Xg h i b)).symm
  have hGminus_pd : ∀ g : Fin G, (Gminus g).PosDef := fun g =>
    hdel_gram g ▸ ch04b_posDef_of_rank (by simpa using hXdel g)
  -- Part (1): `CR3 = ∑ g, vecMulVec (β̂ - β̂_{(-g)}) (β̂ - β̂_{(-g)})`
  have hpart1 : ∀ Yg : ∀ g : Fin G, Fin (ng g) → ℝ,
      ch04b_cr3 Xg Yg =
        ∑ g : Fin G,
          Matrix.vecMulVec (Ch03.olsCoef X (ch04b_clusterVec Yg) - ch04b_locoCoef Xg Yg g)
            (Ch03.olsCoef X (ch04b_clusterVec Yg) - ch04b_locoCoef Xg Yg g) := by
    intro Yg
    dsimp only [ch04b_cr3]
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun g _ => ?_
    have huH : IsUnit (1 - ch04b_clusterLevBlock Xg g) :=
      (result_4_21_leave_one_cluster_out hX Yg g).1.mpr (hGminus_pd g).isUnit
    obtain ⟨h457, h458, _⟩ := (result_4_21_leave_one_cluster_out hX Yg g).2 huH
    have hdiff : Ch03.olsCoef X (ch04b_clusterVec Yg) - ch04b_locoCoef Xg Yg g =
        ((Xᵀ * X)⁻¹ * (Xg g)ᵀ) *ᵥ ch04b_locoError Xg Yg g := by
      rw [h458, sub_sub_cancel, Matrix.mulVec_mulVec]
    rw [hdiff]
    set M := (Xᵀ * X)⁻¹ * (Xg g)ᵀ
    set u := ch04b_locoError Xg Yg g
    have hMt : Mᵀ = Xg g * (Xᵀ * X)⁻¹ := by
      dsimp [M]; rw [Matrix.transpose_mul, Matrix.transpose_transpose, ch04b_gram_inv_transpose X]
    calc (Xᵀ * X)⁻¹ * ((Xg g)ᵀ * Matrix.vecMulVec u u * Xg g) * (Xᵀ * X)⁻¹
      _ = M * Matrix.vecMulVec u u * Mᵀ := by
          rw [hMt]; dsimp [M]; simp only [Matrix.mul_assoc]
      _ = Matrix.vecMulVec (M *ᵥ u) (M *ᵥ u) := by
          ext a b
          simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
            Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
  -- Part (2): Expectation of `CR3`
  let D : Matrix (Σ g : Fin G, Fin (ng g)) (Σ g : Fin G, Fin (ng g)) ℝ :=
    Matrix.of fun p₁ p₂ => if h : p₁.1 = p₂.1 then Sg p₁.1 p₁.2 (h ▸ p₂.2) else 0
  have hcov_D : ∀ p₁ p₂ : Σ g : Fin G, Fin (ng g),
      covariance (fun y => y p₁) (fun y => y p₂) Q = D p₁ p₂ := by
    rintro ⟨g₁, i₁⟩ ⟨g₂, i₂⟩
    by_cases h : g₁ = g₂
    · subst h; simp [D, hSg g₁ i₁ i₂]
    · simp [D, h, hcross h i₁ i₂]
  -- Express cluster-deleted prediction error score `s̃_g(y) := (Xg g)ᵀ *ᵥ locoError` as a linear
  -- function of the centered error vector `e(y) := y - X *ᵥ β`!
  let e_fn : ((Σ g : Fin G, Fin (ng g)) → ℝ) → (Σ g : Fin G, Fin (ng g)) → ℝ :=
    fun y p => y p - (Xg p.1 *ᵥ β) p.2
  have he_L2 : ∀ p : Σ g : Fin G, Fin (ng g), MemLp (fun y => e_fn y p) 2 Q :=
    fun p => (hL2 p).sub (memLp_const _)
  have he_mean : ∀ p : Σ g : Fin G, Fin (ng g), ∫ y, e_fn y p ∂Q = 0 := by
    rintro ⟨g, i⟩
    dsimp [e_fn]
    rw [integral_sub ((hL2 ⟨g, i⟩).integrable one_le_two) (integrable_const _), hmean g i,
      integral_const, probReal_univ, one_smul, sub_self]
  have he_cov : ∀ p₁ p₂ : Σ g : Fin G, Fin (ng g),
      covariance (fun y => e_fn y p₁) (fun y => e_fn y p₂) Q = D p₁ p₂ := by
    intro p₁ p₂
    dsimp [e_fn]
    rw [covariance_sub_const_left, covariance_sub_const_right, hcov_D p₁ p₂]
    · exact (hL2 p₂).integrable one_le_two
    · exact (hL2 p₁).integrable one_le_two
  -- For each `g`, `locoCoef - β = (Gminus g)⁻¹ *ᵥ ∑_{h ≠ g} (Xg h)ᵀ *ᵥ e_h`
  have hloco_err_lin : ∀ (g : Fin G) (y : (Σ g : Fin G, Fin (ng g)) → ℝ),
      let Yg_y : ∀ h : Fin G, Fin (ng h) → ℝ := fun h i => y ⟨h, i⟩
      (Xg g)ᵀ *ᵥ ch04b_locoError Xg Yg_y g =
        (Xg g)ᵀ *ᵥ (fun i => e_fn y ⟨g, i⟩) -
          ((Xg g)ᵀ * Xg g * (Gminus g)⁻¹) *ᵥ
            (∑ h ∈ Finset.univ.erase g, (Xg h)ᵀ *ᵥ fun i => e_fn y ⟨h, i⟩) := by
    intro g y Yg_y
    have hudet_g : IsUnit (Gminus g).det := (Matrix.isUnit_iff_isUnit_det _).mp (hGminus_pd g).isUnit
    have hrhs_split : Xᵀ *ᵥ ch04b_clusterVec Yg_y - (Xg g)ᵀ *ᵥ Yg_y g =
        ∑ h ∈ Finset.univ.erase g, (Xg h)ᵀ *ᵥ Yg_y h := by
      rw [(ch04b_cluster_gram_and_rhs Xg Yg_y).2,
        ← Finset.sum_erase_add Finset.univ (fun h => (Xg h)ᵀ *ᵥ Yg_y h) (Finset.mem_univ g),
        add_sub_cancel_right]
    have hY_h : ∀ h : Fin G, Yg_y h = Xg h *ᵥ β + fun i => e_fn y ⟨h, i⟩ := by
      intro h; ext i; simp [Yg_y, e_fn]
    have hsum_Y : (∑ h ∈ Finset.univ.erase g, (Xg h)ᵀ *ᵥ Yg_y h) =
        Gminus g *ᵥ β + ∑ h ∈ Finset.univ.erase g, (Xg h)ᵀ *ᵥ fun i => e_fn y ⟨h, i⟩ := by
      have hG_sum : Gminus g = ∑ h ∈ Finset.univ.erase g, (Xg h)ᵀ * Xg h := by
        dsimp [Gminus]; rw [(ch04b_cluster_gram_and_rhs Xg Yg_y).1,
          ← Finset.sum_erase_add Finset.univ (fun h => (Xg h)ᵀ * Xg h) (Finset.mem_univ g),
          add_sub_cancel_right]
      rw [hG_sum, Matrix.sum_mulVec, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [hY_h h, Matrix.mulVec_add, Matrix.mulVec_mulVec]
    have hloco_sub : ch04b_locoCoef Xg Yg_y g =
        β + (Gminus g)⁻¹ *ᵥ (∑ h ∈ Finset.univ.erase g, (Xg h)ᵀ *ᵥ fun i => e_fn y ⟨h, i⟩) := by
      unfold ch04b_locoCoef
      change (Gminus g)⁻¹ *ᵥ (Xᵀ *ᵥ ch04b_clusterVec Yg_y - (Xg g)ᵀ *ᵥ Yg_y g) = _
      rw [hrhs_split, hsum_Y, Matrix.mulVec_add, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ hudet_g, Matrix.one_mulVec]
    have herr : ch04b_locoError Xg Yg_y g =
        (fun i => e_fn y ⟨g, i⟩) -
          Xg g *ᵥ ((Gminus g)⁻¹ *ᵥ
            (∑ h ∈ Finset.univ.erase g, (Xg h)ᵀ *ᵥ fun i => e_fn y ⟨h, i⟩)) := by
      unfold ch04b_locoError
      rw [hY_h g, hloco_sub, Matrix.mulVec_add]; abel
    rw [herr, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  -- Represent `s̃_g(y) = L_g *ᵥ e_fn y` via an explicit block matrix `L_g`
  let L_mat : Fin G → Matrix (Fin k) (Σ h : Fin G, Fin (ng h)) ℝ := fun g =>
    Matrix.of fun a p =>
      if hp : p.1 = g then ((Xg g)ᵀ) a (hp ▸ p.2)
      else -(((Xg g)ᵀ * Xg g * (Gminus g)⁻¹ * (Xg p.1)ᵀ) a p.2)
  have hs_tilde_eq : ∀ (g : Fin G) (y : (Σ h : Fin G, Fin (ng h)) → ℝ),
      (Xg g)ᵀ *ᵥ ch04b_locoError Xg (fun h i => y ⟨h, i⟩) g = L_mat g *ᵥ e_fn y := by
    intro g y
    rw [hloco_err_lin g y]
    ext a
    simp only [L_mat, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.sub_apply]
    rw [Fintype.sum_sigma, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ g)]
    simp only [↓reduceDIte, sub_eq_add_neg]
    congr 1
    -- Show `- ((Xg gᵀ * Xg g * (Gminus g)⁻¹) *ᵥ ∑_{h ≠ g} ...) a = ∑_{h ≠ g} ∑ i, - (...) * e`
    simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun h hh => ?_
    have hne : h ≠ g := Finset.ne_of_mem_erase hh
    simp only [hne, ↓reduceDIte, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.sum_mul, neg_mul, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ =>
      Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => by ring
  -- Compute `L_mat g * D * (L_mat g)ᵀ = (Xg g)ᵀ * Sg g * Xg g + ((Xg g)ᵀ * Xg g) * Vminus g * ((Xg g)ᵀ * Xg g)`!
  have hLDLt : ∀ g : Fin G,
      L_mat g * D * (L_mat g)ᵀ =
        (Xg g)ᵀ * Sg g * Xg g + ((Xg g)ᵀ * Xg g) * Vminus g * ((Xg g)ᵀ * Xg g) := by
    intro g
    have hGm_inv_symm : ((Gminus g)⁻¹)ᵀ = (Gminus g)⁻¹ := by
      rw [Matrix.transpose_nonsing_inv]
      dsimp [Gminus]
      rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.transpose_mul, Matrix.transpose_transpose]
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply]
    rw [Fintype.sum_sigma]
    have hcollapse : ∀ h : Fin G,
        (∑ i : Fin (ng h),
          (∑ p : Σ h' : Fin G, Fin (ng h'), L_mat g a p * D p ⟨h, i⟩) * L_mat g b ⟨h, i⟩) =
        if h = g then ((Xg g)ᵀ * Sg g * Xg g) a b
        else (((Xg g)ᵀ * Xg g * (Gminus g)⁻¹) * ((Xg h)ᵀ * Sg h * Xg h) *
          ((Gminus g)⁻¹ * ((Xg g)ᵀ * Xg g))) a b := by
      intro h
      have dinner : ∀ i : Fin (ng h),
          (∑ p : Σ h' : Fin G, Fin (ng h'), L_mat g a p * D p ⟨h, i⟩) =
          ∑ m : Fin (ng h), L_mat g a ⟨h, m⟩ * Sg h m i := by
        intro i
        rw [Fintype.sum_sigma, Finset.sum_eq_single h]
        · simp [D]
        · intro h' _ hh'; refine Finset.sum_eq_zero fun m _ => by simp [D, hh']
        · intro hh; exact absurd (Finset.mem_univ h) hh
      simp_rw [dinner]
      by_cases hhg : h = g
      · subst hhg
        simp only [↓reduceIte, ↓reduceDIte, L_mat, Matrix.of_apply, Matrix.mul_apply,
          Matrix.transpose_apply]
      · simp only [hhg, ↓reduceIte, ↓reduceDIte, L_mat, Matrix.of_apply]
        set K : Matrix (Fin k) (Fin k) ℝ := (Xg g)ᵀ * Xg g * (Gminus g)⁻¹
        have hKt : Kᵀ = (Gminus g)⁻¹ * ((Xg g)ᵀ * Xg g) := by
          dsimp [K]
          rw [Matrix.transpose_mul, hGm_inv_symm, Matrix.transpose_mul, Matrix.transpose_transpose]
        have hrew : (∑ i : Fin (ng h),
            (∑ m : Fin (ng h), -(K * (Xg h)ᵀ) a m * Sg h m i) * -(K * (Xg h)ᵀ) b i) =
            ((K * (Xg h)ᵀ) * Sg h * (K * (Xg h)ᵀ)ᵀ) a b := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul,
            neg_mul, mul_neg]
          simp only [Finset.sum_neg_distrib, neg_neg]
        rw [hrew, Matrix.transpose_mul, Matrix.transpose_transpose, hKt]
        simp only [K, Matrix.mul_assoc]
    simp_rw [hcollapse]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ g)]
    simp only [↓reduceIte]
    congr 1
    have hne_sum : (∑ h ∈ Finset.univ.erase g,
        if h = g then ((Xg g)ᵀ * Sg g * Xg g) a b
        else (((Xg g)ᵀ * Xg g * (Gminus g)⁻¹) * ((Xg h)ᵀ * Sg h * Xg h) *
          ((Gminus g)⁻¹ * ((Xg g)ᵀ * Xg g))) a b) =
        (((Xg g)ᵀ * Xg g) * Vminus g * ((Xg g)ᵀ * Xg g)) a b := by
      have h1 : ∀ h ∈ Finset.univ.erase g,
          (if h = g then ((Xg g)ᵀ * Sg g * Xg g) a b
          else (((Xg g)ᵀ * Xg g * (Gminus g)⁻¹) * ((Xg h)ᵀ * Sg h * Xg h) *
            ((Gminus g)⁻¹ * ((Xg g)ᵀ * Xg g))) a b) =
          (((Xg g)ᵀ * Xg g * (Gminus g)⁻¹) * ((Xg h)ᵀ * Sg h * Xg h) *
            ((Gminus g)⁻¹ * ((Xg g)ᵀ * Xg g))) a b := by
        intro h hh; have hne : h ≠ g := Finset.ne_of_mem_erase hh; simp [hne]
      rw [Finset.sum_congr rfl h1, ← Matrix.sum_apply, ← Matrix.sum_mul, ← Matrix.mul_sum]
      dsimp [Vminus]
      simp only [Matrix.mul_assoc]
    exact hne_sum
  -- Integrate `CR3` entry by entry using `s̃_g(y) = L_mat g *ᵥ e_fn y` (mean 0!)
  have hs_tilde_moments : ∀ (g : Fin G) (r s : Fin k),
      Integrable (fun y => (L_mat g *ᵥ e_fn y) r * (L_mat g *ᵥ e_fn y) s) Q ∧
        ∫ y, (L_mat g *ᵥ e_fn y) r * (L_mat g *ᵥ e_fn y) s ∂Q =
          (L_mat g * D * (L_mat g)ᵀ) r s := by
    intro g r s
    have hL2_r := (ch04b_covariance_mulVec he_L2 he_cov (L_mat g) (L_mat g) r s).1
    have hL2_s := (ch04b_covariance_mulVec he_L2 he_cov (L_mat g) (L_mat g) s r).1
    have hcov_rs := (ch04b_covariance_mulVec he_L2 he_cov (L_mat g) (L_mat g) r s).2
    have hm_r : ∫ y, (L_mat g *ᵥ e_fn y) r ∂Q = 0 := by
      rw [(ch04b_integral_mulVec (fun p => (he_L2 p).integrable one_le_two) (L_mat g) r).2]
      simp [he_mean, Matrix.mulVec, dotProduct]
    have hm_s : ∫ y, (L_mat g *ᵥ e_fn y) s ∂Q = 0 := by
      rw [(ch04b_integral_mulVec (fun p => (he_L2 p).integrable one_le_two) (L_mat g) s).2]
      simp [he_mean, Matrix.mulVec, dotProduct]
    refine ⟨hL2_r.integrable_mul hL2_s, ?_⟩
    rw [covariance_eq_sub hL2_r hL2_s, hm_r, hm_s] at hcov_rs
    simp only [Pi.mul_apply] at hcov_rs
    linarith
  have hcr3_score : ∀ (Yg : ∀ g : Fin G, Fin (ng g) → ℝ),
      ch04b_cr3 Xg Yg =
        (Xᵀ * X)⁻¹ *
          (∑ g : Fin G,
            Matrix.vecMulVec ((Xg g)ᵀ *ᵥ ch04b_locoError Xg Yg g)
              ((Xg g)ᵀ *ᵥ ch04b_locoError Xg Yg g)) *
          (Xᵀ * X)⁻¹ := by
    intro Yg; dsimp only [ch04b_cr3]; congr 2
    refine Finset.sum_congr rfl fun g _ => ?_
    ext r s
    simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
      Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
  have hpart2 : E_cr3 = V + (Xᵀ * X)⁻¹ *
      (∑ g : Fin G, ((Xg g)ᵀ * Xg g) * Vminus g * ((Xg g)ᵀ * Xg g)) * (Xᵀ * X)⁻¹ := by
    ext a b
    dsimp [E_cr3]
    have hy_expand : ∀ y : (Σ h : Fin G, Fin (ng h)) → ℝ,
        ch04b_cr3 Xg (fun h i => y ⟨h, i⟩) a b =
          ∑ g : Fin G, ∑ s : Fin k, ∑ r : Fin k,
            (Xᵀ * X)⁻¹ a r * (Xᵀ * X)⁻¹ s b *
              ((L_mat g *ᵥ e_fn y) r * (L_mat g *ᵥ e_fn y) s) := by
      intro y
      rw [hcr3_score, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [hs_tilde_eq g y]
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => by ring
    simp_rw [hy_expand]
    have hint_grs : ∀ (g : Fin G) (s r : Fin k),
        Integrable (fun y =>
          (Xᵀ * X)⁻¹ a r * (Xᵀ * X)⁻¹ s b *
            ((L_mat g *ᵥ e_fn y) r * (L_mat g *ᵥ e_fn y) s)) Q :=
      fun g s r => ((hs_tilde_moments g r s).1).const_mul _
    rw [integral_finsetSum Finset.univ fun g _ =>
      integrable_finsetSum Finset.univ fun s _ =>
        integrable_finsetSum Finset.univ fun r _ => hint_grs g s r]
    have hmul3 : ∀ B : Matrix (Fin k) (Fin k) ℝ,
        ((Xᵀ * X)⁻¹ * B * (Xᵀ * X)⁻¹) a b =
          ∑ s : Fin k, ∑ r : Fin k, (Xᵀ * X)⁻¹ a r * B r s * (Xᵀ * X)⁻¹ s b :=
      fun B => by simp only [Matrix.mul_apply, Finset.sum_mul]
    have hterm_g : ∀ g : Fin G,
        ∫ y, (∑ s : Fin k, ∑ r : Fin k,
          (Xᵀ * X)⁻¹ a r * (Xᵀ * X)⁻¹ s b *
            ((L_mat g *ᵥ e_fn y) r * (L_mat g *ᵥ e_fn y) s)) ∂Q =
        ((Xᵀ * X)⁻¹ * (L_mat g * D * (L_mat g)ᵀ) * (Xᵀ * X)⁻¹) a b := by
      intro g
      rw [hmul3 (L_mat g * D * (L_mat g)ᵀ),
        integral_finsetSum Finset.univ fun s _ =>
          integrable_finsetSum Finset.univ fun r _ => hint_grs g s r]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [integral_finsetSum Finset.univ fun r _ => hint_grs g s r]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [integral_const_mul, (hs_tilde_moments g r s).2]; ring
    simp_rw [hterm_g, hLDLt]
    rw [← Matrix.sum_apply, ← Matrix.sum_mul, ← Matrix.mul_sum, Finset.sum_add_distrib,
      Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
  -- Part (3): `V ≤ E_cr3` via positive semidefiniteness of `Sg h` and `Vminus g`
  refine ⟨hpart1, hpart2, ?_⟩
  rw [hpart2, Matrix.le_iff, add_sub_cancel_left]
  have hSg_psd : ∀ h : Fin G, (Sg h).PosSemidef := by
    intro h
    have hSg_symm : ∀ i ℓ : Fin (ng h), Sg h i ℓ = Sg h ℓ i := by
      intro i ℓ; rw [← hSg h i ℓ, ← hSg h ℓ i, covariance_comm]
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v => ?_⟩
    · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
      ext i ℓ; exact hSg_symm ℓ i
    · rw [star_trivial]
      -- `v ⬝ᵥ (Sg h *ᵥ v) = Var[∑ i, v i * y ⟨h, i⟩] ≥ 0`
      let rowM : Matrix (Fin 1) (Σ g : Fin G, Fin (ng g)) ℝ :=
        Matrix.of fun _ p => if hp : p.1 = h then v (hp ▸ p.2) else 0
      have hL2_v := (ch04b_covariance_mulVec hL2 hcov_D rowM rowM 0 0).1
      have hcov_v := (ch04b_covariance_mulVec hL2 hcov_D rowM rowM 0 0).2
      rw [covariance_self hL2_v.aemeasurable] at hcov_v
      have hval : (rowM * D * rowMᵀ) 0 0 = v ⬝ᵥ (Sg h *ᵥ v) := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
        rw [Fintype.sum_sigma, Finset.sum_eq_single h]
        · simp only [rowM, Matrix.of_apply, ↓reduceDIte, dotProduct, Matrix.mulVec, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ℓ _ => ?_
          rw [Fintype.sum_sigma, Finset.sum_eq_single h]
          · simp only [D, Matrix.of_apply, ↓reduceDIte, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hSg_symm i ℓ]; ring
          · intro h' _ hh'; refine Finset.sum_eq_zero fun i _ => by simp [D, hh']
          · intro hh; exact absurd (Finset.mem_univ h) hh
        · intro h' _ hh'; refine Finset.sum_eq_zero fun ℓ _ => by simp [rowM, hh']
        · intro hh; exact absurd (Finset.mem_univ h) hh
      rw [← hval, ← hcov_v]
      exact variance_nonneg _ Q
  have hVm_psd : ∀ g : Fin G, (Vminus g).PosSemidef := by
    intro g
    have hGm_inv_symm : ((Gminus g)⁻¹)ᵀ = (Gminus g)⁻¹ := by
      rw [Matrix.transpose_nonsing_inv]
      dsimp [Gminus]
      rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.transpose_mul, Matrix.transpose_transpose]
    have hrew : Vminus g =
        ((Gminus g)⁻¹)ᴴ * (∑ h ∈ Finset.univ.erase g, (Xg h)ᴴ * Sg h * Xg h) * (Gminus g)⁻¹ := by
      dsimp [Vminus]
      simp only [conjTranspose_eq_transpose_of_trivial, hGm_inv_symm]
    rw [hrew]
    refine Matrix.PosSemidef.conjTranspose_mul_mul_same ?_ _
    exact Matrix.posSemidef_sum _ fun h _ => (hSg_psd h).conjTranspose_mul_mul_same (Xg h)
  have hbias_rew :
      (Xᵀ * X)⁻¹ * (∑ g : Fin G, ((Xg g)ᵀ * Xg g) * Vminus g * ((Xg g)ᵀ * Xg g)) * (Xᵀ * X)⁻¹ =
        ((Xᵀ * X)⁻¹)ᴴ *
          (∑ g : Fin G, ((Xg g)ᵀ * Xg g)ᴴ * Vminus g * ((Xg g)ᵀ * Xg g)) * (Xᵀ * X)⁻¹ := by
    have hgram_symm : ∀ g : Fin G, ((Xg g)ᵀ * Xg g)ᴴ = (Xg g)ᵀ * Xg g := fun g => by
      rw [conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [conjTranspose_eq_transpose_of_trivial, ch04b_gram_inv_transpose X]
    simp_rw [hgram_symm]
  rw [hbias_rew]
  refine Matrix.PosSemidef.conjTranspose_mul_mul_same ?_ _
  exact Matrix.posSemidef_sum _ fun g _ => (hVm_psd g).conjTranspose_mul_mul_same ((Xg g)ᵀ * Xg g)

/-! ### Sections 4.22-4.23 (Few Heterogeneous Clusters and Clustering Level) -/

/-- ECON Result (4.22 inference with few heterogeneous clusters).
Finite-sample rank ceiling and Lindeberg negligibility condition under heterogeneous clusters:
(1) Deterministic cluster-score orthogonality `∑ g, X_gᵀ *ᵥ ê_g = 0` and exact rank ceiling
`rank Ω̂_n ≤ min k (G - 1)` and `rank (a_n • ((Xᵀ * X)⁻¹ * Ω̂_n * (Xᵀ * X)⁻¹)) ≤ min k (G - 1)`
whenever `1 ≤ G` and `(ch04b_clusterDesign Xg).rank = k`.
(2) Lindeberg maximum-cluster-variance-share necessity: for any sequence of `L²` cluster score
arrays `u n : Fin (G n) → Ω n → EuclideanSpace ℝ (Fin k)` (`1 ≤ G n`, `0 < ν n`), the multivariate
Lindeberg condition of `Theorem 6.4` implies
`((ν n)²)⁻¹ * max_g E[‖u_{n,g}‖²] → 0`, and when `c₁ * n_{n,g}² ≤ E[‖u_{n,g}‖²]` and
`ν_n² ≤ c₂ * ∑_h n_{n,h}²` (`0 < c₁`, `0 < c₂`, `0 < ∑_h n_{n,h}²`), it forces
`(max_g n_{n,g}²) / (∑_h n_{n,h}²) → 0`. -/
theorem result_4_22_inference_few_heterogeneous_clusters :
    (∀ {G k : ℕ} (_hG : 1 ≤ G) {ng : Fin G → ℕ}
      {Xg : ∀ g : Fin G, Matrix (Fin (ng g)) (Fin k) ℝ}
      (_hX : (ch04b_clusterDesign Xg).rank = k)
      (Yg : ∀ g : Fin G, Fin (ng g) → ℝ) (a_n : ℝ),
      let X := ch04b_clusterDesign Xg
      let Ωhat := ch04b_clusterOmegaHat Xg Yg
      (∑ g : Fin G, (Xg g)ᵀ *ᵥ ch04b_clusterResid Xg Yg g = 0) ∧
        Ωhat.rank ≤ min k (G - 1) ∧
        (a_n • ((Xᵀ * X)⁻¹ * Ωhat * (Xᵀ * X)⁻¹)).rank ≤ min k (G - 1)) ∧
    (∀ {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
      {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
      {k : ℕ} {G : ℕ → ℕ} (hG : ∀ n, 1 ≤ G n)
      {u : ∀ n, Fin (G n) → Ω n → EuclideanSpace ℝ (Fin k)}
      (_hmeas : ∀ n g, Measurable (u n g))
      (_hL2 : ∀ n g, MemLp (u n g) 2 (P n))
      {ν : ℕ → ℝ} (_hν : ∀ n, 0 < ν n)
      (_hlin : ∀ ε : ℝ, 0 < ε →
        Tendsto (fun n => ((ν n) ^ 2)⁻¹ *
          ∑ g : Fin (G n), ∫ ω in {ω | ε * (ν n) ^ 2 ≤ ‖u n g ω‖ ^ 2},
            ‖u n g ω‖ ^ 2 ∂(P n)) atTop (𝓝 0)),
      Tendsto (fun n => ((ν n) ^ 2)⁻¹ *
        Finset.univ.sup' ⟨⟨0, hG n⟩, Finset.mem_univ _⟩
          (fun g => ∫ ω, ‖u n g ω‖ ^ 2 ∂(P n))) atTop (𝓝 0) ∧
      (∀ {ng : ∀ n, Fin (G n) → ℕ} {c₁ c₂ : ℝ},
        0 < c₁ → 0 < c₂ →
        (∀ n, 0 < ∑ h : Fin (G n), (ng n h : ℝ) ^ 2) →
        (∀ n g, c₁ * (ng n g : ℝ) ^ 2 ≤ ∫ ω, ‖u n g ω‖ ^ 2 ∂(P n)) →
        (∀ n, (ν n) ^ 2 ≤ c₂ * ∑ h : Fin (G n), (ng n h : ℝ) ^ 2) →
        Tendsto (fun n =>
          (Finset.univ.sup' ⟨⟨0, hG n⟩, Finset.mem_univ _⟩ fun g => (ng n g : ℝ) ^ 2) /
            (∑ h : Fin (G n), (ng n h : ℝ) ^ 2)) atTop (𝓝 0))) := by
  refine ⟨?_, ?_⟩
  · intro G k hG ng Xg hX Yg a_n X Ωhat
    have hXpd : (Xᵀ * X).PosDef := ch04b_posDef_of_rank (by simpa using hX)
    -- Step 1: `∑ g, Xg gᵀ *ᵥ ê_g = Xᵀ *ᵥ (Y - X *ᵥ β̂) = 0`
    have hsum_score : ∑ g : Fin G, (Xg g)ᵀ *ᵥ ch04b_clusterResid Xg Yg g = 0 := by
      have hstack : ch04b_clusterVec (fun g => ch04b_clusterResid Xg Yg g) =
          ch04b_clusterVec Yg - X *ᵥ Ch03.olsCoef X (ch04b_clusterVec Yg) := by
        ext ⟨g, i⟩; rfl
      rw [← (ch04b_cluster_gram_and_rhs Xg (fun g => ch04b_clusterResid Xg Yg g)).2, hstack]
      exact Ch03.theorem_3_2 hXpd (ch04b_clusterVec Yg)
    -- Step 2: Factor `Ωhat = S * Sᵀ` where `S : Matrix (Fin k) (Fin G) ℝ` has `1 ∈ ker S`
    let S : Matrix (Fin k) (Fin G) ℝ :=
      Matrix.of fun j g => ((Xg g)ᵀ *ᵥ ch04b_clusterResid Xg Yg g) j
    have hΩ_fac : Ωhat = S * Sᵀ := by
      ext a b
      simp only [Ωhat, ch04b_clusterOmegaHat, S, Matrix.sum_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.of_apply, Matrix.vecMulVec_apply]
    have hS_ker1 : S *ᵥ (fun _ : Fin G => (1 : ℝ)) = 0 := by
      ext j
      have hj := congr_fun hsum_score j
      simpa [S, Matrix.mulVec, dotProduct, Finset.sum_apply] using hj
    have hones_ne : (fun _ : Fin G => (1 : ℝ)) ≠ 0 := by
      intro h0
      have h1 := congr_fun h0 ⟨0, hG⟩
      norm_num at h1
    have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker S.mulVecLin) := by
      rw [Module.finrank_pos_iff]
      exact Submodule.nontrivial_iff_ne_bot.mpr
        (fun hbot => hones_ne ((Submodule.eq_bot_iff _).mp hbot _ hS_ker1))
    have hS_rank_le : S.rank ≤ G - 1 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker S.mulVecLin
      rw [Module.finrank_pi (R := ℝ), Fintype.card_fin] at hrn
      change Module.finrank ℝ (LinearMap.range S.mulVecLin) ≤ G - 1
      omega
    have hΩ_rank_G : Ωhat.rank ≤ G - 1 := by
      rw [hΩ_fac]
      exact (Matrix.rank_mul_le_left S Sᵀ).trans hS_rank_le
    have hΩ_rank_k : Ωhat.rank ≤ k := by
      simpa [Fintype.card_fin] using Matrix.rank_le_width Ωhat
    have hΩ_rank : Ωhat.rank ≤ min k (G - 1) := le_min hΩ_rank_k hΩ_rank_G
    have hV_rank : (a_n • ((Xᵀ * X)⁻¹ * Ωhat * (Xᵀ * X)⁻¹)).rank ≤ min k (G - 1) := by
      by_cases ha : a_n = 0
      · rw [ha, zero_smul, Matrix.rank_zero]; exact Nat.zero_le _
      · have hsmul_rank :
            (a_n • ((Xᵀ * X)⁻¹ * Ωhat * (Xᵀ * X)⁻¹)).rank =
              ((Xᵀ * X)⁻¹ * Ωhat * (Xᵀ * X)⁻¹).rank := by
          have hrange_eq :
              LinearMap.range (a_n • ((Xᵀ * X)⁻¹ * Ωhat * (Xᵀ * X)⁻¹)).mulVecLin =
                LinearMap.range ((Xᵀ * X)⁻¹ * Ωhat * (Xᵀ * X)⁻¹).mulVecLin := by
            ext v; simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Matrix.smul_mulVec]
            exact ⟨fun ⟨w, hw⟩ => ⟨a_n • w, by rw [Matrix.mulVec_smul, hw]⟩,
              fun ⟨w, hw⟩ => ⟨a_n⁻¹ • w, by rw [Matrix.mulVec_smul, smul_smul,
                mul_inv_cancel₀ ha, one_smul, hw]⟩⟩
          change Module.finrank ℝ
              (LinearMap.range (a_n • ((Xᵀ * X)⁻¹ * Ωhat * (Xᵀ * X)⁻¹)).mulVecLin) =
            Module.finrank ℝ (LinearMap.range ((Xᵀ * X)⁻¹ * Ωhat * (Xᵀ * X)⁻¹).mulVecLin)
          rw [hrange_eq]
        rw [hsmul_rank]
        exact ((Matrix.rank_mul_le_left _ (Xᵀ * X)⁻¹).trans
          (Matrix.rank_mul_le_right (Xᵀ * X)⁻¹ Ωhat)).trans hΩ_rank
    exact ⟨hsum_score, hΩ_rank, hV_rank⟩
  · intro Ω _ P _ k G hG u hmeas hL2 ν hν hlin
    -- Key inequality: for every `n`, `g`, and `ε > 0`,
    -- `((ν n)^2)⁻¹ * ∫ ‖u n g‖^2 ≤ ε + ((ν n)^2)⁻¹ * ∑ h, ∫_{‖u n h‖^2 ≥ ε ν^2} ‖u n h‖^2`
    have hmax_bound : ∀ (ε : ℝ), 0 < ε → ∀ n : ℕ,
        ((ν n) ^ 2)⁻¹ *
          Finset.univ.sup' ⟨⟨0, hG n⟩, Finset.mem_univ _⟩
            (fun g => ∫ ω, ‖u n g ω‖ ^ 2 ∂(P n)) ≤
        ε + ((ν n) ^ 2)⁻¹ *
          ∑ h : Fin (G n), ∫ ω in {ω | ε * (ν n) ^ 2 ≤ ‖u n h ω‖ ^ 2},
            ‖u n h ω‖ ^ 2 ∂(P n) := by
      intro ε hε n
      have hν2_pos : 0 < (ν n) ^ 2 := sq_pos_of_pos (hν n)
      have hg_le : ∀ g : Fin (G n),
          ∫ ω, ‖u n g ω‖ ^ 2 ∂(P n) ≤
            ε * (ν n) ^ 2 +
              ∑ h : Fin (G n), ∫ ω in {ω | ε * (ν n) ^ 2 ≤ ‖u n h ω‖ ^ 2},
                ‖u n h ω‖ ^ 2 ∂(P n) := by
        intro g
        have hEv_meas_h : ∀ h : Fin (G n),
            MeasurableSet {ω : Ω n | ε * (ν n) ^ 2 ≤ ‖u n h ω‖ ^ 2} :=
          fun h => measurableSet_le measurable_const
            ((continuous_norm.measurable.comp (hmeas n h)).pow_const 2)
        let Ev : Set (Ω n) := {ω | ε * (ν n) ^ 2 ≤ ‖u n g ω‖ ^ 2}
        have hEv_meas : MeasurableSet Ev := hEv_meas_h g
        have hint_g : Integrable (fun ω => ‖u n g ω‖ ^ 2) (P n) :=
          (hL2 n g).integrable_norm_pow (by norm_num)
        rw [← integral_add_compl hEv_meas hint_g, add_comm]
        have hprob_le : (P n).real Evᶜ ≤ 1 := by
          simp only [Measure.real]
          exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
        have hcompl_le : ∫ ω in Evᶜ, ‖u n g ω‖ ^ 2 ∂(P n) ≤ ε * (ν n) ^ 2 := by
          calc ∫ ω in Evᶜ, ‖u n g ω‖ ^ 2 ∂(P n)
            _ ≤ ∫ _ω in Evᶜ, (ε * (ν n) ^ 2) ∂(P n) := by
                refine setIntegral_mono_on hint_g.integrableOn integrableOn_const hEv_meas.compl ?_
                intro ω hω
                exact le_of_lt (not_le.mp hω)
            _ = (P n).real Evᶜ * (ε * (ν n) ^ 2) := by
                rw [setIntegral_const, smul_eq_mul]
            _ ≤ 1 * (ε * (ν n) ^ 2) :=
                mul_le_mul_of_nonneg_right hprob_le (by positivity)
            _ = ε * (ν n) ^ 2 := one_mul _
        have htail_le : ∫ ω in Ev, ‖u n g ω‖ ^ 2 ∂(P n) ≤
            ∑ h : Fin (G n), ∫ ω in {ω | ε * (ν n) ^ 2 ≤ ‖u n h ω‖ ^ 2},
              ‖u n h ω‖ ^ 2 ∂(P n) :=
          Finset.single_le_sum
            (f := fun h : Fin (G n) =>
              ∫ ω in {ω | ε * (ν n) ^ 2 ≤ ‖u n h ω‖ ^ 2}, ‖u n h ω‖ ^ 2 ∂(P n))
            (fun h _ => setIntegral_nonneg (hEv_meas_h h) (fun ω _ => sq_nonneg _))
            (Finset.mem_univ g)
        exact add_le_add hcompl_le htail_le
      have hsup_le :
          Finset.univ.sup' ⟨⟨0, hG n⟩, Finset.mem_univ _⟩ (fun g => ∫ ω, ‖u n g ω‖ ^ 2 ∂(P n)) ≤
          ε * (ν n) ^ 2 +
            ∑ h : Fin (G n), ∫ ω in {ω | ε * (ν n) ^ 2 ≤ ‖u n h ω‖ ^ 2},
              ‖u n h ω‖ ^ 2 ∂(P n) :=
        Finset.sup'_le _ _ fun g _ => hg_le g
      calc ((ν n) ^ 2)⁻¹ *
            Finset.univ.sup' ⟨⟨0, hG n⟩, Finset.mem_univ _⟩
              (fun g => ∫ ω, ‖u n g ω‖ ^ 2 ∂(P n))
        _ ≤ ((ν n) ^ 2)⁻¹ * (ε * (ν n) ^ 2 +
              ∑ h : Fin (G n), ∫ ω in {ω | ε * (ν n) ^ 2 ≤ ‖u n h ω‖ ^ 2},
                ‖u n h ω‖ ^ 2 ∂(P n)) :=
            mul_le_mul_of_nonneg_left hsup_le (inv_nonneg.mpr hν2_pos.le)
        _ = ε + ((ν n) ^ 2)⁻¹ *
              ∑ h : Fin (G n), ∫ ω in {ω | ε * (ν n) ^ 2 ≤ ‖u n h ω‖ ^ 2},
                ‖u n h ω‖ ^ 2 ∂(P n) := by
            rw [mul_add, mul_comm ε ((ν n) ^ 2), inv_mul_cancel_left₀ hν2_pos.ne']
    have hmax_tendsto : Tendsto (fun n => ((ν n) ^ 2)⁻¹ *
        Finset.univ.sup' ⟨⟨0, hG n⟩, Finset.mem_univ _⟩
          (fun g => ∫ ω, ‖u n g ω‖ ^ 2 ∂(P n))) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro δ hδ
      have hδ2 : 0 < δ / 2 := half_pos hδ
      have hev := (Metric.tendsto_nhds.mp (hlin (δ / 2) hδ2)) (δ / 2) hδ2
      filter_upwards [hev] with n hn
      rw [Real.dist_eq, sub_zero] at hn ⊢
      have hnn : 0 ≤ ((ν n) ^ 2)⁻¹ *
          Finset.univ.sup' ⟨⟨0, hG n⟩, Finset.mem_univ _⟩
            (fun g => ∫ ω, ‖u n g ω‖ ^ 2 ∂(P n)) := by
        refine mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) ?_
        have h0 : 0 ≤ ∫ ω, ‖u n ⟨0, hG n⟩ ω‖ ^ 2 ∂(P n) :=
          integral_nonneg fun _ => sq_nonneg _
        exact h0.trans (Finset.le_sup' (fun g => ∫ ω, ‖u n g ω‖ ^ 2 ∂(P n)) (Finset.mem_univ _))
      rw [abs_of_nonneg hnn]
      have hlin_lt : ((ν n) ^ 2)⁻¹ *
          (∑ h : Fin (G n), ∫ ω in {ω | (δ / 2) * (ν n) ^ 2 ≤ ‖u n h ω‖ ^ 2},
            ‖u n h ω‖ ^ 2 ∂(P n)) < δ / 2 := (abs_lt.mp hn).2
      have hbd := hmax_bound (δ / 2) hδ2 n
      linarith
    refine ⟨hmax_tendsto, fun {ng c₁ c₂} hc₁ hc₂ hsum_pos hlow hhigh => ?_⟩
    have hsq_nn : ∀ n, 0 ≤
        (Finset.univ.sup' ⟨⟨0, hG n⟩, Finset.mem_univ _⟩ fun g => (ng n g : ℝ) ^ 2) /
          (∑ h : Fin (G n), (ng n h : ℝ) ^ 2) := by
      intro n
      refine div_nonneg ?_ (hsum_pos n).le
      exact (sq_nonneg (ng n ⟨0, hG n⟩ : ℝ)).trans
        (Finset.le_sup' (fun g => (ng n g : ℝ) ^ 2) (Finset.mem_univ _))
    have hsq_upper : ∀ n,
        (Finset.univ.sup' ⟨⟨0, hG n⟩, Finset.mem_univ _⟩ fun g => (ng n g : ℝ) ^ 2) /
          (∑ h : Fin (G n), (ng n h : ℝ) ^ 2) ≤
        (c₂ / c₁) * (((ν n) ^ 2)⁻¹ *
          Finset.univ.sup' ⟨⟨0, hG n⟩, Finset.mem_univ _⟩
            (fun g => ∫ ω, ‖u n g ω‖ ^ 2 ∂(P n))) := by
      intro n
      have hsup_ng : c₁ * (Finset.univ.sup' ⟨⟨0, hG n⟩, Finset.mem_univ _⟩ fun g => (ng n g : ℝ) ^ 2) ≤
          Finset.univ.sup' ⟨⟨0, hG n⟩, Finset.mem_univ _⟩
            (fun g => ∫ ω, ‖u n g ω‖ ^ 2 ∂(P n)) := by
        rw [← le_div_iff₀' hc₁]
        refine Finset.sup'_le _ _ fun g _ => (le_div_iff₀' hc₁).mpr ?_
        exact (hlow n g).trans
          (Finset.le_sup' (fun h => ∫ ω, ‖u n h ω‖ ^ 2 ∂(P n)) (Finset.mem_univ g))
      have hν2_pos : 0 < (ν n) ^ 2 := sq_pos_of_pos (hν n)
      have hinv_le : (c₂ * ∑ h : Fin (G n), (ng n h : ℝ) ^ 2)⁻¹ ≤ ((ν n) ^ 2)⁻¹ :=
        inv_anti₀ hν2_pos (hhigh n)
      have hsup_u_nn : 0 ≤ Finset.univ.sup' ⟨⟨0, hG n⟩, Finset.mem_univ _⟩
          (fun g => ∫ ω, ‖u n g ω‖ ^ 2 ∂(P n)) :=
        (integral_nonneg fun _ => sq_nonneg _).trans
          (Finset.le_sup' (fun g => ∫ ω, ‖u n g ω‖ ^ 2 ∂(P n)) (Finset.mem_univ ⟨0, hG n⟩))
      calc (Finset.univ.sup' ⟨⟨0, hG n⟩, Finset.mem_univ _⟩ fun g => (ng n g : ℝ) ^ 2) /
            (∑ h : Fin (G n), (ng n h : ℝ) ^ 2)
        _ = (c₂ / c₁) * ((c₂ * ∑ h : Fin (G n), (ng n h : ℝ) ^ 2)⁻¹ *
              (c₁ * Finset.univ.sup' ⟨⟨0, hG n⟩, Finset.mem_univ _⟩ fun g => (ng n g : ℝ) ^ 2)) := by
            field_simp [hc₁.ne', hc₂.ne', (hsum_pos n).ne']
        _ ≤ (c₂ / c₁) * (((ν n) ^ 2)⁻¹ *
              Finset.univ.sup' ⟨⟨0, hG n⟩, Finset.mem_univ _⟩
                (fun g => ∫ ω, ‖u n g ω‖ ^ 2 ∂(P n))) := by
            refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hc₂.le hc₁.le)
            exact mul_le_mul hinv_le hsup_ng
              (mul_nonneg hc₁.le ((sq_nonneg (ng n ⟨0, hG n⟩ : ℝ)).trans
                (Finset.le_sup' (fun g => (ng n g : ℝ) ^ 2) (Finset.mem_univ _))))
              (inv_nonneg.mpr hν2_pos.le)
    have hupper_tendsto : Tendsto (fun n => (c₂ / c₁) * (((ν n) ^ 2)⁻¹ *
        Finset.univ.sup' ⟨⟨0, hG n⟩, Finset.mem_univ _⟩
          (fun g => ∫ ω, ‖u n g ω‖ ^ 2 ∂(P n)))) atTop (𝓝 0) := by
      simpa [mul_zero] using hmax_tendsto.const_mul (c₂ / c₁)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper_tendsto hsq_nn hsq_upper

/-- ECON Result (4.23 clustering level and covariance estimation).
Bias-variance decomposition across nested fine (`Fin C`) versus coarse (`Fin G`) clusterings
defined by `coarseOf : Fin C → Fin G` with coarse fibers `Cg g = univ.filter (coarseOf · = g)`:
(1) Deterministic decomposition: for any subcluster score vectors `sc : Fin C → Fin k → ℝ` and
coarse sums `sg g = ∑ c ∈ Cg g, sc c`,
`∑ g, vecMulVec (sg g) (sg g) = (∑ c, vecMulVec (sc c) (sc c)) + ∑ g, ∑_{c₁ ≠ c₂ ∈ Cg g} vecMulVec (sc c₁) (sc c₂)`.
(2) Too-fine clustering bias: when `sc` are mean-zero `L²(P)` subcluster error scores and coarse
clusters are mutually uncorrelated across `g₁ ≠ g₂`, the coarse infeasible score matrix
`Ω̃_coarse` is unbiased (`E[Ω̃_coarse] = Ω_true`) whereas the fine infeasible score matrix `Ω̃_fine`
has bias `E[Ω̃_fine] = Ω_true - Δ` where `Δ = ∑ g, ∑_{c₁ ≠ c₂ ∈ Cg g} E[sc_{c₁} sc_{c₂}ᵀ]`
(so `Δ.PosDef → (Ω_true - E[Ω̃_fine]).PosDef`, and `Δ = 0 → E[Ω̃_fine] = Ω_true`). -/
theorem result_4_23_clustering_level_covariance_estimation {C G k : ℕ}
    (coarseOf : Fin C → Fin G) :
    let Cg : Fin G → Finset (Fin C) := fun g => Finset.univ.filter (fun c => coarseOf c = g)
    (∀ sc : Fin C → Fin k → ℝ,
      let sg : Fin G → Fin k → ℝ := fun g => ∑ c ∈ Cg g, sc c
      (∑ g : Fin G, Matrix.vecMulVec (sg g) (sg g)) =
        (∑ c : Fin C, Matrix.vecMulVec (sc c) (sc c)) +
          ∑ g : Fin G, ∑ c₁ ∈ Cg g, ∑ c₂ ∈ (Cg g).erase c₁,
            Matrix.vecMulVec (sc c₁) (sc c₂)) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {sc : Fin C → Ω → Fin k → ℝ}
      (_hL2 : ∀ (c : Fin C) (a : Fin k), MemLp (fun ω => sc c ω a) 2 P)
      (_hmean : ∀ (c : Fin C) (a : Fin k), ∫ ω, sc c ω a ∂P = 0),
      let sg : Fin G → Ω → Fin k → ℝ := fun g ω => ∑ c ∈ Cg g, sc c ω
      (∀ {g₁ g₂ : Fin G}, g₁ ≠ g₂ → ∀ a b : Fin k,
        covariance (fun ω => sg g₁ ω a) (fun ω => sg g₂ ω b) P = 0) →
      let Ω_true : Matrix (Fin k) (Fin k) ℝ :=
        Matrix.of fun a b =>
          covariance (fun ω => (∑ c : Fin C, sc c ω) a) (fun ω => (∑ c : Fin C, sc c ω) b) P
      let E_coarse : Matrix (Fin k) (Fin k) ℝ :=
        Matrix.of fun a b =>
          ∫ ω, (∑ g : Fin G, Matrix.vecMulVec (sg g ω) (sg g ω)) a b ∂P
      let E_fine : Matrix (Fin k) (Fin k) ℝ :=
        Matrix.of fun a b =>
          ∫ ω, (∑ c : Fin C, Matrix.vecMulVec (sc c ω) (sc c ω)) a b ∂P
      let Δ : Matrix (Fin k) (Fin k) ℝ :=
        ∑ g : Fin G, ∑ c₁ ∈ Cg g, ∑ c₂ ∈ (Cg g).erase c₁,
          Matrix.of fun a b => ∫ ω, sc c₁ ω a * sc c₂ ω b ∂P
      E_coarse = Ω_true ∧ E_fine = Ω_true - Δ ∧ (Δ.PosDef → (Ω_true - E_fine).PosDef)) := by
  intro Cg
  -- Algebraic decomposition helper for any `sc`
  have halg : ∀ sc : Fin C → Fin k → ℝ,
      let sg : Fin G → Fin k → ℝ := fun g => ∑ c ∈ Cg g, sc c
      (∑ g : Fin G, Matrix.vecMulVec (sg g) (sg g)) =
        (∑ c : Fin C, Matrix.vecMulVec (sc c) (sc c)) +
          ∑ g : Fin G, ∑ c₁ ∈ Cg g, ∑ c₂ ∈ (Cg g).erase c₁,
            Matrix.vecMulVec (sc c₁) (sc c₂) := by
    intro sc sg
    have hsplit_g : ∀ g : Fin G,
        Matrix.vecMulVec (sg g) (sg g) =
          (∑ c₁ ∈ Cg g, Matrix.vecMulVec (sc c₁) (sc c₁)) +
            ∑ c₁ ∈ Cg g, ∑ c₂ ∈ (Cg g).erase c₁, Matrix.vecMulVec (sc c₁) (sc c₂) := by
      intro g
      ext a b
      simp only [sg, Matrix.vecMulVec_apply, Matrix.add_apply, Matrix.sum_apply, Finset.sum_apply]
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c₁ hc₁ => ?_
      rw [Finset.mul_sum, ← Finset.add_sum_erase (Cg g) (fun c₂ => sc c₁ a * sc c₂ b) hc₁]
    simp_rw [hsplit_g, Finset.sum_add_distrib]
    congr 1
    -- `∑ g, ∑ c ∈ Cg g, f c = ∑ c : Fin C, f c` (`Finset.sum_fiberwise`)
    exact Finset.sum_fiberwise Finset.univ coarseOf (fun c => Matrix.vecMulVec (sc c) (sc c))
  refine ⟨halg, ?_⟩
  intro Ω _ P _ sc hL2 hmean sg hcross Ω_true E_coarse E_fine Δ
  have hsg_L2 : ∀ (g : Fin G) (a : Fin k), MemLp (fun ω => sg g ω a) 2 P := by
    intro g a
    have heq : (fun ω => sg g ω a) = fun ω => ∑ c ∈ Cg g, sc c ω a := by
      ext ω; simp [sg, Finset.sum_apply]
    rw [heq]; exact memLp_finsetSum (Cg g) fun c _ => hL2 c a
  have hsg_mean : ∀ (g : Fin G) (a : Fin k), ∫ ω, sg g ω a ∂P = 0 := by
    intro g a
    have heq : (fun ω => sg g ω a) = fun ω => ∑ c ∈ Cg g, sc c ω a := by
      ext ω; simp [sg, Finset.sum_apply]
    rw [heq, integral_finsetSum (Cg g) fun c _ => (hL2 c a).integrable one_le_two]
    exact Finset.sum_eq_zero fun c _ => hmean c a
  have hsum_sc_eq_sg : ∀ ω : Ω, (∑ c : Fin C, sc c ω) = ∑ g : Fin G, sg g ω := by
    intro ω; dsimp [sg]
    exact (Finset.sum_fiberwise Finset.univ coarseOf (fun c => sc c ω)).symm
  -- Step 1: `E_coarse = Ω_true`
  have hsg_prod_int : ∀ (g : Fin G) (a b : Fin k),
      Integrable (fun ω => sg g ω a * sg g ω b) P :=
    fun g a b => (hsg_L2 g a).integrable_mul (hsg_L2 g b)
  have hsc_prod_int : ∀ (c₁ c₂ : Fin C) (a b : Fin k),
      Integrable (fun ω => sc c₁ ω a * sc c₂ ω b) P :=
    fun c₁ c₂ a b => (hL2 c₁ a).integrable_mul (hL2 c₂ b)
  have hEcoarse : E_coarse = Ω_true := by
    ext a b
    dsimp [E_coarse, Ω_true]
    have hlhs : (fun ω => (∑ g : Fin G, Matrix.vecMulVec (sg g ω) (sg g ω)) a b) =
        fun ω => ∑ g : Fin G, sg g ω a * sg g ω b := by
      ext ω; simp [Matrix.sum_apply, Matrix.vecMulVec_apply]
    rw [hlhs, integral_finsetSum Finset.univ fun g _ => hsg_prod_int g a b]
    have hsg_prod : ∀ g : Fin G,
        ∫ ω, sg g ω a * sg g ω b ∂P = covariance (fun ω => sg g ω a) (fun ω => sg g ω b) P := by
      intro g
      have hc := covariance_eq_sub (hsg_L2 g a) (hsg_L2 g b)
      rw [hsg_mean g a, hsg_mean g b] at hc
      simp only [Pi.mul_apply] at hc
      linarith
    simp_rw [hsg_prod, hsum_sc_eq_sg, Finset.sum_apply]
    rw [covariance_fun_sum_fun_sum (fun g => hsg_L2 g a) (fun g => hsg_L2 g b)]
    refine Finset.sum_congr rfl fun g₁ _ => ?_
    rw [Finset.sum_eq_single g₁]
    · intro g₂ _ hg₂; exact hcross (Ne.symm hg₂) a b
    · intro hg₁; exact absurd (Finset.mem_univ g₁) hg₁
  -- Step 2: `E_coarse = E_fine + Δ`, hence `E_fine = Ω_true - Δ`
  have hEsplit : E_coarse = E_fine + Δ := by
    ext a b
    dsimp [E_coarse, E_fine, Δ]
    have hpt : ∀ ω : Ω,
        (∑ g : Fin G, Matrix.vecMulVec (sg g ω) (sg g ω)) a b =
          (∑ c : Fin C, Matrix.vecMulVec (sc c ω) (sc c ω)) a b +
            ∑ g : Fin G, ∑ c₁ ∈ Cg g, ∑ c₂ ∈ (Cg g).erase c₁, sc c₁ ω a * sc c₂ ω b := by
      intro ω
      have h := congr_fun (congr_fun (halg (fun c => sc c ω)) a) b
      simpa [sg, Matrix.add_apply, Matrix.sum_apply, Matrix.vecMulVec_apply] using h
    simp_rw [hpt]
    have hint1 : Integrable (fun ω => (∑ c : Fin C, Matrix.vecMulVec (sc c ω) (sc c ω)) a b) P := by
      have heq : (fun ω => (∑ c : Fin C, Matrix.vecMulVec (sc c ω) (sc c ω)) a b) =
          fun ω => ∑ c : Fin C, sc c ω a * sc c ω b := by
        ext ω; simp [Matrix.sum_apply, Matrix.vecMulVec_apply]
      rw [heq]; exact integrable_finsetSum Finset.univ fun c _ => hsc_prod_int c c a b
    have hint2 : Integrable (fun ω =>
        ∑ g : Fin G, ∑ c₁ ∈ Cg g, ∑ c₂ ∈ (Cg g).erase c₁, sc c₁ ω a * sc c₂ ω b) P :=
      integrable_finsetSum Finset.univ fun g _ =>
        integrable_finsetSum (Cg g) fun c₁ _ =>
          integrable_finsetSum ((Cg g).erase c₁) fun c₂ _ => hsc_prod_int c₁ c₂ a b
    rw [integral_add hint1 hint2]
    congr 1
    rw [integral_finsetSum Finset.univ fun g _ =>
      integrable_finsetSum (Cg g) fun c₁ _ =>
        integrable_finsetSum ((Cg g).erase c₁) fun c₂ _ => hsc_prod_int c₁ c₂ a b]
    simp only [Matrix.sum_apply, Matrix.of_apply]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [integral_finsetSum (Cg g) fun c₁ _ =>
      integrable_finsetSum ((Cg g).erase c₁) fun c₂ _ => hsc_prod_int c₁ c₂ a b]
    refine Finset.sum_congr rfl fun c₁ _ => ?_
    rw [integral_finsetSum ((Cg g).erase c₁) fun c₂ _ => hsc_prod_int c₁ c₂ a b]
  have hEfine : E_fine = Ω_true - Δ := eq_sub_of_add_eq (hEsplit.symm.trans hEcoarse)
  refine ⟨hEcoarse, hEfine, fun hΔ => ?_⟩
  rw [hEfine, sub_sub_cancel]; exact hΔ

set_option maxHeartbeats 800000 in
/-- Clustered OLS is conditionally unbiased given the stacked design. The entries
of the matrix-weighted error must be integrable for the conditional expectation. -/
theorem theorem_4_7_condExp {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G k : ℕ} {ng : Fin G → ℕ}
    {Yg : ∀ g : Fin G, Ω → Fin (ng g) → ℝ}
    {Xg : ∀ g : Fin G, Ω → Matrix (Fin (ng g)) (Fin k) ℝ}
    (hA : Assumption4_4 P ng Yg Xg) (β : Fin k → ℝ)
    (hint : ∀ g i, Integrable (fun ω => Yg g ω i - (Xg g ω *ᵥ β) i) P)
    (hexog : ∀ g i, P[fun ω => Yg g ω i - (Xg g ω *ᵥ β) i |
      MeasurableSpace.comap (fun ω r a => Xg g ω r a) inferInstance] =ᵐ[P] 0)
    (hrank : ∀ᵐ ω ∂P, (ch04b_clusterDesign (fun g => Xg g ω)).rank = k) :
    let mX := MeasurableSpace.comap (fun ω g i j => Xg g ω i j) inferInstance
    let X := fun ω => ch04b_clusterDesign (fun g => Xg g ω)
    let Y := fun ω => ch04b_clusterVec (fun g => Yg g ω)
    let W := fun ω => ((X ω)ᵀ * X ω)⁻¹ * (X ω)ᵀ
    (∀ j (p : Σ g : Fin G, Fin (ng g)),
      Integrable (fun ω => W ω j p * (Y ω p - (X ω *ᵥ β) p)) P) →
    ∀ j, P[fun ω => Ch03.olsCoef (X ω) (Y ω) j | mX] =ᵐ[P] fun _ => β j := by
  intro mX X Y W hW j
  let _ : MeasurableSpace Ω := mΩ
  have hDesign : Measurable[mΩ] (fun ω g i a => Xg g ω i a) :=
    Measurable.of_eval fun g => Measurable.of_eval fun i => Measurable.of_eval fun a =>
      hA.measurable_X g i a
  have hmX : mX ≤ mΩ := hDesign.comap_le
  have hXm : Measurable[mX] X := by
    let _ : MeasurableSpace Ω := mX
    have hid : Measurable[mX] (fun ω g i a => Xg g ω i a) := Measurable.of_comap_le le_rfl
    apply measurable_pi_iff.mpr
    intro p
    apply measurable_pi_iff.mpr
    intro a
    exact (measurable_pi_apply a).comp ((measurable_pi_apply p.2).comp
      ((measurable_pi_apply p.1).comp hid))
  have hWm : Measurable[mX] W := by
    let Gram := fun A : Matrix (Σ g : Fin G, Fin (ng g)) (Fin k) ℝ => Aᵀ * A
    have hGram : Continuous Gram := by dsimp [Gram]; fun_prop
    have hInv : Measurable (fun A => (Gram A)⁻¹) := by
      simp only [Matrix.inv_def, Ring.inverse_eq_inv]
      exact (hGram.matrix_det.measurable.inv).smul hGram.matrix_adjugate.measurable
    let _ : MeasurableSpace Ω := mX
    have hInvX := hInv.comp hXm
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro p
    change Measurable (fun ω => ∑ l, (Gram (X ω))⁻¹ i l * X ω p l)
    exact Finset.measurable_fun_sum _ fun l _ =>
      ((measurable_pi_apply l).comp ((measurable_pi_apply i).comp hInvX)).mul
        ((measurable_pi_apply l).comp ((measurable_pi_apply p).comp hXm))
  let E := fun (p : Σ g : Fin G, Fin (ng g)) ω => Y ω p - (X ω *ᵥ β) p
  let f := fun p ω => W ω j p * E p ω
  have he (p : Σ g : Fin G, Fin (ng g)) : P[E p | mX] =ᵐ[P] 0 :=
    theorem_4_7.2 hA hint hexog p.1 p.2
  have hf (p : Σ g : Fin G, Fin (ng g)) : P[f p | mX] =ᵐ[P] 0 := by
    have hmp : StronglyMeasurable[mX] (fun ω => W ω j p) :=
      ((measurable_pi_apply p).comp ((measurable_pi_apply j).comp hWm)).stronglyMeasurable
    have heI : Integrable (E p) P := hint p.1 p.2
    have hpull := condExp_mul_of_stronglyMeasurable_left hmp (hW j p) heI
    filter_upwards [hpull, he p] with ω h₁ h₂
    change P[f p | mX] ω = W ω j p * P[E p | mX] ω at h₁
    rw [h₁, h₂, Pi.zero_apply, mul_zero]
  have hsumFn : (fun ω => ∑ p, f p ω) = ∑ p, f p := by
    funext ω
    rw [Finset.sum_apply]
  have hsum : P[fun ω => ∑ p, f p ω | mX] =ᵐ[P] 0 := by
    rw [hsumFn]
    refine (condExp_finsetSum (s := Finset.univ) (f := f) (fun p _ => hW j p) mX).trans ?_
    filter_upwards [ae_all_iff.mpr hf] with ω hω
    simp [Finset.sum_apply, hω]
  have heq : (fun ω => Ch03.olsCoef (X ω) (Y ω) j) =ᵐ[P]
      fun ω => β j + ∑ p, f p ω := by
    filter_upwards [hrank] with ω hω
    have hpd : ((X ω)ᵀ * X ω).PosDef := ch04b_posDef_of_rank (by simpa [X] using hω)
    have hd := (Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit
    have hfit : W ω *ᵥ ((X ω) *ᵥ β) = β := by
      dsimp only [W]
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hd, Matrix.one_mulVec]
    have hsumEq : (W ω *ᵥ (Y ω - (X ω) *ᵥ β)) j = ∑ p, f p ω := rfl
    rw [← hsumEq, Matrix.mulVec_sub, hfit]
    rw [Ch03.olsCoef, Matrix.mulVec_mulVec]
    change (W ω *ᵥ Y ω) j = _
    simp
  refine (condExp_congr_ae heq).trans ?_
  have ha := condExp_add (integrable_const (β j))
    (integrable_finsetSum Finset.univ fun p _ => hW j p) mX
  filter_upwards [ha, hsum] with ω h₁ h₂
  change P[fun ω => β j + ∑ p, f p ω | mX] ω =
    P[fun _ => β j | mX] ω + P[fun ω => ∑ p, f p ω | mX] ω at h₁
  rw [h₁, condExp_const hmX (β j), h₂, Pi.zero_apply, add_zero]


end Hansen_METRICS.Ch04
