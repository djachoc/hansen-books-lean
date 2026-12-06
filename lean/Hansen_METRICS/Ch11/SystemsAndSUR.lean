import Hansen_METRICS.AppA
import Hansen_METRICS.AppB
import Hansen_METRICS.Ch03
import Hansen_METRICS.Ch04
import Hansen_METRICS.Ch07
import Hansen_PSE.Common.TendstoInMeasure
import Hansen_PSE.Common.MultivariateGaussian
import Hansen_PSE.Ch07.ConvergenceAndWeakLaws
import Hansen_PSE.Ch08.CLTAndContinuousMapping
import Hansen_PSE.Ch08.DeltaMethodAndPlugin
import Mathlib.Data.Sigma.Order
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Kernel.CondDistrib

/-!
ECON Chapter 11, Part 1: Multivariate Regression Systems, Seemingly Unrelated Regression, and Gaussian Maximum Likelihood (Sections 11.2-11.9).

Formalizes results from Bruce E. Hansen (2022), *Econometrics*, Chapter 11:
`result_11_3_matrix_representation_systems_least`, `result_11_4_finite_sample_expectation_variance`,
`result_11_5_simplifications_asymptotic_score_covariance`, `theorem_11_1`,
`result_11_5_asymptotic_variance_simplifications_common`, `theorem_11_2`, `theorem_11_3`,
`result_11_7_equivalence_sum_matrix_gls`, `theorem_11_4`, `theorem_11_5`, `theorem_11_6`,
`result_11_8_equivalence_sur_ols_common`, `result_11_8_equivalence_sur_ols_diagonal` and
`result_11_9_gaussian_mle_first_order`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Matrix Finset Real
open scoped ENNReal NNReal Topology Kronecker MatrixOrder RealInnerProductSpace
open scoped Matrix.Norms.Frobenius

namespace Hansen_METRICS.Ch11

open Hansen_PSE.Common

/-! ### Systems Regression Encodings and Block-Diagonal Algebra -/

/-- ECON Result (11.3 matrix representation of systems least squares).
Single-observation `m × (Σ j, Fin (k j))` block-diagonal regressor matrix `X̄_i` placing `X_{ji}'`
in row `j` and column block `j`. -/
def sysDesignRow {m : ℕ} {k : Fin m → ℕ}
    (x : ∀ j : Fin m, Fin (k j) → ℝ) : Matrix (Fin m) (Σ j : Fin m, Fin (k j)) ℝ :=
  Matrix.of fun r p => if p.1 = r then x p.1 p.2 else 0

/-- ECON Result (11.3 matrix representation of systems least squares).
Observation-stacked `(n × m) × (Σ j, Fin (k j))` systems regressor matrix `X̄ = [X̄_1', ..., X̄_n']'`. -/
def sysStackedDesign {n m : ℕ} {k : Fin m → ℕ}
    (X : Fin n → ∀ j : Fin m, Fin (k j) → ℝ) :
    Matrix (Fin n × Fin m) (Σ j : Fin m, Fin (k j)) ℝ :=
  Matrix.of fun ir p => sysDesignRow (X ir.1) ir.2 p

/-- ECON Result (11.3 matrix representation of systems least squares).
Observation-stacked `(n × m)` outcome vector `Y = (Y_1', ..., Y_n')'`. -/
def sysStackedOutcome {n m : ℕ} (Y : Fin n → Fin m → ℝ) : Fin n × Fin m → ℝ :=
  fun ir => Y ir.1 ir.2

/-- ECON Result (11.3 matrix representation of systems least squares).
Stacked equation-by-equation ordinary least squares coefficient vector `(β̂_1', ..., β̂_m')'`. -/
def eqByEqOLS {n m : ℕ} {k : Fin m → ℕ}
    (X : Fin n → ∀ j : Fin m, Fin (k j) → ℝ) (Y : Fin n → Fin m → ℝ) :
    (Σ j : Fin m, Fin (k j)) → ℝ :=
  fun p =>
    ((∑ i : Fin n, Matrix.vecMulVec (X i p.1) (X i p.1))⁻¹ *ᵥ
      (∑ i : Fin n, Y i p.1 • X i p.1)) p.2

/-- ECON Result (11.4 finite-sample expectation and variance of systems least squares).
Single-observation `m × (m × k)` common-regressor design matrix `I_m ⊗ x'` with index `Fin m × Fin k`. -/
def commonDesignRow {m k : ℕ} (x : Fin k → ℝ) : Matrix (Fin m) (Fin m × Fin k) ℝ :=
  Matrix.of fun r p => if r = p.1 then x p.2 else 0

/-- ECON Result (11.5 simplifications of asymptotic score covariance).
Entrywise expectation `𝔼[M]` of a random matrix `M : Ω → Matrix ι κ ℝ`. -/
def matExpect {Ω ι κ : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (M : Ω → Matrix ι κ ℝ) : Matrix ι κ ℝ :=
  Matrix.of fun p q => ∫ ω, M ω p q ∂P

/-- ECON Theorem 11.1.
Canonical flattening equivalence `(Σ j : Fin m, Fin (k j)) ≃ Fin (∑ j : Fin m, k j)` identifying
block-indexed system parameters with `ℝ^{\bar k}` (`\bar k = ∑_{j=1}^m k_j`). -/
def sysIdxEquiv {m : ℕ} (k : Fin m → ℕ) :
    (Σ j : Fin m, Fin (k j)) ≃ Fin (∑ j : Fin m, k j) :=
  Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])

/-- ECON Theorem 11.1.
Flattened parameter vector `β = (β_1', ..., β_m')' ∈ EuclideanSpace ℝ (Fin (∑ j, k j))`. -/
def sysPackVec {m : ℕ} {k : Fin m → ℕ}
    (b : ∀ j : Fin m, Fin (k j) → ℝ) : EuclideanSpace ℝ (Fin (∑ j : Fin m, k j)) :=
  WithLp.toLp 2 fun idx => b ((sysIdxEquiv k).symm idx).1 ((sysIdxEquiv k).symm idx).2

/-- ECON Theorem 11.1.
Single-observation `m × (∑ j, k j)` block-diagonal regressor matrix `X̄_i` indexed by `Fin (∑ j, k j)`. -/
def sysDesignMat {m : ℕ} {k : Fin m → ℕ}
    (x : ∀ j : Fin m, Fin (k j) → ℝ) : Matrix (Fin m) (Fin (∑ j : Fin m, k j)) ℝ :=
  (sysDesignRow x).submatrix id (sysIdxEquiv k).symm

/-- ECON Theorem 11.1.
Systems ordinary least squares estimator `β̂_ols = (∑_{i < n} X̄_i' X̄_i)⁻¹ (∑_{i < n} X̄_i' Y_i)`. -/
def sysOLSEstimator {Ω : Type*} {m : ℕ} {k : Fin m → ℕ}
    (Y : ℕ → Ω → Fin m → ℝ) (X : ℕ → Ω → ∀ j : Fin m, Fin (k j) → ℝ)
    (n : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin (∑ j : Fin m, k j)) :=
  let Qhat : Matrix (Fin (∑ j, k j)) (Fin (∑ j, k j)) ℝ :=
    (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, (sysDesignMat (X i ω))ᵀ * sysDesignMat (X i ω)
  let XYhat : Fin (∑ j, k j) → ℝ :=
    (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, (sysDesignMat (X i ω))ᵀ *ᵥ Y i ω
  WithLp.toLp 2 (Qhat⁻¹ *ᵥ XYhat)

/-- ECON Theorem 11.1.
Systems OLS residual vector `ê_i = Y_i - X̄_i β̂_ols`. -/
def sysOLSResidual {Ω : Type*} {m : ℕ} {k : Fin m → ℕ}
    (Y : ℕ → Ω → Fin m → ℝ) (X : ℕ → Ω → ∀ j : Fin m, Fin (k j) → ℝ)
    (n i : ℕ) (ω : Ω) : Fin m → ℝ :=
  Y i ω - sysDesignMat (X i ω) *ᵥ (sysOLSEstimator Y X n ω).ofLp

/-- ECON Theorem 11.3.
Sample error covariance estimator `Σ̂ = n⁻¹ ∑_{i < n} ê_i ê_i'` (11.5). -/
def sysSigmaHat {Ω : Type*} {m : ℕ} {k : Fin m → ℕ}
    (Y : ℕ → Ω → Fin m → ℝ) (X : ℕ → Ω → ∀ j : Fin m, Fin (k j) → ℝ)
    (n : ℕ) (ω : Ω) : Matrix (Fin m) (Fin m) ℝ :=
  (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
    Matrix.vecMulVec (sysOLSResidual Y X n i ω) (sysOLSResidual Y X n i ω)

/-- ECON Theorem 11.3.
Heteroskedasticity-robust systems OLS covariance estimator
`V̂_β = (∑_{i < n} X̄_i' X̄_i)⁻¹ (∑_{i < n} X̄_i' ê_i ê_i' X̄_i) (∑_{i < n} X̄_i' X̄_i)⁻¹`. -/
def sysVarHatRobust {Ω : Type*} {m : ℕ} {k : Fin m → ℕ}
    (Y : ℕ → Ω → Fin m → ℝ) (X : ℕ → Ω → ∀ j : Fin m, Fin (k j) → ℝ)
    (n : ℕ) (ω : Ω) : Matrix (Fin (∑ j : Fin m, k j)) (Fin (∑ j : Fin m, k j)) ℝ :=
  let G := ∑ i ∈ Finset.range n, (sysDesignMat (X i ω))ᵀ * sysDesignMat (X i ω)
  let M := ∑ i ∈ Finset.range n,
    (sysDesignMat (X i ω))ᵀ *
      Matrix.vecMulVec (sysOLSResidual Y X n i ω) (sysOLSResidual Y X n i ω) *
      sysDesignMat (X i ω)
  G⁻¹ * M * G⁻¹

/-- ECON Theorem 11.3.
Homoskedastic systems OLS covariance estimator
`V̂_β⁰ = (∑_{i < n} X̄_i' X̄_i)⁻¹ (∑_{i < n} X̄_i' Σ̂ X̄_i) (∑_{i < n} X̄_i' X̄_i)⁻¹`. -/
def sysVarHatHomo {Ω : Type*} {m : ℕ} {k : Fin m → ℕ}
    (Y : ℕ → Ω → Fin m → ℝ) (X : ℕ → Ω → ∀ j : Fin m, Fin (k j) → ℝ)
    (n : ℕ) (ω : Ω) : Matrix (Fin (∑ j : Fin m, k j)) (Fin (∑ j : Fin m, k j)) ℝ :=
  let G := ∑ i ∈ Finset.range n, (sysDesignMat (X i ω))ᵀ * sysDesignMat (X i ω)
  let M0 := ∑ i ∈ Finset.range n,
    (sysDesignMat (X i ω))ᵀ * sysSigmaHat Y X n ω * sysDesignMat (X i ω)
  G⁻¹ * M0 * G⁻¹

/-- ECON Theorem 11.4.
Feasible Seemingly Unrelated Regression (SUR) estimator
`β̂_sur = (∑_{i < n} X̄_i' Σ̂⁻¹ X̄_i)⁻¹ (∑_{i < n} X̄_i' Σ̂⁻¹ Y_i)` (11.18). -/
def surEstimator {Ω : Type*} {m : ℕ} {k : Fin m → ℕ}
    (Y : ℕ → Ω → Fin m → ℝ) (X : ℕ → Ω → ∀ j : Fin m, Fin (k j) → ℝ)
    (n : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin (∑ j : Fin m, k j)) :=
  let W := (sysSigmaHat Y X n ω)⁻¹
  let Mhat := (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, (sysDesignMat (X i ω))ᵀ * W * sysDesignMat (X i ω)
  let rhs := (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, ((sysDesignMat (X i ω))ᵀ * W) *ᵥ Y i ω
  WithLp.toLp 2 (Mhat⁻¹ *ᵥ rhs)

/-- ECON Theorem 11.6.
SUR finite-sample covariance estimator `V̂_sur = (∑_{i < n} X̄_i' Σ̂⁻¹ X̄_i)⁻¹`. -/
def surVarHat {Ω : Type*} {m : ℕ} {k : Fin m → ℕ}
    (Y : ℕ → Ω → Fin m → ℝ) (X : ℕ → Ω → ∀ j : Fin m, Fin (k j) → ℝ)
    (n : ℕ) (ω : Ω) : Matrix (Fin (∑ j : Fin m, k j)) (Fin (∑ j : Fin m, k j)) ℝ :=
  (∑ i ∈ Finset.range n, (sysDesignMat (X i ω))ᵀ * (sysSigmaHat Y X n ω)⁻¹ * sysDesignMat (X i ω))⁻¹

/-- ECON Result (11.9 Gaussian MLE first-order equations and equivalence to iterated SUR).
Sample Gaussian log-likelihood `ℓ_n(β, S) = -(n m / 2) log(2π) + (n / 2) log(det S) - (1 / 2) ∑_i (Y_i - X̄_i β)' S (Y_i - X̄_i β)`
parameterized by precision matrix `S = Σ⁻¹`. -/
def sysGaussianLogLik {n m : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (Xbar : Fin n → Matrix (Fin m) κ ℝ) (Y : Fin n → Fin m → ℝ)
    (β : κ → ℝ) (S : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  -((n : ℝ) * (m : ℝ) / 2) * Real.log (2 * Real.pi) +
    ((n : ℝ) / 2) * Real.log S.det -
    (1 / 2 : ℝ) * ∑ i : Fin n, (Y i - Xbar i *ᵥ β) ⬝ᵥ (S *ᵥ (Y i - Xbar i *ᵥ β))

private lemma blockDiagonal'_mul_blockDiagonal' {m : ℕ} {k : Fin m → ℕ}
    (A B : ∀ j : Fin m, Matrix (Fin (k j)) (Fin (k j)) ℝ) :
    Matrix.blockDiagonal' A * Matrix.blockDiagonal' B =
      Matrix.blockDiagonal' (fun j => A j * B j) := by
  ext ⟨j₁, a⟩ ⟨j₂, b⟩
  rw [Matrix.mul_apply, Fintype.sum_sigma]
  by_cases hj : j₁ = j₂
  · subst hj
    rw [Finset.sum_eq_single j₁]
    · simp [Matrix.blockDiagonal'_apply_eq, Matrix.mul_apply]
    · intro j _ hj'
      exact Finset.sum_eq_zero fun c _ => by simp [Matrix.blockDiagonal'_apply_ne, hj'.symm]
    · intro h; exact absurd (Finset.mem_univ j₁) h
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hj]
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun c _ => ?_
    by_cases h1 : j₁ = j
    · subst h1
      simp [Matrix.blockDiagonal'_apply_ne _ _ _ hj]
    · simp [Matrix.blockDiagonal'_apply_ne _ _ _ h1]

private lemma blockDiagonal'_one {m : ℕ} {k : Fin m → ℕ} :
    Matrix.blockDiagonal' (fun j : Fin m => (1 : Matrix (Fin (k j)) (Fin (k j)) ℝ)) = 1 := by
  ext ⟨j₁, a⟩ ⟨j₂, b⟩
  by_cases hj : j₁ = j₂
  · subst hj
    simp [Matrix.blockDiagonal'_apply_eq, Matrix.one_apply]
  · simp [Matrix.blockDiagonal'_apply_ne _ _ _ hj, hj]

private lemma blockDiagonal'_inv_of_isUnit {m : ℕ} {k : Fin m → ℕ}
    {S : ∀ j : Fin m, Matrix (Fin (k j)) (Fin (k j)) ℝ}
    (hS : ∀ j : Fin m, IsUnit (S j)) :
    IsUnit (Matrix.blockDiagonal' S) ∧
      (Matrix.blockDiagonal' S)⁻¹ = Matrix.blockDiagonal' (fun j => (S j)⁻¹) := by
  have hmul1 : Matrix.blockDiagonal' S * Matrix.blockDiagonal' (fun j => (S j)⁻¹) = 1 := by
    rw [blockDiagonal'_mul_blockDiagonal']
    have h1 : (fun j : Fin m => S j * (S j)⁻¹) = fun _ => 1 :=
      funext fun j => Matrix.mul_nonsing_inv (S j) ((Matrix.isUnit_iff_isUnit_det _).mp (hS j))
    rw [h1, blockDiagonal'_one]
  have hmul2 : Matrix.blockDiagonal' (fun j => (S j)⁻¹) * Matrix.blockDiagonal' S = 1 := by
    rw [blockDiagonal'_mul_blockDiagonal']
    have h2 : (fun j : Fin m => (S j)⁻¹ * S j) = fun _ => 1 :=
      funext fun j => Matrix.nonsing_inv_mul (S j) ((Matrix.isUnit_iff_isUnit_det _).mp (hS j))
    rw [h2, blockDiagonal'_one]
  exact ⟨⟨⟨_, _, hmul1, hmul2⟩, rfl⟩, Matrix.inv_eq_right_inv hmul1⟩

private lemma mulVec_dotProduct_eq_transpose {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (x : κ → ℝ) (y : ι → ℝ) :
    (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Aᵀ *ᵥ y) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma measurable_dep_proj {α : Type*} [MeasurableSpace α] {m : ℕ} {k : Fin m → ℕ}
    {f : α → ∀ j : Fin m, Fin (k j) → ℝ} (hf : Measurable f) (j : Fin m) (a : Fin (k j)) :
    Measurable (fun x => f x j a) :=
  (measurable_pi_apply a).comp ((measurable_pi_apply j).comp hf)

private lemma sysDesignRow_gram {m : ℕ} {k : Fin m → ℕ}
    (x : ∀ j : Fin m, Fin (k j) → ℝ) :
    (sysDesignRow x)ᵀ * sysDesignRow x =
      Matrix.blockDiagonal' (fun j => Matrix.vecMulVec (x j) (x j)) := by
  ext ⟨j₁, a⟩ ⟨j₂, b⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single j₁]
  · by_cases hj : j₁ = j₂
    · subst hj
      simp [sysDesignRow, Matrix.blockDiagonal'_apply_eq, Matrix.vecMulVec_apply]
    · have hj' : j₂ ≠ j₁ := Ne.symm hj
      simp [sysDesignRow, hj', Matrix.blockDiagonal'_apply_ne _ _ _ hj]
  · intro r _ hr
    have hr' : j₁ ≠ r := Ne.symm hr
    simp [sysDesignRow, hr']
  · intro h; exact absurd (Finset.mem_univ j₁) h

private lemma sysDesignRow_transpose_mulVec {m : ℕ} {k : Fin m → ℕ}
    (x : ∀ j : Fin m, Fin (k j) → ℝ) (y : Fin m → ℝ) :
    (sysDesignRow x)ᵀ *ᵥ y = fun p => y p.1 * x p.1 p.2 := by
  ext ⟨j, a⟩
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
  · simp [sysDesignRow, mul_comm]
  · intro r _ hr
    have hr' : j ≠ r := Ne.symm hr
    simp [sysDesignRow, hr']
  · intro h; exact absurd (Finset.mem_univ j) h

/-! ### Result (11.3 matrix representation of systems least squares) -/

/-- ECON Result (11.3 matrix representation of systems least squares).
Under nonsingular equation-specific Gram matrices `∑_i X_{ji} X_{ji}'`, the stacked systems least
squares formulas `(X̄' X̄)⁻¹ (X̄' Y)` and `(∑_i X̄_i' X̄_i)⁻¹ (∑_i X̄_i' Y_i)` (11.4) coincide
and equal the stacked equation-by-equation OLS vector `eqByEqOLS X Y`. -/
theorem result_11_3_matrix_representation_systems_least {n m : ℕ} {k : Fin m → ℕ}
    (X : Fin n → ∀ j : Fin m, Fin (k j) → ℝ) (Y : Fin n → Fin m → ℝ)
    (hS : ∀ j : Fin m, IsUnit (∑ i : Fin n, Matrix.vecMulVec (X i j) (X i j))) :
    let Xstack := sysStackedDesign X
    let Ystack := sysStackedOutcome Y
    Xstackᵀ * Xstack = ∑ i : Fin n, (sysDesignRow (X i))ᵀ * sysDesignRow (X i) ∧
      (∑ i : Fin n, (sysDesignRow (X i))ᵀ * sysDesignRow (X i)) =
        Matrix.blockDiagonal' (fun j => ∑ i : Fin n, Matrix.vecMulVec (X i j) (X i j)) ∧
      Xstackᵀ *ᵥ Ystack = ∑ i : Fin n, (sysDesignRow (X i))ᵀ *ᵥ Y i ∧
      IsUnit (Xstackᵀ * Xstack) ∧
      (Xstackᵀ * Xstack)⁻¹ *ᵥ (Xstackᵀ *ᵥ Ystack) =
        (∑ i : Fin n, (sysDesignRow (X i))ᵀ * sysDesignRow (X i))⁻¹ *ᵥ
          (∑ i : Fin n, (sysDesignRow (X i))ᵀ *ᵥ Y i) ∧
      (∑ i : Fin n, (sysDesignRow (X i))ᵀ * sysDesignRow (X i))⁻¹ *ᵥ
          (∑ i : Fin n, (sysDesignRow (X i))ᵀ *ᵥ Y i) =
        eqByEqOLS X Y := by
  intro Xstack Ystack
  have hgram1 : Xstackᵀ * Xstack = ∑ i : Fin n, (sysDesignRow (X i))ᵀ * sysDesignRow (X i) := by
    ext p q
    simp only [Xstack, sysStackedDesign, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, Matrix.sum_apply]
    exact Fintype.sum_prod_type _
  have hgram2 : (∑ i : Fin n, (sysDesignRow (X i))ᵀ * sysDesignRow (X i)) =
      Matrix.blockDiagonal' (fun j => ∑ i : Fin n, Matrix.vecMulVec (X i j) (X i j)) := by
    simp_rw [sysDesignRow_gram]
    ext ⟨j₁, a⟩ ⟨j₂, b⟩
    rw [Matrix.sum_apply]
    by_cases hj : j₁ = j₂
    · subst hj
      simp [Matrix.blockDiagonal'_apply_eq, Matrix.sum_apply]
    · simp [Matrix.blockDiagonal'_apply_ne _ _ _ hj]
  have hrhs : Xstackᵀ *ᵥ Ystack = ∑ i : Fin n, (sysDesignRow (X i))ᵀ *ᵥ Y i := by
    ext p
    simp only [Xstack, Ystack, sysStackedDesign, sysStackedOutcome, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Matrix.of_apply, Finset.sum_apply]
    exact Fintype.sum_prod_type _
  obtain ⟨hU, hInv⟩ := blockDiagonal'_inv_of_isUnit hS
  have hU_stack : IsUnit (Xstackᵀ * Xstack) := by rwa [hgram1, hgram2]
  have heq1 : (Xstackᵀ * Xstack)⁻¹ *ᵥ (Xstackᵀ *ᵥ Ystack) =
      (∑ i : Fin n, (sysDesignRow (X i))ᵀ * sysDesignRow (X i))⁻¹ *ᵥ
        (∑ i : Fin n, (sysDesignRow (X i))ᵀ *ᵥ Y i) := by
    rw [hgram1, hrhs]
  refine ⟨hgram1, hgram2, hrhs, hU_stack, heq1, ?_⟩
  rw [hgram2, hInv]
  ext ⟨j, a⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma, Finset.sum_apply,
    sysDesignRow_transpose_mulVec, eqByEqOLS, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp [Matrix.blockDiagonal'_apply_eq]
  · intro j' _ hj'
    exact Finset.sum_eq_zero fun c _ => by simp [Matrix.blockDiagonal'_apply_ne _ _ _ hj'.symm]
  · intro h; exact absurd (Finset.mem_univ j) h

/-! ### Result (11.4 finite-sample expectation and variance of systems least squares) -/

private lemma commonDesignRow_quad {m k : ℕ} (x : Fin k → ℝ) (A : Matrix (Fin m) (Fin m) ℝ) :
    (commonDesignRow x)ᵀ * A * commonDesignRow x = A ⊗ₖ Matrix.vecMulVec x x := by
  ext ⟨j₁, a⟩ ⟨j₂, b⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, commonDesignRow, Matrix.of_apply,
    Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply]
  rw [Finset.sum_eq_single j₂]
  · simp only [↓reduceIte]
    rw [Finset.sum_eq_single j₁]
    · simp only [↓reduceIte]; ring
    · intro r₁ _ hr₁; simp [hr₁]
    · intro h; exact absurd (Finset.mem_univ j₁) h
  · intro r₂ _ hr₂; simp [hr₂]
  · intro h; exact absurd (Finset.mem_univ j₂) h

private lemma commonDesignRow_gram {m k : ℕ} (x : Fin k → ℝ) :
    (commonDesignRow x)ᵀ * commonDesignRow x =
      (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ Matrix.vecMulVec x x := by
  simpa using commonDesignRow_quad x (1 : Matrix (Fin m) (Fin m) ℝ)

private lemma commonDesignRow_transpose_mul {m k : ℕ} (x : Fin k → ℝ)
    (W : Matrix (Fin m) (Fin m) ℝ) :
    (commonDesignRow x)ᵀ * W =
      (W ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℝ)) * (commonDesignRow x)ᵀ := by
  ext ⟨j, a⟩ r
  simp only [Matrix.mul_apply, Matrix.transpose_apply, commonDesignRow, Matrix.of_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  have hL : (∑ s : Fin m, (if s = j then x a else 0) * W s r) = x a * W j r := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro s _ hs; simp [hs]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hR : (∑ p : Fin m × Fin k,
      W j p.1 * (if a = p.2 then (1 : ℝ) else 0) * (if r = p.1 then x p.2 else 0)) =
      W j r * x a := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single r]
    · rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hb; simp [hb.symm]
      · intro h; exact absurd (Finset.mem_univ a) h
    · intro s _ hs
      exact Finset.sum_eq_zero fun b _ => by simp [hs.symm]
    · intro h; exact absurd (Finset.mem_univ r) h
  rw [hL, hR, mul_comm]

private lemma ae_eq_condExp_comap_pi_sys
    {Ω ι β : Type*} [mΩ : MeasurableSpace Ω] [Fintype ι] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ι → β} (hX : ∀ i : ι, Measurable (fun ω => X ω i))
    {g h : Ω → ℝ} (hg : Integrable g P) (hh : Integrable h P)
    (hh_sm : StronglyMeasurable[MeasurableSpace.comap X inferInstance] h)
    (hrect : ∀ B : ι → Set β, (∀ i : ι, MeasurableSet (B i)) →
      ∫ ω in X ⁻¹' Set.univ.pi B, h ω ∂P = ∫ ω in X ⁻¹' Set.univ.pi B, g ω ∂P) :
    h =ᵐ[P] P[g | MeasurableSpace.comap X inferInstance] := by
  have hX_meas : Measurable X := measurable_pi_iff.mpr hX
  refine ae_eq_condExp_of_forall_setIntegral_eq hX_meas.comap_le hg
    (fun _ _ _ => hh.integrableOn) ?_ hh_sm.aestronglyMeasurable
  rintro s ⟨E, hE, rfl⟩ _
  let C : Set (Set (ι → β)) :=
    Set.pi Set.univ '' Set.pi Set.univ fun _ : ι => {A : Set β | MeasurableSet A}
  have hgen : MeasurableSpace.pi = MeasurableSpace.generateFrom C := generateFrom_pi.symm
  have hpi : IsPiSystem C := isPiSystem_pi
  refine MeasurableSpace.induction_on_inter hgen hpi
    (C := fun A _ => ∫ ω in X ⁻¹' A, h ω ∂P = ∫ ω in X ⁻¹' A, g ω ∂P) ?_ ?_ ?_ ?_ E hE
  · simp
  · rintro _ ⟨B, hB, rfl⟩
    exact hrect B (fun i => hB i (Set.mem_univ i))
  · intro A hA ih
    have hAm : MeasurableSet (X ⁻¹' A) := hX_meas hA
    have htot : ∫ ω, h ω ∂P = ∫ ω, g ω ∂P := by
      have hu := hrect (fun _ => Set.univ) (fun _ => MeasurableSet.univ)
      have huniv : Set.univ.pi (fun _ : ι => (Set.univ : Set β)) = Set.univ := by ext; simp
      simpa [huniv] using hu
    have h1 := integral_add_compl hAm hh
    have h2 := integral_add_compl hAm hg
    have hcompl : X ⁻¹' Aᶜ = (X ⁻¹' A)ᶜ := rfl
    rw [hcompl]; linarith
  · intro f hdisj hf ih
    have hpre_eq : X ⁻¹' (⋃ m, f m) = ⋃ m, X ⁻¹' f m := preimage_iUnion
    have hdisj' : Pairwise (Disjoint on fun m => X ⁻¹' f m) :=
      fun _ _ hm => (hdisj hm).preimage X
    have hf' : ∀ m, MeasurableSet (X ⁻¹' f m) := fun m => hX_meas (hf m)
    rw [hpre_eq, integral_iUnion hf' hdisj' hh.integrableOn,
      integral_iUnion hf' hdisj' hg.integrableOn]
    exact tsum_congr ih

private lemma condExp_indep_join_sys
    {Ω ι α β : Type*} [mΩ : MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ι → Ω → α × β} (hZ_meas : ∀ j : ι, Measurable (Z j)) (hindep : iIndepFun Z P)
    (i : ι) {f : α × β → ℝ} (hf_meas : Measurable f)
    (hf_int : Integrable (fun ω => f (Z i ω)) P) :
    P[fun ω => f (Z i ω) | MeasurableSpace.comap (fun ω j => (Z j ω).2) inferInstance] =ᵐ[P]
      P[fun ω => f (Z i ω) | MeasurableSpace.comap (fun ω => (Z i ω).2) inferInstance] := by
  let X : Ω → ι → β := fun ω j => (Z j ω).2
  have hX_meas : ∀ j : ι, Measurable (fun ω => X ω j) :=
    fun j => measurable_snd.comp (hZ_meas j)
  have hmXi_le_mX :
      MeasurableSpace.comap (fun ω => (Z i ω).2) inferInstance ≤
        MeasurableSpace.comap X inferInstance := by
    rintro _ ⟨A, hA, rfl⟩
    exact ⟨Function.eval i ⁻¹' A, measurable_pi_apply i hA, rfl⟩
  have hmXi_le : MeasurableSpace.comap (fun ω => (Z i ω).2) inferInstance ≤ mΩ :=
    (hX_meas i).comap_le
  set h : Ω → ℝ :=
    P[fun ω => f (Z i ω) | MeasurableSpace.comap (fun ω => (Z i ω).2) inferInstance]
  have hh_sm_Xi :
      StronglyMeasurable[MeasurableSpace.comap (fun ω => (Z i ω).2) inferInstance] h :=
    stronglyMeasurable_condExp
  have hh_sm_X : StronglyMeasurable[MeasurableSpace.comap X inferInstance] h :=
    hh_sm_Xi.mono hmXi_le_mX
  have hh_int : Integrable h P := integrable_condExp
  refine (ae_eq_condExp_comap_pi_sys hX_meas hf_int hh_int hh_sm_X ?_).symm
  intro B hB
  let S_i : Set Ω := {ω | X ω i ∈ B i}
  let S_rest : Set Ω := ⋂ j ∈ Finset.univ.erase i, {ω | X ω j ∈ B j}
  have hrect_split : X ⁻¹' Set.univ.pi B = S_i ∩ S_rest := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_univ_pi, S_i, S_rest, Set.mem_inter_iff, Set.mem_iInter,
      Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun hall => ⟨hall i, fun j _ => hall j⟩,
      fun ⟨hi, hrest⟩ j => if hji : j = i then hji ▸ hi else hrest j hji⟩
  have hSi_mXi :
      MeasurableSet[MeasurableSpace.comap (fun ω => (Z i ω).2) inferInstance] S_i :=
    ⟨B i, hB i, rfl⟩
  have hSi_meas : MeasurableSet S_i := hmXi_le _ hSi_mXi
  have hdisj : Disjoint ({i} : Finset ι) (Finset.univ.erase i) := by simp
  have hind_split := hindep.indepFun_finset ({i} : Finset ι) (Finset.univ.erase i) hdisj hZ_meas
  let restVal : Ω → (∀ j : Finset.univ.erase i, α × β) := fun ω j => Z j.1 ω
  have hrest_meas : Measurable restVal := measurable_pi_iff.mpr fun j => hZ_meas j.1
  have hind_Zi_rest : IndepFun (Z i) restVal P := by
    have heval : Z i = (fun u : (∀ j : ({i} : Finset ι), α × β) => u ⟨i, by simp⟩) ∘
        (fun ω (j : ({i} : Finset ι)) => Z j.1 ω) := rfl
    rw [heval]
    exact hind_split.comp (measurable_pi_apply _) measurable_id
  let E_rest : Set (∀ j : Finset.univ.erase i, α × β) :=
    Set.univ.pi fun j => Set.univ ×ˢ B j.1
  have hE_rest_meas : MeasurableSet E_rest :=
    MeasurableSet.univ_pi fun j => MeasurableSet.univ.prod (hB j.1)
  have hS_rest_eq : S_rest = restVal ⁻¹' E_rest := by ext ω; simp [S_rest, restVal, E_rest, X]
  let indRest : Ω → ℝ := (E_rest.indicator (fun _ => (1 : ℝ))) ∘ restVal
  have hindRest_apply : ∀ ω, indRest ω = S_rest.indicator (fun _ => (1 : ℝ)) ω := by
    intro ω
    simp only [indRest, Function.comp_apply, hS_rest_eq]
    by_cases hω : restVal ω ∈ E_rest <;> simp [hω]
  obtain ⟨h_fn, hh_fn_meas, hh_fn_eq⟩ := hh_sm_Xi.measurable.exists_eq_measurable_comp
  let U_h : (α × β) → ℝ := fun z => (B i).indicator (fun x => h_fn x) z.2
  let U_g : (α × β) → ℝ := fun z => (B i).indicator (fun _ => f z) z.2
  have hUh_meas : Measurable U_h := by
    have : U_h = ((B i).indicator h_fn) ∘ Prod.snd := by
      ext z; by_cases hz : z.2 ∈ B i <;> simp [U_h, hz]
    rw [this]; exact (hh_fn_meas.indicator (hB i)).comp measurable_snd
  have hUg_meas : Measurable U_g := by
    have : U_g = {z : α × β | z.2 ∈ B i}.indicator f := by
      ext z; by_cases hz : z.2 ∈ B i <;> simp [U_g, hz]
    rw [this]; exact hf_meas.indicator (measurable_snd (hB i))
  have hUh_comp : (U_h ∘ Z i) = S_i.indicator h := by
    ext ω
    have hω_eq := congr_fun hh_fn_eq ω
    simp only [Function.comp_apply] at hω_eq ⊢
    by_cases hω : X ω i ∈ B i <;> simp [U_h, S_i, X, hω, hω_eq]
  have hUg_comp : (U_g ∘ Z i) = S_i.indicator (fun ω => f (Z i ω)) := by
    ext ω; by_cases hω : X ω i ∈ B i <;> simp [U_g, S_i, X, hω]
  have hind_h : IndepFun (S_i.indicator h) indRest P := by
    rw [← hUh_comp]; exact hind_Zi_rest.comp hUh_meas (measurable_const.indicator hE_rest_meas)
  have hind_g : IndepFun (S_i.indicator (fun ω => f (Z i ω))) indRest P := by
    rw [← hUg_comp]; exact hind_Zi_rest.comp hUg_meas (measurable_const.indicator hE_rest_meas)
  have hS_rest_meas : MeasurableSet S_rest := hS_rest_eq ▸ hrest_meas hE_rest_meas
  have h_prod_eq : ∀ F : Ω → ℝ, Integrable F P →
      ∫ ω in S_i ∩ S_rest, F ω ∂P = ∫ ω, (S_i.indicator F * indRest) ω ∂P := by
    intro F _
    rw [← integral_indicator (hSi_meas.inter hS_rest_meas)]
    congr 1; ext ω; rw [Pi.mul_apply, hindRest_apply]
    by_cases h1 : ω ∈ S_i <;> by_cases h2 : ω ∈ S_rest <;> simp [h1, h2]
  have hRest_int : Integrable indRest P :=
    ((integrable_const (1 : ℝ)).indicator hS_rest_meas).congr
      (ae_of_all _ fun ω => (hindRest_apply ω).symm)
  rw [hrect_split, h_prod_eq h hh_int, h_prod_eq _ hf_int,
    hind_h.integral_mul_eq_mul_integral (hh_int.indicator hSi_meas).aestronglyMeasurable
      hRest_int.aestronglyMeasurable,
    hind_g.integral_mul_eq_mul_integral (hf_int.indicator hSi_meas).aestronglyMeasurable
      hRest_int.aestronglyMeasurable,
    integral_indicator hSi_meas, integral_indicator hSi_meas,
    setIntegral_condExp hmXi_le hf_int hSi_mXi]

private lemma condExp_mul_indep_join_eq_zero_sys
    {Ω ι α β : Type*} [mΩ : MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ι → Ω → α × β} (hZ_meas : ∀ m : ι, Measurable (Z m)) (hindep : iIndepFun Z P)
    {i j : ι} (hij : i ≠ j) {f₁ f₂ : α × β → ℝ}
    (hf₁_meas : Measurable f₁) (hf₂_meas : Measurable f₂)
    (hf₁_int : Integrable (fun ω => f₁ (Z i ω)) P)
    (hf₂_int : Integrable (fun ω => f₂ (Z j ω)) P)
    (hf₁_ce : P[fun ω => f₁ (Z i ω) | MeasurableSpace.comap (fun ω => (Z i ω).2) inferInstance]
      =ᵐ[P] 0) :
    P[fun ω => f₁ (Z i ω) * f₂ (Z j ω) |
      MeasurableSpace.comap (fun ω m => (Z m ω).2) inferInstance] =ᵐ[P] 0 := by
  let X : Ω → ι → β := fun ω m => (Z m ω).2
  have hX_meas : ∀ m : ι, Measurable (fun ω => X ω m) :=
    fun m => measurable_snd.comp (hZ_meas m)
  have hmXi_le : MeasurableSpace.comap (fun ω => X ω i) inferInstance ≤ mΩ :=
    (hX_meas i).comap_le
  have hind_ij : IndepFun (fun ω => f₁ (Z i ω)) (fun ω => f₂ (Z j ω)) P :=
    (hindep.indepFun hij).comp hf₁_meas hf₂_meas
  have hprod_int : Integrable (fun ω => f₁ (Z i ω) * f₂ (Z j ω)) P :=
    hind_ij.integrable_mul hf₁_int hf₂_int
  refine (ae_eq_condExp_comap_pi_sys hX_meas hprod_int (integrable_zero _ _ _)
    stronglyMeasurable_zero ?_).symm
  intro B hB
  simp only [Pi.zero_apply, integral_zero]
  let S_i : Set Ω := {ω | X ω i ∈ B i}
  let S_rest : Set Ω := ⋂ m ∈ Finset.univ.erase i, {ω | X ω m ∈ B m}
  have hrect_split : X ⁻¹' Set.univ.pi B = S_i ∩ S_rest := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_univ_pi, S_i, S_rest, Set.mem_inter_iff, Set.mem_iInter,
      Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun hall => ⟨hall i, fun m _ => hall m⟩,
      fun ⟨hi, hr⟩ m => if hmi : m = i then hmi ▸ hi else hr m hmi⟩
  have hSi_mXi :
      MeasurableSet[MeasurableSpace.comap (fun ω => X ω i) inferInstance] S_i :=
    ⟨B i, hB i, rfl⟩
  have hSi_meas : MeasurableSet S_i := hmXi_le _ hSi_mXi
  have hdisj : Disjoint ({i} : Finset ι) (Finset.univ.erase i) := by simp
  have hind_split := hindep.indepFun_finset ({i} : Finset ι) (Finset.univ.erase i) hdisj hZ_meas
  let restVal : Ω → (∀ m : Finset.univ.erase i, α × β) := fun ω m => Z m.1 ω
  have hrest_meas : Measurable restVal := measurable_pi_iff.mpr fun m => hZ_meas m.1
  have hind_Zi_rest : IndepFun (Z i) restVal P := by
    have heval : Z i = (fun u : (∀ m : ({i} : Finset ι), α × β) => u ⟨i, by simp⟩) ∘
        (fun ω (m : ({i} : Finset ι)) => Z m.1 ω) := rfl
    rw [heval]
    exact hind_split.comp (measurable_pi_apply _) measurable_id
  let E_rest : Set (∀ m : Finset.univ.erase i, α × β) :=
    Set.univ.pi fun m => Set.univ ×ˢ B m.1
  have hE_rest_meas : MeasurableSet E_rest :=
    MeasurableSet.univ_pi fun m => MeasurableSet.univ.prod (hB m.1)
  have hS_rest_eq : S_rest = restVal ⁻¹' E_rest := by ext ω; simp [S_rest, restVal, E_rest, X]
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  let jSub : Finset.univ.erase i := ⟨j, hj_mem⟩
  let V_rest : (∀ m : Finset.univ.erase i, α × β) → ℝ :=
    E_rest.indicator (fun u => f₂ (u jSub))
  have hV_rest_meas : Measurable V_rest :=
    (hf₂_meas.comp (measurable_pi_apply jSub)).indicator hE_rest_meas
  let U_i : (α × β) → ℝ := {z : α × β | z.2 ∈ B i}.indicator f₁
  have hUi_meas : Measurable U_i := hf₁_meas.indicator (measurable_snd (hB i))
  have hUi_comp : (U_i ∘ Z i) = S_i.indicator (fun ω => f₁ (Z i ω)) := by
    ext ω; by_cases hω : X ω i ∈ B i <;> simp [U_i, S_i, X, hω]
  have hV_comp : (V_rest ∘ restVal) = S_rest.indicator (fun ω => f₂ (Z j ω)) := by
    ext ω; simp only [Function.comp_apply, V_rest, hS_rest_eq, jSub]
    by_cases hω : restVal ω ∈ E_rest <;> simp [hω, restVal]
  have hind_prod :
      IndepFun (S_i.indicator (fun ω => f₁ (Z i ω)))
        (S_rest.indicator (fun ω => f₂ (Z j ω))) P := by
    rw [← hUi_comp, ← hV_comp]
    exact hind_Zi_rest.comp hUi_meas hV_rest_meas
  have hS_rest_meas : MeasurableSet S_rest := hS_rest_eq ▸ hrest_meas hE_rest_meas
  have h_rewrite : ∫ ω in S_i ∩ S_rest, f₁ (Z i ω) * f₂ (Z j ω) ∂P =
      ∫ ω, (S_i.indicator (fun ω' => f₁ (Z i ω')) *
        S_rest.indicator (fun ω' => f₂ (Z j ω'))) ω ∂P := by
    rw [← integral_indicator (hSi_meas.inter hS_rest_meas)]
    congr 1; ext ω; rw [Pi.mul_apply]
    by_cases h1 : ω ∈ S_i <;> by_cases h2 : ω ∈ S_rest <;> simp [h1, h2]
  have hzero_i : ∫ ω, S_i.indicator (fun ω' => f₁ (Z i ω')) ω ∂P = 0 := by
    rw [integral_indicator hSi_meas, ← setIntegral_condExp hmXi_le hf₁_int hSi_mXi]
    have hae0 : ∀ᵐ ω ∂P.restrict S_i,
        P[fun ω' => f₁ (Z i ω') |
          MeasurableSpace.comap (fun ω' => X ω' i) inferInstance] ω = 0 :=
      ae_restrict_of_ae hf₁_ce
    rw [integral_congr_ae hae0, integral_zero]
  rw [hrect_split, h_rewrite,
    hind_prod.integral_mul_eq_mul_integral (hf₁_int.indicator hSi_meas).aestronglyMeasurable
      (hf₂_int.indicator hS_rest_meas).aestronglyMeasurable,
    hzero_i, zero_mul]

/-- ECON Result (11.4 finite-sample expectation and variance of systems least squares).
Under mutually independent observations `(Y_i, X_i)` (`i : Fin n`), Borel-measurable design map
`xbarFn : Ξ → Matrix (Fin m) κ ℝ`, conditional mean-zero errors `𝔼[e_i | X_i] = 0` (11.7) with
finite second moments `e_{ir} ∈ L²(P)`, and a.s. nonsingular sample Gram matrix
`∑_i X̄_i' X̄_i`:
(1) `P[e_{ir} | σ(X)] = 0` and `P[e_{ir} e_{js} | σ(X)] = δ_{ij} Σ_i(X_i)_{rs}` a.s.
(2) under the regular conditional distribution `condDistrib e_all X_all P x`, for `(P.map X_all)`-a.e.
design `x`, the systems OLS estimator `β̂(x, X̄(x)β + ε)` has exact conditional mean `β` and exact
conditional covariance `(X̄' X̄)⁻¹ (∑_i X̄_i' Σ_i(x_i) X̄_i) (X̄' X̄)⁻¹` (requiring zero moment
assumptions on `X_i`).
(3) under conditional homoskedasticity `𝔼[e_i e_i' | X_i] = Σ` (11.8), the conditional covariance
simplifies to `(X̄' X̄)⁻¹ (∑_i X̄_i' Σ X̄_i) (X̄' X̄)⁻¹`.
(4) with common regressors `X̄_i = I_m ⊗ X_i'` and nonsingular `X' X`, the general and homoskedastic
variance formulas equal `(I_m ⊗ (X' X)⁻¹) (∑_i (Σ_i ⊗ X_i X_i')) (I_m ⊗ (X' X)⁻¹)` and
`Σ ⊗ (X' X)⁻¹` (11.6). -/
theorem result_11_4_finite_sample_expectation_variance
    {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {n m : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Y : Fin n → Ω → Fin m → ℝ} {X_obs : Fin n → Ω → Ξ}
    (xbarFn : Ξ → Matrix (Fin m) κ ℝ) (hxbar_meas : Measurable xbarFn)
    (β : κ → ℝ)
    (hZ_meas : ∀ i : Fin n, Measurable (fun ω => (Y i ω, X_obs i ω)))
    (hindep : iIndepFun (fun i ω => (Y i ω, X_obs i ω)) P)
    (hL2_e : ∀ (i : Fin n) (r : Fin m),
      MemLp (fun ω => Y i ω r - (xbarFn (X_obs i ω) *ᵥ β) r) 2 P)
    (hce_zero : ∀ (i : Fin n) (r : Fin m),
      P[fun ω => Y i ω r - (xbarFn (X_obs i ω) *ᵥ β) r |
        MeasurableSpace.comap (X_obs i) inferInstance] =ᵐ[P] 0)
    (hdet_ae : ∀ᵐ ω ∂P, IsUnit (∑ i : Fin n, (xbarFn (X_obs i ω))ᵀ * xbarFn (X_obs i ω)).det) :
    let X_all : Ω → Fin n → Ξ := fun ω i => X_obs i ω
    let e : Fin n → Ω → Fin m → ℝ := fun i ω r => Y i ω r - (xbarFn (X_obs i ω) *ᵥ β) r
    let e_all : Ω → Fin n × Fin m → ℝ := fun ω ir => e ir.1 ω ir.2
    let G_x : (Fin n → Ξ) → Matrix κ κ ℝ := fun x => ∑ i : Fin n, (xbarFn (x i))ᵀ * xbarFn (x i)
    let betaHat_x : (Fin n → Ξ) → (Fin n × Fin m → ℝ) → κ → ℝ := fun x ε =>
      (G_x x)⁻¹ *ᵥ (∑ i : Fin n, (xbarFn (x i))ᵀ *ᵥ (xbarFn (x i) *ᵥ β + fun r => ε (i, r)))
    let Sigma_x : Fin n → (Fin n → Ξ) → Matrix (Fin m) (Fin m) ℝ := fun i x =>
      Matrix.of fun r s => ∫ ε, ε (i, r) * ε (i, s) ∂(condDistrib e_all X_all P x)
    (∀ (i : Fin n) (r : Fin m),
      P[fun ω => e i ω r | MeasurableSpace.comap X_all inferInstance] =ᵐ[P] 0) ∧
    (∀ (i j : Fin n) (r s : Fin m),
      P[fun ω => e i ω r * e j ω s | MeasurableSpace.comap X_all inferInstance] =ᵐ[P]
        if i = j then
          P[fun ω => e i ω r * e i ω s | MeasurableSpace.comap (X_obs i) inferInstance]
        else 0) ∧
    (∀ (i : Fin n) (r s : Fin m),
      (fun ω => Sigma_x i (X_all ω) r s) =ᵐ[P]
        P[fun ω => e i ω r * e i ω s | MeasurableSpace.comap (X_obs i) inferInstance]) ∧
    (∀ᵐ x ∂(P.map X_all),
      (∫ ε, betaHat_x x ε ∂(condDistrib e_all X_all P x)) = β ∧
      ∀ p q : κ,
        cov[fun ε => betaHat_x x ε p, fun ε => betaHat_x x ε q; condDistrib e_all X_all P x] =
          ((G_x x)⁻¹ * (∑ i : Fin n, (xbarFn (x i))ᵀ * Sigma_x i x * xbarFn (x i)) *
            (G_x x)⁻¹) p q) ∧
    (∀ (SigmaMat : Matrix (Fin m) (Fin m) ℝ),
      (∀ (i : Fin n) (r s : Fin m),
        P[fun ω => e i ω r * e i ω s | MeasurableSpace.comap (X_obs i) inferInstance] =ᵐ[P]
          fun _ => SigmaMat r s) →
      ∀ᵐ x ∂(P.map X_all), ∀ p q : κ,
        cov[fun ε => betaHat_x x ε p, fun ε => betaHat_x x ε q; condDistrib e_all X_all P x] =
          ((G_x x)⁻¹ * (∑ i : Fin n, (xbarFn (x i))ᵀ * SigmaMat * xbarFn (x i)) * (G_x x)⁻¹) p q) ∧
    (∀ {k_c : ℕ} (x_c : Fin n → Fin k_c → ℝ) (Sig : Fin n → Matrix (Fin m) (Fin m) ℝ)
        (SigmaMat : Matrix (Fin m) (Fin m) ℝ),
      IsUnit (∑ i : Fin n, Matrix.vecMulVec (x_c i) (x_c i)) →
        (let G_c := ∑ i : Fin n, (commonDesignRow (m := m) (x_c i))ᵀ * commonDesignRow (x_c i)
         let XX := ∑ i : Fin n, Matrix.vecMulVec (x_c i) (x_c i)
         G_c⁻¹ * (∑ i : Fin n, (commonDesignRow (x_c i))ᵀ * Sig i * commonDesignRow (x_c i)) *
             G_c⁻¹ =
           ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ XX⁻¹) *
             (∑ i : Fin n, Sig i ⊗ₖ Matrix.vecMulVec (x_c i) (x_c i)) *
             ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ XX⁻¹) ∧
         G_c⁻¹ * (∑ i : Fin n, (commonDesignRow (x_c i))ᵀ * SigmaMat * commonDesignRow (x_c i)) *
             G_c⁻¹ =
           SigmaMat ⊗ₖ XX⁻¹)) := by
  intro X_all e e_all G_x betaHat_x Sigma_x
  let Z : Fin n → Ω → (Fin m → ℝ) × Ξ := fun i ω => (Y i ω, X_obs i ω)
  have hX_meas : ∀ i : Fin n, Measurable (X_obs i) := fun i => measurable_snd.comp (hZ_meas i)
  have hXall_meas : Measurable X_all := measurable_pi_iff.mpr hX_meas
  let f_er : Fin m → ((Fin m → ℝ) × Ξ) → ℝ := fun r z => z.1 r - (xbarFn z.2 *ᵥ β) r
  have hfer_meas : ∀ r : Fin m, Measurable (f_er r) := by
    intro r
    refine ((measurable_pi_apply r).comp measurable_fst).sub ?_
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum Finset.univ fun p _ =>
      (((measurable_pi_apply p).comp ((measurable_pi_apply r).comp
        (hxbar_meas.comp measurable_snd)))).mul_const (β p)
  have he_meas : ∀ (i : Fin n) (r : Fin m), Measurable (fun ω => e i ω r) :=
    fun i r => (hfer_meas r).comp (hZ_meas i)
  have heall_meas : Measurable e_all := measurable_pi_iff.mpr fun ir => he_meas ir.1 ir.2
  have he_int : ∀ (i : Fin n) (r : Fin m), Integrable (fun ω => e i ω r) P :=
    fun i r => (hL2_e i r).integrable one_le_two
  have he_prod_int_same : ∀ (i : Fin n) (r s : Fin m),
      Integrable (fun ω => e i ω r * e i ω s) P :=
    fun i r s => (hL2_e i r).integrable_mul (hL2_e i s)
  have he_prod_int : ∀ (i j : Fin n) (r s : Fin m),
      Integrable (fun ω => e i ω r * e j ω s) P := by
    intro i j r s
    by_cases hij : i = j
    · subst hij; exact he_prod_int_same i r s
    · exact ((hindep.indepFun hij).comp (hfer_meas r) (hfer_meas s)).integrable_mul
        (he_int i r) (he_int j s)
  -- (1) Conditional error moments given all X
  have hce1 : ∀ (i : Fin n) (r : Fin m),
      P[fun ω => e i ω r | MeasurableSpace.comap X_all inferInstance] =ᵐ[P] 0 := by
    intro i r
    exact (condExp_indep_join_sys hZ_meas hindep i (hfer_meas r) (he_int i r)).trans (hce_zero i r)
  have hce2 : ∀ (i j : Fin n) (r s : Fin m),
      P[fun ω => e i ω r * e j ω s | MeasurableSpace.comap X_all inferInstance] =ᵐ[P]
        if i = j then
          P[fun ω => e i ω r * e i ω s | MeasurableSpace.comap (X_obs i) inferInstance]
        else 0 := by
    intro i j r s
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      exact condExp_indep_join_sys hZ_meas hindep i ((hfer_meas r).mul (hfer_meas s))
        (he_prod_int_same i r s)
    · simp only [hij, ↓reduceIte]
      exact condExp_mul_indep_join_eq_zero_sys hZ_meas hindep hij (hfer_meas r) (hfer_meas s)
        (he_int i r) (he_int j s) (hce_zero i r)
  -- Bridge to condDistrib e_all X_all P
  have hSig_bridge : ∀ (i : Fin n) (r s : Fin m),
      (fun ω => Sigma_x i (X_all ω) r s) =ᵐ[P]
        P[fun ω => e i ω r * e i ω s | MeasurableSpace.comap (X_obs i) inferInstance] := by
    intro i r s
    let prodFn : (Fin n × Fin m → ℝ) → ℝ := fun ε => ε (i, r) * ε (i, s)
    have hp_sm : StronglyMeasurable prodFn :=
      ((measurable_pi_apply (i, r)).mul (measurable_pi_apply (i, s))).stronglyMeasurable
    have hb := condExp_ae_eq_integral_condDistrib hXall_meas heall_meas.aemeasurable hp_sm
      (he_prod_int_same i r s)
    filter_upwards [hb.symm, hce2 i i r s] with ω h1 h2
    simp only [↓reduceIte] at h2
    exact h1.trans h2
  have hcd_L2 : ∀ ir : Fin n × Fin m,
      ∀ᵐ x ∂(P.map X_all),
        Integrable (fun ε : Fin n × Fin m → ℝ => ε ir) (condDistrib e_all X_all P x) ∧
          Integrable (fun ε : Fin n × Fin m → ℝ => (ε ir) ^ 2) (condDistrib e_all X_all P x) := by
    intro ir
    let p1 : (Fin n → Ξ) × (Fin n × Fin m → ℝ) → ℝ := fun z => z.2 ir
    let p2 : (Fin n → Ξ) × (Fin n × Fin m → ℝ) → ℝ := fun z => (z.2 ir) ^ 2
    have hp1_meas : Measurable p1 := (measurable_pi_apply ir).comp measurable_snd
    have hp2_meas : Measurable p2 := hp1_meas.pow_const 2
    have hm1 : Integrable p1 (P.map fun ω => (X_all ω, e_all ω)) :=
      (integrable_map_measure hp1_meas.aestronglyMeasurable
        (hXall_meas.prodMk heall_meas).aemeasurable).mpr (he_int ir.1 ir.2)
    have hm2 : Integrable p2 (P.map fun ω => (X_all ω, e_all ω)) :=
      (integrable_map_measure hp2_meas.aestronglyMeasurable
        (hXall_meas.prodMk heall_meas).aemeasurable).mpr ((hL2_e ir.1 ir.2).integrable_sq)
    filter_upwards [hm1.condDistrib_ae_map hXall_meas.aemeasurable heall_meas.aemeasurable,
      hm2.condDistrib_ae_map hXall_meas.aemeasurable heall_meas.aemeasurable] with x hx1 hx2
    exact ⟨hx1, hx2⟩
  have hcd_mean0 : ∀ ir : Fin n × Fin m,
      ∀ᵐ x ∂(P.map X_all), (∫ ε, ε ir ∂(condDistrib e_all X_all P x)) = 0 := by
    intro ir
    have hb := condExp_ae_eq_integral_condDistrib hXall_meas heall_meas.aemeasurable
      (measurable_pi_apply ir).stronglyMeasurable (he_int ir.1 ir.2)
    have haeP : ∀ᵐ ω ∂P, (∫ ε, ε ir ∂(condDistrib e_all X_all P (X_all ω))) = 0 := by
      filter_upwards [hb.symm, hce1 ir.1 ir.2] with ω h1 h2
      exact h1.trans h2
    let p1 : (Fin n → Ξ) × (Fin n × Fin m → ℝ) → ℝ := fun z => z.2 ir
    have hp1_sm : StronglyMeasurable p1 :=
      ((measurable_pi_apply ir).comp measurable_snd).stronglyMeasurable
    have hm : Measurable (fun x : Fin n → Ξ => ∫ ε, p1 (x, ε) ∂(condDistrib e_all X_all P x)) :=
      (StronglyMeasurable.integral_condDistrib hp1_sm).measurable
    exact (ae_map_iff hXall_meas.aemeasurable (measurableSet_eq_fun hm measurable_const)).mpr haeP
  have hcd_prod : ∀ ir js : Fin n × Fin m,
      ∀ᵐ x ∂(P.map X_all),
        (∫ ε, ε ir * ε js ∂(condDistrib e_all X_all P x)) =
          if ir.1 = js.1 then Sigma_x ir.1 x ir.2 js.2 else 0 := by
    intro ir js
    by_cases hij : ir.1 = js.1
    · refine ae_of_all _ fun x => ?_
      rcases ir with ⟨i, r⟩; rcases js with ⟨j, s⟩
      dsimp at hij; subst hij
      simp [Sigma_x]
    · let p12 : (Fin n × Fin m → ℝ) → ℝ := fun ε => ε ir * ε js
      have hp12_sm : StronglyMeasurable p12 :=
        ((measurable_pi_apply ir).mul (measurable_pi_apply js)).stronglyMeasurable
      have hb := condExp_ae_eq_integral_condDistrib hXall_meas heall_meas.aemeasurable hp12_sm
        (he_prod_int ir.1 js.1 ir.2 js.2)
      have haeP : ∀ᵐ ω ∂P, (∫ ε, ε ir * ε js ∂(condDistrib e_all X_all P (X_all ω))) = 0 := by
        filter_upwards [hb.symm, hce2 ir.1 js.1 ir.2 js.2] with ω h1 h2
        simp only [hij, ↓reduceIte] at h2
        exact h1.trans h2
      let q12 : (Fin n → Ξ) × (Fin n × Fin m → ℝ) → ℝ := fun z => z.2 ir * z.2 js
      have hq12_sm : StronglyMeasurable q12 :=
        (((measurable_pi_apply ir).comp measurable_snd).mul
          ((measurable_pi_apply js).comp measurable_snd)).stronglyMeasurable
      have hm : Measurable (fun x : Fin n → Ξ =>
          ∫ ε, q12 (x, ε) ∂(condDistrib e_all X_all P x)) :=
        (StronglyMeasurable.integral_condDistrib hq12_sm).measurable
      filter_upwards [(ae_map_iff hXall_meas.aemeasurable
        (measurableSet_eq_fun hm measurable_const)).mpr haeP] with x hx
      simp only [hij, ↓reduceIte]
      exact hx
  have hdet_map : ∀ᵐ x ∂(P.map X_all), IsUnit (G_x x).det := by
    have hG_meas : Measurable (fun x : Fin n → Ξ => (G_x x).det) := by
      have hGx_meas : Measurable G_x := by
        refine Measurable.of_eval fun p => Measurable.of_eval fun q => ?_
        simp only [G_x, Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply]
        refine Finset.measurable_sum Finset.univ fun i _ =>
          Finset.measurable_sum Finset.univ fun r _ => ?_
        exact (((measurable_pi_apply p).comp ((measurable_pi_apply r).comp
          (hxbar_meas.comp (measurable_pi_apply i))))).mul
          (((measurable_pi_apply q).comp ((measurable_pi_apply r).comp
            (hxbar_meas.comp (measurable_pi_apply i)))))
      exact continuous_id.matrix_det.measurable.comp hGx_meas
    have hset : {x : Fin n → Ξ | IsUnit (G_x x).det} = {x | (G_x x).det ≠ 0} := by
      ext x; exact isUnit_iff_ne_zero
    rw [ae_iff, show {x : Fin n → Ξ | ¬ IsUnit (G_x x).det} = {x | (G_x x).det = 0} by
      ext x; simp [isUnit_iff_ne_zero]]
    rw [Measure.map_apply hXall_meas (measurableSet_eq_fun hG_meas measurable_const)]
    have h0 : {ω : Ω | ¬ IsUnit (G_x (X_all ω)).det} = X_all ⁻¹' {x | (G_x x).det = 0} := by
      ext ω; simp [isUnit_iff_ne_zero]
    rw [← h0]
    exact ae_iff.mp hdet_ae
  -- Combine on (P.map X_all)-a.e. x
  have hmain_x : ∀ᵐ x ∂(P.map X_all),
      (∫ ε, betaHat_x x ε ∂(condDistrib e_all X_all P x)) = β ∧
      ∀ p q : κ,
        cov[fun ε => betaHat_x x ε p, fun ε => betaHat_x x ε q; condDistrib e_all X_all P x] =
          ((G_x x)⁻¹ * (∑ i : Fin n, (xbarFn (x i))ᵀ * Sigma_x i x * xbarFn (x i)) *
            (G_x x)⁻¹) p q := by
    filter_upwards [hdet_map, ae_all_iff.mpr hcd_L2, ae_all_iff.mpr hcd_mean0,
      ae_all_iff.mpr fun ir => ae_all_iff.mpr (hcd_prod ir)] with x hdet hint hmean0 hprod
    let Qx := condDistrib e_all X_all P x
    have hL2_Qx : ∀ ir : Fin n × Fin m, MemLp (fun ε : Fin n × Fin m → ℝ => ε ir) 2 Qx := by
      intro ir
      exact (memLp_two_iff_integrable_sq (measurable_pi_apply ir).aestronglyMeasurable).mpr
        (hint ir).2
    -- Algebraic decomposition betaHat_x x ε = β + A_x *ᵥ ε
    let A_x : Matrix κ (Fin n × Fin m) ℝ :=
      (G_x x)⁻¹ * Matrix.of (fun p (ir : Fin n × Fin m) => (xbarFn (x ir.1))ᵀ p ir.2)
    have hGsymm : (G_x x)ᵀ = G_x x := by
      ext p q
      simp [G_x, Matrix.sum_apply, Matrix.mul_apply, mul_comm]
    have hGinvsymm : ((G_x x)⁻¹)ᵀ = (G_x x)⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, hGsymm]
    have hbeta_eq : ∀ ε : Fin n × Fin m → ℝ, betaHat_x x ε = β + A_x *ᵥ ε := by
      intro ε
      have hsum_split : (∑ i : Fin n, (xbarFn (x i))ᵀ *ᵥ (xbarFn (x i) *ᵥ β + fun r => ε (i, r))) =
          G_x x *ᵥ β + Matrix.of (fun p (ir : Fin n × Fin m) => (xbarFn (x ir.1))ᵀ p ir.2) *ᵥ ε := by
        ext p
        simp only [Matrix.mulVec_add, Finset.sum_add_distrib, Pi.add_apply, G_x,
          Matrix.sum_mulVec, Matrix.mulVec_mulVec]
        congr 1
        simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Matrix.of_apply]
        exact (Fintype.sum_prod_type
          (fun ir : Fin n × Fin m => (xbarFn (x ir.1))ᵀ p ir.2 * ε ir)).symm
      dsimp only [betaHat_x]
      rw [hsum_split, Matrix.mulVec_add, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec, Matrix.mulVec_mulVec]
    have hcoord_int : ∀ p : κ, Integrable (fun ε => betaHat_x x ε p) Qx := by
      intro p
      have h1 : (fun ε => betaHat_x x ε p) =
          fun ε => β p + ∑ ir : Fin n × Fin m, A_x p ir * ε ir := by
        ext ε; rw [hbeta_eq ε]; simp [Matrix.mulVec, dotProduct]
      rw [h1]
      exact (integrable_const (β p)).add
        (integrable_finsetSum Finset.univ fun ir _ => ((hint ir).1).const_mul _)
    have hexp : (∫ ε, betaHat_x x ε ∂Qx) = β := by
      ext p
      have heval : (∫ ε, betaHat_x x ε ∂Qx) p = ∫ ε, betaHat_x x ε p ∂Qx :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) p).integral_comp_comm
          (integrable_pi_iff.mpr hcoord_int)).symm
      rw [heval]
      have h1 : (fun ε => betaHat_x x ε p) =
          fun ε => β p + ∑ ir : Fin n × Fin m, A_x p ir * ε ir := by
        ext ε; rw [hbeta_eq ε]; simp [Matrix.mulVec, dotProduct]
      rw [h1, integral_add (integrable_const _)
        (integrable_finsetSum Finset.univ fun ir _ => ((hint ir).1).const_mul _),
        integral_const, probReal_univ, one_smul,
        integral_finsetSum Finset.univ fun ir _ => ((hint ir).1).const_mul _]
      have hz : ∑ ir : Fin n × Fin m, ∫ ε, A_x p ir * ε ir ∂Qx = 0 := by
        refine Finset.sum_eq_zero fun ir _ => ?_
        rw [integral_const_mul, hmean0 ir, mul_zero]
      rw [hz, add_zero]
    refine ⟨hexp, fun p q => ?_⟩
    have hp_eq : (fun ε => betaHat_x x ε p) =
        fun ε => β p + ∑ ir : Fin n × Fin m, A_x p ir * ε ir := by
      ext ε; rw [hbeta_eq ε]; simp [Matrix.mulVec, dotProduct]
    have hq_eq : (fun ε => betaHat_x x ε q) =
        fun ε => β q + ∑ js : Fin n × Fin m, A_x q js * ε js := by
      ext ε; rw [hbeta_eq ε]; simp [Matrix.mulVec, dotProduct]
    rw [hp_eq, hq_eq, covariance_const_add_left, covariance_const_add_right,
      covariance_fun_sum_fun_sum
        (fun ir => (hL2_Qx ir).const_mul (A_x p ir))
        (fun js => (hL2_Qx js).const_mul (A_x q js))]
    have hcov_cell : ∀ ir js : Fin n × Fin m,
        cov[fun ε => A_x p ir * ε ir, fun ε => A_x q js * ε js; Qx] =
          A_x p ir * (if ir.1 = js.1 then Sigma_x ir.1 x ir.2 js.2 else 0) * A_x q js := by
      intro ir js
      rw [covariance_const_mul_left, covariance_const_mul_right]
      dsimp only [Qx, covariance]
      rw [hmean0 ir, hmean0 js]
      simp only [sub_zero]
      rw [hprod ir js]
      ring
    simp_rw [hcov_cell]
    -- Collapse double sum over (i, r) and (j, s)
    simp only [Fintype.sum_prod_type]
    have hdiag_sum : (∑ x_1 : Fin n, ∑ x_2 : Fin m, ∑ x_3 : Fin n, ∑ x_4 : Fin m,
        A_x p (x_1, x_2) * (if x_1 = x_3 then Sigma_x x_1 x x_2 x_4 else 0) * A_x q (x_3, x_4)) =
        ∑ i : Fin n, ∑ r : Fin m, ∑ s : Fin m,
          A_x p (i, r) * Sigma_x i x r s * A_x q (i, s) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        exact Finset.sum_eq_zero fun s _ => by simp [hj.symm]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hdiag_sum]
    -- Match matrix product ((G_x x)⁻¹ * (∑_i X̄_i' Σ_i X̄_i) * (G_x x)⁻¹) p q via 2-step matrix assoc
    have hmat_entry : ((G_x x)⁻¹ *
        (∑ i : Fin n, (xbarFn (x i))ᵀ * Sigma_x i x * xbarFn (x i)) * (G_x x)⁻¹) p q =
        ∑ i : Fin n, ∑ r : Fin m, ∑ s : Fin m,
          A_x p (i, r) * Sigma_x i x r s * A_x q (i, s) := by
      let B_x : Matrix κ (Fin n × Fin m) ℝ :=
        Matrix.of fun a (ir : Fin n × Fin m) => (xbarFn (x ir.1))ᵀ a ir.2
      let M_mid : Matrix κ κ ℝ :=
        Matrix.of fun a b => ∑ i : Fin n, ∑ r : Fin m, ∑ s : Fin m,
          B_x a (i, r) * Sigma_x i x r s * B_x b (i, s)
      have hmid_eq : (∑ i : Fin n, (xbarFn (x i))ᵀ * Sigma_x i x * xbarFn (x i)) = M_mid := by
        ext a b
        simp only [M_mid, B_x, Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.of_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
      rw [hmid_eq]
      have hinv_qp : ∀ b : κ, (G_x x)⁻¹ b q = (G_x x)⁻¹ q b :=
        fun b => congr_fun (congr_fun hGinvsymm q) b
      have hL : ∀ i r, ∑ a : κ, (G_x x)⁻¹ p a * B_x a (i, r) = A_x p (i, r) :=
        fun _ _ => rfl
      have hR : ∀ i s, ∑ b : κ, B_x b (i, s) * (G_x x)⁻¹ q b = A_x q (i, s) := fun i s => by
        simp only [A_x, B_x, Matrix.mul_apply, Matrix.of_apply]
        exact Finset.sum_congr rfl fun b _ => mul_comm _ _
      simp only [Matrix.mul_apply, M_mid, Matrix.of_apply, hinv_qp]
      have hstep1 : (∑ b : κ, (∑ a : κ, (G_x x)⁻¹ p a *
            ∑ i : Fin n, ∑ r : Fin m, ∑ s : Fin m,
              B_x a (i, r) * Sigma_x i x r s * B_x b (i, s)) * (G_x x)⁻¹ q b) =
          ∑ b : κ, ∑ i : Fin n, ∑ r : Fin m, ∑ s : Fin m,
            A_x p (i, r) * Sigma_x i x r s * (B_x b (i, s) * (G_x x)⁻¹ q b) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine (Finset.sum_mul _ _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
        rw [Finset.sum_comm]
        refine (Finset.sum_mul _ _ _).trans (Finset.sum_congr rfl fun r _ => ?_)
        rw [Finset.sum_comm]
        refine (Finset.sum_mul _ _ _).trans (Finset.sum_congr rfl fun s _ => ?_)
        rw [← hL i r]
        simp only [Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ => by ring
      rw [hstep1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.mul_sum, hR i s]
    · rw [hmat_entry]
    · exact integrable_finsetSum Finset.univ fun _ _ => ((hint _).1).const_mul _
    · exact integrable_finsetSum Finset.univ fun _ _ => ((hint _).1).const_mul _
  -- (3) Conditional homoskedasticity specialization
  have hhomo_x : ∀ (SigmaMat : Matrix (Fin m) (Fin m) ℝ),
      (∀ (i : Fin n) (r s : Fin m),
        P[fun ω => e i ω r * e i ω s | MeasurableSpace.comap (X_obs i) inferInstance] =ᵐ[P]
          fun _ => SigmaMat r s) →
      ∀ᵐ x ∂(P.map X_all), ∀ p q : κ,
        cov[fun ε => betaHat_x x ε p, fun ε => betaHat_x x ε q; condDistrib e_all X_all P x] =
          ((G_x x)⁻¹ * (∑ i : Fin n, (xbarFn (x i))ᵀ * SigmaMat * xbarFn (x i)) * (G_x x)⁻¹) p q := by
    intro SigmaMat hSig
    have hSig_const : ∀ (i : Fin n) (r s : Fin m),
        ∀ᵐ x ∂(P.map X_all), Sigma_x i x r s = SigmaMat r s := by
      intro i r s
      have haeP : ∀ᵐ ω ∂P, Sigma_x i (X_all ω) r s = SigmaMat r s := by
        filter_upwards [hSig_bridge i r s, hSig i r s] with ω h1 h2
        exact h1.trans h2
      let q_rs : (Fin n → Ξ) × (Fin n × Fin m → ℝ) → ℝ := fun z => z.2 (i, r) * z.2 (i, s)
      have hq_sm : StronglyMeasurable q_rs :=
        (((measurable_pi_apply (i, r)).comp measurable_snd).mul
          ((measurable_pi_apply (i, s)).comp measurable_snd)).stronglyMeasurable
      have hm : Measurable (fun x : Fin n → Ξ =>
          ∫ ε, q_rs (x, ε) ∂(condDistrib e_all X_all P x)) :=
        (StronglyMeasurable.integral_condDistrib hq_sm).measurable
      exact (ae_map_iff hXall_meas.aemeasurable
        (measurableSet_eq_fun hm measurable_const)).mpr haeP
    filter_upwards [hmain_x,
      ae_all_iff.mpr fun i => ae_all_iff.mpr fun r => ae_all_iff.mpr (hSig_const i r)]
      with x hx hS_eq p q
    have hmat_eq : ∀ i : Fin n, Sigma_x i x = SigmaMat := fun i => by
      ext r s; exact hS_eq i r s
    rw [hx.2 p q]
    simp only [hmat_eq]
  -- (4) Common-regressor Kronecker identities
  refine ⟨hce1, hce2, hSig_bridge, hmain_x, hhomo_x, ?_⟩
  intro k_c x_c Sig SigmaMat hXX G_c XX
  have hGc_eq : G_c = (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ XX := by
    dsimp [G_c, XX]
    simp_rw [commonDesignRow_gram]
    ext ⟨j₁, a⟩ ⟨j₂, b⟩
    simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]
  have hGc_inv : G_c⁻¹ = (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ XX⁻¹ := by
    rw [hGc_eq]
    have hdXX : IsUnit XX.det := (Matrix.isUnit_iff_isUnit_det _).mp hXX
    apply Matrix.inv_eq_right_inv
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_nonsing_inv _ hdXX,
      Matrix.one_kronecker_one]
  have hmeat_gen : (∑ i : Fin n, (commonDesignRow (x_c i))ᵀ * Sig i * commonDesignRow (x_c i)) =
      ∑ i : Fin n, Sig i ⊗ₖ Matrix.vecMulVec (x_c i) (x_c i) := by
    refine Finset.sum_congr rfl fun i _ => commonDesignRow_quad (x_c i) (Sig i)
  have hmeat_hom : (∑ i : Fin n, (commonDesignRow (x_c i))ᵀ * SigmaMat * commonDesignRow (x_c i)) =
      SigmaMat ⊗ₖ XX := by
    simp_rw [commonDesignRow_quad]
    ext ⟨j₁, a⟩ ⟨j₂, b⟩
    simp [XX, Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]
  refine ⟨by rw [hGc_inv, hmeat_gen], ?_⟩
  rw [hGc_inv, hmeat_hom, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one]
  have hdXX : IsUnit XX.det := (Matrix.isUnit_iff_isUnit_det _).mp hXX
  rw [Matrix.nonsing_inv_mul _ hdXX, Matrix.one_mul]

/-! ### Result (11.5 simplifications of asymptotic score covariance) -/

/-- ECON Result (11.5 simplifications of asymptotic score covariance).
Under integrable score outer-product entries `X̄_{rp} e_r e_s X̄_{sq}` and `e_r e_s`:
(1) `Ω = 𝔼[X̄' e e' X̄] = 𝔼[X̄' 𝔼[e e' | X] X̄]`.
(2) under conditional homoskedasticity `𝔼[e e' | X] = Σ` (11.8) with integrable `X̄_{rp} X̄_{sq}`,
`Ω = 𝔼[X̄' Σ X̄]` (11.10), and for `X̄ = sysDesignRow X` its `(j, ℓ)` block equals
`Σ_{jℓ} • 𝔼[X_j X_ℓ']` (11.12). -/
theorem result_11_5_simplifications_asymptotic_score_covariance
    {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℕ} {κ : Type*} [Fintype κ]
    {X_obs : Ω → Ξ} (hX_meas : Measurable X_obs)
    (xbarFn : Ξ → Matrix (Fin m) κ ℝ) (hxbar_meas : Measurable xbarFn)
    {e : Ω → Fin m → ℝ}
    (he2_int : ∀ r s : Fin m, Integrable (fun ω => e ω r * e ω s) P)
    (hscore_int : ∀ (p q : κ) (r s : Fin m),
      Integrable (fun ω => xbarFn (X_obs ω) r p * xbarFn (X_obs ω) s q * (e ω r * e ω s)) P) :
    let Xbar : Ω → Matrix (Fin m) κ ℝ := fun ω => xbarFn (X_obs ω)
    let condCov : Ω → Matrix (Fin m) (Fin m) ℝ := fun ω =>
      Matrix.of fun r s =>
        P[fun ω' => e ω' r * e ω' s | MeasurableSpace.comap X_obs inferInstance] ω
    matExpect P (fun ω => (Xbar ω)ᵀ * Matrix.vecMulVec (e ω) (e ω) * Xbar ω) =
      matExpect P (fun ω => (Xbar ω)ᵀ * condCov ω * Xbar ω) ∧
    (∀ (SigmaMat : Matrix (Fin m) (Fin m) ℝ),
      (∀ r s : Fin m,
        P[fun ω => e ω r * e ω s | MeasurableSpace.comap X_obs inferInstance] =ᵐ[P]
          fun _ => SigmaMat r s) →
      (∀ (p q : κ) (r s : Fin m), Integrable (fun ω => Xbar ω r p * Xbar ω s q) P) →
      matExpect P (fun ω => (Xbar ω)ᵀ * Matrix.vecMulVec (e ω) (e ω) * Xbar ω) =
        matExpect P (fun ω => (Xbar ω)ᵀ * SigmaMat * Xbar ω)) ∧
    (∀ {k : Fin m → ℕ} (X_eq : Ω → ∀ j : Fin m, Fin (k j) → ℝ)
        (SigmaMat : Matrix (Fin m) (Fin m) ℝ) (j ℓ : Fin m) (a : Fin (k j)) (b : Fin (k ℓ)),
      Integrable (fun ω => X_eq ω j a * X_eq ω ℓ b) P →
      matExpect P (fun ω => (sysDesignRow (X_eq ω))ᵀ * SigmaMat * sysDesignRow (X_eq ω))
          ⟨j, a⟩ ⟨ℓ, b⟩ =
        SigmaMat j ℓ * ∫ ω, X_eq ω j a * X_eq ω ℓ b ∂P) := by
  intro Xbar condCov
  have hmX_le : MeasurableSpace.comap X_obs inferInstance ≤ mΩ := hX_meas.comap_le
  have hcell_eq : ∀ (p q : κ) (r s : Fin m),
      Integrable (fun ω => Xbar ω r p * condCov ω r s * Xbar ω s q) P ∧
      (∫ ω, Xbar ω r p * (e ω r * e ω s) * Xbar ω s q ∂P) =
        ∫ ω, Xbar ω r p * condCov ω r s * Xbar ω s q ∂P := by
    intro p q r s
    let f_pq : Ω → ℝ := fun ω => Xbar ω r p * Xbar ω s q
    let g_rs : Ω → ℝ := fun ω => e ω r * e ω s
    have hf_sm : StronglyMeasurable[MeasurableSpace.comap X_obs inferInstance] f_pq := by
      let pairFn : Ξ → ℝ := fun x => xbarFn x r p * xbarFn x s q
      have hp_meas : Measurable pairFn :=
        (((measurable_pi_apply p).comp ((measurable_pi_apply r).comp hxbar_meas))).mul
          (((measurable_pi_apply q).comp ((measurable_pi_apply s).comp hxbar_meas)))
      exact (hp_meas.comp
        (@Measurable.of_comap_le Ω Ξ (MeasurableSpace.comap X_obs inferInstance) _ X_obs
          le_rfl)).stronglyMeasurable
    have hpull := condExp_mul_of_stronglyMeasurable_left
      (m := MeasurableSpace.comap X_obs inferInstance) hf_sm
      (hscore_int p q r s) (he2_int r s)
    have hprod_ae : (fun ω => Xbar ω r p * condCov ω r s * Xbar ω s q) =ᵐ[P]
        P[f_pq * g_rs | MeasurableSpace.comap X_obs inferInstance] := by
      filter_upwards [hpull.symm] with ω hω
      simpa [f_pq, g_rs, condCov, mul_assoc, mul_left_comm, mul_comm] using hω
    have hint_cond : Integrable (fun ω => Xbar ω r p * condCov ω r s * Xbar ω s q) P :=
      integrable_condExp.congr hprod_ae.symm
    refine ⟨hint_cond, ?_⟩
    rw [integral_congr_ae hprod_ae, integral_condExp hmX_le]
    exact integral_congr_ae (ae_of_all P fun ω => by dsimp [f_pq, g_rs]; ring)
  have hpart1 : matExpect P (fun ω => (Xbar ω)ᵀ * Matrix.vecMulVec (e ω) (e ω) * Xbar ω) =
      matExpect P (fun ω => (Xbar ω)ᵀ * condCov ω * Xbar ω) := by
    ext p q
    simp only [matExpect, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.vecMulVec_apply, Finset.sum_mul]
    have hL_int : ∀ s r : Fin m,
        Integrable (fun ω => Xbar ω r p * (e ω r * e ω s) * Xbar ω s q) P := fun s r =>
      (hscore_int p q r s).congr (ae_of_all P fun ω => by ring)
    rw [integral_finsetSum Finset.univ fun s _ =>
        integrable_finsetSum Finset.univ fun r _ => hL_int s r,
      integral_finsetSum Finset.univ fun s _ =>
        integrable_finsetSum Finset.univ fun r _ => (hcell_eq p q r s).1]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [integral_finsetSum Finset.univ fun r _ => hL_int s r,
      integral_finsetSum Finset.univ fun r _ => (hcell_eq p q r s).1]
    exact Finset.sum_congr rfl fun r _ => (hcell_eq p q r s).2
  refine ⟨hpart1, ?_, ?_⟩
  · intro SigmaMat hSig hXX_int
    rw [hpart1]
    ext p q
    simp only [matExpect, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [integral_finsetSum Finset.univ fun s _ =>
        integrable_finsetSum Finset.univ fun r _ => (hcell_eq p q r s).1,
      integral_finsetSum Finset.univ fun s _ =>
        integrable_finsetSum Finset.univ fun r _ =>
          ((hXX_int p q r s).const_mul (SigmaMat r s)).congr (ae_of_all P fun ω => by ring)]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [integral_finsetSum Finset.univ fun r _ => (hcell_eq p q r s).1,
      integral_finsetSum Finset.univ fun r _ =>
        ((hXX_int p q r s).const_mul (SigmaMat r s)).congr (ae_of_all P fun ω => by ring)]
    refine Finset.sum_congr rfl fun r _ => integral_congr_ae ?_
    filter_upwards [hSig r s] with ω hω
    simp only [condCov, Matrix.of_apply, hω]
  · intro k X_eq SigmaMat j ℓ a b _
    simp only [matExpect, Matrix.of_apply]
    have hcollapse : ∀ ω : Ω,
        ((sysDesignRow (X_eq ω))ᵀ * SigmaMat * sysDesignRow (X_eq ω)) ⟨j, a⟩ ⟨ℓ, b⟩ =
          SigmaMat j ℓ * (X_eq ω j a * X_eq ω ℓ b) := by
      intro ω
      simp only [Matrix.mul_apply, Matrix.transpose_apply, sysDesignRow, Matrix.of_apply]
      rw [Finset.sum_eq_single ℓ]
      · simp only [↓reduceIte]
        rw [Finset.sum_eq_single j]
        · simp only [↓reduceIte]; ring
        · intro r _ hr; simp [hr.symm]
        · intro h; exact absurd (Finset.mem_univ j) h
      · intro s _ hs; simp [hs.symm]
      · intro h; exact absurd (Finset.mem_univ ℓ) h
    simp_rw [hcollapse]
    exact integral_const_mul (SigmaMat j ℓ) _

/-! ### Theorem 11.1, Consistency and Asymptotic Normality of Systems OLS -/

/-- ECON Theorem 11.1.
Multi-equation `Assumption 7.2` for an `m`-equation regression system: i.i.d. observations
`(Y_i, X_i)` (`i : ℕ`), equation-wise projection orthogonality `𝔼[X_{ji} e_{ji}] = 0` (11.9),
finite fourth moments `Y_{0j} ∈ L⁴(P)` and `X_{0ja} ∈ L⁴(P)`, and positive definite equation
Gram matrices `𝔼[X_{0j} X_{0j}'] > 0`. -/
structure SysAssumption7_2 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {m : ℕ} {k : Fin m → ℕ}
    (Y : ℕ → Ω → Fin m → ℝ) (X : ℕ → Ω → ∀ j : Fin m, Fin (k j) → ℝ)
    (β : ∀ j : Fin m, Fin (k j) → ℝ) : Prop where
  indep : iIndepFun (fun i ω => (Y i ω, X i ω)) P
  ident : ∀ i : ℕ, IdentDistrib (fun ω => (Y i ω, X i ω)) (fun ω => (Y 0 ω, X 0 ω)) P P
  orth : ∀ (j : Fin m) (a : Fin (k j)), ∫ ω, X 0 ω j a * (Y 0 ω j - X 0 ω j ⬝ᵥ β j) ∂P = 0
  memLp_Y : ∀ j : Fin m, MemLp (fun ω => Y 0 ω j) 4 P
  memLp_X : ∀ (j : Fin m) (a : Fin (k j)), MemLp (fun ω => X 0 ω j a) 4 P
  posDef_Q : ∀ j : Fin m, (matExpect P (fun ω => Matrix.vecMulVec (X 0 ω j) (X 0 ω j))).PosDef

private lemma sysDesignMat_gram_block {m : ℕ} {k : Fin m → ℕ}
    (x : ∀ j : Fin m, Fin (k j) → ℝ) (p q : Fin (∑ j : Fin m, k j)) :
    ((sysDesignMat x)ᵀ * sysDesignMat x) p q =
      (Matrix.blockDiagonal' (fun j => Matrix.vecMulVec (x j) (x j)))
        ((sysIdxEquiv k).symm p) ((sysIdxEquiv k).symm q) := by
  have h := congr_fun (congr_fun (sysDesignRow_gram x) ((sysIdxEquiv k).symm p))
    ((sysIdxEquiv k).symm q)
  simpa [sysDesignMat, Matrix.mul_apply] using h

private lemma sysDesignMat_mulVec_pack {m : ℕ} {k : Fin m → ℕ}
    (x b : ∀ j : Fin m, Fin (k j) → ℝ) :
    sysDesignMat x *ᵥ (sysPackVec b).ofLp = fun j => x j ⬝ᵥ b j := by
  ext j
  have h1 : (sysDesignMat x *ᵥ (sysPackVec b).ofLp) j =
      ∑ idx : Fin (∑ j, k j),
        sysDesignRow x j ((sysIdxEquiv k).symm idx) *
          b ((sysIdxEquiv k).symm idx).1 ((sysIdxEquiv k).symm idx).2 := rfl
  rw [h1, ← (sysIdxEquiv k).sum_comp, Fintype.sum_sigma, Finset.sum_eq_single j]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [Equiv.symm_apply_apply]
    simp [sysDesignRow]
  · intro j' _ hj'
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [Equiv.symm_apply_apply]
    simp [sysDesignRow, hj']
  · intro h; exact absurd (Finset.mem_univ j) h

private lemma sysDesignMat_transpose_mulVec_apply {m : ℕ} {k : Fin m → ℕ}
    (x : ∀ j : Fin m, Fin (k j) → ℝ) (y : Fin m → ℝ) (p : Fin (∑ j : Fin m, k j)) :
    ((sysDesignMat x)ᵀ *ᵥ y) p =
      y ((sysIdxEquiv k).symm p).1 * x ((sysIdxEquiv k).symm p).1 ((sysIdxEquiv k).symm p).2 := by
  have h := congr_fun (sysDesignRow_transpose_mulVec x y) ((sysIdxEquiv k).symm p)
  simpa [sysDesignMat, Matrix.mulVec, dotProduct] using h

private lemma sysAssumption_memLp_e {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {k : Fin m → ℕ}
    {Y : ℕ → Ω → Fin m → ℝ} {X : ℕ → Ω → ∀ j : Fin m, Fin (k j) → ℝ}
    {β : ∀ j : Fin m, Fin (k j) → ℝ}
    (h : SysAssumption7_2 P Y X β) (j : Fin m) :
    MemLp (fun ω => Y 0 ω j - X 0 ω j ⬝ᵥ β j) 4 P := by
  have hlin : MemLp (fun ω => X 0 ω j ⬝ᵥ β j) 4 P := by
    simp only [dotProduct]
    exact memLp_finsetSum Finset.univ fun a _ => (h.memLp_X j a).mul_const (β j a)
  exact (h.memLp_Y j).sub hlin

private lemma memLp_toLp_of_coord {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {f : Ω → Fin d → ℝ} {q : ℝ≥0∞}
    (hf : ∀ p : Fin d, MemLp (fun ω => f ω p) q P) :
    MemLp (fun ω => WithLp.toLp 2 (f ω)) q P := by
  have hdecomp : (fun ω => WithLp.toLp 2 (f ω)) =
      fun ω => ∑ p : Fin d, f ω p • EuclideanSpace.single p (1 : ℝ) := by
    ext ω p
    have hs : (∑ a : Fin d, f ω a • EuclideanSpace.single a (1 : ℝ)) p =
        ∑ a : Fin d, (f ω a • EuclideanSpace.single a (1 : ℝ)) p :=
      map_sum (EuclideanSpace.proj p) _ _
    rw [hs]
    simp [PiLp.single_apply]
  rw [hdecomp]
  exact memLp_finsetSum Finset.univ fun p _ =>
    ContinuousLinearMap.comp_memLp'
      ((1 : ℝ →L[ℝ] ℝ).smulRight (EuclideanSpace.single p (1 : ℝ))) (hf p)

private lemma memLp_four_mul_memLp_four_memLp_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f g : Ω → ℝ} (hf : MemLp f 4 P) (hg : MemLp g 4 P) :
    MemLp (fun ω => f ω * g ω) 2 P := by
  have habs4 : ∀ x : ℝ, ‖x‖ ^ 4 = (x ^ 2) ^ 2 := fun x => by
    rw [Real.norm_eq_abs]
    calc |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
      _ = (x ^ 2) ^ 2 := by rw [sq_abs]
  have hf2 : MemLp (fun ω => (f ω) ^ 2) 2 P := by
    have h4 := hf.integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)
    refine (memLp_two_iff_integrable_sq (hf.aestronglyMeasurable.pow 2)).mpr ?_
    exact h4.congr (ae_of_all P fun ω => habs4 (f ω))
  have hg2 : MemLp (fun ω => (g ω) ^ 2) 2 P := by
    have h4 := hg.integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)
    refine (memLp_two_iff_integrable_sq (hg.aestronglyMeasurable.pow 2)).mpr ?_
    exact h4.congr (ae_of_all P fun ω => habs4 (g ω))
  refine (memLp_two_iff_integrable_sq
    (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)).mpr ?_
  exact (hf2.integrable_mul hg2).congr (ae_of_all P fun ω => by dsimp only [Pi.mul_apply]; ring)

private lemma integrable_triple_of_memLp_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f₁ f₂ f₃ g : Ω → ℝ}
    (h1 : MemLp f₁ 4 P) (h2 : MemLp f₂ 4 P) (h3 : MemLp f₃ 4 P) (hg : MemLp g 4 P) :
    Integrable (fun ω => f₁ ω * f₂ ω * f₃ ω * g ω) P := by
  have ha := memLp_four_mul_memLp_four_memLp_two h1 h2
  have hb := memLp_four_mul_memLp_four_memLp_two h3 hg
  exact (ha.integrable_mul hb).congr (ae_of_all P fun ω => by dsimp only [Pi.mul_apply]; ring)

private lemma sysPopGram_posDef {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {k : Fin m → ℕ}
    {Y : ℕ → Ω → Fin m → ℝ} {X : ℕ → Ω → ∀ j : Fin m, Fin (k j) → ℝ}
    {β : ∀ j : Fin m, Fin (k j) → ℝ}
    (h : SysAssumption7_2 P Y X β) :
    (matExpect P (fun ω => (sysDesignMat (X 0 ω))ᵀ * sysDesignMat (X 0 ω))).PosDef := by
  set Q := matExpect P (fun ω => (sysDesignMat (X 0 ω))ᵀ * sysDesignMat (X 0 ω))
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv => ?_⟩
  · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    ext p q
    simp only [Q, matExpect, Matrix.transpose_apply, Matrix.of_apply, Matrix.mul_apply]
    exact integral_congr_ae (ae_of_all P fun ω => by simp [mul_comm])
  · simp only [star_trivial]
    -- Decompose v ⬝ᵥ Q *ᵥ v into ∑_{j : Fin m} v_j ⬝ᵥ Q_j *ᵥ v_j
    let vj : ∀ j : Fin m, Fin (k j) → ℝ := fun j a => v (sysIdxEquiv k ⟨j, a⟩)
    have hexists_ne : ∃ j : Fin m, vj j ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hv; ext p
      obtain ⟨⟨j, a⟩, rfl⟩ := (sysIdxEquiv k).surjective p
      exact congr_fun (hall j) a
    have hsum_eq : v ⬝ᵥ (Q *ᵥ v) =
        ∑ j : Fin m, vj j ⬝ᵥ
          ((matExpect P (fun ω => Matrix.vecMulVec (X 0 ω j) (X 0 ω j))) *ᵥ vj j) := by
      simp only [dotProduct, Matrix.mulVec]
      rw [← (sysIdxEquiv k).sum_comp]
      conv_lhs =>
        arg 2; ext p
        rw [← (sysIdxEquiv k).sum_comp]
      simp only [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun j₁ _ => ?_
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single j₁]
      · refine Finset.sum_congr rfl fun b _ => ?_
        have hblk : Q (sysIdxEquiv k ⟨j₁, a⟩) (sysIdxEquiv k ⟨j₁, b⟩) =
            matExpect P (fun ω => Matrix.vecMulVec (X 0 ω j₁) (X 0 ω j₁)) a b := by
          simp only [Q, matExpect, Matrix.of_apply, sysDesignMat_gram_block,
            Equiv.symm_apply_apply, Matrix.blockDiagonal'_apply_eq]
        rw [hblk]
      · intro j₂ _ hj₂
        refine Finset.sum_eq_zero fun b _ => ?_
        have hblk0 : Q (sysIdxEquiv k ⟨j₁, a⟩) (sysIdxEquiv k ⟨j₂, b⟩) = 0 := by
          simp only [Q, matExpect, Matrix.of_apply, sysDesignMat_gram_block,
            Equiv.symm_apply_apply, Matrix.blockDiagonal'_apply_ne _ _ _ hj₂.symm, integral_zero]
        rw [hblk0]; ring
      · intro h0; exact absurd (Finset.mem_univ j₁) h0
    rw [hsum_eq]
    obtain ⟨j₀, hj₀⟩ := hexists_ne
    refine Finset.sum_pos' (fun j _ => ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
    · simpa [star_trivial] using (h.posDef_Q j).posSemidef.dotProduct_mulVec_nonneg (vj j)
    · simpa [star_trivial] using (h.posDef_Q j₀).dotProduct_mulVec_pos hj₀

private lemma tendstoInMeasure_zero_mul_iid_L2_sum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {c : ℕ → Ω → ℝ} (hc : TendstoInMeasure P c atTop (fun _ => 0))
    {U : ℕ → Ω → ℝ} (hU_indep : iIndepFun U P)
    (hU_ident : ∀ i : ℕ, IdentDistrib (U i) (U 0) P P)
    (hU_L2 : MemLp (U 0) 2 P) (hU_mean0 : ∫ ω, U 0 ω ∂P = 0) :
    TendstoInMeasure P
      (fun n ω => c n ω * ((Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, U i ω))
      atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  rw [ENNReal.tendsto_atTop_zero]
  intro δ_enn hδ_enn
  set C2 : ℝ := ∫ ω, (U 0 ω) ^ 2 ∂P
  have hC2_nn : 0 ≤ C2 := integral_nonneg fun ω => sq_nonneg _
  let δ_top : ℝ≥0∞ := min δ_enn 1
  have hδ_top_pos : 0 < δ_top := lt_min hδ_enn zero_lt_one
  have hδ_top_ne_top : δ_top ≠ ⊤ := (min_le_right _ _).trans_lt ENNReal.one_lt_top |>.ne
  let δ : ℝ := δ_top.toReal
  have hδ : 0 < δ := ENNReal.toReal_pos hδ_top_pos.ne' hδ_top_ne_top
  let η : ℝ := δ / 2
  have hη_gt0 : 0 < η := half_pos hδ
  let K : ℝ := Real.sqrt ((C2 + 1) / η) + 1
  have hK_pos : 0 < K := by positivity
  have hc_lim := (tendstoInMeasure_iff_norm.mp hc) (ε / K) (div_pos hε hK_pos)
  obtain ⟨N₀, hN₀⟩ := (ENNReal.tendsto_atTop_zero.mp hc_lim) (ENNReal.ofReal η)
    (ENNReal.ofReal_pos.mpr hη_gt0)
  refine ⟨N₀, fun n hnN => ?_⟩
  have hn := hN₀ n hnN
  let S_fn : Ω → ℝ := fun ω => (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, U i ω
  have hsub : {ω : Ω | ε ≤ ‖c n ω * S_fn ω - 0‖} ⊆
      {ω : Ω | ε / K ≤ ‖c n ω - 0‖} ∪ {ω : Ω | K ≤ |S_fn ω|} := by
    intro ω hω
    change ε ≤ ‖c n ω * S_fn ω - 0‖ at hω
    rw [sub_zero, Real.norm_eq_abs, abs_mul] at hω
    rw [Set.mem_union]
    change ε / K ≤ ‖c n ω - 0‖ ∨ K ≤ |S_fn ω|
    rw [sub_zero, Real.norm_eq_abs]
    by_contra hnot
    push Not at hnot
    have hmul_lt : |c n ω| * |S_fn ω| < (ε / K) * K :=
      mul_lt_mul'' hnot.1 hnot.2 (abs_nonneg _) (abs_nonneg _)
    rw [div_mul_cancel₀ ε hK_pos.ne'] at hmul_lt
    linarith
  have hS_tail : P {ω : Ω | K ≤ |S_fn ω|} ≤ ENNReal.ofReal η := by
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hempty : {ω : Ω | K ≤ |S_fn ω|} = ∅ := by
        ext ω; simp [S_fn, hK_pos.not_ge]
      rw [hempty, measure_empty]; exact zero_le
    · have hUi_L2 : ∀ i : ℕ, MemLp (U i) 2 P := fun i => (hU_ident i).symm.memLp_snd hU_L2
      have hUi_mean : ∀ i : ℕ, ∫ ω, U i ω ∂P = 0 := fun i => by
        rw [(hU_ident i).integral_eq, hU_mean0]
      have hUi_var : ∀ i : ℕ, Var[U i; P] = C2 := fun i => by
        rw [(hU_ident i).variance_eq, variance_eq_sub hU_L2, hU_mean0]
        simp [C2]
      have hind_pair : Pairwise fun i j : ℕ => IndepFun (U i) (U j) P :=
        fun i j hij => hU_indep.indepFun hij
      have hS_L2 : MemLp S_fn 2 P :=
        (memLp_finsetSum (Finset.range n) fun i _ => hUi_L2 i).const_mul _
      have hS_mean0 : ∫ ω, S_fn ω ∂P = 0 := by
        simp only [S_fn]
        rw [integral_const_mul, integral_finsetSum (Finset.range n) fun i _ =>
          (hUi_L2 i).integrable one_le_two]
        simp [hUi_mean]
      have hS_var : ∫ ω, (S_fn ω) ^ 2 ∂P = C2 := by
        have hvar_sum : Var[fun ω => ∑ i ∈ Finset.range n, U i ω; P] = (n : ℝ) * C2 := by
          have hfn_eq : (fun ω => ∑ i ∈ Finset.range n, U i ω) = ∑ i ∈ Finset.range n, U i := by
            ext ω; simp
          rw [hfn_eq, IndepFun.variance_sum (fun i _ => hUi_L2 i)
            (fun i _ j _ hij => hind_pair hij)]
          simp [hUi_var]
        have h1 : Var[S_fn; P] = ((Real.sqrt (n : ℝ))⁻¹) ^ 2 * ((n : ℝ) * C2) := by
          dsimp [S_fn]
          rw [variance_const_mul, hvar_sum]
        have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
        have hsq_inv : ((Real.sqrt (n : ℝ))⁻¹) ^ 2 * (n : ℝ) = 1 := by
          rw [inv_pow, Real.sq_sqrt hn_nn, inv_mul_cancel₀ hn0]
        have hvar_eq : Var[S_fn; P] = C2 := by
          rw [h1, ← mul_assoc, hsq_inv, one_mul]
        rw [variance_eq_sub hS_L2, hS_mean0] at hvar_eq
        simpa using hvar_eq
      have hmarkov := mul_meas_ge_le_lintegral₀
        (ENNReal.measurable_ofReal.comp_aemeasurable
          (hS_L2.aestronglyMeasurable.pow 2).aemeasurable)
        (ENNReal.ofReal (K ^ 2))
      have hset_sub : {ω : Ω | K ≤ |S_fn ω|} ⊆
          {ω : Ω | ENNReal.ofReal (K ^ 2) ≤ ENNReal.ofReal ((S_fn ω) ^ 2)} := by
        intro ω hω
        change K ≤ |S_fn ω| at hω
        exact ENNReal.ofReal_le_ofReal (sq_le_sq.mpr (by rwa [abs_of_pos hK_pos]))
      have hlint : ∫⁻ ω, ENNReal.ofReal ((S_fn ω) ^ 2) ∂P = ENNReal.ofReal C2 := by
        rw [← ofReal_integral_eq_lintegral_ofReal hS_L2.integrable_sq
          (ae_of_all P fun ω => sq_nonneg _), hS_var]
      have hK2_pos : 0 < K ^ 2 := sq_pos_of_pos hK_pos
      have hne0 : ENNReal.ofReal (K ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr hK2_pos).ne'
      have hne_top : ENNReal.ofReal (K ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
      have hle_div : P {ω : Ω | K ≤ |S_fn ω|} ≤ ENNReal.ofReal (C2 / K ^ 2) := by
        have hstep1 : ENNReal.ofReal (K ^ 2) * P {ω : Ω | K ≤ |S_fn ω|} ≤ ENNReal.ofReal C2 := by
          have hm0 : ENNReal.ofReal (K ^ 2) *
              P {ω : Ω | ENNReal.ofReal (K ^ 2) ≤ ENNReal.ofReal ((S_fn ω) ^ 2)} ≤
              ∫⁻ ω, ENNReal.ofReal ((S_fn ω) ^ 2) ∂P := by
            simpa [Function.comp_apply, Pi.pow_apply] using hmarkov
          calc ENNReal.ofReal (K ^ 2) * P {ω : Ω | K ≤ |S_fn ω|}
            _ ≤ ENNReal.ofReal (K ^ 2) *
                P {ω : Ω | ENNReal.ofReal (K ^ 2) ≤ ENNReal.ofReal ((S_fn ω) ^ 2)} := by
              gcongr
            _ ≤ ∫⁻ ω, ENNReal.ofReal ((S_fn ω) ^ 2) ∂P := hm0
            _ = ENNReal.ofReal C2 := hlint
        rw [ENNReal.ofReal_div_of_pos hK2_pos, ENNReal.le_div_iff_mul_le (Or.inl hne0) (Or.inl hne_top),
          mul_comm]
        exact hstep1
      refine hle_div.trans (ENNReal.ofReal_le_ofReal ?_)
      have hK_gt : Real.sqrt ((C2 + 1) / η) < K := by dsimp [K]; linarith
      have hK2_gt : (C2 + 1) / η < K ^ 2 := by
        have hnn : 0 ≤ (C2 + 1) / η := by positivity
        calc (C2 + 1) / η = (Real.sqrt ((C2 + 1) / η)) ^ 2 := (Real.sq_sqrt hnn).symm
          _ < K ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg ((C2 + 1) / η)]) hK_gt
      rw [div_le_iff₀ hK2_pos]
      have h1 : (C2 + 1) / η * η = C2 + 1 := div_mul_cancel₀ _ hη_gt0.ne'
      nlinarith
  calc P {ω : Ω | ε ≤ ‖c n ω * S_fn ω - 0‖}
    _ ≤ P ({ω : Ω | ε / K ≤ ‖c n ω - 0‖} ∪ {ω : Ω | K ≤ |S_fn ω|}) := measure_mono hsub
    _ ≤ P {ω : Ω | ε / K ≤ ‖c n ω - 0‖} + P {ω : Ω | K ≤ |S_fn ω|} := measure_union_le _ _
    _ ≤ ENNReal.ofReal η + ENNReal.ofReal η := add_le_add hn hS_tail
    _ = ENNReal.ofReal δ := by
      rw [← ENNReal.ofReal_add hη_gt0.le hη_gt0.le]
      dsimp [η]; ring_nf
    _ = δ_top := ENNReal.ofReal_toReal hδ_top_ne_top
    _ ≤ δ_enn := min_le_left _ _

private lemma tendstoInMeasure_const_fn {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [SeminormedAddCommGroup E] (c : E) :
    TendstoInMeasure P (fun (_ : ℕ) (_ : Ω) => c) atTop (fun _ => c) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hempty : {ω : Ω | ε ≤ ‖c - c‖} = ∅ := by
    ext ω
    simp only [Set.mem_empty_iff_false, iff_false]
    change ¬ (ε ≤ ‖c - c‖)
    rw [sub_self, norm_zero]
    exact hε.not_ge
  rw [hempty, measure_empty]
  exact tendsto_const_nhds

private lemma tendstoInMeasure_add_const {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [SeminormedAddCommGroup E]
    {X Y : ℕ → Ω → E} {a b : E}
    (hX : TendstoInMeasure P X atTop (fun _ => a))
    (hY : TendstoInMeasure P Y atTop (fun _ => b)) :
    TendstoInMeasure P (fun n ω => X n ω + Y n ω) atTop (fun _ => a + b) := by
  rw [tendstoInMeasure_iff_norm] at hX hY ⊢
  intro ε hε
  have hzero : (0 : ℝ≥0∞) = 0 + 0 := (zero_add 0).symm
  have hsum : Tendsto (fun n => P {ω | ε / 2 ≤ ‖X n ω - a‖} + P {ω | ε / 2 ≤ ‖Y n ω - b‖})
      atTop (𝓝 0) := by
    rw [hzero]
    exact (hX (ε / 2) (half_pos hε)).add (hY (ε / 2) (half_pos hε))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) fun n => ?_
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  change ε ≤ ‖(X n ω + Y n ω) - (a + b)‖ at hω
  rw [Set.mem_union]
  change ε / 2 ≤ ‖X n ω - a‖ ∨ ε / 2 ≤ ‖Y n ω - b‖
  by_contra hnot
  push Not at hnot
  have htri : ‖(X n ω + Y n ω) - (a + b)‖ ≤ ‖X n ω - a‖ + ‖Y n ω - b‖ := by
    rw [add_sub_add_comm]; exact norm_add_le _ _
  linarith [hnot.1, hnot.2]

private lemma tendstoInMeasure_sub_const {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [SeminormedAddCommGroup E]
    {X Y : ℕ → Ω → E} {a b : E}
    (hX : TendstoInMeasure P X atTop (fun _ => a))
    (hY : TendstoInMeasure P Y atTop (fun _ => b)) :
    TendstoInMeasure P (fun n ω => X n ω - Y n ω) atTop (fun _ => a - b) := by
  rw [tendstoInMeasure_iff_norm] at hX hY ⊢
  intro ε hε
  have hzero : (0 : ℝ≥0∞) = 0 + 0 := (zero_add 0).symm
  have hsum : Tendsto (fun n => P {ω | ε / 2 ≤ ‖X n ω - a‖} + P {ω | ε / 2 ≤ ‖Y n ω - b‖})
      atTop (𝓝 0) := by
    rw [hzero]
    exact (hX (ε / 2) (half_pos hε)).add (hY (ε / 2) (half_pos hε))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) fun n => ?_
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  change ε ≤ ‖(X n ω - Y n ω) - (a - b)‖ at hω
  rw [Set.mem_union]
  change ε / 2 ≤ ‖X n ω - a‖ ∨ ε / 2 ≤ ‖Y n ω - b‖
  by_contra hnot
  push Not at hnot
  have htri : ‖(X n ω - Y n ω) - (a - b)‖ ≤ ‖X n ω - a‖ + ‖Y n ω - b‖ := by
    have heq : (X n ω - Y n ω) - (a - b) = (X n ω - a) - (Y n ω - b) := by abel
    rw [heq]; exact norm_sub_le _ _
  linarith [hnot.1, hnot.2]

private lemma tendstoInMeasure_finset_sum_const {Ω ι E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [SeminormedAddCommGroup E]
    (s : Finset ι) {f : ι → ℕ → Ω → E} {c : ι → E}
    (hf : ∀ i ∈ s, TendstoInMeasure P (f i) atTop (fun _ => c i)) :
    TendstoInMeasure P (fun n ω => ∑ i ∈ s, f i n ω) atTop (fun _ => ∑ i ∈ s, c i) := by
  induction s using Finset.cons_induction with
  | empty =>
    simpa using tendstoInMeasure_const_fn (P := P) (0 : E)
  | cons a s has ih =>
    have ha := hf a (Finset.mem_cons_self a s)
    have hs := ih fun i hi => hf i (Finset.mem_cons_of_mem hi)
    simpa [Finset.sum_cons] using tendstoInMeasure_add_const ha hs

private lemma tendstoInMeasure_mul_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : ℕ → Ω → ℝ} {a b : ℝ}
    (hX : TendstoInMeasure P X atTop (fun _ => a))
    (hY : TendstoInMeasure P Y atTop (fun _ => b)) :
    TendstoInMeasure P (fun n ω => X n ω * Y n ω) atTop (fun _ => a * b) := by
  rw [tendstoInMeasure_iff_norm] at hX hY ⊢
  intro ε hε
  let M : ℝ := |a| + |b| + 1
  have hM_pos : 0 < M := by positivity
  let η : ℝ := min 1 (ε / (3 * M))
  have hη_pos : 0 < η := lt_min zero_lt_one (div_pos hε (by positivity))
  have hzero : (0 : ℝ≥0∞) = 0 + 0 := (zero_add 0).symm
  have hsum : Tendsto (fun n => P {ω | η ≤ ‖X n ω - a‖} + P {ω | η ≤ ‖Y n ω - b‖})
      atTop (𝓝 0) := by
    rw [hzero]
    exact (hX η hη_pos).add (hY η hη_pos)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) fun n => ?_
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  change ε ≤ ‖X n ω * Y n ω - a * b‖ at hω
  rw [Set.mem_union]
  change η ≤ ‖X n ω - a‖ ∨ η ≤ ‖Y n ω - b‖
  by_contra hnot
  push Not at hnot
  rw [Real.norm_eq_abs] at hω hnot
  have hη_le1 : η ≤ 1 := min_le_left _ _
  have hη_leM : 3 * M * η ≤ ε := by
    have h1 : η ≤ ε / (3 * M) := min_le_right _ _
    have h3M : 0 < 3 * M := by positivity
    have h2 : η * (3 * M) ≤ ε := (le_div_iff₀ h3M).mp h1
    linarith
  have hdecomp : X n ω * Y n ω - a * b =
      (X n ω - a) * (Y n ω - b) + a * (Y n ω - b) + (X n ω - a) * b := by ring
  have htri : |X n ω * Y n ω - a * b| ≤
      |X n ω - a| * |Y n ω - b| + |a| * |Y n ω - b| + |X n ω - a| * |b| := by
    rw [hdecomp]
    refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl) |>.trans ?_
    simp only [abs_mul, le_refl]
  have hprod_lt : |X n ω - a| * |Y n ω - b| < 1 * η :=
    mul_lt_mul'' (hnot.1.trans_le hη_le1) hnot.2 (abs_nonneg _) (abs_nonneg _)
  have ha_le : |a| * |Y n ω - b| ≤ |a| * η :=
    mul_le_mul_of_nonneg_left hnot.2.le (abs_nonneg _)
  have hb_le : |X n ω - a| * |b| ≤ η * |b| :=
    mul_le_mul_of_nonneg_right hnot.1.le (abs_nonneg _)
  have htot_lt : |X n ω * Y n ω - a * b| < (1 + |a| + |b|) * η := by
    linarith [htri, hprod_lt, ha_le, hb_le]
  have h1M : (1 + |a| + |b|) * η ≤ 3 * M * η := by
    have hcoeff : 1 + |a| + |b| ≤ 3 * M := by dsimp [M]; linarith [abs_nonneg a, abs_nonneg b]
    exact mul_le_mul_of_nonneg_right hcoeff hη_pos.le
  linarith [hω, htot_lt, h1M, hη_leM]

private lemma tendstoInMeasure_matrix_mul_const {Ω : Type*} {d₁ d₂ d₃ : ℕ}
    [MeasurableSpace Ω] {P : Measure Ω}
    {A : ℕ → Ω → Matrix (Fin d₁) (Fin d₂) ℝ} {B : ℕ → Ω → Matrix (Fin d₂) (Fin d₃) ℝ}
    {A₀ : Matrix (Fin d₁) (Fin d₂) ℝ} {B₀ : Matrix (Fin d₂) (Fin d₃) ℝ}
    (hA : TendstoInMeasure P A atTop (fun _ => A₀))
    (hB : TendstoInMeasure P B atTop (fun _ => B₀)) :
    TendstoInMeasure P (fun n ω => A n ω * B n ω) atTop (fun _ => A₀ * B₀) := by
  rw [Ch07.tendstoInMeasure_matrix_iff_entry] at hA hB ⊢
  intro i k
  simp only [Matrix.mul_apply]
  exact tendstoInMeasure_finset_sum_const Finset.univ fun j _ =>
    tendstoInMeasure_mul_const (hA i j) (hB j k)

private lemma tendstoInMeasure_eventually_eq {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [SeminormedAddCommGroup E]
    {f g : ℕ → Ω → E} {a : E}
    (hf : TendstoInMeasure P f atTop (fun _ => a))
    (heq : ∀ᶠ n in atTop, ∀ ω, f n ω = g n ω) :
    TendstoInMeasure P g atTop (fun _ => a) := by
  rw [tendstoInMeasure_iff_norm] at hf ⊢
  intro ε hε
  refine (hf ε hε).congr' ?_
  filter_upwards [heq] with n hn
  congr 1
  ext ω
  simp [hn ω]

private lemma tendstoInMeasure_zero_mul_wlln {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω}
    {c : ℕ → Ω → ℝ} (hc : TendstoInMeasure P c atTop (fun _ => 0))
    {g : ℕ → Ω → ℝ} {μ : ℝ} (hg : TendstoInMeasure P g atTop (fun _ => μ)) :
    TendstoInMeasure P (fun n ω => c n ω * g n ω) atTop (fun _ => 0) := by
  simpa using tendstoInMeasure_mul_const hc hg

/-- ECON Theorem 11.1.
Consistency and Asymptotic Normality of Systems Least Squares: under `SysAssumption7_2 P Y X β`:
(1) `Q = 𝔼[X̄' X̄]` is positive definite and `Q̂_n →p Q`.
(2) `β̂_ols →p β` (`sysOLSEstimator Y X →p sysPackVec β`).
(3) `√n (β̂_ols - β) →d N(0, V_β)` where `V_β = Q⁻¹ Ω Q⁻¹` and `Ω = 𝔼[X̄' e e' X̄]` (11.11). -/
theorem theorem_11_1 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℕ} {k : Fin m → ℕ}
    {Y : ℕ → Ω → Fin m → ℝ} {X : ℕ → Ω → ∀ j : Fin m, Fin (k j) → ℝ}
    {β : ∀ j : Fin m, Fin (k j) → ℝ}
    (h : SysAssumption7_2 P Y X β) :
    let e : ℕ → Ω → Fin m → ℝ := fun i ω j => Y i ω j - X i ω j ⬝ᵥ β j
    let Q := matExpect P (fun ω => (sysDesignMat (X 0 ω))ᵀ * sysDesignMat (X 0 ω))
    let OmegaMat := matExpect P
      (fun ω => (sysDesignMat (X 0 ω))ᵀ * Matrix.vecMulVec (e 0 ω) (e 0 ω) * sysDesignMat (X 0 ω))
    let V_beta := Q⁻¹ * OmegaMat * Q⁻¹
    let Qhat : ℕ → Ω → Matrix (Fin (∑ j, k j)) (Fin (∑ j, k j)) ℝ :=
      fun n ω => (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, (sysDesignMat (X i ω))ᵀ * sysDesignMat (X i ω)
    Q.PosDef ∧
      TendstoInMeasure P Qhat atTop (fun _ => Q) ∧
      TendstoInMeasure P (sysOLSEstimator Y X) atTop (fun _ => sysPackVec β) ∧
      (∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
        {Z : Ω' → EuclideanSpace ℝ (Fin (∑ j, k j))},
        HasLaw Z (multivariateGaussian 0 V_beta) P' →
        TendstoInDistribution
          (fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (sysOLSEstimator Y X n ω - sysPackVec β))
          atTop Z (fun _ => P) P') := by
  intro e Q OmegaMat V_beta Qhat
  have hQ_pd : Q.PosDef := sysPopGram_posDef h
  let Zpair : ℕ → Ω → (Fin m → ℝ) × (∀ j : Fin m, Fin (k j) → ℝ) := fun i ω => (Y i ω, X i ω)
  -- (1) Q̂_n →p Q via WLLN entrywise
  have hQhat_inm : TendstoInMeasure P Qhat atTop (fun _ => Q) := by
    rw [Ch07.tendstoInMeasure_matrix_iff_entry]
    intro p q
    let g_pq : (Fin m → ℝ) × (∀ j : Fin m, Fin (k j) → ℝ) → ℝ :=
      fun z => ((sysDesignMat z.2)ᵀ * sysDesignMat z.2) p q
    have hg_meas : Measurable g_pq := by
      simp only [g_pq, Matrix.mul_apply, Matrix.transpose_apply, sysDesignMat,
        Matrix.submatrix_apply, id_eq, sysDesignRow, Matrix.of_apply]
      refine Finset.measurable_sum Finset.univ fun r _ => ?_
      by_cases h1 : ((sysIdxEquiv k).symm p).1 = r <;>
        by_cases h2 : ((sysIdxEquiv k).symm q).1 = r
      · simp only [h1, h2, ↓reduceIte]
        have hm1 : Measurable (fun z : (Fin m → ℝ) × (∀ j : Fin m, Fin (k j) → ℝ) =>
            z.2 ((sysIdxEquiv k).symm p).1 ((sysIdxEquiv k).symm p).2) :=
          (measurable_pi_apply ((sysIdxEquiv k).symm p).2).comp
            ((measurable_pi_apply ((sysIdxEquiv k).symm p).1).comp measurable_snd)
        have hm2 : Measurable (fun z : (Fin m → ℝ) × (∀ j : Fin m, Fin (k j) → ℝ) =>
            z.2 ((sysIdxEquiv k).symm q).1 ((sysIdxEquiv k).symm q).2) :=
          (measurable_pi_apply ((sysIdxEquiv k).symm q).2).comp
            ((measurable_pi_apply ((sysIdxEquiv k).symm q).1).comp measurable_snd)
        exact hm1.mul hm2
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    have hg_int : Integrable (fun ω => g_pq (Zpair 0 ω)) P := by
      simp only [g_pq, Zpair, Matrix.mul_apply, Matrix.transpose_apply, sysDesignMat,
        Matrix.submatrix_apply, id_eq, sysDesignRow, Matrix.of_apply]
      refine integrable_finsetSum Finset.univ fun r _ => ?_
      by_cases h1 : ((sysIdxEquiv k).symm p).1 = r <;>
        by_cases h2 : ((sysIdxEquiv k).symm q).1 = r
      · simp only [h1, h2, ↓reduceIte]
        exact ((h.memLp_X _ _).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).integrable_mul
          ((h.memLp_X _ _).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4))
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    have hw := Hansen_PSE.Ch07.theorem_7_4
      (h.indep.comp (fun _ => g_pq) (fun _ => hg_meas))
      (fun i => (h.ident i).comp hg_meas) hg_int
    refine hw.congr (fun n => Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun _ => rfl)
    simp [Qhat, g_pq, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  have hQinv_inm : TendstoInMeasure P (fun n ω => (Qhat n ω)⁻¹) atTop (fun _ => Q⁻¹) :=
    tendstoInMeasure_comp_continuousAt_const (h := Inv.inv)
      (Ch07.continuousAt_inv_of_posDef hQ_pd) hQhat_inm
  -- Score vectors U_i = X̄_i' e_i in EuclideanSpace ℝ (Fin kbar)
  let scoreMap : ((Fin m → ℝ) × (∀ j : Fin m, Fin (k j) → ℝ)) →
      EuclideanSpace ℝ (Fin (∑ j, k j)) :=
    fun z => WithLp.toLp 2 ((sysDesignMat z.2)ᵀ *ᵥ fun j => z.1 j - z.2 j ⬝ᵥ β j)
  have hsm_meas : Measurable scoreMap := by
    refine (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun p => ?_)
    have heq : (fun z : (Fin m → ℝ) × (∀ j : Fin m, Fin (k j) → ℝ) =>
        ((sysDesignMat z.2)ᵀ *ᵥ fun j => z.1 j - z.2 j ⬝ᵥ β j) p) =
        fun z => (z.1 ((sysIdxEquiv k).symm p).1 -
          ∑ a : Fin (k ((sysIdxEquiv k).symm p).1),
            z.2 ((sysIdxEquiv k).symm p).1 a * β ((sysIdxEquiv k).symm p).1 a) *
          z.2 ((sysIdxEquiv k).symm p).1 ((sysIdxEquiv k).symm p).2 := by
      ext z
      rw [sysDesignMat_transpose_mulVec_apply]; rfl
    rw [heq]
    set jp := ((sysIdxEquiv k).symm p).1
    set ap := ((sysIdxEquiv k).symm p).2
    refine (((measurable_pi_apply jp).comp measurable_fst).sub ?_).mul
      (((measurable_pi_apply ap).comp ((measurable_pi_apply jp).comp measurable_snd)))
    exact Finset.measurable_sum Finset.univ fun a _ =>
      (((measurable_pi_apply a).comp ((measurable_pi_apply jp).comp measurable_snd))).mul_const _
  let U : ℕ → Ω → EuclideanSpace ℝ (Fin (∑ j, k j)) := fun i ω => scoreMap (Zpair i ω)
  have hU_indep : iIndepFun U P := h.indep.comp _ (fun _ => hsm_meas)
  have hU_ident : ∀ i, IdentDistrib (U i) (U 0) P P := fun i => (h.ident i).comp hsm_meas
  have hU_L2 : MemLp (U 0) 2 P := by
    refine memLp_toLp_of_coord fun p => ?_
    have heq : (fun ω => ((sysDesignMat (X 0 ω))ᵀ *ᵥ fun j => Y 0 ω j - X 0 ω j ⬝ᵥ β j) p) =
        fun ω => e 0 ω ((sysIdxEquiv k).symm p).1 *
          X 0 ω ((sysIdxEquiv k).symm p).1 ((sysIdxEquiv k).symm p).2 := by
      ext ω
      exact sysDesignMat_transpose_mulVec_apply (X 0 ω) (e 0 ω) p
    rw [heq]
    exact memLp_four_mul_memLp_four_memLp_two (sysAssumption_memLp_e h _) (h.memLp_X _ _)
  have hU_mean0 : ∀ p : Fin (∑ j, k j), ∫ ω, U 0 ω p ∂P = 0 := by
    intro p
    have heq : (fun ω => U 0 ω p) =
        fun ω => X 0 ω ((sysIdxEquiv k).symm p).1 ((sysIdxEquiv k).symm p).2 *
          e 0 ω ((sysIdxEquiv k).symm p).1 := by
      ext ω
      dsimp [U, scoreMap, Zpair, e]
      rw [sysDesignMat_transpose_mulVec_apply, mul_comm]
    rw [heq]
    exact h.orth _ _
  have hU_vec_mean0 : P[U 0] = 0 := by
    ext p
    rw [PiLp.zero_apply]
    have hev : (∫ ω, U 0 ω ∂P) p = ∫ ω, U 0 ω p ∂P :=
      ((EuclideanSpace.proj p).integral_comp_comm (hU_L2.integrable one_le_two)).symm
    rw [hev, hU_mean0 p]
  have hcovU_eq : covMatrix (U 0) P = OmegaMat := by
    rw [covMatrix_eq_integral_outer]
    ext p q
    simp only [Matrix.of_apply, hU_mean0 p, hU_mean0 q, sub_zero, OmegaMat, matExpect]
    refine integral_congr_ae (ae_of_all P fun ω => ?_)
    change (U 0 ω).ofLp p * (U 0 ω).ofLp q =
      ((sysDesignMat (X 0 ω))ᵀ * Matrix.vecMulVec (e 0 ω) (e 0 ω) * sysDesignMat (X 0 ω)) p q
    have hp : (U 0 ω).ofLp p = ((sysDesignMat (X 0 ω))ᵀ *ᵥ e 0 ω) p := rfl
    have hq : (U 0 ω).ofLp q = ((sysDesignMat (X 0 ω))ᵀ *ᵥ e 0 ω) q := rfl
    rw [hp, hq]
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.vecMulVec_apply, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
  -- Sample Xe →p 0 via WLLN
  let XeHat : ℕ → Ω → Fin (∑ j, k j) → ℝ :=
    fun n ω => (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, (U i ω).ofLp
  have hXe_inm : ∀ p : Fin (∑ j, k j),
      TendstoInMeasure P (fun n ω => XeHat n ω p) atTop (fun _ => 0) := by
    intro p
    let up : EuclideanSpace ℝ (Fin (∑ j, k j)) → ℝ := fun v => v p
    have hup_meas : Measurable up := (EuclideanSpace.proj p).continuous.measurable
    have hw := Hansen_PSE.Ch07.theorem_7_4
      (hU_indep.comp _ (fun _ => hup_meas))
      (fun i => (hU_ident i).comp hup_meas)
      ((hU_L2.eval_piLp p).integrable one_le_two)
    have hm0 : (∫ x, (up ∘ U 0) x ∂P) = 0 := hU_mean0 p
    rw [hm0] at hw
    refine hw.congr (fun n => Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun _ => rfl)
    simp [XeHat, up, Finset.sum_apply, smul_eq_mul]
  -- Algebraic decomposition on {det Q̂_n > 0} for n ≥ 1
  have hdet_inm : TendstoInMeasure P (fun n ω => (Qhat n ω).det) atTop (fun _ => Q.det) :=
    tendstoInMeasure_comp_continuousAt_const (h := Matrix.det)
      continuous_id.matrix_det.continuousAt hQhat_inm
  have hQdet_pos : 0 < Q.det := hQ_pd.det_pos
  have hols_decomp : ∀ {n : ℕ}, 0 < n → ∀ {ω : Ω}, IsUnit (Qhat n ω).det →
      sysOLSEstimator Y X n ω = sysPackVec β + WithLp.toLp 2 ((Qhat n ω)⁻¹ *ᵥ XeHat n ω) := by
    intro n _ ω hdet_u
    have hXY : ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, (sysDesignMat (X i ω))ᵀ *ᵥ Y i ω) =
        Qhat n ω *ᵥ (sysPackVec β).ofLp + XeHat n ω := by
      have hY_split : ∀ i : ℕ, Y i ω = sysDesignMat (X i ω) *ᵥ (sysPackVec β).ofLp + e i ω := by
        intro i; ext j
        rw [Pi.add_apply, sysDesignMat_mulVec_pack]
        dsimp [e]; ring
      ext p
      simp only [hY_split, Matrix.mulVec_add, Finset.sum_add_distrib, smul_add,
        Qhat, XeHat, Matrix.smul_mulVec, Matrix.sum_mulVec, Matrix.mulVec_mulVec]
      rfl
    ext p
    simp only [sysOLSEstimator, PiLp.add_apply]
    change ((Qhat n ω)⁻¹ *ᵥ ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
        (sysDesignMat (X i ω))ᵀ *ᵥ Y i ω)) p = _
    rw [hXY, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hdet_u, Matrix.one_mulVec, Pi.add_apply]
  -- (2) Consistency β̂_ols →p β
  have hbeta_inm : TendstoInMeasure P (sysOLSEstimator Y X) atTop (fun _ => sysPackVec β) := by
    let approx : ℕ → Ω → EuclideanSpace ℝ (Fin (∑ j, k j)) :=
      fun n ω => sysPackVec β + WithLp.toLp 2 ((Qhat n ω)⁻¹ *ᵥ XeHat n ω)
    have happrox_inm : TendstoInMeasure P approx atTop (fun _ => sysPackVec β) := by
      rw [tendstoInMeasure_euclideanSpace_iff_coord]
      intro p
      have hsum_zero : TendstoInMeasure P
          (fun n ω => ∑ q : Fin (∑ j, k j), (Qhat n ω)⁻¹ p q * XeHat n ω q)
          atTop (fun _ => (0 : ℝ)) := by
        have hterm : ∀ q : Fin (∑ j, k j),
            TendstoInMeasure P (fun n ω => XeHat n ω q * (Qhat n ω)⁻¹ p q) atTop (fun _ => 0) :=
          fun q => tendstoInMeasure_zero_mul_wlln (hXe_inm q)
            ((Ch07.tendstoInMeasure_matrix_iff_entry.mp hQinv_inm) p q)
        have hsum : TendstoInMeasure P
            (fun n ω => ∑ q : Fin (∑ j, k j), (Qhat n ω)⁻¹ p q * XeHat n ω q)
            atTop (fun _ => ∑ _q : Fin (∑ j, k j), (0 : ℝ)) :=
          tendstoInMeasure_finset_sum_const Finset.univ fun q _ => by
            simpa [mul_comm] using hterm q
        simpa using hsum
      have hadd := tendstoInMeasure_add_const
        (tendstoInMeasure_const_fn (P := P) ((sysPackVec β) p)) hsum_zero
      simpa [approx, Matrix.mulVec, dotProduct] using hadd
    -- Difference sysOLSEstimator - approx vanishes on {det Q̂_n > 0} for n ≥ 1
    have hrem : TendstoInMeasure P (fun n ω => sysOLSEstimator Y X n ω - approx n ω)
        atTop (fun _ => 0) := by
      rw [tendstoInMeasure_iff_norm]
      intro ε hε
      have hbad := (tendstoInMeasure_iff_norm.mp hdet_inm) (Q.det / 2) (half_pos hQdet_pos)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbad
        (Eventually.of_forall fun _ => zero_le) ?_
      filter_upwards [Filter.eventually_gt_atTop 0] with n hn_pos
      refine measure_mono fun ω hω => ?_
      by_contra hlt
      have hclose : |(Qhat n ω).det - Q.det| < Q.det / 2 := by
        simpa [Real.norm_eq_abs] using not_le.mp hlt
      have hdpos : 0 < (Qhat n ω).det := by linarith [(abs_lt.mp hclose).1]
      have heq := hols_decomp hn_pos (Ne.isUnit hdpos.ne')
      simp [approx, heq, hε.not_ge] at hω
    have htot := tendstoInMeasure_add_const happrox_inm hrem
    refine htot.congr (fun n => Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun _ => ?_)
    · simp [approx]
    · simp
  -- (3) Asymptotic normality √n (β̂_ols - β) →d N(0, V_beta)
  refine ⟨hQ_pd, hQhat_inm, hbeta_inm, ?_⟩
  intro Ω' _ P' _ Z hZ
  let d := ∑ j : Fin m, k j
  let P_sc : Measure (EuclideanSpace ℝ (Fin d)) := multivariateGaussian 0 OmegaMat
  have hW_law' : HasLaw (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (multivariateGaussian 0 (covMatrix (U 0) P)) P_sc := by
    rw [hcovU_eq]; exact ⟨aemeasurable_id, Measure.map_id⟩
  let S_n : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
    fun n ω => (Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, U i ω
  have hS_clt : TendstoInDistribution S_n atTop id (fun _ => P) P_sc := by
    have hclt := Hansen_PSE.Ch08.theorem_8_5 hU_indep hU_ident hU_L2 hW_law'
    refine hclt.congr (fun n => Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun _ => rfl)
    simp [S_n, hU_vec_mean0]
  -- Pair S_n with flattened Q̂_n⁻¹
  let matToVec : Matrix (Fin d) (Fin d) ℝ → EuclideanSpace ℝ (Fin d × Fin d) :=
    fun M => WithLp.toLp 2 fun p => M p.1 p.2
  let vecToMat : EuclideanSpace ℝ (Fin d × Fin d) → Matrix (Fin d) (Fin d) ℝ :=
    fun v => Matrix.of fun a b => v (a, b)
  have hvecToMat_cont : Continuous vecToMat :=
    continuous_pi fun a => continuous_pi fun b => PiLp.continuous_apply 2 _ (a, b)
  have hB_inm : TendstoInMeasure P (fun n ω => matToVec (Qhat n ω)⁻¹) atTop
      (fun _ => matToVec Q⁻¹) := by
    rw [tendstoInMeasure_euclideanSpace_iff_coord]
    intro p
    exact (Ch07.tendstoInMeasure_matrix_iff_entry.mp hQinv_inm) p.1 p.2
  have hZ_aem : ∀ i, AEMeasurable (Zpair i) P :=
    fun i => (h.ident i).aemeasurable_fst
  have hQhat_aem : ∀ n, AEMeasurable (fun ω => matToVec (Qhat n ω)) P := by
    intro n
    refine (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable (AEMeasurable.of_eval fun p => ?_)
    let gp : ((Fin m → ℝ) × (∀ j : Fin m, Fin (k j) → ℝ)) → ℝ :=
      fun z => ((sysDesignMat z.2)ᵀ * sysDesignMat z.2) p.1 p.2
    have hgp_meas : Measurable gp := by
      simp only [gp, Matrix.mul_apply, Matrix.transpose_apply, sysDesignMat,
        Matrix.submatrix_apply, id_eq, sysDesignRow, Matrix.of_apply]
      refine Finset.measurable_sum Finset.univ fun r _ => ?_
      by_cases h1 : ((sysIdxEquiv k).symm p.1).1 = r <;>
        by_cases h2 : ((sysIdxEquiv k).symm p.2).1 = r
      · simp only [h1, h2, ↓reduceIte]
        have hm1 : Measurable (fun z : (Fin m → ℝ) × (∀ j : Fin m, Fin (k j) → ℝ) =>
            z.2 ((sysIdxEquiv k).symm p.1).1 ((sysIdxEquiv k).symm p.1).2) :=
          (measurable_pi_apply ((sysIdxEquiv k).symm p.1).2).comp
            ((measurable_pi_apply ((sysIdxEquiv k).symm p.1).1).comp measurable_snd)
        have hm2 : Measurable (fun z : (Fin m → ℝ) × (∀ j : Fin m, Fin (k j) → ℝ) =>
            z.2 ((sysIdxEquiv k).symm p.2).1 ((sysIdxEquiv k).symm p.2).2) :=
          (measurable_pi_apply ((sysIdxEquiv k).symm p.2).2).comp
            ((measurable_pi_apply ((sysIdxEquiv k).symm p.2).1).comp measurable_snd)
        exact hm1.mul hm2
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    have heq : (fun ω => matToVec (Qhat n ω) p) =
        fun ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, gp (Zpair i ω) := by
      ext ω; simp [matToVec, Qhat, gp, Zpair, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    rw [heq]
    exact (Finset.aemeasurable_fun_sum (Finset.range n) fun i _ =>
      hgp_meas.comp_aemeasurable (hZ_aem i)).const_mul _
  have hB_aem : ∀ n, AEMeasurable (fun ω => matToVec (Qhat n ω)⁻¹) P := by
    intro n
    let invVec : EuclideanSpace ℝ (Fin d × Fin d) → EuclideanSpace ℝ (Fin d × Fin d) :=
      fun v => matToVec (vecToMat v)⁻¹
    have hinvVec_meas : Measurable invVec := by
      refine (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun p => ?_)
      have heq : (fun v : EuclideanSpace ℝ (Fin d × Fin d) => (vecToMat v)⁻¹ p.1 p.2) =
          fun v => ((vecToMat v).det)⁻¹ * (vecToMat v).adjugate p.1 p.2 := by
        ext v; simp [Matrix.inv_def, Ring.inverse_eq_inv]
      rw [heq]
      exact hvecToMat_cont.matrix_det.measurable.inv.mul
        (((continuous_apply p.2).comp ((continuous_apply p.1).comp
          hvecToMat_cont.matrix_adjugate)).measurable)
    have hcomp : (fun ω => matToVec (Qhat n ω)⁻¹) = fun ω => invVec (matToVec (Qhat n ω)) := by
      ext ω p; rfl
    rw [hcomp]
    exact hinvVec_meas.comp_aemeasurable (hQhat_aem n)
  let action : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d × Fin d) →
      EuclideanSpace ℝ (Fin d) :=
    fun p => WithLp.toLp 2 ((Matrix.of fun a b => p.2 (a, b)) *ᵥ p.1.ofLp)
  have hact_cont : Continuous action := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp (continuous_pi fun a => ?_)
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    exact continuous_finsetSum Finset.univ fun b _ =>
      (((PiLp.continuous_apply 2 _ (a, b)).comp continuous_snd).mul
        ((PiLp.continuous_apply 2 _ b).comp continuous_fst))
  have hprod_clt : TendstoInDistribution
      (fun n ω => action (S_n n ω, matToVec (Qhat n ω)⁻¹))
      atTop (fun w => action (w, matToVec Q⁻¹)) (fun _ => P) P_sc :=
    hS_clt.continuous_comp_prodMk_of_tendstoInMeasure_const hact_cont hB_inm hB_aem
  -- Remainder vanishes on {det Q̂_n > 0} for n ≥ 1
  let R_rem : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun n ω =>
    Real.sqrt (n : ℝ) • (sysOLSEstimator Y X n ω - sysPackVec β) -
      action (S_n n ω, matToVec (Qhat n ω)⁻¹)
  have hR_inm : TendstoInMeasure P R_rem atTop (fun _ => 0) := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have hbad := (tendstoInMeasure_iff_norm.mp hdet_inm) (Q.det / 2) (half_pos hQdet_pos)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbad
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with n hn_pos
    refine measure_mono fun ω hω => ?_
    by_contra hlt
    have hclose : |(Qhat n ω).det - Q.det| < Q.det / 2 := by
      simpa [Real.norm_eq_abs] using not_le.mp hlt
    have hdpos : 0 < (Qhat n ω).det := by linarith [(abs_lt.mp hclose).1]
    have heq := hols_decomp hn_pos (Ne.isUnit hdpos.ne')
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    have hsq : Real.sqrt (n : ℝ) * (n : ℝ)⁻¹ = (Real.sqrt (n : ℝ))⁻¹ := by
      have hpos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)
      have hsqn : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
        Real.mul_self_sqrt (Nat.cast_nonneg n)
      field_simp [hn0, hpos.ne']; linarith
    have hR0 : R_rem n ω = 0 := by
      dsimp [R_rem]; rw [heq, add_sub_cancel_left]
      ext p
      have hsum_coord : (∑ i ∈ Finset.range n, U i ω).ofLp =
          ∑ i ∈ Finset.range n, (U i ω).ofLp := by
        ext q; rw [Finset.sum_apply]; exact map_sum (EuclideanSpace.proj q) _ _
      simp only [action, matToVec, S_n, XeHat, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply,
        Matrix.of_apply, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        hsum_coord]
      change Real.sqrt (n : ℝ) *
          (∑ q : Fin d, (Qhat n ω)⁻¹ p q * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, U i ω q)) -
        ∑ q : Fin d, (Qhat n ω)⁻¹ p q *
          ((Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, U i ω q) = 0
      rw [Finset.mul_sum]
      have hs : (∑ q : Fin d, Real.sqrt (n : ℝ) *
          ((Qhat n ω)⁻¹ p q * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, U i ω q))) =
          ∑ q : Fin d, (Qhat n ω)⁻¹ p q *
            ((Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, U i ω q) := by
        refine Finset.sum_congr rfl fun q _ => ?_
        calc Real.sqrt (n : ℝ) *
              ((Qhat n ω)⁻¹ p q * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, U i ω q))
          _ = (Qhat n ω)⁻¹ p q *
              ((Real.sqrt (n : ℝ) * (n : ℝ)⁻¹) * ∑ i ∈ Finset.range n, U i ω q) := by ring
          _ = _ := by rw [hsq]
      rw [hs, sub_self]
    simp [hR0, hε.not_ge] at hω
  have hols_aem : ∀ n, AEMeasurable (sysOLSEstimator Y X n) P := by
    intro n
    let xyVec : Ω → EuclideanSpace ℝ (Fin d) := fun ω =>
      WithLp.toLp 2 ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, (sysDesignMat (X i ω))ᵀ *ᵥ Y i ω)
    have hxy_aem : AEMeasurable xyVec P := by
      refine (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable (AEMeasurable.of_eval fun p => ?_)
      let hp_fn : ((Fin m → ℝ) × (∀ j : Fin m, Fin (k j) → ℝ)) → ℝ :=
        fun z => ((sysDesignMat z.2)ᵀ *ᵥ z.1) p
      have hpm : Measurable hp_fn := by
        have heq : hp_fn = fun z => z.1 ((sysIdxEquiv k).symm p).1 *
            z.2 ((sysIdxEquiv k).symm p).1 ((sysIdxEquiv k).symm p).2 := by
          ext z; exact sysDesignMat_transpose_mulVec_apply z.2 z.1 p
        rw [heq]
        exact (((measurable_pi_apply _).comp measurable_fst)).mul
          (((measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_snd)))
      have heq2 : (fun ω => xyVec ω p) =
          fun ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, hp_fn (Zpair i ω) := by
        ext ω; simp [xyVec, hp_fn, Zpair, Finset.sum_apply, smul_eq_mul]
      rw [heq2]
      exact (Finset.aemeasurable_fun_sum (Finset.range n) fun i _ =>
        hpm.comp_aemeasurable (hZ_aem i)).const_mul _
    have hcomp : sysOLSEstimator Y X n =
        fun ω => action (xyVec ω, matToVec (Qhat n ω)⁻¹) := by
      ext ω p; rfl
    rw [hcomp]
    exact hact_cont.measurable.comp_aemeasurable (hxy_aem.prodMk (hB_aem n))
  have hR_aem : ∀ n, AEMeasurable (R_rem n) P := fun n =>
    (((hols_aem n).sub_const (sysPackVec β)).const_smul (Real.sqrt (n : ℝ))).sub
      (hprod_clt.forall_aemeasurable n)
  have hsum_clt : TendstoInDistribution
      (fun (n : ℕ) ω => action (S_n n ω, matToVec (Qhat n ω)⁻¹) + R_rem n ω)
      atTop (fun w => action (w, matToVec Q⁻¹) + 0) (fun _ => P) P_sc :=
    hprod_clt.add_of_tendstoInMeasure_const hR_inm hR_aem
  have htarget_eq : (fun (n : ℕ) ω => action (S_n n ω, matToVec (Qhat n ω)⁻¹) + R_rem n ω) =
      fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (sysOLSEstimator Y X n ω - sysPackVec β) := by
    ext n ω p; simp [R_rem]
  rw [htarget_eq] at hsum_clt
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ProbabilityTheory.matrixToEuclideanCLMRect Q⁻¹
  have hlim_eq : (fun w : EuclideanSpace ℝ (Fin d) => action (w, matToVec Q⁻¹) + 0) = L := by
    ext w p
    simp only [action, matToVec, L, add_zero, ProbabilityTheory.ofLp_matrixToEuclideanCLMRect]
    rfl
  rw [hlim_eq] at hsum_clt
  have hQinv_symm : (Q⁻¹)ᵀ = Q⁻¹ := by
    have hs : Qᵀ = Q := by
      simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hQ_pd.isHermitian
    rw [Matrix.transpose_nonsing_inv, hs]
  have hΩ_psd : OmegaMat.PosSemidef := by
    rw [← hcovU_eq]; exact covMatrix_posSemidef hU_L2
  have hmap_law : P_sc.map L = P'.map Z := by
    dsimp [P_sc]
    rw [multivariateGaussian_map_clm L 0 hΩ_psd, map_zero,
      clmToMatrix_matrixToEuclideanCLMRect, hQinv_symm, hZ.map_eq]
  have : IsProbabilityMeasure (P_sc.map L) :=
    isProbabilityMeasure_map_of_aemeasurable hsum_clt.aemeasurable_limit
  have : IsProbabilityMeasure (P'.map Z) :=
    isProbabilityMeasure_map_of_aemeasurable hZ.aemeasurable
  refine ⟨hsum_clt.forall_aemeasurable, hZ.aemeasurable, ?_⟩
  have hpt : (⟨P_sc.map L, inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) =
      ⟨P'.map Z, inferInstance⟩ := Subtype.ext hmap_law
  rw [← hpt]
  exact hsum_clt.tendsto

/-! ### Result (11.5 asymptotic variance simplifications with common regressors) -/

/-- ECON Result (11.5 asymptotic variance simplifications with common regressors).
With common regressors `X̄ = I_m ⊗ X'` (`commonDesignRow (X ω)`) and nonsingular `Q_X = 𝔼[X X']`
having integrable entries `X_a X_b`:
(1) `Q = 𝔼[X̄' X̄] = I_m ⊗ 𝔼[X X']` (11.13) and `Q⁻¹ = I_m ⊗ Q_X⁻¹`.
(2) `Ω = 𝔼[X̄' e e' X̄] = 𝔼[e e' ⊗ X X']` and
`V_β = Q⁻¹ Ω Q⁻¹ = (I_m ⊗ Q_X⁻¹) 𝔼[e e' ⊗ X X'] (I_m ⊗ Q_X⁻¹)`.
(3) under conditional homoskedasticity `Ω = 𝔼[X̄' Σ X̄]`, `Ω = Σ ⊗ Q_X` and
`V_β = Σ ⊗ (𝔼[X X'])⁻¹` (11.14). -/
theorem result_11_5_asymptotic_variance_simplifications_common
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m k : ℕ} {X : Ω → Fin k → ℝ} {e : Ω → Fin m → ℝ}
    (_hXX_int : ∀ a b : Fin k, Integrable (fun ω => X ω a * X ω b) P)
    (hQX_unit : IsUnit (matExpect P (fun ω => Matrix.vecMulVec (X ω) (X ω)))) :
    let Q_X := matExpect P (fun ω => Matrix.vecMulVec (X ω) (X ω))
    let Q := matExpect P
      (fun ω => (commonDesignRow (m := m) (X ω))ᵀ * commonDesignRow (X ω))
    let OmegaGen := matExpect P
      (fun ω => (commonDesignRow (m := m) (X ω))ᵀ * Matrix.vecMulVec (e ω) (e ω) *
        commonDesignRow (X ω))
    Q = (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ Q_X ∧
      Q⁻¹ = (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ Q_X⁻¹ ∧
      OmegaGen = matExpect P (fun ω => Matrix.vecMulVec (e ω) (e ω) ⊗ₖ Matrix.vecMulVec (X ω) (X ω)) ∧
      Q⁻¹ * OmegaGen * Q⁻¹ =
        ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ Q_X⁻¹) *
          matExpect P (fun ω => Matrix.vecMulVec (e ω) (e ω) ⊗ₖ Matrix.vecMulVec (X ω) (X ω)) *
          ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ Q_X⁻¹) ∧
      ∀ SigmaMat : Matrix (Fin m) (Fin m) ℝ,
        matExpect P (fun ω => (commonDesignRow (m := m) (X ω))ᵀ * SigmaMat * commonDesignRow (X ω)) =
          SigmaMat ⊗ₖ Q_X ∧
        Q⁻¹ *
          matExpect P (fun ω => (commonDesignRow (m := m) (X ω))ᵀ * SigmaMat * commonDesignRow (X ω)) *
          Q⁻¹ = SigmaMat ⊗ₖ Q_X⁻¹ := by
  intro Q_X Q OmegaGen
  have hQ_eq : Q = (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ Q_X := by
    dsimp [Q, Q_X]
    simp_rw [commonDesignRow_gram]
    ext ⟨j₁, a⟩ ⟨j₂, b⟩
    simp only [matExpect, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Matrix.vecMulVec_apply]
    by_cases hj : j₁ = j₂
    · subst hj; simp
    · simp [hj]
  have hdQX : IsUnit Q_X.det := (Matrix.isUnit_iff_isUnit_det _).mp hQX_unit
  have hQ_inv : Q⁻¹ = (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ Q_X⁻¹ := by
    rw [hQ_eq]
    apply Matrix.inv_eq_right_inv
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_nonsing_inv _ hdQX,
      Matrix.one_kronecker_one]
  have hΩ_eq : OmegaGen =
      matExpect P (fun ω => Matrix.vecMulVec (e ω) (e ω) ⊗ₖ Matrix.vecMulVec (X ω) (X ω)) := by
    dsimp [OmegaGen]
    simp_rw [commonDesignRow_quad]
  refine ⟨hQ_eq, hQ_inv, hΩ_eq, by rw [hQ_inv, hΩ_eq], fun SigmaMat => ?_⟩
  have hΩ0 :
      matExpect P (fun ω => (commonDesignRow (m := m) (X ω))ᵀ * SigmaMat * commonDesignRow (X ω)) =
        SigmaMat ⊗ₖ Q_X := by
    simp_rw [commonDesignRow_quad]
    ext ⟨j₁, a⟩ ⟨j₂, b⟩
    simp only [matExpect, Q_X, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply]
    exact integral_const_mul (SigmaMat j₁ j₂) (fun ω => X ω a * X ω b)
  refine ⟨hΩ0, ?_⟩
  rw [hQ_inv, hΩ0, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, Matrix.nonsing_inv_mul _ hdQX, Matrix.one_mul]

/-! ### Theorem 11.2, Delta Method for Cross-Equation Parameter Functions -/

/-- ECON Theorem 11.2.
Delta Method for Cross-Equation Parameter Functions: under `SysAssumption7_2 P Y X β` and Fréchet
differentiability `HasFDerivAt r Dr (sysPackVec β)` for measurable `r : ℝ^{\bar k} → ℝ^q`,
`r(β̂_ols) →p r(β)` and `√n (r(β̂_ols) - r(β)) →d N(0, R' V_β R)` where `R = (clmToMatrix Dr)ᵀ`
(so `R' V_β R = clmToMatrix Dr * V_β * (clmToMatrix Dr)ᵀ`). -/
theorem theorem_11_2 {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {m q : ℕ} {k : Fin m → ℕ}
    {Y : ℕ → Ω → Fin m → ℝ} {X : ℕ → Ω → ∀ j : Fin m, Fin (k j) → ℝ}
    {β : ∀ j : Fin m, Fin (k j) → ℝ}
    (h : SysAssumption7_2 P Y X β)
    {r : EuclideanSpace ℝ (Fin (∑ j, k j)) → EuclideanSpace ℝ (Fin q)}
    (hr_meas : Measurable r)
    {Dr : EuclideanSpace ℝ (Fin (∑ j, k j)) →L[ℝ] EuclideanSpace ℝ (Fin q)}
    (hr_deriv : HasFDerivAt r Dr (sysPackVec β)) :
    let e : ℕ → Ω → Fin m → ℝ := fun i ω j => Y i ω j - X i ω j ⬝ᵥ β j
    let Q := matExpect P (fun ω => (sysDesignMat (X 0 ω))ᵀ * sysDesignMat (X 0 ω))
    let OmegaMat := matExpect P
      (fun ω => (sysDesignMat (X 0 ω))ᵀ * Matrix.vecMulVec (e 0 ω) (e 0 ω) * sysDesignMat (X 0 ω))
    let V_beta := Q⁻¹ * OmegaMat * Q⁻¹
    let V_theta := clmToMatrix Dr * V_beta * (clmToMatrix Dr)ᵀ
    TendstoInMeasure P (fun n ω => r (sysOLSEstimator Y X n ω)) atTop
        (fun _ => r (sysPackVec β)) ∧
      ∀ {Z : Ω' → EuclideanSpace ℝ (Fin q)},
        HasLaw Z (multivariateGaussian 0 V_theta) P' →
        TendstoInDistribution
          (fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (r (sysOLSEstimator Y X n ω) - r (sysPackVec β)))
          atTop Z (fun _ => P) P' := by
  intro e Q OmegaMat V_beta V_theta
  obtain ⟨hQ_pd, _, hbeta_inm, hbeta_clt⟩ := theorem_11_1 h
  have hr_inm : TendstoInMeasure P (fun n ω => r (sysOLSEstimator Y X n ω)) atTop
      (fun _ => r (sysPackVec β)) :=
    tendstoInMeasure_comp_continuousAt_const (h := r) hr_deriv.continuousAt hbeta_inm
  refine ⟨hr_inm, fun {Z} hZ => ?_⟩
  let P_β : Measure (EuclideanSpace ℝ (Fin (∑ j, k j))) := multivariateGaussian 0 V_beta
  have hξ_law : HasLaw (id : EuclideanSpace ℝ (Fin (∑ j, k j)) → EuclideanSpace ℝ (Fin (∑ j, k j)))
      P_β P_β := ⟨aemeasurable_id, Measure.map_id⟩
  have hclt_id := hbeta_clt hξ_law
  have hols_aem : ∀ n : ℕ, AEMeasurable (sysOLSEstimator Y X n) P := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have h0 : sysOLSEstimator Y X 0 = fun _ => 0 := by
        ext ω p; simp [sysOLSEstimator]
      rw [h0]; exact aemeasurable_const
    · have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)).ne'
      have hsc := hclt_id.forall_aemeasurable n
      let unscale : EuclideanSpace ℝ (Fin (∑ j, k j)) → EuclideanSpace ℝ (Fin (∑ j, k j)) :=
        fun v => (Real.sqrt (n : ℝ))⁻¹ • v + sysPackVec β
      have hunscale_meas : Measurable unscale :=
        (measurable_id.const_smul (Real.sqrt (n : ℝ))⁻¹).add_const (sysPackVec β)
      have hrec : sysOLSEstimator Y X n =
          fun ω => unscale (Real.sqrt (n : ℝ) • (sysOLSEstimator Y X n ω - sysPackVec β)) := by
        funext ω
        dsimp [unscale]
        rw [smul_smul, inv_mul_cancel₀ hsn, one_smul, sub_add_cancel]
      rw [hrec]
      exact hunscale_meas.comp_aemeasurable hsc
  have hVβ_psd : V_beta.PosSemidef := by
    have hΩ_psd : OmegaMat.PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun v => ?_⟩
      · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
        ext p q
        simp only [OmegaMat, matExpect, Matrix.transpose_apply, Matrix.of_apply, Matrix.mul_apply,
          Matrix.vecMulVec_apply, Finset.sum_mul]
        refine integral_congr_ae (ae_of_all P fun ω => ?_)
        dsimp only
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
      · simp only [star_trivial]
        have hquad : v ⬝ᵥ (OmegaMat *ᵥ v) =
            ∫ ω, ((sysDesignMat (X 0 ω) *ᵥ v) ⬝ᵥ e 0 ω) ^ 2 ∂P := by
          let u : Fin (∑ j, k j) → Ω → ℝ := fun p ω => ((sysDesignMat (X 0 ω))ᵀ *ᵥ e 0 ω) p
          have hu_L2 : ∀ p, MemLp (u p) 2 P := fun p => by
            have heq : u p = fun ω => e 0 ω ((sysIdxEquiv k).symm p).1 *
                X 0 ω ((sysIdxEquiv k).symm p).1 ((sysIdxEquiv k).symm p).2 := by
              ext ω; exact sysDesignMat_transpose_mulVec_apply (X 0 ω) (e 0 ω) p
            rw [heq]
            exact memLp_four_mul_memLp_four_memLp_two (sysAssumption_memLp_e h _) (h.memLp_X _ _)
          have hcell : ∀ p q, OmegaMat p q = ∫ ω, u p ω * u q ω ∂P := fun p q => by
            simp only [OmegaMat, matExpect, Matrix.of_apply, u, Matrix.mulVec, dotProduct,
              Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply,
              Finset.sum_mul, Finset.mul_sum]
            refine integral_congr_ae (ae_of_all P fun ω => ?_)
            dsimp only
            exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => by ring
          simp only [dotProduct, Matrix.mulVec, hcell]
          have h1 : (∑ p, v p * ∑ q, (∫ ω, u p ω * u q ω ∂P) * v q) =
              ∑ p, ∑ q, ∫ ω, (v p * u p ω) * (v q * u q ω) ∂P := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [← integral_mul_const, ← integral_const_mul]
            exact integral_congr_ae (ae_of_all P fun ω => by ring)
          rw [h1]
          have hint_pq : ∀ p q, Integrable (fun ω => (v p * u p ω) * (v q * u q ω)) P :=
            fun p q => ((hu_L2 p).const_mul (v p)).integrable_mul ((hu_L2 q).const_mul (v q))
          have h2 : (∑ p, ∑ q, ∫ ω, (v p * u p ω) * (v q * u q ω) ∂P) =
              ∫ ω, ∑ p, ∑ q, (v p * u p ω) * (v q * u q ω) ∂P := by
            calc ∑ p, ∑ q, ∫ ω, (v p * u p ω) * (v q * u q ω) ∂P
              _ = ∑ p, ∫ ω, ∑ q, (v p * u p ω) * (v q * u q ω) ∂P :=
                Finset.sum_congr rfl fun p _ =>
                  (integral_finsetSum Finset.univ fun q _ => hint_pq p q).symm
              _ = _ := (integral_finsetSum Finset.univ fun p _ =>
                integrable_finsetSum Finset.univ fun q _ => hint_pq p q).symm
          rw [h2]
          refine integral_congr_ae (ae_of_all P fun ω => ?_)
          dsimp only
          have hvu : ∑ p, v p * u p ω = ∑ r, (∑ p, sysDesignMat (X 0 ω) r p * v p) * e 0 ω r := by
            simp only [u, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
              Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun p _ => by ring
          rw [← hvu, sq, Finset.sum_mul]
          exact Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm
        rw [hquad]
        exact integral_nonneg fun ω => sq_nonneg _
    have hQinv_symm : (Q⁻¹)ᵀ = Q⁻¹ := by
      have hs : Qᵀ = Q := by
        simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hQ_pd.isHermitian
      rw [Matrix.transpose_nonsing_inv, hs]
    have hc := hΩ_psd.mul_mul_conjTranspose_same Q⁻¹
    rwa [conjTranspose_eq_transpose_of_trivial, hQinv_symm] at hc
  exact Hansen_PSE.Ch08.theorem_8_8_part2 hols_aem hr_meas hr_deriv hVβ_psd hξ_law hZ hclt_id

/-! ### Theorem 11.3, Consistency of Systems Covariance Estimators -/

/-- ECON Theorem 11.3.
Under `SysAssumption7_2 P Y X β`:
(1) `Σ̂ = n⁻¹ ∑_{i < n} ê_i ê_i' →p Σ = 𝔼[e e']`.
(2) `n • V̂_β →p V_β = Q⁻¹ Ω Q⁻¹` (robust sandwich covariance consistency).
(3) `n • V̂_β⁰ →p V_β⁰ = Q⁻¹ 𝔼[X̄' Σ X̄] Q⁻¹` (homoskedastic covariance consistency). -/
theorem theorem_11_3 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℕ} {k : Fin m → ℕ}
    {Y : ℕ → Ω → Fin m → ℝ} {X : ℕ → Ω → ∀ j : Fin m, Fin (k j) → ℝ}
    {β : ∀ j : Fin m, Fin (k j) → ℝ}
    (h : SysAssumption7_2 P Y X β) :
    let e : ℕ → Ω → Fin m → ℝ := fun i ω j => Y i ω j - X i ω j ⬝ᵥ β j
    let Q := matExpect P (fun ω => (sysDesignMat (X 0 ω))ᵀ * sysDesignMat (X 0 ω))
    let SigmaPop := matExpect P (fun ω => Matrix.vecMulVec (e 0 ω) (e 0 ω))
    let OmegaMat := matExpect P
      (fun ω => (sysDesignMat (X 0 ω))ᵀ * Matrix.vecMulVec (e 0 ω) (e 0 ω) * sysDesignMat (X 0 ω))
    let V_beta := Q⁻¹ * OmegaMat * Q⁻¹
    let V_beta0 := Q⁻¹ *
      matExpect P (fun ω => (sysDesignMat (X 0 ω))ᵀ * SigmaPop * sysDesignMat (X 0 ω)) * Q⁻¹
    TendstoInMeasure P (sysSigmaHat Y X) atTop (fun _ => SigmaPop) ∧
      TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ) • sysVarHatRobust Y X n ω)
        atTop (fun _ => V_beta) ∧
      TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ) • sysVarHatHomo Y X n ω)
        atTop (fun _ => V_beta0) := by
  intro e Q SigmaPop OmegaMat V_beta V_beta0
  let d := ∑ j : Fin m, k j
  obtain ⟨hQ_pd, hQhat_inm, hbeta_inm, _⟩ := theorem_11_1.{_, 0} h
  let Qhat : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ :=
    fun n ω => (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, (sysDesignMat (X i ω))ᵀ * sysDesignMat (X i ω)
  have hQinv_inm : TendstoInMeasure P (fun n ω => (Qhat n ω)⁻¹) atTop (fun _ => Q⁻¹) :=
    tendstoInMeasure_comp_continuousAt_const (h := Inv.inv)
      (Ch07.continuousAt_inv_of_posDef hQ_pd) hQhat_inm
  let Δ : ℕ → Ω → Fin d → ℝ := fun n ω p => sysOLSEstimator Y X n ω p - (sysPackVec β) p
  have hΔ_inm : ∀ p : Fin d, TendstoInMeasure P (fun n ω => Δ n ω p) atTop (fun _ => 0) := by
    intro p
    have hsub := tendstoInMeasure_sub_const hbeta_inm
      (tendstoInMeasure_const_fn (P := P) (sysPackVec β))
    have hc := (tendstoInMeasure_euclideanSpace_iff_coord.mp hsub) p
    simpa [Δ] using hc
  let Zpair : ℕ → Ω → (Fin m → ℝ) × (∀ j : Fin m, Fin (k j) → ℝ) := fun i ω => (Y i ω, X i ω)
  -- Helper: WLLN for any measurable L¹ function of Zpair_i
  have hwlln_Z : ∀ (f : ((Fin m → ℝ) × (∀ j : Fin m, Fin (k j) → ℝ)) → ℝ),
      Measurable f → Integrable (fun ω => f (Zpair 0 ω)) P →
      TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f (Zpair i ω))
        atTop (fun _ => ∫ ω, f (Zpair 0 ω) ∂P) := by
    intro f hf hf_int
    exact Hansen_PSE.Ch07.theorem_7_4
      (h.indep.comp _ (fun _ => hf)) (fun i => (h.ident i).comp hf) hf_int
  -- Measurability of Xbar entry and error entry on Zpair
  let xEnt : Fin m → Fin d → ((Fin m → ℝ) × (∀ j : Fin m, Fin (k j) → ℝ)) → ℝ :=
    fun r p z => sysDesignMat z.2 r p
  have hxEnt_meas : ∀ r p, Measurable (xEnt r p) := by
    intro r p
    simp only [xEnt, sysDesignMat, Matrix.submatrix_apply, id_eq, sysDesignRow, Matrix.of_apply]
    by_cases hp : ((sysIdxEquiv k).symm p).1 = r
    · simp only [hp, ↓reduceIte]
      exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_snd)
    · simp [hp]
  have hxEnt_L4 : ∀ r p, MemLp (fun ω => xEnt r p (Zpair 0 ω)) 4 P := by
    intro r p
    simp only [xEnt, Zpair, sysDesignMat, Matrix.submatrix_apply, id_eq, sysDesignRow, Matrix.of_apply]
    by_cases hp : ((sysIdxEquiv k).symm p).1 = r
    · simp only [hp, ↓reduceIte]; exact h.memLp_X _ _
    · simp only [hp, ↓reduceIte]; exact memLp_const 0
  let eEnt : Fin m → ((Fin m → ℝ) × (∀ j : Fin m, Fin (k j) → ℝ)) → ℝ :=
    fun r z => z.1 r - z.2 r ⬝ᵥ β r
  have heEnt_meas : ∀ r, Measurable (eEnt r) := by
    intro r
    refine ((measurable_pi_apply r).comp measurable_fst).sub ?_
    exact Finset.measurable_sum Finset.univ fun a _ =>
      (((measurable_pi_apply a).comp ((measurable_pi_apply r).comp measurable_snd))).mul_const _
  have heEnt_L4 : ∀ r, MemLp (fun ω => eEnt r (Zpair 0 ω)) 4 P :=
    fun r => sysAssumption_memLp_e h r
  -- Residual identity: ê_i(r) = e_i(r) - ∑_p X̄_i(r, p) Δ_n(p)
  have hehat_eq : ∀ n i ω r,
      sysOLSResidual Y X n i ω r = e i ω r - ∑ p : Fin d, xEnt r p (Zpair i ω) * Δ n ω p := by
    intro n i ω r
    have hpack : X i ω r ⬝ᵥ β r = ∑ p : Fin d, sysDesignMat (X i ω) r p * (sysPackVec β) p := by
      have hp := congr_fun (sysDesignMat_mulVec_pack (X i ω) β) r
      simpa [Matrix.mulVec, dotProduct] using hp.symm
    have hres : sysOLSResidual Y X n i ω r =
        Y i ω r - ∑ p : Fin d, sysDesignMat (X i ω) r p * sysOLSEstimator Y X n ω p := by
      simp only [sysOLSResidual, Pi.sub_apply, Matrix.mulVec, dotProduct]
      rfl
    have hsum_diff : (∑ p : Fin d, xEnt r p (Zpair i ω) * Δ n ω p) =
        (∑ p : Fin d, sysDesignMat (X i ω) r p * sysOLSEstimator Y X n ω p) -
          ∑ p : Fin d, sysDesignMat (X i ω) r p * (sysPackVec β) p := by
      simp only [xEnt, Zpair, Δ, mul_sub, Finset.sum_sub_distrib]
    rw [hres, hsum_diff]
    dsimp only [e]
    rw [hpack]
    ring
  -- (1) Σ̂ →p SigmaPop
  have hSigma_inm : TendstoInMeasure P (sysSigmaHat Y X) atTop (fun _ => SigmaPop) := by
    rw [Ch07.tendstoInMeasure_matrix_iff_entry]
    intro r s
    have hlead : TendstoInMeasure P
        (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, e i ω r * e i ω s)
        atTop (fun _ => SigmaPop r s) :=
      hwlln_Z (fun z => eEnt r z * eEnt s z) ((heEnt_meas r).mul (heEnt_meas s))
        (((heEnt_L4 r).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).integrable_mul
          ((heEnt_L4 s).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)))
    have ht1 : TendstoInMeasure P
        (fun (n : ℕ) ω => ∑ p : Fin d, Δ n ω p *
          ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, e i ω r * xEnt s p (Zpair i ω)))
        atTop (fun _ => 0) := by
      have hp_zero : ∀ p : Fin d, TendstoInMeasure P
          (fun (n : ℕ) ω => Δ n ω p *
            ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, e i ω r * xEnt s p (Zpair i ω)))
          atTop (fun _ => 0) := fun p =>
        tendstoInMeasure_zero_mul_wlln (hΔ_inm p)
          (hwlln_Z (fun z => eEnt r z * xEnt s p z) ((heEnt_meas r).mul (hxEnt_meas s p))
            (((heEnt_L4 r).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).integrable_mul
              ((hxEnt_L4 s p).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4))))
      simpa using tendstoInMeasure_finset_sum_const Finset.univ fun p _ => hp_zero p
    have ht2 : TendstoInMeasure P
        (fun (n : ℕ) ω => ∑ p : Fin d, Δ n ω p *
          ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, xEnt r p (Zpair i ω) * e i ω s))
        atTop (fun _ => 0) := by
      have hp_zero : ∀ p : Fin d, TendstoInMeasure P
          (fun (n : ℕ) ω => Δ n ω p *
            ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, xEnt r p (Zpair i ω) * e i ω s))
          atTop (fun _ => 0) := fun p =>
        tendstoInMeasure_zero_mul_wlln (hΔ_inm p)
          (hwlln_Z (fun z => xEnt r p z * eEnt s z) ((hxEnt_meas r p).mul (heEnt_meas s))
            (((hxEnt_L4 r p).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).integrable_mul
              ((heEnt_L4 s).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4))))
      simpa using tendstoInMeasure_finset_sum_const Finset.univ fun p _ => hp_zero p
    have ht3 : TendstoInMeasure P
        (fun (n : ℕ) ω => ∑ p : Fin d, ∑ q : Fin d, (Δ n ω p * Δ n ω q) *
          ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, xEnt r p (Zpair i ω) * xEnt s q (Zpair i ω)))
        atTop (fun _ => 0) := by
      have hpq_zero : ∀ p q : Fin d, TendstoInMeasure P
          (fun (n : ℕ) ω => (Δ n ω p * Δ n ω q) *
            ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, xEnt r p (Zpair i ω) * xEnt s q (Zpair i ω)))
          atTop (fun _ => 0) := fun p q =>
        tendstoInMeasure_zero_mul_wlln
          (tendstoInMeasure_zero_mul_wlln (hΔ_inm p) (hΔ_inm q))
          (hwlln_Z (fun z => xEnt r p z * xEnt s q z) ((hxEnt_meas r p).mul (hxEnt_meas s q))
            (((hxEnt_L4 r p).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).integrable_mul
              ((hxEnt_L4 s q).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4))))
      have hsum := tendstoInMeasure_finset_sum_const (Finset.univ : Finset (Fin d)) fun p _ =>
        tendstoInMeasure_finset_sum_const (Finset.univ : Finset (Fin d)) fun q _ => hpq_zero p q
      simpa using hsum
    have hcomb := tendstoInMeasure_add_const
      (tendstoInMeasure_sub_const (tendstoInMeasure_sub_const hlead ht1) ht2) ht3
    refine hcomb.congr (fun n => Eventually.of_forall fun ω => ?_)
      (Eventually.of_forall fun _ => by simp)
    simp only [sysSigmaHat, Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
      smul_eq_mul, hehat_eq]
    -- Pure ring/sum algebra
    have hexp : ∀ i : ℕ,
        (e i ω r - ∑ p : Fin d, xEnt r p (Zpair i ω) * Δ n ω p) *
          (e i ω s - ∑ q : Fin d, xEnt s q (Zpair i ω) * Δ n ω q) =
        e i ω r * e i ω s -
          (∑ p : Fin d, Δ n ω p * (e i ω r * xEnt s p (Zpair i ω))) -
          (∑ p : Fin d, Δ n ω p * (xEnt r p (Zpair i ω) * e i ω s)) +
          (∑ p : Fin d, ∑ q : Fin d,
            (Δ n ω p * Δ n ω q) * (xEnt r p (Zpair i ω) * xEnt s q (Zpair i ω))) := by
      intro i
      set er := e i ω r
      set es := e i ω s
      have h1 : er * ∑ q : Fin d, xEnt s q (Zpair i ω) * Δ n ω q =
          ∑ p : Fin d, Δ n ω p * (er * xEnt s p (Zpair i ω)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by ring
      have h2 : (∑ p : Fin d, xEnt r p (Zpair i ω) * Δ n ω p) * es =
          ∑ p : Fin d, Δ n ω p * (xEnt r p (Zpair i ω) * es) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun p _ => by ring
      have h3 : (∑ p : Fin d, xEnt r p (Zpair i ω) * Δ n ω p) *
            (∑ q : Fin d, xEnt s q (Zpair i ω) * Δ n ω q) =
          ∑ p : Fin d, ∑ q : Fin d,
            (Δ n ω p * Δ n ω q) * (xEnt r p (Zpair i ω) * xEnt s q (Zpair i ω)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun q _ => by ring
      calc (er - ∑ p : Fin d, xEnt r p (Zpair i ω) * Δ n ω p) *
            (es - ∑ q : Fin d, xEnt s q (Zpair i ω) * Δ n ω q)
        _ = er * es - er * (∑ q, xEnt s q (Zpair i ω) * Δ n ω q) -
            (∑ p, xEnt r p (Zpair i ω) * Δ n ω p) * es +
            (∑ p, xEnt r p (Zpair i ω) * Δ n ω p) *
              (∑ q, xEnt s q (Zpair i ω) * Δ n ω q) := by ring
        _ = _ := by rw [h1, h2, h3]
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hc1 : (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        ∑ p : Fin d, Δ n ω p * (e i ω r * xEnt s p (Zpair i ω)) =
        ∑ p : Fin d, Δ n ω p *
          ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, e i ω r * xEnt s p (Zpair i ω)) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by rw [← Finset.mul_sum]; ring
    have hc2 : (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        ∑ p : Fin d, Δ n ω p * (xEnt r p (Zpair i ω) * e i ω s) =
        ∑ p : Fin d, Δ n ω p *
          ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, xEnt r p (Zpair i ω) * e i ω s) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by rw [← Finset.mul_sum]; ring
    have hc3 : (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        ∑ p : Fin d, ∑ q : Fin d,
          (Δ n ω p * Δ n ω q) * (xEnt r p (Zpair i ω) * xEnt s q (Zpair i ω)) =
        ∑ p : Fin d, ∑ q : Fin d, (Δ n ω p * Δ n ω q) *
          ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, xEnt r p (Zpair i ω) * xEnt s q (Zpair i ω)) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by rw [← Finset.mul_sum]; ring
    rw [mul_add, mul_sub, mul_sub, hc1, hc2, hc3]
  -- (2) Ω̂_n := n⁻¹ ∑ X̄_i' ê_i ê_i' X̄_i →p OmegaMat
  let OmegaHat : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ := fun n ω =>
    (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
      (sysDesignMat (X i ω))ᵀ *
        Matrix.vecMulVec (sysOLSResidual Y X n i ω) (sysOLSResidual Y X n i ω) *
        sysDesignMat (X i ω)
  have hOmega_inm : TendstoInMeasure P OmegaHat atTop (fun _ => OmegaMat) := by
    rw [Ch07.tendstoInMeasure_matrix_iff_entry]
    intro a b
    have cell_inm : ∀ r s : Fin m, TendstoInMeasure P
        (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          xEnt r a (Zpair i ω) *
            (sysOLSResidual Y X n i ω r * sysOLSResidual Y X n i ω s) *
            xEnt s b (Zpair i ω))
        atTop (fun _ => ∫ ω, xEnt r a (Zpair 0 ω) * (e 0 ω r * e 0 ω s) * xEnt s b (Zpair 0 ω) ∂P) := by
      intro r s
      have h0_wlln := hwlln_Z
        (fun z => xEnt r a z * (eEnt r z * eEnt s z) * xEnt s b z)
        (((hxEnt_meas r a).mul ((heEnt_meas r).mul (heEnt_meas s))).mul (hxEnt_meas s b))
        ((integrable_triple_of_memLp_four (hxEnt_L4 r a) (hxEnt_L4 s b) (heEnt_L4 r) (heEnt_L4 s)).congr
          (ae_of_all P fun ω => by dsimp [e, eEnt, Zpair]; ring))
      have ht1 : TendstoInMeasure P
          (fun (n : ℕ) ω => ∑ p : Fin d, Δ n ω p *
            ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
              xEnt r a (Zpair i ω) * xEnt s b (Zpair i ω) * xEnt s p (Zpair i ω) * e i ω r))
          atTop (fun _ => 0) := by
        have hp0 : ∀ p : Fin d, TendstoInMeasure P
            (fun (n : ℕ) ω => Δ n ω p *
              ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
                xEnt r a (Zpair i ω) * xEnt s b (Zpair i ω) * xEnt s p (Zpair i ω) * e i ω r))
            atTop (fun _ => 0) := fun p =>
          tendstoInMeasure_zero_mul_wlln (hΔ_inm p)
            (hwlln_Z
              (fun z => xEnt r a z * xEnt s b z * xEnt s p z * eEnt r z)
              ((((hxEnt_meas r a).mul (hxEnt_meas s b)).mul (hxEnt_meas s p)).mul (heEnt_meas r))
              (integrable_triple_of_memLp_four (hxEnt_L4 r a) (hxEnt_L4 s b) (hxEnt_L4 s p) (heEnt_L4 r)))
        simpa using tendstoInMeasure_finset_sum_const Finset.univ fun p _ => hp0 p
      have ht2 : TendstoInMeasure P
          (fun (n : ℕ) ω => ∑ p : Fin d, Δ n ω p *
            ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
              xEnt r a (Zpair i ω) * xEnt s b (Zpair i ω) * xEnt r p (Zpair i ω) * e i ω s))
          atTop (fun _ => 0) := by
        have hp0 : ∀ p : Fin d, TendstoInMeasure P
            (fun (n : ℕ) ω => Δ n ω p *
              ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
                xEnt r a (Zpair i ω) * xEnt s b (Zpair i ω) * xEnt r p (Zpair i ω) * e i ω s))
            atTop (fun _ => 0) := fun p =>
          tendstoInMeasure_zero_mul_wlln (hΔ_inm p)
            (hwlln_Z
              (fun z => xEnt r a z * xEnt s b z * xEnt r p z * eEnt s z)
              ((((hxEnt_meas r a).mul (hxEnt_meas s b)).mul (hxEnt_meas r p)).mul (heEnt_meas s))
              (integrable_triple_of_memLp_four (hxEnt_L4 r a) (hxEnt_L4 s b) (hxEnt_L4 r p) (heEnt_L4 s)))
        simpa using tendstoInMeasure_finset_sum_const Finset.univ fun p _ => hp0 p
      have ht3 : TendstoInMeasure P
          (fun (n : ℕ) ω => ∑ p : Fin d, ∑ q : Fin d, (Δ n ω p * Δ n ω q) *
            ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
              xEnt r a (Zpair i ω) * xEnt s b (Zpair i ω) *
                xEnt r p (Zpair i ω) * xEnt s q (Zpair i ω)))
          atTop (fun _ => 0) := by
        have hpq0 : ∀ p q : Fin d, TendstoInMeasure P
            (fun (n : ℕ) ω => (Δ n ω p * Δ n ω q) *
              ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
                xEnt r a (Zpair i ω) * xEnt s b (Zpair i ω) *
                  xEnt r p (Zpair i ω) * xEnt s q (Zpair i ω)))
            atTop (fun _ => 0) := fun p q =>
          tendstoInMeasure_zero_mul_wlln
            (tendstoInMeasure_zero_mul_wlln (hΔ_inm p) (hΔ_inm q))
            (hwlln_Z
              (fun z => xEnt r a z * xEnt s b z * xEnt r p z * xEnt s q z)
              ((((hxEnt_meas r a).mul (hxEnt_meas s b)).mul (hxEnt_meas r p)).mul (hxEnt_meas s q))
              (integrable_triple_of_memLp_four
                (hxEnt_L4 r a) (hxEnt_L4 s b) (hxEnt_L4 r p) (hxEnt_L4 s q)))
        have hsum := tendstoInMeasure_finset_sum_const (Finset.univ : Finset (Fin d)) fun p _ =>
          tendstoInMeasure_finset_sum_const (Finset.univ : Finset (Fin d)) fun q _ => hpq0 p q
        simpa using hsum
      have hcomb := tendstoInMeasure_add_const
        (tendstoInMeasure_sub_const (tendstoInMeasure_sub_const h0_wlln ht1) ht2) ht3
      refine hcomb.congr (fun n => Eventually.of_forall fun ω => ?_)
        (Eventually.of_forall fun _ => by simp [e, eEnt, Zpair])
      simp only [hehat_eq]
      have hexp : ∀ i : ℕ,
          xEnt r a (Zpair i ω) *
              ((e i ω r - ∑ p : Fin d, xEnt r p (Zpair i ω) * Δ n ω p) *
                (e i ω s - ∑ q : Fin d, xEnt s q (Zpair i ω) * Δ n ω q)) *
              xEnt s b (Zpair i ω) =
          xEnt r a (Zpair i ω) * (e i ω r * e i ω s) * xEnt s b (Zpair i ω) -
            (∑ p : Fin d, Δ n ω p *
              (xEnt r a (Zpair i ω) * xEnt s b (Zpair i ω) * xEnt s p (Zpair i ω) * e i ω r)) -
            (∑ p : Fin d, Δ n ω p *
              (xEnt r a (Zpair i ω) * xEnt s b (Zpair i ω) * xEnt r p (Zpair i ω) * e i ω s)) +
            (∑ p : Fin d, ∑ q : Fin d, (Δ n ω p * Δ n ω q) *
              (xEnt r a (Zpair i ω) * xEnt s b (Zpair i ω) *
                xEnt r p (Zpair i ω) * xEnt s q (Zpair i ω))) := by
        intro i
        set er := e i ω r
        set es := e i ω s
        set xa := xEnt r a (Zpair i ω)
        set xb := xEnt s b (Zpair i ω)
        have h1 : xa * (er * ∑ q : Fin d, xEnt s q (Zpair i ω) * Δ n ω q) * xb =
            ∑ p : Fin d, Δ n ω p * (xa * xb * xEnt s p (Zpair i ω) * er) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun p _ => by ring
        have h2 : xa * ((∑ p : Fin d, xEnt r p (Zpair i ω) * Δ n ω p) * es) * xb =
            ∑ p : Fin d, Δ n ω p * (xa * xb * xEnt r p (Zpair i ω) * es) := by
          rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun p _ => by ring
        have h3 : xa * ((∑ p : Fin d, xEnt r p (Zpair i ω) * Δ n ω p) *
              (∑ q : Fin d, xEnt s q (Zpair i ω) * Δ n ω q)) * xb =
            ∑ p : Fin d, ∑ q : Fin d, (Δ n ω p * Δ n ω q) *
              (xa * xb * xEnt r p (Zpair i ω) * xEnt s q (Zpair i ω)) := by
          rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun q _ => by ring
        calc xa * ((er - ∑ p, xEnt r p (Zpair i ω) * Δ n ω p) *
              (es - ∑ q, xEnt s q (Zpair i ω) * Δ n ω q)) * xb
          _ = xa * (er * es) * xb -
              xa * (er * ∑ q, xEnt s q (Zpair i ω) * Δ n ω q) * xb -
              xa * ((∑ p, xEnt r p (Zpair i ω) * Δ n ω p) * es) * xb +
              xa * ((∑ p, xEnt r p (Zpair i ω) * Δ n ω p) *
                (∑ q, xEnt s q (Zpair i ω) * Δ n ω q)) * xb := by ring
          _ = _ := by rw [h1, h2, h3]
      have he_def : ∀ i : ℕ, eEnt r (Zpair i ω) = e i ω r ∧ eEnt s (Zpair i ω) = e i ω s :=
        fun _ => ⟨rfl, rfl⟩
      simp_rw [fun i => (he_def i).1, fun i => (he_def i).2, hexp,
        Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hc1 : (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          ∑ p : Fin d, Δ n ω p *
            (xEnt r a (Zpair i ω) * xEnt s b (Zpair i ω) * xEnt s p (Zpair i ω) * e i ω r) =
          ∑ p : Fin d, Δ n ω p *
            ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
              xEnt r a (Zpair i ω) * xEnt s b (Zpair i ω) * xEnt s p (Zpair i ω) * e i ω r) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => by rw [← Finset.mul_sum]; ring
      have hc2 : (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          ∑ p : Fin d, Δ n ω p *
            (xEnt r a (Zpair i ω) * xEnt s b (Zpair i ω) * xEnt r p (Zpair i ω) * e i ω s) =
          ∑ p : Fin d, Δ n ω p *
            ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
              xEnt r a (Zpair i ω) * xEnt s b (Zpair i ω) * xEnt r p (Zpair i ω) * e i ω s) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => by rw [← Finset.mul_sum]; ring
      have hc3 : (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          ∑ p : Fin d, ∑ q : Fin d, (Δ n ω p * Δ n ω q) *
            (xEnt r a (Zpair i ω) * xEnt s b (Zpair i ω) *
              xEnt r p (Zpair i ω) * xEnt s q (Zpair i ω)) =
          ∑ p : Fin d, ∑ q : Fin d, (Δ n ω p * Δ n ω q) *
            ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
              xEnt r a (Zpair i ω) * xEnt s b (Zpair i ω) *
                xEnt r p (Zpair i ω) * xEnt s q (Zpair i ω)) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm, Finset.mul_sum]
        exact Finset.sum_congr rfl fun q _ => by rw [← Finset.mul_sum]; ring
      rw [mul_add, mul_sub, mul_sub, hc1, hc2, hc3]
    -- Sum cell_inm over r, s : Fin m
    have hsum_rs : TendstoInMeasure P
        (fun (n : ℕ) ω => ∑ s : Fin m, ∑ r : Fin m,
          (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
            xEnt r a (Zpair i ω) *
              (sysOLSResidual Y X n i ω r * sysOLSResidual Y X n i ω s) *
              xEnt s b (Zpair i ω))
        atTop (fun _ => ∑ s : Fin m, ∑ r : Fin m,
          ∫ ω, xEnt r a (Zpair 0 ω) * (e 0 ω r * e 0 ω s) * xEnt s b (Zpair 0 ω) ∂P) :=
      tendstoInMeasure_finset_sum_const Finset.univ fun s _ =>
        tendstoInMeasure_finset_sum_const Finset.univ fun r _ => cell_inm r s
    have hΩ_ab : OmegaMat a b = ∑ s : Fin m, ∑ r : Fin m,
        ∫ ω, xEnt r a (Zpair 0 ω) * (e 0 ω r * e 0 ω s) * xEnt s b (Zpair 0 ω) ∂P := by
      simp only [OmegaMat, matExpect, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.vecMulVec_apply, Finset.sum_mul, xEnt, Zpair]
      have hint_sr : ∀ s r : Fin m,
          Integrable (fun ω => sysDesignMat (X 0 ω) r a * (e 0 ω r * e 0 ω s) *
            sysDesignMat (X 0 ω) s b) P := fun s r =>
        (integrable_triple_of_memLp_four (hxEnt_L4 r a) (hxEnt_L4 s b) (heEnt_L4 r) (heEnt_L4 s)).congr
          (ae_of_all P fun ω => by dsimp [xEnt, eEnt, e, Zpair]; ring)
      rw [integral_finsetSum Finset.univ fun s _ =>
        integrable_finsetSum Finset.univ fun r _ => hint_sr s r]
      exact Finset.sum_congr rfl fun s _ => integral_finsetSum Finset.univ fun r _ => hint_sr s r
    rw [hΩ_ab]
    refine hsum_rs.congr (fun n => Eventually.of_forall fun ω => ?_)
      (Eventually.of_forall fun _ => rfl)
    symm
    simp only [OmegaHat, Matrix.smul_apply, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.vecMulVec_apply, smul_eq_mul, Finset.sum_mul, xEnt, Zpair]
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm]
  -- (3) Ω̂⁰_n := n⁻¹ ∑ X̄_i' Σ̂_n X̄_i →p 𝔼[X̄' SigmaPop X̄]
  let OmegaHat0 : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ := fun n ω =>
    (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
      (sysDesignMat (X i ω))ᵀ * sysSigmaHat Y X n ω * sysDesignMat (X i ω)
  let Omega0Pop := matExpect P (fun ω => (sysDesignMat (X 0 ω))ᵀ * SigmaPop * sysDesignMat (X 0 ω))
  have hOmega0_inm : TendstoInMeasure P OmegaHat0 atTop (fun _ => Omega0Pop) := by
    rw [Ch07.tendstoInMeasure_matrix_iff_entry]
    intro a b
    have cell0 : ∀ r s : Fin m, TendstoInMeasure P
        (fun (n : ℕ) ω => sysSigmaHat Y X n ω r s *
          ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, xEnt r a (Zpair i ω) * xEnt s b (Zpair i ω)))
        atTop (fun _ => SigmaPop r s * ∫ ω, xEnt r a (Zpair 0 ω) * xEnt s b (Zpair 0 ω) ∂P) := by
      intro r s
      have h1 := (Ch07.tendstoInMeasure_matrix_iff_entry.mp hSigma_inm) r s
      have h2 := hwlln_Z (fun z => xEnt r a z * xEnt s b z)
        ((hxEnt_meas r a).mul (hxEnt_meas s b))
        (((hxEnt_L4 r a).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).integrable_mul
          ((hxEnt_L4 s b).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)))
      exact tendstoInMeasure_mul_const h1 h2
    have hsum0 : TendstoInMeasure P
        (fun (n : ℕ) ω => ∑ s : Fin m, ∑ r : Fin m,
          sysSigmaHat Y X n ω r s *
            ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, xEnt r a (Zpair i ω) * xEnt s b (Zpair i ω)))
        atTop (fun _ => ∑ s : Fin m, ∑ r : Fin m,
          SigmaPop r s * ∫ ω, xEnt r a (Zpair 0 ω) * xEnt s b (Zpair 0 ω) ∂P) :=
      tendstoInMeasure_finset_sum_const Finset.univ fun s _ =>
        tendstoInMeasure_finset_sum_const Finset.univ fun r _ => cell0 r s
    have hΩ0_ab : Omega0Pop a b = ∑ s : Fin m, ∑ r : Fin m,
        SigmaPop r s * ∫ ω, xEnt r a (Zpair 0 ω) * xEnt s b (Zpair 0 ω) ∂P := by
      simp only [Omega0Pop, matExpect, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Finset.sum_mul, xEnt, Zpair]
      have hint_sr : ∀ s r : Fin m,
          Integrable (fun ω => sysDesignMat (X 0 ω) r a * SigmaPop r s * sysDesignMat (X 0 ω) s b) P :=
        fun s r => ((((hxEnt_L4 r a).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).integrable_mul
          ((hxEnt_L4 s b).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4))).const_mul (SigmaPop r s)).congr
          (ae_of_all P fun ω => by dsimp [xEnt, Zpair]; ring)
      rw [integral_finsetSum Finset.univ fun s _ =>
        integrable_finsetSum Finset.univ fun r _ => hint_sr s r]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [integral_finsetSum Finset.univ fun r _ => hint_sr s r]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all P fun ω => by ring)
    rw [hΩ0_ab]
    refine hsum0.congr (fun n => Eventually.of_forall fun ω => ?_)
      (Eventually.of_forall fun _ => rfl)
    symm
    simp only [OmegaHat0, Matrix.smul_apply, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.transpose_apply, smul_eq_mul, Finset.sum_mul, xEnt, Zpair]
    rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    exact Finset.sum_congr rfl fun i _ => by ring
  let sandMap : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ :=
    fun p => p.1 * p.2 * p.1
  have hsand1 : TendstoInMeasure P (fun n ω => sandMap ((Qhat n ω)⁻¹, OmegaHat n ω))
      atTop (fun _ => V_beta) :=
    tendstoInMeasure_matrix_mul_const
      (tendstoInMeasure_matrix_mul_const hQinv_inm hOmega_inm) hQinv_inm
  have hsand2 : TendstoInMeasure P (fun n ω => sandMap ((Qhat n ω)⁻¹, OmegaHat0 n ω))
      atTop (fun _ => V_beta0) :=
    tendstoInMeasure_matrix_mul_const
      (tendstoInMeasure_matrix_mul_const hQinv_inm hOmega0_inm) hQinv_inm
  have hscale_eq1 : ∀ᶠ (n : ℕ) in atTop,
      (fun ω => (n : ℝ) • sysVarHatRobust Y X n ω) =
        fun ω => sandMap ((Qhat n ω)⁻¹, OmegaHat n ω) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℕ)] with n hn_pos
    ext ω a b
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    have hinv_scale : (Qhat n ω)⁻¹ =
        (n : ℝ) • (∑ i ∈ Finset.range n, (sysDesignMat (X i ω))ᵀ * sysDesignMat (X i ω))⁻¹ := by
      dsimp [Qhat]
      rw [Ch07.matrix_smul_inv (inv_ne_zero hn0) _, inv_inv]
    simp only [sandMap, sysVarHatRobust, OmegaHat, hinv_scale, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul]
    have hc : (n : ℝ) * ((n : ℝ)⁻¹ * (n : ℝ)) = (n : ℝ) := by field_simp [hn0]
    rw [hc]
  have hscale_eq2 : ∀ᶠ (n : ℕ) in atTop,
      (fun ω => (n : ℝ) • sysVarHatHomo Y X n ω) =
        fun ω => sandMap ((Qhat n ω)⁻¹, OmegaHat0 n ω) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℕ)] with n hn_pos
    ext ω a b
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    have hinv_scale : (Qhat n ω)⁻¹ =
        (n : ℝ) • (∑ i ∈ Finset.range n, (sysDesignMat (X i ω))ᵀ * sysDesignMat (X i ω))⁻¹ := by
      dsimp [Qhat]
      rw [Ch07.matrix_smul_inv (inv_ne_zero hn0) _, inv_inv]
    simp only [sandMap, sysVarHatHomo, OmegaHat0, hinv_scale, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul]
    have hc : (n : ℝ) * ((n : ℝ)⁻¹ * (n : ℝ)) = (n : ℝ) := by field_simp [hn0]
    rw [hc]
  refine ⟨hSigma_inm, ?_, ?_⟩
  · exact tendstoInMeasure_eventually_eq hsand1
      (hscale_eq1.mono fun n hn ω => (congr_fun hn ω).symm)
  · exact tendstoInMeasure_eventually_eq hsand2
      (hscale_eq2.mono fun n hn ω => (congr_fun hn ω).symm)

/-! ### Result (11.7 equivalence of sum and matrix GLS expressions) -/

/-- ECON Result (11.7 equivalence of sum and matrix GLS expressions).
For any `n × m` stacked system with row blocks `X̄_i : Matrix (Fin m) κ ℝ`, outcomes
`Y_i : Fin m → ℝ`, and `m × m` covariance matrix `SigmaMat`:
`X̄' (I_n ⊗ SigmaMat⁻¹) X̄ = ∑_i X̄_i' SigmaMat⁻¹ X̄_i`,
`X̄' (I_n ⊗ SigmaMat⁻¹) Y = ∑_i X̄_i' SigmaMat⁻¹ Y_i`, and therefore the stacked Kronecker GLS formula
(11.17) and observation-sum GLS formula (11.16) are algebraically identical. -/
theorem result_11_7_equivalence_sum_matrix_gls {n m : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (Xbar : Fin n → Matrix (Fin m) κ ℝ) (Y : Fin n → Fin m → ℝ)
    (SigmaMat : Matrix (Fin m) (Fin m) ℝ) :
    let Xstack : Matrix (Fin n × Fin m) κ ℝ := Matrix.of fun ir p => Xbar ir.1 ir.2 p
    let Ystack : Fin n × Fin m → ℝ := fun ir => Y ir.1 ir.2
    let Wbig : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ :=
      (1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ SigmaMat⁻¹
    Xstackᵀ * Wbig * Xstack = ∑ i : Fin n, (Xbar i)ᵀ * SigmaMat⁻¹ * Xbar i ∧
      (Xstackᵀ * Wbig) *ᵥ Ystack = ∑ i : Fin n, ((Xbar i)ᵀ * SigmaMat⁻¹) *ᵥ Y i ∧
      (Xstackᵀ * Wbig * Xstack)⁻¹ *ᵥ ((Xstackᵀ * Wbig) *ᵥ Ystack) =
        (∑ i : Fin n, (Xbar i)ᵀ * SigmaMat⁻¹ * Xbar i)⁻¹ *ᵥ
          (∑ i : Fin n, ((Xbar i)ᵀ * SigmaMat⁻¹) *ᵥ Y i) := by
  intro Xstack Ystack Wbig
  have hXW : Xstackᵀ * Wbig = Matrix.of fun p (js : Fin n × Fin m) =>
      ((Xbar js.1)ᵀ * SigmaMat⁻¹) p js.2 := by
    ext p ⟨j, s⟩
    simp only [Xstack, Wbig, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      exact Finset.sum_eq_zero fun r _ => by simp [hi]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hgram : Xstackᵀ * Wbig * Xstack = ∑ i : Fin n, (Xbar i)ᵀ * SigmaMat⁻¹ * Xbar i := by
    rw [hXW]
    ext p q
    simp only [Xstack, Matrix.mul_apply, Matrix.of_apply, Matrix.sum_apply]
    exact Fintype.sum_prod_type _
  have hrhs : (Xstackᵀ * Wbig) *ᵥ Ystack = ∑ i : Fin n, ((Xbar i)ᵀ * SigmaMat⁻¹) *ᵥ Y i := by
    rw [hXW]
    ext p
    simp only [Ystack, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply]
    exact Fintype.sum_prod_type _
  exact ⟨hgram, hrhs, by rw [hgram, hrhs]⟩

/-! ### Theorem 11.4 and Theorem 11.6, Asymptotic Normality and Variance Consistency of SUR -/

private lemma sur_weight_gram_posDef {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {k : Fin m → ℕ}
    {Y : ℕ → Ω → Fin m → ℝ} {X : ℕ → Ω → ∀ j : Fin m, Fin (k j) → ℝ}
    {β : ∀ j : Fin m, Fin (k j) → ℝ}
    (h : SysAssumption7_2 P Y X β) {SigmaPop : Matrix (Fin m) (Fin m) ℝ} (hSig_pd : SigmaPop.PosDef) :
    (matExpect P (fun ω => (sysDesignMat (X 0 ω))ᵀ * SigmaPop⁻¹ * sysDesignMat (X 0 ω))).PosDef := by
  have hQ_pd := sysPopGram_posDef h
  have hSinv_pd : SigmaPop⁻¹.PosDef := hSig_pd.inv
  obtain ⟨H, lam, _, hHtH, hHHt, hspec, _, _⟩ :=
    AppA.ordered_spectral_decomposition hSinv_pd.isHermitian.isSymm
  have hpos_lam : ∀ r : Fin m, 0 < lam r := by
    intro r
    let v : Fin m → ℝ := H *ᵥ Pi.single r 1
    have hv_ne : v ≠ 0 := by
      intro hv0
      have h1 : (Hᵀ *ᵥ v) r = 0 := by rw [hv0, Matrix.mulVec_zero]; rfl
      rw [Matrix.mulVec_mulVec, hHtH, Matrix.one_mulVec, Pi.single_eq_same] at h1
      exact one_ne_zero h1
    have hpos := hSinv_pd.dotProduct_mulVec_pos hv_ne
    have hquad : v ⬝ᵥ (SigmaPop⁻¹ *ᵥ v) = lam r := by
      rw [hspec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have hHtv : Hᵀ *ᵥ v = Pi.single r 1 := by
        dsimp [v]; rw [Matrix.mulVec_mulVec, hHtH, Matrix.one_mulVec]
      rw [hHtv, Matrix.diagonal_mulVec_single, mul_one]
      have hps : Pi.single r (lam r) = lam r • Pi.single r (1 : ℝ) := by
        ext s; simp [Pi.single_apply, mul_ite]
      rw [hps, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
      have hvv : v ⬝ᵥ v = 1 := by
        have hc := congr_fun (congr_fun hHtH r) r
        simpa [v, Matrix.mulVec_single_one, dotProduct, Matrix.mul_apply] using hc
      have hvv' : v ⬝ᵥ (H *ᵥ Pi.single r 1) = 1 := hvv
      rw [hvv', mul_one]
    simpa [star_trivial, hquad] using hpos
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v hv => ?_⟩
    · ext p q; exact Fin.elim0 (by simpa using p)
    · exfalso; apply hv; ext p; exact Fin.elim0 (by simpa using p)
  · have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
      ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
    let c_min : ℝ := Finset.inf' Finset.univ hne lam
    have hc_pos : 0 < c_min := (Finset.lt_inf'_iff hne).mpr fun r _ => hpos_lam r
    have hc_le : ∀ r : Fin m, c_min ≤ lam r := fun r => Finset.inf'_le lam (Finset.mem_univ r)
    set M_Sigma := matExpect P (fun ω => (sysDesignMat (X 0 ω))ᵀ * SigmaPop⁻¹ * sysDesignMat (X 0 ω))
    set Q := matExpect P (fun ω => (sysDesignMat (X 0 ω))ᵀ * sysDesignMat (X 0 ω))
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v hv => ?_⟩
    · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
      have hSsym : (SigmaPop⁻¹)ᵀ = SigmaPop⁻¹ := by
        simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hSinv_pd.isHermitian
      ext p q
      simp only [M_Sigma, matExpect, Matrix.transpose_apply, Matrix.of_apply]
      refine integral_congr_ae (ae_of_all P fun ω => ?_)
      have ht : ((sysDesignMat (X 0 ω))ᵀ * SigmaPop⁻¹ * sysDesignMat (X 0 ω))ᵀ =
          (sysDesignMat (X 0 ω))ᵀ * SigmaPop⁻¹ * sysDesignMat (X 0 ω) := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hSsym,
          Matrix.mul_assoc]
      exact congr_fun (congr_fun ht p) q
    · simp only [star_trivial]
      have hpt_quad : ∀ ω : Ω,
          c_min * (v ⬝ᵥ (((sysDesignMat (X 0 ω))ᵀ * sysDesignMat (X 0 ω)) *ᵥ v)) ≤
            v ⬝ᵥ (((sysDesignMat (X 0 ω))ᵀ * SigmaPop⁻¹ * sysDesignMat (X 0 ω)) *ᵥ v) := by
        intro ω
        let w : Fin m → ℝ := sysDesignMat (X 0 ω) *ᵥ v
        have hLHS : v ⬝ᵥ (((sysDesignMat (X 0 ω))ᵀ * sysDesignMat (X 0 ω)) *ᵥ v) = w ⬝ᵥ w := by
          dsimp only [w]
          rw [← Matrix.mulVec_mulVec, ← mulVec_dotProduct_eq_transpose, dotProduct_comm]
        have hRHS : v ⬝ᵥ (((sysDesignMat (X 0 ω))ᵀ * SigmaPop⁻¹ * sysDesignMat (X 0 ω)) *ᵥ v) =
            w ⬝ᵥ (SigmaPop⁻¹ *ᵥ w) := by
          dsimp only [w]
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            ← mulVec_dotProduct_eq_transpose]
        rw [hLHS, hRHS]
        let u : Fin m → ℝ := Hᵀ *ᵥ w
        have hww : w ⬝ᵥ w = u ⬝ᵥ u := by
          dsimp only [u]
          symm
          rw [mulVec_dotProduct_eq_transpose Hᵀ w (Hᵀ *ᵥ w), Matrix.transpose_transpose,
            Matrix.mulVec_mulVec, hHHt, Matrix.one_mulVec]
        have hwSw : w ⬝ᵥ (SigmaPop⁻¹ *ᵥ w) = ∑ r : Fin m, lam r * (u r) ^ 2 := by
          rw [hspec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          change w ⬝ᵥ (H *ᵥ (Matrix.diagonal lam *ᵥ u)) = _
          rw [dotProduct_comm, mulVec_dotProduct_eq_transpose]
          change (Matrix.diagonal lam *ᵥ u) ⬝ᵥ u = _
          simp only [dotProduct, Matrix.mulVec_diagonal]
          exact Finset.sum_congr rfl fun r _ => by ring
        rw [hww, hwSw, dotProduct, Finset.mul_sum]
        refine Finset.sum_le_sum fun r _ => ?_
        have hsq : (u r) ^ 2 = u r * u r := sq (u r)
        rw [← hsq]
        exact mul_le_mul_of_nonneg_right (hc_le r) (sq_nonneg _)
      let d := ∑ j : Fin m, k j
      have hXX_int : ∀ p q : Fin d,
          Integrable (fun ω => ((sysDesignMat (X 0 ω))ᵀ * sysDesignMat (X 0 ω)) p q) P := by
        intro p q
        simp only [Matrix.mul_apply, Matrix.transpose_apply, sysDesignMat,
          Matrix.submatrix_apply, id_eq, sysDesignRow, Matrix.of_apply]
        refine integrable_finsetSum Finset.univ fun r _ => ?_
        by_cases h1 : ((sysIdxEquiv k).symm p).1 = r <;>
          by_cases h2 : ((sysIdxEquiv k).symm q).1 = r
        · simp only [h1, h2, ↓reduceIte]
          exact ((h.memLp_X _ _).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).integrable_mul
            ((h.memLp_X _ _).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4))
        · simp [h1, h2]
        · simp [h1, h2]
        · simp [h1, h2]
      have hXSX_int : ∀ p q : Fin d,
          Integrable (fun ω =>
            ((sysDesignMat (X 0 ω))ᵀ * SigmaPop⁻¹ * sysDesignMat (X 0 ω)) p q) P := by
        intro p q
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, sysDesignMat,
          Matrix.submatrix_apply, id_eq, sysDesignRow, Matrix.of_apply]
        refine integrable_finsetSum Finset.univ fun s _ =>
          integrable_finsetSum Finset.univ fun r _ => ?_
        by_cases h1 : ((sysIdxEquiv k).symm p).1 = r <;>
          by_cases h2 : ((sysIdxEquiv k).symm q).1 = s
        · simp only [h1, h2, ↓reduceIte]
          exact ((((h.memLp_X ((sysIdxEquiv k).symm p).1 ((sysIdxEquiv k).symm p).2).mono_exponent
              (by norm_num : (2 : ℝ≥0∞) ≤ 4)).integrable_mul
            ((h.memLp_X ((sysIdxEquiv k).symm q).1 ((sysIdxEquiv k).symm q).2).mono_exponent
              (by norm_num : (2 : ℝ≥0∞) ≤ 4))).const_mul
            (SigmaPop⁻¹ r s)).congr (ae_of_all P fun ω => by dsimp only [Pi.mul_apply]; ring)
        · simp [h1, h2]
        · simp [h1, h2]
        · simp [h1, h2]
      have hint_Q : v ⬝ᵥ (Q *ᵥ v) =
          ∫ ω, v ⬝ᵥ (((sysDesignMat (X 0 ω))ᵀ * sysDesignMat (X 0 ω)) *ᵥ v) ∂P := by
        simp only [Q, matExpect, dotProduct, Matrix.mulVec, Matrix.of_apply]
        calc ∑ p, v p * ∑ q, (∫ ω, ((sysDesignMat (X 0 ω))ᵀ * sysDesignMat (X 0 ω)) p q ∂P) * v q
          _ = ∑ p, ∑ q, ∫ ω, v p * (((sysDesignMat (X 0 ω))ᵀ * sysDesignMat (X 0 ω)) p q * v q) ∂P := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [← integral_mul_const, ← integral_const_mul]
          _ = ∑ p, ∫ ω, ∑ q, v p * (((sysDesignMat (X 0 ω))ᵀ * sysDesignMat (X 0 ω)) p q * v q) ∂P :=
            Finset.sum_congr rfl fun p _ => (integral_finsetSum Finset.univ fun q _ =>
              ((hXX_int p q).mul_const _).const_mul _).symm
          _ = ∫ ω, ∑ p, ∑ q, v p * (((sysDesignMat (X 0 ω))ᵀ * sysDesignMat (X 0 ω)) p q * v q) ∂P :=
            (integral_finsetSum Finset.univ fun p _ =>
              integrable_finsetSum Finset.univ fun q _ =>
                ((hXX_int p q).mul_const _).const_mul _).symm
          _ = _ := integral_congr_ae (ae_of_all P fun ω =>
            Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm)
      have hint_M : v ⬝ᵥ (M_Sigma *ᵥ v) =
          ∫ ω, v ⬝ᵥ (((sysDesignMat (X 0 ω))ᵀ * SigmaPop⁻¹ * sysDesignMat (X 0 ω)) *ᵥ v) ∂P := by
        simp only [M_Sigma, matExpect, dotProduct, Matrix.mulVec, Matrix.of_apply]
        calc ∑ p, v p * ∑ q,
              (∫ ω, ((sysDesignMat (X 0 ω))ᵀ * SigmaPop⁻¹ * sysDesignMat (X 0 ω)) p q ∂P) * v q
          _ = ∑ p, ∑ q, ∫ ω, v p *
              (((sysDesignMat (X 0 ω))ᵀ * SigmaPop⁻¹ * sysDesignMat (X 0 ω)) p q * v q) ∂P := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [← integral_mul_const, ← integral_const_mul]
          _ = ∑ p, ∫ ω, ∑ q, v p *
              (((sysDesignMat (X 0 ω))ᵀ * SigmaPop⁻¹ * sysDesignMat (X 0 ω)) p q * v q) ∂P :=
            Finset.sum_congr rfl fun p _ => (integral_finsetSum Finset.univ fun q _ =>
              ((hXSX_int p q).mul_const _).const_mul _).symm
          _ = ∫ ω, ∑ p, ∑ q, v p *
              (((sysDesignMat (X 0 ω))ᵀ * SigmaPop⁻¹ * sysDesignMat (X 0 ω)) p q * v q) ∂P :=
            (integral_finsetSum Finset.univ fun p _ =>
              integrable_finsetSum Finset.univ fun q _ =>
                ((hXSX_int p q).mul_const _).const_mul _).symm
          _ = _ := integral_congr_ae (ae_of_all P fun ω =>
            Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm)
      have hQpos : 0 < v ⬝ᵥ (Q *ᵥ v) := by simpa [star_trivial] using hQ_pd.dotProduct_mulVec_pos hv
      have hle_int : c_min * (v ⬝ᵥ (Q *ᵥ v)) ≤ v ⬝ᵥ (M_Sigma *ᵥ v) := by
        rw [hint_Q, ← integral_const_mul, hint_M]
        refine integral_mono ?_ ?_ hpt_quad
        · simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          exact integrable_finsetSum Finset.univ fun p _ =>
            integrable_finsetSum Finset.univ fun q _ =>
              (((hXX_int p q).mul_const (v q)).const_mul (v p)).const_mul c_min
        · simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          exact integrable_finsetSum Finset.univ fun p _ =>
            integrable_finsetSum Finset.univ fun q _ =>
              ((hXSX_int p q).mul_const (v q)).const_mul (v p)
      nlinarith [mul_pos hc_pos hQpos]

/-- ECON Theorem 11.6.
Consistency of the Scaled SUR Variance Estimator: under `SysAssumption7_2 P Y X β` and positive
definite `Σ = 𝔼[e e']`, `n • surVarHat Y X n = (n⁻¹ ∑_{i < n} X̄_i' Σ̂⁻¹ X̄_i)⁻¹ →p V_β^*`
where `V_β^* = (𝔼[X̄' Σ⁻¹ X̄])⁻¹` (correcting the printed `V_β` to `V_β^*`). -/
theorem theorem_11_6 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℕ} {k : Fin m → ℕ}
    {Y : ℕ → Ω → Fin m → ℝ} {X : ℕ → Ω → ∀ j : Fin m, Fin (k j) → ℝ}
    {β : ∀ j : Fin m, Fin (k j) → ℝ}
    (h : SysAssumption7_2 P Y X β)
    (hSig_pd : (matExpect P (fun ω =>
      Matrix.vecMulVec (fun j => Y 0 ω j - X 0 ω j ⬝ᵥ β j)
        (fun j => Y 0 ω j - X 0 ω j ⬝ᵥ β j))).PosDef) :
    let M_Sigma := matExpect P (fun ω =>
      (sysDesignMat (X 0 ω))ᵀ *
        (matExpect P (fun ω' =>
          Matrix.vecMulVec (fun j => Y 0 ω' j - X 0 ω' j ⬝ᵥ β j)
            (fun j => Y 0 ω' j - X 0 ω' j ⬝ᵥ β j)))⁻¹ *
        sysDesignMat (X 0 ω))
    M_Sigma.PosDef ∧
      TendstoInMeasure P
        (fun (n : ℕ) ω => (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
          (sysDesignMat (X i ω))ᵀ * (sysSigmaHat Y X n ω)⁻¹ * sysDesignMat (X i ω))
        atTop (fun _ => M_Sigma) ∧
      TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ) • surVarHat Y X n ω)
        atTop (fun _ => M_Sigma⁻¹) := by
  intro M_Sigma
  set SigmaPop := matExpect P (fun ω =>
    Matrix.vecMulVec (fun j => Y 0 ω j - X 0 ω j ⬝ᵥ β j)
      (fun j => Y 0 ω j - X 0 ω j ⬝ᵥ β j))
  have hM_pd : M_Sigma.PosDef := sur_weight_gram_posDef h hSig_pd
  have hSigma_inm := (theorem_11_3 h).1
  have hSigInv_inm : TendstoInMeasure P (fun n ω => (sysSigmaHat Y X n ω)⁻¹)
      atTop (fun _ => SigmaPop⁻¹) :=
    tendstoInMeasure_comp_continuousAt_const (h := Inv.inv)
      (Ch07.continuousAt_inv_of_posDef hSig_pd) hSigma_inm
  let d := ∑ j : Fin m, k j
  let Zpair : ℕ → Ω → (Fin m → ℝ) × (∀ j : Fin m, Fin (k j) → ℝ) := fun i ω => (Y i ω, X i ω)
  let xEnt : Fin m → Fin d → ((Fin m → ℝ) × (∀ j : Fin m, Fin (k j) → ℝ)) → ℝ :=
    fun r p z => sysDesignMat z.2 r p
  have hxEnt_meas : ∀ r p, Measurable (xEnt r p) := by
    intro r p
    simp only [xEnt, sysDesignMat, Matrix.submatrix_apply, id_eq, sysDesignRow, Matrix.of_apply]
    by_cases hp : ((sysIdxEquiv k).symm p).1 = r
    · simp only [hp, ↓reduceIte]
      exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_snd)
    · simp [hp]
  have hxEnt_L4 : ∀ r p, MemLp (fun ω => xEnt r p (Zpair 0 ω)) 4 P := by
    intro r p
    simp only [xEnt, Zpair, sysDesignMat, Matrix.submatrix_apply, id_eq, sysDesignRow, Matrix.of_apply]
    by_cases hp : ((sysIdxEquiv k).symm p).1 = r
    · simp only [hp, ↓reduceIte]; exact h.memLp_X _ _
    · simp only [hp, ↓reduceIte]; exact memLp_const 0
  let Mhat : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ := fun n ω =>
    (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
      (sysDesignMat (X i ω))ᵀ * (sysSigmaHat Y X n ω)⁻¹ * sysDesignMat (X i ω)
  have hMhat_inm : TendstoInMeasure P Mhat atTop (fun _ => M_Sigma) := by
    rw [Ch07.tendstoInMeasure_matrix_iff_entry]
    intro a b
    have cell : ∀ r s : Fin m, TendstoInMeasure P
        (fun (n : ℕ) ω => (sysSigmaHat Y X n ω)⁻¹ r s *
          ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, xEnt r a (Zpair i ω) * xEnt s b (Zpair i ω)))
        atTop (fun _ => SigmaPop⁻¹ r s * ∫ ω, xEnt r a (Zpair 0 ω) * xEnt s b (Zpair 0 ω) ∂P) := by
      intro r s
      have h1 := (Ch07.tendstoInMeasure_matrix_iff_entry.mp hSigInv_inm) r s
      have h2 := Hansen_PSE.Ch07.theorem_7_4
        (h.indep.comp _ (fun _ => (hxEnt_meas r a).mul (hxEnt_meas s b)))
        (fun i => (h.ident i).comp ((hxEnt_meas r a).mul (hxEnt_meas s b)))
        (((hxEnt_L4 r a).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).integrable_mul
          ((hxEnt_L4 s b).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)))
      exact tendstoInMeasure_mul_const h1 h2
    have hsum : TendstoInMeasure P
        (fun (n : ℕ) ω => ∑ s : Fin m, ∑ r : Fin m,
          (sysSigmaHat Y X n ω)⁻¹ r s *
            ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, xEnt r a (Zpair i ω) * xEnt s b (Zpair i ω)))
        atTop (fun _ => ∑ s : Fin m, ∑ r : Fin m,
          SigmaPop⁻¹ r s * ∫ ω, xEnt r a (Zpair 0 ω) * xEnt s b (Zpair 0 ω) ∂P) :=
      tendstoInMeasure_finset_sum_const Finset.univ fun s _ =>
        tendstoInMeasure_finset_sum_const Finset.univ fun r _ => cell r s
    have hM_ab : M_Sigma a b = ∑ s : Fin m, ∑ r : Fin m,
        SigmaPop⁻¹ r s * ∫ ω, xEnt r a (Zpair 0 ω) * xEnt s b (Zpair 0 ω) ∂P := by
      change (matExpect P (fun ω =>
        (sysDesignMat (X 0 ω))ᵀ * SigmaPop⁻¹ * sysDesignMat (X 0 ω))) a b = _
      simp only [matExpect, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Finset.sum_mul, xEnt, Zpair]
      have hint_sr : ∀ s r : Fin m,
          Integrable (fun ω => sysDesignMat (X 0 ω) r a * SigmaPop⁻¹ r s * sysDesignMat (X 0 ω) s b) P :=
        fun s r => ((((hxEnt_L4 r a).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).integrable_mul
          ((hxEnt_L4 s b).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4))).const_mul (SigmaPop⁻¹ r s)).congr
          (ae_of_all P fun ω => by dsimp [xEnt, Zpair]; ring)
      rw [integral_finsetSum Finset.univ fun s _ =>
        integrable_finsetSum Finset.univ fun r _ => hint_sr s r]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [integral_finsetSum Finset.univ fun r _ => hint_sr s r]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all P fun ω => by ring)
    rw [hM_ab]
    refine hsum.congr (fun n => Eventually.of_forall fun ω => ?_)
      (Eventually.of_forall fun _ => rfl)
    symm
    simp only [Mhat, Matrix.smul_apply, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.transpose_apply, smul_eq_mul, Finset.sum_mul, xEnt, Zpair]
    rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    exact Finset.sum_congr rfl fun i _ => by ring
  have hMinv_inm : TendstoInMeasure P (fun n ω => (Mhat n ω)⁻¹) atTop (fun _ => M_Sigma⁻¹) :=
    tendstoInMeasure_comp_continuousAt_const (h := Inv.inv)
      (Ch07.continuousAt_inv_of_posDef hM_pd) hMhat_inm
  refine ⟨hM_pd, hMhat_inm, ?_⟩
  refine tendstoInMeasure_eventually_eq hMinv_inm ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℕ)] with n hn_pos ω
  ext a b
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  dsimp [Mhat, surVarHat]
  rw [Ch07.matrix_smul_inv (inv_ne_zero hn0) _, inv_inv]
  rfl

private lemma theorem_11_4_score_and_cons {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℕ} {k : Fin m → ℕ}
    {Y : ℕ → Ω → Fin m → ℝ} {X : ℕ → Ω → ∀ j : Fin m, Fin (k j) → ℝ}
    {β : ∀ j : Fin m, Fin (k j) → ℝ}
    (h : SysAssumption7_2 P Y X β)
    (hX0_meas : Measurable (X 0))
    (hcross_orth : ∀ (j ℓ : Fin m) (a : Fin (k j)),
      ∫ ω, X 0 ω j a * (Y 0 ω ℓ - X 0 ω ℓ ⬝ᵥ β ℓ) ∂P = 0)
    {SigmaMat : Matrix (Fin m) (Fin m) ℝ} (hSig_pd : SigmaMat.PosDef)
    (hhomo : ∀ r s : Fin m,
      P[fun ω => (Y 0 ω r - X 0 ω r ⬝ᵥ β r) * (Y 0 ω s - X 0 ω s ⬝ᵥ β s) |
        MeasurableSpace.comap (X 0) inferInstance] =ᵐ[P] fun _ => SigmaMat r s) :
    let d := ∑ j : Fin m, k j
    let e : ℕ → Ω → Fin m → ℝ := fun i ω j => Y i ω j - X i ω j ⬝ᵥ β j
    let M_Sigma := matExpect P (fun ω => (sysDesignMat (X 0 ω))ᵀ * SigmaMat⁻¹ * sysDesignMat (X 0 ω))
    let Mhat : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ := fun n ω =>
      (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
        (sysDesignMat (X i ω))ᵀ * (sysSigmaHat Y X n ω)⁻¹ * sysDesignMat (X i ω)
    let S_sur : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun n ω =>
      WithLp.toLp 2 ((Real.sqrt (n : ℝ))⁻¹ •
        ∑ i ∈ Finset.range n, ((sysDesignMat (X i ω))ᵀ * (sysSigmaHat Y X n ω)⁻¹) *ᵥ e i ω)
    M_Sigma.PosDef ∧
      TendstoInMeasure P Mhat atTop (fun _ => M_Sigma) ∧
      TendstoInMeasure P (fun n ω => (Mhat n ω)⁻¹) atTop (fun _ => M_Sigma⁻¹) ∧
      TendstoInMeasure P (surEstimator Y X) atTop (fun _ => sysPackVec β) ∧
      TendstoInDistribution S_sur atTop id (fun _ => P) (multivariateGaussian 0 M_Sigma) := by
  intro d e M_Sigma Mhat S_sur
  have hSig_eq : matExpect P (fun ω => Matrix.vecMulVec (e 0 ω) (e 0 ω)) = SigmaMat := by
    ext r s
    simp only [matExpect, Matrix.of_apply, Matrix.vecMulVec_apply]
    have hmX_le : MeasurableSpace.comap (X 0) inferInstance ≤ ‹MeasurableSpace Ω› :=
      hX0_meas.comap_le
    rw [← integral_condExp hmX_le, integral_congr_ae (hhomo r s), integral_const,
      probReal_univ, one_smul]
  have hSig_pop_pd : (matExpect P (fun ω => Matrix.vecMulVec (e 0 ω) (e 0 ω))).PosDef := by
    rwa [hSig_eq]
  obtain ⟨hM_pd_raw, hMhat_inm_raw, _⟩ := theorem_11_6 h hSig_pop_pd
  have hM_pd : M_Sigma.PosDef := by
    dsimp only [e] at hSig_eq
    rw [hSig_eq] at hM_pd_raw
    exact hM_pd_raw
  have hMhat_inm : TendstoInMeasure P Mhat atTop (fun _ => M_Sigma) := by
    dsimp only [e] at hSig_eq
    rw [hSig_eq] at hMhat_inm_raw
    exact hMhat_inm_raw
  have hMinv_inm : TendstoInMeasure P (fun n ω => (Mhat n ω)⁻¹) atTop (fun _ => M_Sigma⁻¹) :=
    tendstoInMeasure_comp_continuousAt_const (h := Inv.inv)
      (Ch07.continuousAt_inv_of_posDef hM_pd) hMhat_inm
  have hSigma_inm : TendstoInMeasure P (sysSigmaHat Y X) atTop (fun _ => SigmaMat) := by
    rw [← hSig_eq]; exact (theorem_11_3 h).1
  have hSigInv_inm : TendstoInMeasure P (fun n ω => (sysSigmaHat Y X n ω)⁻¹)
      atTop (fun _ => SigmaMat⁻¹) :=
    tendstoInMeasure_comp_continuousAt_const (h := Inv.inv)
      (Ch07.continuousAt_inv_of_posDef hSig_pd) hSigma_inm
  let Zpair : ℕ → Ω → (Fin m → ℝ) × (∀ j : Fin m, Fin (k j) → ℝ) := fun i ω => (Y i ω, X i ω)
  let glsScoreMap : ((Fin m → ℝ) × (∀ j : Fin m, Fin (k j) → ℝ)) → EuclideanSpace ℝ (Fin d) :=
    fun z => WithLp.toLp 2 (((sysDesignMat z.2)ᵀ * SigmaMat⁻¹) *ᵥ fun r => z.1 r - z.2 r ⬝ᵥ β r)
  have hgls_apply : ∀ z : (Fin m → ℝ) × (∀ j : Fin m, Fin (k j) → ℝ), ∀ p : Fin d,
      glsScoreMap z p =
        ∑ ℓ : Fin m, SigmaMat⁻¹ ((sysIdxEquiv k).symm p).1 ℓ *
          (z.2 ((sysIdxEquiv k).symm p).1 ((sysIdxEquiv k).symm p).2 *
            (z.1 ℓ - z.2 ℓ ⬝ᵥ β ℓ)) := by
    intro z p
    dsimp [glsScoreMap]
    rw [← Matrix.mulVec_mulVec, sysDesignMat_transpose_mulVec_apply]
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun ℓ _ => by ring
  have hgls_meas : Measurable glsScoreMap := by
    refine (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun p => ?_)
    have heq : (fun z => glsScoreMap z p) = fun z =>
        ∑ ℓ : Fin m, SigmaMat⁻¹ ((sysIdxEquiv k).symm p).1 ℓ *
          (z.2 ((sysIdxEquiv k).symm p).1 ((sysIdxEquiv k).symm p).2 *
            (z.1 ℓ - ∑ a, z.2 ℓ a * β ℓ a)) := by
      ext z; exact hgls_apply z p
    rw [heq]
    refine Finset.measurable_sum Finset.univ fun ℓ _ => Measurable.const_mul ?_ _
    refine (measurable_dep_proj measurable_snd ((sysIdxEquiv k).symm p).1
      ((sysIdxEquiv k).symm p).2).mul ?_
    refine ((measurable_pi_apply ℓ).comp measurable_fst).sub ?_
    exact Finset.measurable_sum Finset.univ fun a _ =>
      (measurable_dep_proj measurable_snd ℓ a).mul_const _
  let U_gls : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun i ω => glsScoreMap (Zpair i ω)
  have hU_indep : iIndepFun U_gls P := h.indep.comp _ (fun _ => hgls_meas)
  have hU_ident : ∀ i, IdentDistrib (U_gls i) (U_gls 0) P P := fun i => (h.ident i).comp hgls_meas
  have hU_L2 : MemLp (U_gls 0) 2 P := by
    refine memLp_toLp_of_coord fun p => ?_
    have heq : (fun ω => (((sysDesignMat (X 0 ω))ᵀ * SigmaMat⁻¹) *ᵥ
        fun r => Y 0 ω r - X 0 ω r ⬝ᵥ β r) p) = fun ω =>
        ∑ ℓ : Fin m, SigmaMat⁻¹ ((sysIdxEquiv k).symm p).1 ℓ *
          (X 0 ω ((sysIdxEquiv k).symm p).1 ((sysIdxEquiv k).symm p).2 * e 0 ω ℓ) := by
      ext ω; exact hgls_apply (Zpair 0 ω) p
    rw [heq]
    exact memLp_finsetSum Finset.univ fun ℓ _ =>
      (memLp_four_mul_memLp_four_memLp_two (h.memLp_X _ _) (sysAssumption_memLp_e h ℓ)).const_mul _
  have hU_mean0 : ∀ p : Fin d, ∫ ω, U_gls 0 ω p ∂P = 0 := by
    intro p
    have heq : (fun ω => U_gls 0 ω p) = fun ω =>
        ∑ ℓ : Fin m, SigmaMat⁻¹ ((sysIdxEquiv k).symm p).1 ℓ *
          (X 0 ω ((sysIdxEquiv k).symm p).1 ((sysIdxEquiv k).symm p).2 * e 0 ω ℓ) := by
      ext ω; exact hgls_apply (Zpair 0 ω) p
    rw [heq, integral_finsetSum Finset.univ fun ℓ _ =>
      ((memLp_four_mul_memLp_four_memLp_two (h.memLp_X _ _)
        (sysAssumption_memLp_e h ℓ)).integrable one_le_two).const_mul _]
    refine Finset.sum_eq_zero fun ℓ _ => ?_
    rw [integral_const_mul, hcross_orth _ ℓ _, mul_zero]
  have hU_vec_mean0 : P[U_gls 0] = 0 := by
    ext p
    rw [PiLp.zero_apply]
    have hev : (∫ ω, U_gls 0 ω ∂P) p = ∫ ω, U_gls 0 ω p ∂P :=
      ((EuclideanSpace.proj p).integral_comp_comm (hU_L2.integrable one_le_two)).symm
    rw [hev, hU_mean0 p]
  have hcovU_eq : covMatrix (U_gls 0) P = M_Sigma := by
    have hSsym : (SigmaMat⁻¹)ᵀ = SigmaMat⁻¹ := by
      simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hSig_pd.inv.isHermitian
    have hdSig : IsUnit SigmaMat.det := (Matrix.isUnit_iff_isUnit_det _).mp hSig_pd.isUnit
    let xbarTilde : (∀ j : Fin m, Fin (k j) → ℝ) → Matrix (Fin m) (Fin d) ℝ :=
      fun x => SigmaMat⁻¹ * sysDesignMat x
    have hxt_meas : Measurable xbarTilde := by
      refine Measurable.of_eval fun r => Measurable.of_eval fun p => ?_
      simp only [xbarTilde, Matrix.mul_apply, sysDesignMat, Matrix.submatrix_apply, id_eq,
        sysDesignRow, Matrix.of_apply]
      refine Finset.measurable_sum Finset.univ fun s _ => Measurable.const_mul ?_ _
      by_cases hp : ((sysIdxEquiv k).symm p).1 = s
      · simp only [hp, ↓reduceIte]
        exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_id)
      · simp [hp]
    have hxt_L4 : ∀ r p, MemLp (fun ω => xbarTilde (X 0 ω) r p) 4 P := by
      intro r p
      simp only [xbarTilde, Matrix.mul_apply, sysDesignMat, Matrix.submatrix_apply, id_eq,
        sysDesignRow, Matrix.of_apply]
      refine memLp_finsetSum Finset.univ fun s _ => ?_
      by_cases hp : ((sysIdxEquiv k).symm p).1 = s
      · simp only [hp, ↓reduceIte]; exact (h.memLp_X _ _).const_mul _
      · simp only [hp, ↓reduceIte, mul_zero]; exact memLp_const 0
    have h115 := result_11_5_simplifications_asymptotic_score_covariance hX0_meas xbarTilde hxt_meas
      (e := e 0)
      (fun r s => ((sysAssumption_memLp_e h r).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).integrable_mul
        ((sysAssumption_memLp_e h s).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)))
      (fun p q r s => (integrable_triple_of_memLp_four (hxt_L4 r p) (hxt_L4 s q)
        (sysAssumption_memLp_e h r) (sysAssumption_memLp_e h s)).congr
        (ae_of_all P fun ω => by ring))
    have hhomo_sim := h115.2.1 SigmaMat hhomo fun p q r s =>
      ((hxt_L4 r p).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).integrable_mul
        ((hxt_L4 s q).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4))
    have hmat_sim : ∀ ω : Ω,
        (xbarTilde (X 0 ω))ᵀ * SigmaMat * xbarTilde (X 0 ω) =
          (sysDesignMat (X 0 ω))ᵀ * SigmaMat⁻¹ * sysDesignMat (X 0 ω) := by
      intro ω
      dsimp [xbarTilde]
      rw [Matrix.transpose_mul, hSsym]
      calc (sysDesignMat (X 0 ω))ᵀ * SigmaMat⁻¹ * SigmaMat * (SigmaMat⁻¹ * sysDesignMat (X 0 ω))
        _ = (sysDesignMat (X 0 ω))ᵀ * (SigmaMat⁻¹ * SigmaMat) * SigmaMat⁻¹ * sysDesignMat (X 0 ω) := by
          simp only [Matrix.mul_assoc]
        _ = (sysDesignMat (X 0 ω))ᵀ * SigmaMat⁻¹ * sysDesignMat (X 0 ω) := by
          rw [Matrix.nonsing_inv_mul _ hdSig, Matrix.mul_one]
    rw [covMatrix_eq_integral_outer]
    have hout : (Matrix.of fun p q : Fin d =>
        ∫ ω, (U_gls 0 ω p - ∫ ω', U_gls 0 ω' p ∂P) *
          (U_gls 0 ω q - ∫ ω', U_gls 0 ω' q ∂P) ∂P) =
        matExpect P (fun ω => (xbarTilde (X 0 ω))ᵀ * Matrix.vecMulVec (e 0 ω) (e 0 ω) *
          xbarTilde (X 0 ω)) := by
      ext p q
      simp only [Matrix.of_apply, hU_mean0 p, hU_mean0 q, sub_zero, matExpect]
      refine integral_congr_ae (ae_of_all P fun ω => ?_)
      change (U_gls 0 ω).ofLp p * (U_gls 0 ω).ofLp q =
        ((xbarTilde (X 0 ω))ᵀ * Matrix.vecMulVec (e 0 ω) (e 0 ω) * xbarTilde (X 0 ω)) p q
      have hp : (U_gls 0 ω).ofLp p = ((xbarTilde (X 0 ω))ᵀ *ᵥ e 0 ω) p := by
        dsimp [U_gls, glsScoreMap, Zpair, xbarTilde, e]
        rw [Matrix.transpose_mul, hSsym]
      have hq : (U_gls 0 ω).ofLp q = ((xbarTilde (X 0 ω))ᵀ *ᵥ e 0 ω) q := by
        dsimp [U_gls, glsScoreMap, Zpair, xbarTilde, e]
        rw [Matrix.transpose_mul, hSsym]
      rw [hp, hq]
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.vecMulVec_apply, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
    rw [hout, hhomo_sim]
    ext p q
    simp only [M_Sigma, matExpect, Matrix.of_apply]
    exact integral_congr_ae (ae_of_all P fun ω => congr_fun (congr_fun (hmat_sim ω) p) q)
  let S_gls : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
    fun n ω => (Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, U_gls i ω
  have hS_diff_inm : TendstoInMeasure P (fun n ω => S_sur n ω - S_gls n ω)
      atTop (fun _ => 0) := by
    rw [tendstoInMeasure_euclideanSpace_iff_coord]
    intro p
    set jp := ((sysIdxEquiv k).symm p).1
    set ap := ((sysIdxEquiv k).symm p).2
    have hterm_zero : ∀ ℓ : Fin m, TendstoInMeasure P
        (fun n ω => ((sysSigmaHat Y X n ω)⁻¹ jp ℓ - SigmaMat⁻¹ jp ℓ) *
          ((Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, X i ω jp ap * e i ω ℓ))
        atTop (fun _ => 0) := by
      intro ℓ
      have hc0 : TendstoInMeasure P
          (fun n ω => (sysSigmaHat Y X n ω)⁻¹ jp ℓ - SigmaMat⁻¹ jp ℓ) atTop (fun _ => 0) := by
        have h1 := (Ch07.tendstoInMeasure_matrix_iff_entry.mp hSigInv_inm) jp ℓ
        simpa using tendstoInMeasure_sub_const h1
          (tendstoInMeasure_const_fn (P := P) (SigmaMat⁻¹ jp ℓ))
      let crossFn : ((Fin m → ℝ) × (∀ j : Fin m, Fin (k j) → ℝ)) → ℝ :=
        fun z => z.2 jp ap * (z.1 ℓ - z.2 ℓ ⬝ᵥ β ℓ)
      have hcm : Measurable crossFn := by
        refine (measurable_dep_proj measurable_snd jp ap).mul ?_
        refine ((measurable_pi_apply ℓ).comp measurable_fst).sub ?_
        exact Finset.measurable_sum Finset.univ fun a _ =>
          (measurable_dep_proj measurable_snd ℓ a).mul_const _
      exact tendstoInMeasure_zero_mul_iid_L2_sum hc0
        (h.indep.comp _ (fun _ => hcm))
        (fun i => (h.ident i).comp hcm)
        (memLp_four_mul_memLp_four_memLp_two (h.memLp_X jp ap) (sysAssumption_memLp_e h ℓ))
        (hcross_orth jp ℓ ap)
    have hsum_zero : TendstoInMeasure P
        (fun (n : ℕ) ω => ∑ ℓ : Fin m, ((sysSigmaHat Y X n ω)⁻¹ jp ℓ - SigmaMat⁻¹ jp ℓ) *
          ((Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, X i ω jp ap * e i ω ℓ))
        atTop (fun _ => 0) := by
      simpa using tendstoInMeasure_finset_sum_const Finset.univ fun ℓ _ => hterm_zero ℓ
    refine hsum_zero.congr (fun n => Eventually.of_forall fun ω => ?_)
      (Eventually.of_forall fun _ => rfl)
    have hsum_coord : (∑ i ∈ Finset.range n, U_gls i ω).ofLp p =
        ∑ i ∈ Finset.range n, U_gls i ω p := map_sum (EuclideanSpace.proj p) _ _
    simp only [S_sur, S_gls, PiLp.sub_apply, PiLp.smul_apply, hsum_coord, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    have hsur_i : ∀ i : ℕ,
        (((sysDesignMat (X i ω))ᵀ * (sysSigmaHat Y X n ω)⁻¹) *ᵥ e i ω) p =
          ∑ ℓ : Fin m, (sysSigmaHat Y X n ω)⁻¹ jp ℓ * (X i ω jp ap * e i ω ℓ) := by
      intro i
      rw [← Matrix.mulVec_mulVec, sysDesignMat_transpose_mulVec_apply]
      simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
      exact Finset.sum_congr rfl fun ℓ _ => by ring
    have hgls_i : ∀ i : ℕ, U_gls i ω p =
        ∑ ℓ : Fin m, SigmaMat⁻¹ jp ℓ * (X i ω jp ap * e i ω ℓ) :=
      fun i => hgls_apply (Zpair i ω) p
    simp_rw [hsur_i, hgls_i]
    rw [Finset.sum_comm (s := Finset.range n), Finset.sum_comm (s := Finset.range n),
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.sum_congr rfl fun ℓ _ => ?_).symm
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    ring
  let surXe : ℕ → Ω → Fin d → ℝ := fun n ω =>
    (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
      ((sysDesignMat (X i ω))ᵀ * (sysSigmaHat Y X n ω)⁻¹) *ᵥ e i ω
  have hsurXe_inm : ∀ p : Fin d,
      TendstoInMeasure P (fun n ω => surXe n ω p) atTop (fun _ => 0) := by
    intro p
    have h1 : TendstoInMeasure P
        (fun (n : ℕ) ω => (Real.sqrt (n : ℝ))⁻¹ * (S_sur n ω p - S_gls n ω p)) atTop (fun _ => 0) := by
      have hc_sqrt : TendstoInMeasure P (fun (n : ℕ) (_ : Ω) => (Real.sqrt (n : ℝ))⁻¹)
          atTop (fun _ => (0 : ℝ)) := by
        rw [tendstoInMeasure_iff_norm]
        intro ε hε
        have ht : Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹) atTop (nhds 0) := by
          exact Filter.Tendsto.inv_tendsto_atTop
            (by
              rw [Filter.tendsto_atTop_atTop]
              intro b
              refine ⟨Nat.ceil (max b 0 ^ 2), fun n hn => ?_⟩
              have hb : max b 0 ^ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
              calc b ≤ max b 0 := le_max_left _ _
                _ = Real.sqrt (max b 0 ^ 2) := (Real.sqrt_sq (le_max_right _ _)).symm
                _ ≤ Real.sqrt n := Real.sqrt_le_sqrt hb)
        have hev := (Metric.tendsto_nhds.mp ht) ε hε
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev] with n hn
        have hemp : {ω : Ω | ε ≤ ‖(Real.sqrt (n : ℝ))⁻¹ - 0‖} = ∅ := by
          ext ω
          simp only [Set.mem_empty_iff_false, iff_false]
          change ¬ (ε ≤ ‖(Real.sqrt (n : ℝ))⁻¹ - 0‖)
          rw [not_le]
          simpa [Real.dist_eq] using hn
        rw [hemp, measure_empty]
      exact tendstoInMeasure_zero_mul_wlln hc_sqrt
        ((tendstoInMeasure_euclideanSpace_iff_coord.mp hS_diff_inm) p)
    let up : EuclideanSpace ℝ (Fin d) → ℝ := fun v => v p
    have hup_meas : Measurable up := (EuclideanSpace.proj p).continuous.measurable
    have h2 := Hansen_PSE.Ch07.theorem_7_4
      (hU_indep.comp _ (fun _ => hup_meas))
      (fun i => (hU_ident i).comp hup_meas)
      ((hU_L2.eval_piLp p).integrable one_le_two)
    have hm0 : (∫ x, (up ∘ U_gls 0) x ∂P) = 0 := hU_mean0 p
    rw [hm0] at h2
    have hcomb := tendstoInMeasure_add_const h1 h2
    rw [zero_add] at hcomb
    refine tendstoInMeasure_eventually_eq hcomb ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with n _ ω
    have hsq_inv : (Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (n : ℝ))⁻¹ = (n : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n)]
    have hsum_coord : (∑ i ∈ Finset.range n, U_gls i ω).ofLp p =
        ∑ i ∈ Finset.range n, U_gls i ω p := map_sum (EuclideanSpace.proj p) _ _
    simp only [S_sur, S_gls, surXe, up, Function.comp_apply, PiLp.smul_apply, hsum_coord,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_sub, ← mul_assoc, ← mul_assoc, hsq_inv]
    ring
  have hdetM_inm : TendstoInMeasure P (fun n ω => (Mhat n ω).det) atTop (fun _ => M_Sigma.det) :=
    tendstoInMeasure_comp_continuousAt_const (h := Matrix.det)
      continuous_id.matrix_det.continuousAt hMhat_inm
  have hMdet_pos : 0 < M_Sigma.det := hM_pd.det_pos
  have hsur_decomp : ∀ {n : ℕ}, 0 < n → ∀ {ω : Ω}, IsUnit (Mhat n ω).det →
      surEstimator Y X n ω = sysPackVec β + WithLp.toLp 2 ((Mhat n ω)⁻¹ *ᵥ surXe n ω) := by
    intro n _ ω hdet_u
    have hY_split : ∀ i : ℕ, Y i ω = sysDesignMat (X i ω) *ᵥ (sysPackVec β).ofLp + e i ω := by
      intro i; ext j
      rw [Pi.add_apply, sysDesignMat_mulVec_pack]; dsimp [e]; ring
    have hrhs : ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
        ((sysDesignMat (X i ω))ᵀ * (sysSigmaHat Y X n ω)⁻¹) *ᵥ Y i ω) =
        Mhat n ω *ᵥ (sysPackVec β).ofLp + surXe n ω := by
      ext p
      simp only [hY_split, Matrix.mulVec_add, Finset.sum_add_distrib, smul_add,
        Mhat, surXe, Matrix.smul_mulVec, Matrix.sum_mulVec, Matrix.mulVec_mulVec]
    ext p
    simp only [surEstimator, PiLp.add_apply]
    change ((Mhat n ω)⁻¹ *ᵥ ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
        ((sysDesignMat (X i ω))ᵀ * (sysSigmaHat Y X n ω)⁻¹) *ᵥ Y i ω)) p = _
    rw [hrhs, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hdet_u, Matrix.one_mulVec, Pi.add_apply]
  have hsur_inm : TendstoInMeasure P (surEstimator Y X) atTop (fun _ => sysPackVec β) := by
    let approx : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
      fun n ω => sysPackVec β + WithLp.toLp 2 ((Mhat n ω)⁻¹ *ᵥ surXe n ω)
    have happrox_inm : TendstoInMeasure P approx atTop (fun _ => sysPackVec β) := by
      rw [tendstoInMeasure_euclideanSpace_iff_coord]
      intro p
      have hterm : ∀ q : Fin d,
          TendstoInMeasure P (fun n ω => surXe n ω q * (Mhat n ω)⁻¹ p q) atTop (fun _ => 0) :=
        fun q => tendstoInMeasure_zero_mul_wlln (hsurXe_inm q)
          ((Ch07.tendstoInMeasure_matrix_iff_entry.mp hMinv_inm) p q)
      have hsum : TendstoInMeasure P
          (fun n ω => ∑ q : Fin d, (Mhat n ω)⁻¹ p q * surXe n ω q)
          atTop (fun _ => ∑ _q : Fin d, (0 : ℝ)) :=
        tendstoInMeasure_finset_sum_const Finset.univ fun q _ => by
          simpa [mul_comm] using hterm q
      have hsum0 : TendstoInMeasure P
          (fun n ω => ∑ q : Fin d, (Mhat n ω)⁻¹ p q * surXe n ω q)
          atTop (fun _ => (0 : ℝ)) := by simpa using hsum
      have hadd := tendstoInMeasure_add_const
        (tendstoInMeasure_const_fn (P := P) ((sysPackVec β) p)) hsum0
      simpa [approx, Matrix.mulVec, dotProduct] using hadd
    have hrem : TendstoInMeasure P (fun n ω => surEstimator Y X n ω - approx n ω)
        atTop (fun _ => 0) := by
      rw [tendstoInMeasure_iff_norm]
      intro ε hε
      have hbad := (tendstoInMeasure_iff_norm.mp hdetM_inm) (M_Sigma.det / 2) (half_pos hMdet_pos)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbad
        (Eventually.of_forall fun _ => zero_le) ?_
      filter_upwards [Filter.eventually_gt_atTop 0] with n hn_pos
      refine measure_mono fun ω hω => ?_
      by_contra hlt
      have hclose : |(Mhat n ω).det - M_Sigma.det| < M_Sigma.det / 2 := by
        simpa [Real.norm_eq_abs] using not_le.mp hlt
      have hdpos : 0 < (Mhat n ω).det := by linarith [(abs_lt.mp hclose).1]
      have heq := hsur_decomp hn_pos (Ne.isUnit hdpos.ne')
      simp [approx, heq, hε.not_ge] at hω
    have htot := tendstoInMeasure_add_const happrox_inm hrem
    refine htot.congr (fun n => Eventually.of_forall fun ω => ?_)
      (Eventually.of_forall fun _ => by simp)
    simp [approx]
  let P_gls : Measure (EuclideanSpace ℝ (Fin d)) := multivariateGaussian 0 M_Sigma
  have hW_law' : HasLaw (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (multivariateGaussian 0 (covMatrix (U_gls 0) P)) P_gls := by
    rw [hcovU_eq]; exact ⟨aemeasurable_id, Measure.map_id⟩
  have hSgls_clt : TendstoInDistribution S_gls atTop id (fun _ => P) P_gls := by
    have hclt := Hansen_PSE.Ch08.theorem_8_5 hU_indep hU_ident hU_L2 hW_law'
    refine hclt.congr (fun n => Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun _ => rfl)
    simp [S_gls, hU_vec_mean0]
  have hZ_aem : ∀ i, AEMeasurable (Zpair i) P := fun i => (h.ident i).aemeasurable_fst
  have hols_aem : ∀ n, AEMeasurable (sysOLSEstimator Y X n) P := by
    obtain ⟨_, _, _, hclt_ols⟩ := theorem_11_1 h
    let V0 := (matExpect P (fun ω => (sysDesignMat (X 0 ω))ᵀ * sysDesignMat (X 0 ω)))⁻¹ *
      matExpect P (fun ω => (sysDesignMat (X 0 ω))ᵀ *
        Matrix.vecMulVec (e 0 ω) (e 0 ω) * sysDesignMat (X 0 ω)) *
      (matExpect P (fun ω => (sysDesignMat (X 0 ω))ᵀ * sysDesignMat (X 0 ω)))⁻¹
    let PV0 : Measure (EuclideanSpace ℝ (Fin d)) := multivariateGaussian 0 V0
    have hid0 : HasLaw (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) PV0 PV0 :=
      ⟨aemeasurable_id, Measure.map_id⟩
    have hc := hclt_ols hid0
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have h0 : sysOLSEstimator Y X 0 = fun _ => 0 := by ext; simp [sysOLSEstimator]
      rw [h0]; exact aemeasurable_const
    · have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)).ne'
      let unscale : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
        fun v => (Real.sqrt (n : ℝ))⁻¹ • v + sysPackVec β
      have hunscale_meas : Measurable unscale :=
        (measurable_id.const_smul (Real.sqrt (n : ℝ))⁻¹).add_const (sysPackVec β)
      have hrec : sysOLSEstimator Y X n =
          fun ω => unscale (Real.sqrt (n : ℝ) • (sysOLSEstimator Y X n ω - sysPackVec β)) := by
        funext ω; dsimp [unscale]
        rw [smul_smul, inv_mul_cancel₀ hsn, one_smul, sub_add_cancel]
      rw [hrec]
      exact hunscale_meas.comp_aemeasurable (hc.forall_aemeasurable n)
  have hSig_aem : ∀ n (r s : Fin m), AEMeasurable (fun ω => sysSigmaHat Y X n ω r s) P := by
    intro n r s
    have hehat_aem : ∀ i (j : Fin m), AEMeasurable (fun ω => sysOLSResidual Y X n i ω j) P := by
      intro i j
      have hy_aem : AEMeasurable (fun ω => Y i ω j) P :=
        ((measurable_pi_apply j).comp measurable_fst).comp_aemeasurable (hZ_aem i)
      have hx_aem : ∀ p : Fin d, AEMeasurable (fun ω => sysDesignMat (X i ω) j p) P := by
        intro p
        simp only [sysDesignMat, Matrix.submatrix_apply, id_eq, sysDesignRow, Matrix.of_apply]
        by_cases hp : ((sysIdxEquiv k).symm p).1 = j
        · simp only [hp, ↓reduceIte]
          exact (measurable_dep_proj measurable_snd ((sysIdxEquiv k).symm p).1
            ((sysIdxEquiv k).symm p).2).comp_aemeasurable (hZ_aem i)
        · simp only [hp, ↓reduceIte]; exact aemeasurable_const
      have hlin_aem : AEMeasurable (fun ω => (sysDesignMat (X i ω) *ᵥ (sysOLSEstimator Y X n ω).ofLp) j) P := by
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.aemeasurable_fun_sum Finset.univ fun p _ =>
          (hx_aem p).mul (((EuclideanSpace.proj p).continuous.measurable).comp_aemeasurable (hols_aem n))
      exact hy_aem.sub hlin_aem
    simp only [sysSigmaHat, Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    exact (Finset.aemeasurable_fun_sum (Finset.range n) fun i _ =>
      (hehat_aem i r).mul (hehat_aem i s)).const_mul _
  have hSigInv_aem : ∀ n (r s : Fin m), AEMeasurable (fun ω => (sysSigmaHat Y X n ω)⁻¹ r s) P := by
    intro n r s
    let sigMat_aem : AEMeasurable (sysSigmaHat Y X n) P :=
      AEMeasurable.of_eval fun r' => AEMeasurable.of_eval fun s' => hSig_aem n r' s'
    have hinv_meas : Measurable (fun M : Matrix (Fin m) (Fin m) ℝ => M⁻¹ r s) := by
      have heq : (fun M : Matrix (Fin m) (Fin m) ℝ => M⁻¹ r s) =
          fun M => (M.det)⁻¹ * M.adjugate r s := by
        ext M; simp [Matrix.inv_def, Ring.inverse_eq_inv]
      rw [heq]
      exact continuous_id.matrix_det.measurable.inv.mul
        (((continuous_apply s).comp ((continuous_apply r).comp
          continuous_id.matrix_adjugate)).measurable)
    exact hinv_meas.comp_aemeasurable sigMat_aem
  have hSsur_aem : ∀ n, AEMeasurable (S_sur n) P := by
    intro n
    refine (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable (AEMeasurable.of_eval fun p => ?_)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine (Finset.aemeasurable_fun_sum (Finset.range n) fun i _ => ?_).const_mul _
    have heq : (fun ω => (((sysDesignMat (X i ω))ᵀ * (sysSigmaHat Y X n ω)⁻¹) *ᵥ e i ω) p) =
        fun ω => ∑ ℓ : Fin m, (sysSigmaHat Y X n ω)⁻¹ ((sysIdxEquiv k).symm p).1 ℓ *
          (X i ω ((sysIdxEquiv k).symm p).1 ((sysIdxEquiv k).symm p).2 * e i ω ℓ) := by
      ext ω
      rw [← Matrix.mulVec_mulVec, sysDesignMat_transpose_mulVec_apply]
      simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
      exact Finset.sum_congr rfl fun ℓ _ => by ring
    rw [heq]
    refine Finset.aemeasurable_fun_sum Finset.univ fun ℓ _ => (hSigInv_aem n _ ℓ).mul ?_
    have hxa : AEMeasurable (fun ω => X i ω ((sysIdxEquiv k).symm p).1 ((sysIdxEquiv k).symm p).2) P :=
      (measurable_dep_proj measurable_snd ((sysIdxEquiv k).symm p).1
        ((sysIdxEquiv k).symm p).2).comp_aemeasurable (hZ_aem i)
    have hel : AEMeasurable (fun ω => e i ω ℓ) P := by
      dsimp [e]
      refine (((measurable_pi_apply ℓ).comp measurable_fst).comp_aemeasurable (hZ_aem i)).sub ?_
      exact Finset.aemeasurable_fun_sum Finset.univ fun a _ =>
        ((measurable_dep_proj measurable_snd ℓ a).comp_aemeasurable (hZ_aem i)).mul_const _
    exact hxa.mul hel
  have hSsur_clt : TendstoInDistribution S_sur atTop id (fun _ => P) P_gls := by
    have hsum := hSgls_clt.add_of_tendstoInMeasure_const hS_diff_inm
      (fun n => (hSsur_aem n).sub (hSgls_clt.forall_aemeasurable n))
    refine hsum.congr (fun n => Eventually.of_forall fun ω => ?_)
      (Eventually.of_forall fun _ => by simp)
    simp
  exact ⟨hM_pd, hMhat_inm, hMinv_inm, hsur_inm, hSsur_clt⟩

private lemma aemeasurable_matrix_inv_entry {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {q : ℕ} {M : Ω → Matrix (Fin q) (Fin q) ℝ}
    (hM : ∀ a b : Fin q, AEMeasurable (fun ω => M ω a b) P) (r s : Fin q) :
    AEMeasurable (fun ω => (M ω)⁻¹ r s) P := by
  let matToVec : Matrix (Fin q) (Fin q) ℝ → EuclideanSpace ℝ (Fin q × Fin q) :=
    fun A => WithLp.toLp 2 fun p => A p.1 p.2
  let vecToMat : EuclideanSpace ℝ (Fin q × Fin q) → Matrix (Fin q) (Fin q) ℝ :=
    fun v => Matrix.of fun a b => v (a, b)
  have hvecToMat_cont : Continuous vecToMat := by
    refine continuous_pi fun a => continuous_pi fun b => ?_
    simpa [vecToMat] using (PiLp.continuous_apply 2 (fun _ : Fin q × Fin q => ℝ) (a, b))
  have hM_vec_aem : AEMeasurable (fun ω => matToVec (M ω)) P :=
    (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable
      (AEMeasurable.of_eval fun p => hM p.1 p.2)
  let invEntry : EuclideanSpace ℝ (Fin q × Fin q) → ℝ := fun v => (vecToMat v)⁻¹ r s
  have hinv_meas : Measurable invEntry := by
    have heq : invEntry = fun v => ((vecToMat v).det)⁻¹ * (vecToMat v).adjugate r s := by
      ext v; simp [invEntry, Matrix.inv_def, Ring.inverse_eq_inv]
    rw [heq]
    exact hvecToMat_cont.matrix_det.measurable.inv.mul
      (((continuous_apply s).comp ((continuous_apply r).comp
        hvecToMat_cont.matrix_adjugate)).measurable)
  have hcomp : (fun ω => (M ω)⁻¹ r s) = fun ω => invEntry (matToVec (M ω)) := by
    ext ω
    have hv : vecToMat (matToVec (M ω)) = M ω := by ext a b; rfl
    simp [invEntry, hv]
  rw [hcomp]
  exact hinv_meas.comp_aemeasurable hM_vec_aem

private lemma slutsky_inv_mul_score_clt {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {d : ℕ} {M_Sigma : Matrix (Fin d) (Fin d) ℝ} (hM_pd : M_Sigma.PosDef)
    {Mhat : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hMhat_aem : ∀ n (a b : Fin d), AEMeasurable (fun ω => Mhat n ω a b) P)
    (hMhat_inm : TendstoInMeasure P Mhat atTop (fun _ => M_Sigma))
    (hMinv_inm : TendstoInMeasure P (fun n ω => (Mhat n ω)⁻¹) atTop (fun _ => M_Sigma⁻¹))
    {S : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hS_clt : TendstoInDistribution S atTop id (fun _ => P) (multivariateGaussian 0 M_Sigma))
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {θ₀ : EuclideanSpace ℝ (Fin d)}
    (hθ_aem : ∀ n, AEMeasurable (θ_hat n) P)
    (h_eq_on_unit : ∀ {n : ℕ}, 0 < n → ∀ {ω : Ω}, IsUnit (Mhat n ω).det →
      Real.sqrt (n : ℝ) • (θ_hat n ω - θ₀) = WithLp.toLp 2 ((Mhat n ω)⁻¹ *ᵥ (S n ω).ofLp))
    {Z : Ω' → EuclideanSpace ℝ (Fin d)}
    (hZ : HasLaw Z (multivariateGaussian 0 M_Sigma⁻¹) P') :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (θ_hat n ω - θ₀))
      atTop Z (fun _ => P) P' := by
  let P_gls : Measure (EuclideanSpace ℝ (Fin d)) := multivariateGaussian 0 M_Sigma
  have hdetM_inm : TendstoInMeasure P (fun n ω => (Mhat n ω).det) atTop (fun _ => M_Sigma.det) :=
    tendstoInMeasure_comp_continuousAt_const (h := Matrix.det)
      continuous_id.matrix_det.continuousAt hMhat_inm
  have hMdet_pos : 0 < M_Sigma.det := hM_pd.det_pos
  let matToVec : Matrix (Fin d) (Fin d) ℝ → EuclideanSpace ℝ (Fin d × Fin d) :=
    fun M => WithLp.toLp 2 fun p => M p.1 p.2
  have hMinv_vec_aem : ∀ n, AEMeasurable (fun ω => matToVec (Mhat n ω)⁻¹) P := fun n =>
    (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable
      (AEMeasurable.of_eval fun p => aemeasurable_matrix_inv_entry (hMhat_aem n) p.1 p.2)
  let action : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d × Fin d) →
      EuclideanSpace ℝ (Fin d) :=
    fun p => WithLp.toLp 2 ((Matrix.of fun a b => p.2 (a, b)) *ᵥ p.1.ofLp)
  have hact_cont : Continuous action := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp (continuous_pi fun a => ?_)
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    exact continuous_finsetSum Finset.univ fun b _ =>
      (((PiLp.continuous_apply 2 _ (a, b)).comp continuous_snd).mul
        ((PiLp.continuous_apply 2 _ b).comp continuous_fst))
  have hMinv_vec_inm : TendstoInMeasure P (fun n ω => matToVec (Mhat n ω)⁻¹) atTop
      (fun _ => matToVec M_Sigma⁻¹) := by
    rw [tendstoInMeasure_euclideanSpace_iff_coord]
    intro p
    exact (Ch07.tendstoInMeasure_matrix_iff_entry.mp hMinv_inm) p.1 p.2
  have hprod_clt : TendstoInDistribution
      (fun n ω => action (S n ω, matToVec (Mhat n ω)⁻¹))
      atTop (fun w => action (w, matToVec M_Sigma⁻¹)) (fun _ => P) P_gls :=
    hS_clt.continuous_comp_prodMk_of_tendstoInMeasure_const hact_cont hMinv_vec_inm hMinv_vec_aem
  let R_rem : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun n ω =>
    Real.sqrt (n : ℝ) • (θ_hat n ω - θ₀) - action (S n ω, matToVec (Mhat n ω)⁻¹)
  have hR_inm : TendstoInMeasure P R_rem atTop (fun _ => 0) := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have hbad := (tendstoInMeasure_iff_norm.mp hdetM_inm) (M_Sigma.det / 2) (half_pos hMdet_pos)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbad
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℕ)] with n hn_pos
    refine measure_mono fun ω hω => ?_
    by_contra hlt
    have hclose : |(Mhat n ω).det - M_Sigma.det| < M_Sigma.det / 2 := by
      simpa [Real.norm_eq_abs] using not_le.mp hlt
    have hdpos : 0 < (Mhat n ω).det := by linarith [(abs_lt.mp hclose).1]
    have heq := h_eq_on_unit hn_pos (Ne.isUnit hdpos.ne')
    have hact_eq : action (S n ω, matToVec (Mhat n ω)⁻¹) =
        WithLp.toLp 2 ((Mhat n ω)⁻¹ *ᵥ (S n ω).ofLp) := by
      ext p; simp [action, matToVec, Matrix.mulVec, dotProduct]
    have hR0 : R_rem n ω = 0 := by
      dsimp [R_rem]; rw [heq, hact_eq, sub_self]
    simp [hR0, hε.not_ge] at hω
  have hR_aem : ∀ n, AEMeasurable (R_rem n) P := fun n =>
    (((hθ_aem n).sub_const θ₀).const_smul (Real.sqrt (n : ℝ))).sub
      (hprod_clt.forall_aemeasurable n)
  have hsum_clt : TendstoInDistribution
      (fun (n : ℕ) ω => action (S n ω, matToVec (Mhat n ω)⁻¹) + R_rem n ω)
      atTop (fun w => action (w, matToVec M_Sigma⁻¹) + 0) (fun _ => P) P_gls :=
    hprod_clt.add_of_tendstoInMeasure_const hR_inm hR_aem
  have htarget_eq : (fun (n : ℕ) ω => action (S n ω, matToVec (Mhat n ω)⁻¹) + R_rem n ω) =
      fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (θ_hat n ω - θ₀) := by
    ext n ω p; simp [R_rem]
  rw [htarget_eq] at hsum_clt
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ProbabilityTheory.matrixToEuclideanCLMRect M_Sigma⁻¹
  have hlim_eq : (fun w : EuclideanSpace ℝ (Fin d) => action (w, matToVec M_Sigma⁻¹) + 0) = L := by
    ext w p
    simp only [action, matToVec, L, add_zero, ProbabilityTheory.ofLp_matrixToEuclideanCLMRect]
    rfl
  rw [hlim_eq] at hsum_clt
  have hMinv_symm : (M_Sigma⁻¹)ᵀ = M_Sigma⁻¹ := by
    have hs : M_Sigmaᵀ = M_Sigma := by
      simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hM_pd.isHermitian
    rw [Matrix.transpose_nonsing_inv, hs]
  have hdM : IsUnit M_Sigma.det := (Matrix.isUnit_iff_isUnit_det _).mp hM_pd.isUnit
  have hV_eq : M_Sigma⁻¹ * M_Sigma * (M_Sigma⁻¹)ᵀ = M_Sigma⁻¹ := by
    rw [hMinv_symm, Matrix.nonsing_inv_mul _ hdM, Matrix.one_mul]
  have hmap_law : P_gls.map L = P'.map Z := by
    dsimp [P_gls]
    rw [multivariateGaussian_map_clm L 0 hM_pd.posSemidef, map_zero,
      clmToMatrix_matrixToEuclideanCLMRect, hV_eq, hZ.map_eq]
  have : IsProbabilityMeasure (P_gls.map L) :=
    isProbabilityMeasure_map_of_aemeasurable hsum_clt.aemeasurable_limit
  have : IsProbabilityMeasure (P'.map Z) :=
    isProbabilityMeasure_map_of_aemeasurable hZ.aemeasurable
  refine ⟨hsum_clt.forall_aemeasurable, hZ.aemeasurable, ?_⟩
  have hpt : (⟨P_gls.map L, inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) =
      ⟨P'.map Z, inferInstance⟩ := Subtype.ext hmap_law
  rw [← hpt]
  exact hsum_clt.tendsto

/-- ECON Theorem 11.4.
Asymptotic Normality of Feasible Seemingly Unrelated Regression (SUR): under `SysAssumption7_2 P Y X β`,
Borel-measurable `X_0`, cross-equation orthogonality `𝔼[X_{0ja} e_{0ℓ}] = 0` for all `j, ℓ`,
conditional homoskedasticity `𝔼[e_0 e_0' | X_0] = Σ` (11.8) with `Σ > 0`,
(1) `β̂_sur →p β`.
(2) `√n (β̂_sur - β) →d N(0, V_β^*)` where `V_β^* = (𝔼[X̄' Σ⁻¹ X̄])⁻¹`. -/
theorem theorem_11_4 {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {m : ℕ} {k : Fin m → ℕ}
    {Y : ℕ → Ω → Fin m → ℝ} {X : ℕ → Ω → ∀ j : Fin m, Fin (k j) → ℝ}
    {β : ∀ j : Fin m, Fin (k j) → ℝ}
    (h : SysAssumption7_2 P Y X β)
    (hX0_meas : Measurable (X 0))
    (hcross_orth : ∀ (j ℓ : Fin m) (a : Fin (k j)),
      ∫ ω, X 0 ω j a * (Y 0 ω ℓ - X 0 ω ℓ ⬝ᵥ β ℓ) ∂P = 0)
    {SigmaMat : Matrix (Fin m) (Fin m) ℝ} (hSig_pd : SigmaMat.PosDef)
    (hhomo : ∀ r s : Fin m,
      P[fun ω => (Y 0 ω r - X 0 ω r ⬝ᵥ β r) * (Y 0 ω s - X 0 ω s ⬝ᵥ β s) |
        MeasurableSpace.comap (X 0) inferInstance] =ᵐ[P] fun _ => SigmaMat r s) :
    let V_sur :=
      (matExpect P (fun ω => (sysDesignMat (X 0 ω))ᵀ * SigmaMat⁻¹ * sysDesignMat (X 0 ω)))⁻¹
    TendstoInMeasure P (surEstimator Y X) atTop (fun _ => sysPackVec β) ∧
      ∀ {Z : Ω' → EuclideanSpace ℝ (Fin (∑ j, k j))},
        HasLaw Z (multivariateGaussian 0 V_sur) P' →
        TendstoInDistribution
          (fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (surEstimator Y X n ω - sysPackVec β))
          atTop Z (fun _ => P) P' := by
  intro V_sur
  let d := ∑ j : Fin m, k j
  let e : ℕ → Ω → Fin m → ℝ := fun i ω j => Y i ω j - X i ω j ⬝ᵥ β j
  let M_Sigma := matExpect P (fun ω => (sysDesignMat (X 0 ω))ᵀ * SigmaMat⁻¹ * sysDesignMat (X 0 ω))
  let Mhat : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ := fun n ω =>
    (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
      (sysDesignMat (X i ω))ᵀ * (sysSigmaHat Y X n ω)⁻¹ * sysDesignMat (X i ω)
  let S_sur : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun n ω =>
    WithLp.toLp 2 ((Real.sqrt (n : ℝ))⁻¹ •
      ∑ i ∈ Finset.range n, ((sysDesignMat (X i ω))ᵀ * (sysSigmaHat Y X n ω)⁻¹) *ᵥ e i ω)
  let surXe : ℕ → Ω → Fin d → ℝ := fun n ω =>
    (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
      ((sysDesignMat (X i ω))ᵀ * (sysSigmaHat Y X n ω)⁻¹) *ᵥ e i ω
  obtain ⟨hM_pd, hMhat_inm, hMinv_inm, hsur_inm, hSsur_clt⟩ :=
    theorem_11_4_score_and_cons h hX0_meas hcross_orth hSig_pd hhomo
  refine ⟨hsur_inm, fun {Z} hZ => ?_⟩
  let Zpair : ℕ → Ω → (Fin m → ℝ) × (∀ j : Fin m, Fin (k j) → ℝ) := fun i ω => (Y i ω, X i ω)
  have hZ_aem : ∀ i, AEMeasurable (Zpair i) P := fun i => (h.ident i).aemeasurable_fst
  have hols_aem : ∀ n, AEMeasurable (sysOLSEstimator Y X n) P := by
    obtain ⟨_, _, _, hclt_ols⟩ := theorem_11_1 h
    let V0 := (matExpect P (fun ω => (sysDesignMat (X 0 ω))ᵀ * sysDesignMat (X 0 ω)))⁻¹ *
      matExpect P (fun ω => (sysDesignMat (X 0 ω))ᵀ *
        Matrix.vecMulVec (e 0 ω) (e 0 ω) * sysDesignMat (X 0 ω)) *
      (matExpect P (fun ω => (sysDesignMat (X 0 ω))ᵀ * sysDesignMat (X 0 ω)))⁻¹
    let PV0 : Measure (EuclideanSpace ℝ (Fin d)) := multivariateGaussian 0 V0
    have hid0 : HasLaw (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) PV0 PV0 :=
      ⟨aemeasurable_id, Measure.map_id⟩
    have hc := hclt_ols hid0
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have h0 : sysOLSEstimator Y X 0 = fun _ => 0 := by ext; simp [sysOLSEstimator]
      rw [h0]; exact aemeasurable_const
    · have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)).ne'
      let unscale : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
        fun v => (Real.sqrt (n : ℝ))⁻¹ • v + sysPackVec β
      have hunscale_meas : Measurable unscale :=
        (measurable_id.const_smul (Real.sqrt (n : ℝ))⁻¹).add_const (sysPackVec β)
      have hrec : sysOLSEstimator Y X n =
          fun ω => unscale (Real.sqrt (n : ℝ) • (sysOLSEstimator Y X n ω - sysPackVec β)) := by
        funext ω; dsimp [unscale]
        rw [smul_smul, inv_mul_cancel₀ hsn, one_smul, sub_add_cancel]
      rw [hrec]
      exact hunscale_meas.comp_aemeasurable (hc.forall_aemeasurable n)
  have hSig_aem : ∀ n (r s : Fin m), AEMeasurable (fun ω => sysSigmaHat Y X n ω r s) P := by
    intro n r s
    have hehat_aem : ∀ i (j : Fin m), AEMeasurable (fun ω => sysOLSResidual Y X n i ω j) P := by
      intro i j
      have hy_aem : AEMeasurable (fun ω => Y i ω j) P :=
        ((measurable_pi_apply j).comp measurable_fst).comp_aemeasurable (hZ_aem i)
      have hx_aem : ∀ p : Fin d, AEMeasurable (fun ω => sysDesignMat (X i ω) j p) P := by
        intro p
        simp only [sysDesignMat, Matrix.submatrix_apply, id_eq, sysDesignRow, Matrix.of_apply]
        by_cases hp : ((sysIdxEquiv k).symm p).1 = j
        · simp only [hp, ↓reduceIte]
          exact (measurable_dep_proj measurable_snd ((sysIdxEquiv k).symm p).1
            ((sysIdxEquiv k).symm p).2).comp_aemeasurable (hZ_aem i)
        · simp only [hp, ↓reduceIte]; exact aemeasurable_const
      have hlin_aem : AEMeasurable (fun ω => (sysDesignMat (X i ω) *ᵥ (sysOLSEstimator Y X n ω).ofLp) j) P := by
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.aemeasurable_fun_sum Finset.univ fun p _ =>
          (hx_aem p).mul (((EuclideanSpace.proj p).continuous.measurable).comp_aemeasurable (hols_aem n))
      exact hy_aem.sub hlin_aem
    simp only [sysSigmaHat, Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    exact (Finset.aemeasurable_fun_sum (Finset.range n) fun i _ =>
      (hehat_aem i r).mul (hehat_aem i s)).const_mul _
  have hSigInv_aem : ∀ n (r s : Fin m), AEMeasurable (fun ω => (sysSigmaHat Y X n ω)⁻¹ r s) P :=
    fun n r s => aemeasurable_matrix_inv_entry (hSig_aem n) r s
  have hMhat_aem : ∀ n (a b : Fin d), AEMeasurable (fun ω => Mhat n ω a b) P := by
    intro n a b
    simp only [Mhat, Matrix.smul_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply,
      smul_eq_mul, Finset.sum_mul]
    refine (Finset.aemeasurable_fun_sum (Finset.range n) fun i _ => ?_).const_mul _
    refine Finset.aemeasurable_fun_sum Finset.univ fun s _ =>
      Finset.aemeasurable_fun_sum Finset.univ fun r _ => ?_
    have hxa : AEMeasurable (fun ω => sysDesignMat (X i ω) r a) P := by
      simp only [sysDesignMat, Matrix.submatrix_apply, id_eq, sysDesignRow, Matrix.of_apply]
      by_cases hp : ((sysIdxEquiv k).symm a).1 = r
      · simp only [hp, ↓reduceIte]
        exact (measurable_dep_proj measurable_snd ((sysIdxEquiv k).symm a).1
          ((sysIdxEquiv k).symm a).2).comp_aemeasurable (hZ_aem i)
      · simp only [hp, ↓reduceIte]; exact aemeasurable_const
    have hxb : AEMeasurable (fun ω => sysDesignMat (X i ω) s b) P := by
      simp only [sysDesignMat, Matrix.submatrix_apply, id_eq, sysDesignRow, Matrix.of_apply]
      by_cases hp : ((sysIdxEquiv k).symm b).1 = s
      · simp only [hp, ↓reduceIte]
        exact (measurable_dep_proj measurable_snd ((sysIdxEquiv k).symm b).1
          ((sysIdxEquiv k).symm b).2).comp_aemeasurable (hZ_aem i)
      · simp only [hp, ↓reduceIte]; exact aemeasurable_const
    exact (hxa.mul (hSigInv_aem n r s)).mul hxb
  have hsur_aem : ∀ n, AEMeasurable (surEstimator Y X n) P := by
    intro n
    refine (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable (AEMeasurable.of_eval fun p => ?_)
    have hrhs_p : ∀ q : Fin d, AEMeasurable (fun ω =>
        ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
          ((sysDesignMat (X i ω))ᵀ * (sysSigmaHat Y X n ω)⁻¹) *ᵥ Y i ω) q) P := by
      intro q
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine (Finset.aemeasurable_fun_sum (Finset.range n) fun i _ => ?_).const_mul _
      have heq : (fun ω => (((sysDesignMat (X i ω))ᵀ * (sysSigmaHat Y X n ω)⁻¹) *ᵥ Y i ω) q) =
          fun ω => ∑ ℓ : Fin m, (sysSigmaHat Y X n ω)⁻¹ ((sysIdxEquiv k).symm q).1 ℓ *
            (X i ω ((sysIdxEquiv k).symm q).1 ((sysIdxEquiv k).symm q).2 * Y i ω ℓ) := by
        ext ω
        rw [← Matrix.mulVec_mulVec, sysDesignMat_transpose_mulVec_apply]
        simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
        exact Finset.sum_congr rfl fun ℓ _ => by ring
      rw [heq]
      refine Finset.aemeasurable_fun_sum Finset.univ fun ℓ _ => (hSigInv_aem n _ ℓ).mul ?_
      exact ((measurable_dep_proj measurable_snd ((sysIdxEquiv k).symm q).1
        ((sysIdxEquiv k).symm q).2).comp_aemeasurable (hZ_aem i)).mul
        (((measurable_pi_apply ℓ).comp measurable_fst).comp_aemeasurable (hZ_aem i))
    have hMinv_pq : ∀ q : Fin d, AEMeasurable (fun ω => (Mhat n ω)⁻¹ p q) P :=
      fun q => aemeasurable_matrix_inv_entry (hMhat_aem n) p q
    change AEMeasurable (fun ω => ∑ q : Fin d, (Mhat n ω)⁻¹ p q *
      ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
        ((sysDesignMat (X i ω))ᵀ * (sysSigmaHat Y X n ω)⁻¹) *ᵥ Y i ω) q) P
    exact Finset.aemeasurable_fun_sum Finset.univ fun q _ => (hMinv_pq q).mul (hrhs_p q)
  refine slutsky_inv_mul_score_clt hM_pd hMhat_aem hMhat_inm hMinv_inm hSsur_clt hsur_aem
    (fun {n} hn_pos {ω} hdet_u => ?_) hZ
  have hY_split : ∀ i : ℕ, Y i ω = sysDesignMat (X i ω) *ᵥ (sysPackVec β).ofLp + e i ω := by
    intro i; ext j
    rw [Pi.add_apply, sysDesignMat_mulVec_pack]; dsimp [e]; ring
  have hrhs : ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
      ((sysDesignMat (X i ω))ᵀ * (sysSigmaHat Y X n ω)⁻¹) *ᵥ Y i ω) =
      Mhat n ω *ᵥ (sysPackVec β).ofLp + surXe n ω := by
    ext p
    simp only [hY_split, Matrix.mulVec_add, Finset.sum_add_distrib, smul_add,
      Mhat, surXe, Matrix.smul_mulVec, Matrix.sum_mulVec, Matrix.mulVec_mulVec]
  have hsur_eq : surEstimator Y X n ω = sysPackVec β + WithLp.toLp 2 ((Mhat n ω)⁻¹ *ᵥ surXe n ω) := by
    ext p
    simp only [surEstimator, PiLp.add_apply]
    change ((Mhat n ω)⁻¹ *ᵥ ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
        ((sysDesignMat (X i ω))ᵀ * (sysSigmaHat Y X n ω)⁻¹) *ᵥ Y i ω)) p = _
    rw [hrhs, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hdet_u, Matrix.one_mulVec, Pi.add_apply]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hsq : Real.sqrt (n : ℝ) * (n : ℝ)⁻¹ = (Real.sqrt (n : ℝ))⁻¹ := by
    have hpos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)
    have hsqn : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg n)
    field_simp [hn0, hpos.ne']; linarith
  rw [hsur_eq, add_sub_cancel_left]
  ext p
  dsimp only [S_sur, surXe]
  simp only [PiLp.smul_apply, Matrix.mulVec, dotProduct,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  let s_q := ∑ i ∈ Finset.range n,
    (((sysDesignMat (X i ω))ᵀ * (sysSigmaHat Y X n ω)⁻¹) *ᵥ e i ω) q
  calc Real.sqrt (n : ℝ) * ((Mhat n ω)⁻¹ p q * ((n : ℝ)⁻¹ * s_q))
    _ = (Mhat n ω)⁻¹ p q * ((Real.sqrt (n : ℝ) * (n : ℝ)⁻¹) * s_q) := by ring
    _ = (Mhat n ω)⁻¹ p q * ((Real.sqrt (n : ℝ))⁻¹ * s_q) := by rw [hsq]

/-! ### Theorem 11.5, Asymptotic Efficiency of SUR over Systems OLS -/

/-- ECON Theorem 11.5.
Asymptotic Efficiency of SUR over Systems OLS: for any random `m × κ` design matrix `X̄` with
square-integrable entries (`MemLp (X̄ · r p) 2 P`), positive definite `Q = 𝔼[X̄' X̄]`, and positive
definite `SigmaMat : Matrix (Fin m) (Fin m) ℝ` (with `M_Sigma = 𝔼[X̄' SigmaMat⁻¹ X̄] > 0`),
`M_Sigma⁻¹ ≤ Q⁻¹ 𝔼[X̄' SigmaMat X̄] Q⁻¹` in the Loewner positive semidefinite order. -/
theorem theorem_11_5 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Xbar : Ω → Matrix (Fin m) κ ℝ}
    (hL2 : ∀ (r : Fin m) (p : κ), MemLp (fun ω => Xbar ω r p) 2 P)
    {SigmaMat : Matrix (Fin m) (Fin m) ℝ} (hSig_pd : SigmaMat.PosDef)
    (hQ_pd : (matExpect P (fun ω => (Xbar ω)ᵀ * Xbar ω)).PosDef)
    (hM_pd : (matExpect P (fun ω => (Xbar ω)ᵀ * SigmaMat⁻¹ * Xbar ω)).PosDef) :
    let Q := matExpect P (fun ω => (Xbar ω)ᵀ * Xbar ω)
    let M_Sigma := matExpect P (fun ω => (Xbar ω)ᵀ * SigmaMat⁻¹ * Xbar ω)
    M_Sigma⁻¹ ≤ Q⁻¹ * matExpect P (fun ω => (Xbar ω)ᵀ * SigmaMat * Xbar ω) * Q⁻¹ := by
  intro Q M_Sigma
  rw [Matrix.le_iff]
  have hSig_sym : SigmaMatᵀ = SigmaMat := by
    simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hSig_pd.isHermitian
  have hQsym : Qᵀ = Q := by
    simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hQ_pd.isHermitian
  have hQinvsym : (Q⁻¹)ᵀ = Q⁻¹ := by rw [Matrix.transpose_nonsing_inv, hQsym]
  have hMsym : M_Sigmaᵀ = M_Sigma := by
    simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hM_pd.isHermitian
  have hMinvsym : (M_Sigma⁻¹)ᵀ = M_Sigma⁻¹ := by rw [Matrix.transpose_nonsing_inv, hMsym]
  have hdSig : IsUnit SigmaMat.det := (Matrix.isUnit_iff_isUnit_det _).mp hSig_pd.isUnit
  have hdQ : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det _).mp hQ_pd.isUnit
  have hdM : IsUnit M_Sigma.det := (Matrix.isUnit_iff_isUnit_det _).mp hM_pd.isUnit
  set Omega0 := matExpect P (fun ω => (Xbar ω)ᵀ * SigmaMat * Xbar ω)
  have hΩ0sym : Omega0ᵀ = Omega0 := by
    ext p q
    simp only [Omega0, matExpect, Matrix.transpose_apply, Matrix.of_apply]
    refine integral_congr_ae (ae_of_all P fun ω => ?_)
    have ht : ((Xbar ω)ᵀ * SigmaMat * Xbar ω)ᵀ = (Xbar ω)ᵀ * SigmaMat * Xbar ω := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hSig_sym,
        Matrix.mul_assoc]
    exact congr_fun (congr_fun ht p) q
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v => ?_⟩
  · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
      Matrix.transpose_mul, Matrix.transpose_mul, hQinvsym, hΩ0sym, hMinvsym, Matrix.mul_assoc]
  · simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg]
    let c : κ → ℝ := Q⁻¹ *ᵥ v
    let u : κ → ℝ := M_Sigma⁻¹ *ᵥ v
    let w : Ω → Fin m → ℝ := fun ω => (SigmaMat * Xbar ω) *ᵥ c - Xbar ω *ᵥ u
    have hnonneg : 0 ≤ ∫ ω, w ω ⬝ᵥ (SigmaMat⁻¹ *ᵥ w ω) ∂P :=
      integral_nonneg fun ω => by
        simpa [star_trivial] using hSig_pd.inv.posSemidef.dotProduct_mulVec_nonneg (w ω)
    have hpt_eq : ∀ ω : Ω,
        w ω ⬝ᵥ (SigmaMat⁻¹ *ᵥ w ω) =
          c ⬝ᵥ (((Xbar ω)ᵀ * SigmaMat * Xbar ω) *ᵥ c) -
            c ⬝ᵥ (((Xbar ω)ᵀ * Xbar ω) *ᵥ u) -
            u ⬝ᵥ (((Xbar ω)ᵀ * Xbar ω) *ᵥ c) +
            u ⬝ᵥ (((Xbar ω)ᵀ * SigmaMat⁻¹ * Xbar ω) *ᵥ u) := by
      intro ω
      have hSw : SigmaMat⁻¹ *ᵥ w ω = Xbar ω *ᵥ c - (SigmaMat⁻¹ * Xbar ω) *ᵥ u := by
        calc SigmaMat⁻¹ *ᵥ w ω
          _ = SigmaMat⁻¹ *ᵥ ((SigmaMat * Xbar ω) *ᵥ c) - SigmaMat⁻¹ *ᵥ (Xbar ω *ᵥ u) :=
            Matrix.mulVec_sub _ _ _
          _ = Xbar ω *ᵥ c - (SigmaMat⁻¹ * Xbar ω) *ᵥ u := by
            rw [Matrix.mulVec_mulVec (v := c) SigmaMat⁻¹ (SigmaMat * Xbar ω), ← Matrix.mul_assoc,
              Matrix.nonsing_inv_mul _ hdSig, Matrix.one_mul,
              Matrix.mulVec_mulVec (v := u) SigmaMat⁻¹ (Xbar ω)]
      rw [hSw]
      dsimp only [w]
      rw [dotProduct_sub, sub_dotProduct, sub_dotProduct]
      have t1 : ((SigmaMat * Xbar ω) *ᵥ c) ⬝ᵥ (Xbar ω *ᵥ c) =
          c ⬝ᵥ (((Xbar ω)ᵀ * SigmaMat * Xbar ω) *ᵥ c) := by
        rw [mulVec_dotProduct_eq_transpose, Matrix.transpose_mul, hSig_sym,
          Matrix.mulVec_mulVec]
      have t2 : ((SigmaMat * Xbar ω) *ᵥ c) ⬝ᵥ ((SigmaMat⁻¹ * Xbar ω) *ᵥ u) =
          c ⬝ᵥ (((Xbar ω)ᵀ * Xbar ω) *ᵥ u) := by
        rw [mulVec_dotProduct_eq_transpose, Matrix.transpose_mul, hSig_sym,
          Matrix.mulVec_mulVec]
        congr 2
        calc (Xbar ω)ᵀ * SigmaMat * (SigmaMat⁻¹ * Xbar ω)
          _ = (Xbar ω)ᵀ * (SigmaMat * SigmaMat⁻¹) * Xbar ω := by simp only [Matrix.mul_assoc]
          _ = (Xbar ω)ᵀ * Xbar ω := by rw [Matrix.mul_nonsing_inv _ hdSig, Matrix.mul_one]
      have t3 : (Xbar ω *ᵥ u) ⬝ᵥ (Xbar ω *ᵥ c) = u ⬝ᵥ (((Xbar ω)ᵀ * Xbar ω) *ᵥ c) := by
        rw [mulVec_dotProduct_eq_transpose, Matrix.mulVec_mulVec]
      have t4 : (Xbar ω *ᵥ u) ⬝ᵥ ((SigmaMat⁻¹ * Xbar ω) *ᵥ u) =
          u ⬝ᵥ (((Xbar ω)ᵀ * SigmaMat⁻¹ * Xbar ω) *ᵥ u) := by
        rw [mulVec_dotProduct_eq_transpose, Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
      rw [t1, t2, t3, t4]; ring
    have hint_quad : ∀ (M : Ω → Matrix κ κ ℝ) (x z : κ → ℝ),
        (∀ p q : κ, Integrable (fun ω => M ω p q) P) →
        (∫ ω, x ⬝ᵥ (M ω *ᵥ z) ∂P) = x ⬝ᵥ ((matExpect P M) *ᵥ z) ∧
          Integrable (fun ω => x ⬝ᵥ (M ω *ᵥ z)) P := by
      intro M x z hMint
      have hint_term : ∀ p q : κ, Integrable (fun ω => x p * (M ω p q * z q)) P :=
        fun p q => ((hMint p q).mul_const (z q)).const_mul (x p)
      have hint_xMz : Integrable (fun ω => x ⬝ᵥ (M ω *ᵥ z)) P := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        exact integrable_finsetSum Finset.univ fun p _ =>
          integrable_finsetSum Finset.univ fun q _ => hint_term p q
      refine ⟨?_, hint_xMz⟩
      simp only [dotProduct, Matrix.mulVec, matExpect, Matrix.of_apply, Finset.mul_sum]
      rw [integral_finsetSum Finset.univ fun p _ =>
        integrable_finsetSum Finset.univ fun q _ => hint_term p q]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [integral_finsetSum Finset.univ fun q _ => hint_term p q]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [integral_const_mul, integral_mul_const]
    have hXX_int : ∀ p q : κ, Integrable (fun ω => ((Xbar ω)ᵀ * Xbar ω) p q) P := fun p q => by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact integrable_finsetSum Finset.univ fun r _ => (hL2 r p).integrable_mul (hL2 r q)
    have hXWX_int : ∀ (W : Matrix (Fin m) (Fin m) ℝ) (p q : κ),
        Integrable (fun ω => ((Xbar ω)ᵀ * W * Xbar ω) p q) P := fun W p q => by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      exact integrable_finsetSum Finset.univ fun s _ =>
        integrable_finsetSum Finset.univ fun r _ =>
          (((hL2 r p).integrable_mul (hL2 s q)).const_mul (W r s)).congr
            (ae_of_all P fun ω => by dsimp only [Pi.mul_apply]; ring)
    have q1 := hint_quad (fun ω => (Xbar ω)ᵀ * SigmaMat * Xbar ω) c c (hXWX_int SigmaMat)
    have q2 := hint_quad (fun ω => (Xbar ω)ᵀ * Xbar ω) c u hXX_int
    have q3 := hint_quad (fun ω => (Xbar ω)ᵀ * Xbar ω) u c hXX_int
    have q4 := hint_quad (fun ω => (Xbar ω)ᵀ * SigmaMat⁻¹ * Xbar ω) u u (hXWX_int SigmaMat⁻¹)
    simp_rw [hpt_eq] at hnonneg
    have hint_split : (∫ ω,
        c ⬝ᵥ (((Xbar ω)ᵀ * SigmaMat * Xbar ω) *ᵥ c) -
          c ⬝ᵥ (((Xbar ω)ᵀ * Xbar ω) *ᵥ u) -
          u ⬝ᵥ (((Xbar ω)ᵀ * Xbar ω) *ᵥ c) +
          u ⬝ᵥ (((Xbar ω)ᵀ * SigmaMat⁻¹ * Xbar ω) *ᵥ u) ∂P) =
        c ⬝ᵥ (Omega0 *ᵥ c) - c ⬝ᵥ (Q *ᵥ u) - u ⬝ᵥ (Q *ᵥ c) + u ⬝ᵥ (M_Sigma *ᵥ u) := by
      have ha := integral_add (((q1.2.sub q2.2).sub q3.2)) q4.2
      have hb := integral_sub (q1.2.sub q2.2) q3.2
      have hc_sub := integral_sub q1.2 q2.2
      dsimp only [Pi.add_apply, Pi.sub_apply] at ha hb hc_sub
      rw [ha, hb, hc_sub, q1.1, q2.1, q3.1, q4.1]
    rw [hint_split] at hnonneg
    have hQc : Q *ᵥ c = v := by
      dsimp [c]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdQ, Matrix.one_mulVec]
    have hMu : M_Sigma *ᵥ u = v := by
      dsimp [u]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdM, Matrix.one_mulVec]
    have hterm1 : c ⬝ᵥ (Omega0 *ᵥ c) = v ⬝ᵥ ((Q⁻¹ * Omega0 * Q⁻¹) *ᵥ v) := by
      dsimp only [c]
      rw [mulVec_dotProduct_eq_transpose, hQinvsym, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.mul_assoc]
    have hterm2 : c ⬝ᵥ (Q *ᵥ u) = v ⬝ᵥ (M_Sigma⁻¹ *ᵥ v) := by
      rw [dotProduct_comm, mulVec_dotProduct_eq_transpose, hQsym, hQc, dotProduct_comm]
    have hterm3 : u ⬝ᵥ (Q *ᵥ c) = v ⬝ᵥ (M_Sigma⁻¹ *ᵥ v) := by
      rw [hQc, dotProduct_comm]
    have hterm4 : u ⬝ᵥ (M_Sigma *ᵥ u) = v ⬝ᵥ (M_Sigma⁻¹ *ᵥ v) := by
      rw [hMu, dotProduct_comm]
    linarith [hnonneg, hterm1, hterm2, hterm3, hterm4]

/-- ECON Theorem 11.5.
For a random matrix `M` with integrable entries, `∫ x' M(ω) z dP = x' 𝔼[M] z`, and the integrand
is integrable. -/
theorem theorem_11_5_integral_quad {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {κ : Type*} [Fintype κ] (M : Ω → Matrix κ κ ℝ) (x z : κ → ℝ)
    (hMint : ∀ p q : κ, Integrable (fun ω => M ω p q) P) :
    (∫ ω, x ⬝ᵥ (M ω *ᵥ z) ∂P) = x ⬝ᵥ ((matExpect P M) *ᵥ z) ∧
      Integrable (fun ω => x ⬝ᵥ (M ω *ᵥ z)) P := by
  have hint_term : ∀ p q : κ, Integrable (fun ω => x p * (M ω p q * z q)) P :=
    fun p q => ((hMint p q).mul_const (z q)).const_mul (x p)
  have hint_xMz : Integrable (fun ω => x ⬝ᵥ (M ω *ᵥ z)) P := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact integrable_finsetSum Finset.univ fun p _ =>
      integrable_finsetSum Finset.univ fun q _ => hint_term p q
  refine ⟨?_, hint_xMz⟩
  simp only [dotProduct, Matrix.mulVec, matExpect, Matrix.of_apply, Finset.mul_sum]
  rw [integral_finsetSum Finset.univ fun p _ =>
    integrable_finsetSum Finset.univ fun q _ => hint_term p q]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_finsetSum Finset.univ fun q _ => hint_term p q]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [integral_const_mul, integral_mul_const]

/-- ECON Theorem 11.5.
Entries of `X̄' W X̄` are integrable when the entries of `X̄` are in `L²(P)`. -/
theorem theorem_11_5_integrable_weight {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {κ : Type*} [Fintype κ] {Xbar : Ω → Matrix (Fin m) κ ℝ}
    (hL2 : ∀ (r : Fin m) (p : κ), MemLp (fun ω => Xbar ω r p) 2 P)
    (W : Matrix (Fin m) (Fin m) ℝ) (p q : κ) :
    Integrable (fun ω => ((Xbar ω)ᵀ * W * Xbar ω) p q) P := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  exact integrable_finsetSum Finset.univ fun s _ =>
    integrable_finsetSum Finset.univ fun r _ =>
      (((hL2 r p).integrable_mul (hL2 s q)).const_mul (W r s)).congr
        (ae_of_all P fun ω => by dsimp only [Pi.mul_apply]; ring)

/-- ECON Theorem 11.5.
For square-integrable `X̄`, a positive definite weight `W` and positive definite `Q = 𝔼[X̄' X̄]`,
the weighted Gram matrix `𝔼[X̄' W X̄]` is positive definite. With `W = Σ⁻¹` this derives the
hypothesis `hM_pd` of `theorem_11_5` from `hSig_pd` and
`hQ_pd`. -/
theorem theorem_11_5_posDef_weight {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Xbar : Ω → Matrix (Fin m) κ ℝ}
    (hL2 : ∀ (r : Fin m) (p : κ), MemLp (fun ω => Xbar ω r p) 2 P)
    {W : Matrix (Fin m) (Fin m) ℝ} (hW : W.PosDef)
    (hQ_pd : (matExpect P (fun ω => (Xbar ω)ᵀ * Xbar ω)).PosDef) :
    (matExpect P (fun ω => (Xbar ω)ᵀ * W * Xbar ω)).PosDef := by
  have hW_sym : Wᵀ = W := by
    simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hW.isHermitian
  have hXX_int : ∀ p q : κ, Integrable (fun ω => ((Xbar ω)ᵀ * Xbar ω) p q) P := fun p q => by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact integrable_finsetSum Finset.univ fun r _ => (hL2 r p).integrable_mul (hL2 r q)
  have hXWX_int : ∀ p q : κ, Integrable (fun ω => ((Xbar ω)ᵀ * W * Xbar ω) p q) P :=
    theorem_11_5_integrable_weight hL2 W
  have hpt : ∀ (ω : Ω) (v : κ → ℝ),
      v ⬝ᵥ (((Xbar ω)ᵀ * W * Xbar ω) *ᵥ v) = (Xbar ω *ᵥ v) ⬝ᵥ (W *ᵥ (Xbar ω *ᵥ v)) := by
    intro ω v
    rw [mulVec_dotProduct_eq_transpose, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hptQ : ∀ (ω : Ω) (v : κ → ℝ),
      v ⬝ᵥ (((Xbar ω)ᵀ * Xbar ω) *ᵥ v) = (Xbar ω *ᵥ v) ⬝ᵥ (Xbar ω *ᵥ v) := by
    intro ω v
    rw [mulVec_dotProduct_eq_transpose, Matrix.mulVec_mulVec]
  have hquadM : ∀ v : κ → ℝ, v ⬝ᵥ (matExpect P (fun ω => (Xbar ω)ᵀ * W * Xbar ω) *ᵥ v) =
      ∫ ω, (Xbar ω *ᵥ v) ⬝ᵥ (W *ᵥ (Xbar ω *ᵥ v)) ∂P := by
    intro v
    rw [← (theorem_11_5_integral_quad (fun ω => (Xbar ω)ᵀ * W * Xbar ω) v v hXWX_int).1]
    exact integral_congr_ae (ae_of_all P fun ω => hpt ω v)
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv => ?_⟩
  · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    ext p q
    simp only [matExpect, Matrix.transpose_apply, Matrix.of_apply]
    refine integral_congr_ae (ae_of_all P fun ω => ?_)
    have ht : ((Xbar ω)ᵀ * W * Xbar ω)ᵀ = (Xbar ω)ᵀ * W * Xbar ω := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hW_sym,
        Matrix.mul_assoc]
    exact congr_fun (congr_fun ht p) q
  · rw [star_trivial, hquadM v]
    have hnn : ∀ ω, 0 ≤ (Xbar ω *ᵥ v) ⬝ᵥ (W *ᵥ (Xbar ω *ᵥ v)) := fun ω => by
      simpa [star_trivial] using hW.posSemidef.dotProduct_mulVec_nonneg (Xbar ω *ᵥ v)
    have hint : Integrable (fun ω => (Xbar ω *ᵥ v) ⬝ᵥ (W *ᵥ (Xbar ω *ᵥ v))) P :=
      (theorem_11_5_integral_quad (fun ω => (Xbar ω)ᵀ * W * Xbar ω) v v hXWX_int).2.congr
        (ae_of_all P fun ω => hpt ω v)
    refine lt_of_le_of_ne (integral_nonneg hnn) (fun h0 => hv ?_)
    have hae := (integral_eq_zero_iff_of_nonneg (fun ω => hnn ω) hint).mp h0.symm
    have hXv : ∀ᵐ ω ∂P, Xbar ω *ᵥ v = 0 := by
      filter_upwards [hae] with ω hω
      have hω' : (Xbar ω *ᵥ v) ⬝ᵥ (W *ᵥ (Xbar ω *ᵥ v)) = 0 := hω
      by_contra hne
      have hpos := hW.dotProduct_mulVec_pos hne
      rw [star_trivial] at hpos
      exact hpos.ne' hω'
    have hQv : v ⬝ᵥ (matExpect P (fun ω => (Xbar ω)ᵀ * Xbar ω) *ᵥ v) = 0 := by
      rw [← (theorem_11_5_integral_quad (fun ω => (Xbar ω)ᵀ * Xbar ω) v v hXX_int).1]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hXv] with ω hω
      show v ⬝ᵥ (((Xbar ω)ᵀ * Xbar ω) *ᵥ v) = 0
      rw [hptQ ω v, hω, dotProduct_zero]
    by_contra hv0
    have hpos := hQ_pd.dotProduct_mulVec_pos hv0
    rw [star_trivial, hQv] at hpos
    exact lt_irrefl 0 hpos

/-- ECON Theorem 11.5.
`theorem_11_5` without the hypothesis `hM_pd`, which follows from `hSig_pd` and `hQ_pd`
(`theorem_11_5_posDef_weight`): `(𝔼[X̄' Σ⁻¹ X̄])⁻¹ ≤ Q⁻¹ 𝔼[X̄' Σ X̄] Q⁻¹` in the Loewner order. -/
theorem theorem_11_5_of_posDef {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Xbar : Ω → Matrix (Fin m) κ ℝ}
    (hL2 : ∀ (r : Fin m) (p : κ), MemLp (fun ω => Xbar ω r p) 2 P)
    {SigmaMat : Matrix (Fin m) (Fin m) ℝ} (hSig_pd : SigmaMat.PosDef)
    (hQ_pd : (matExpect P (fun ω => (Xbar ω)ᵀ * Xbar ω)).PosDef) :
    let Q := matExpect P (fun ω => (Xbar ω)ᵀ * Xbar ω)
    let M_Sigma := matExpect P (fun ω => (Xbar ω)ᵀ * SigmaMat⁻¹ * Xbar ω)
    M_Sigma⁻¹ ≤ Q⁻¹ * matExpect P (fun ω => (Xbar ω)ᵀ * SigmaMat * Xbar ω) * Q⁻¹ :=
  theorem_11_5 hL2 hSig_pd hQ_pd (theorem_11_5_posDef_weight hL2 hSig_pd.inv hQ_pd)

/-- ECON Theorem 11.5.
Exact gap identity behind the Loewner ordering: for every `v`, with `c = Q⁻¹ v`, `u = M_Σ⁻¹ v` and
`w(ω) = Σ X̄(ω) c - X̄(ω) u`, `v' (Q⁻¹ 𝔼[X̄' Σ X̄] Q⁻¹ - M_Σ⁻¹) v = 𝔼[w' Σ⁻¹ w]`, and the integrand is
integrable. -/
theorem theorem_11_5_quad_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Xbar : Ω → Matrix (Fin m) κ ℝ}
    (hL2 : ∀ (r : Fin m) (p : κ), MemLp (fun ω => Xbar ω r p) 2 P)
    {SigmaMat : Matrix (Fin m) (Fin m) ℝ} (hSig_pd : SigmaMat.PosDef)
    (hQ_pd : (matExpect P (fun ω => (Xbar ω)ᵀ * Xbar ω)).PosDef) :
    let Q := matExpect P (fun ω => (Xbar ω)ᵀ * Xbar ω)
    let M_Sigma := matExpect P (fun ω => (Xbar ω)ᵀ * SigmaMat⁻¹ * Xbar ω)
    ∀ v : κ → ℝ,
      Integrable (fun ω => ((SigmaMat * Xbar ω) *ᵥ (Q⁻¹ *ᵥ v) - Xbar ω *ᵥ (M_Sigma⁻¹ *ᵥ v)) ⬝ᵥ
        (SigmaMat⁻¹ *ᵥ ((SigmaMat * Xbar ω) *ᵥ (Q⁻¹ *ᵥ v) - Xbar ω *ᵥ (M_Sigma⁻¹ *ᵥ v)))) P ∧
      (∫ ω, ((SigmaMat * Xbar ω) *ᵥ (Q⁻¹ *ᵥ v) - Xbar ω *ᵥ (M_Sigma⁻¹ *ᵥ v)) ⬝ᵥ
          (SigmaMat⁻¹ *ᵥ ((SigmaMat * Xbar ω) *ᵥ (Q⁻¹ *ᵥ v) - Xbar ω *ᵥ (M_Sigma⁻¹ *ᵥ v))) ∂P) =
        v ⬝ᵥ ((Q⁻¹ * matExpect P (fun ω => (Xbar ω)ᵀ * SigmaMat * Xbar ω) * Q⁻¹ - M_Sigma⁻¹) *ᵥ v) := by
  intro Q M_Sigma v
  have hM_pd : M_Sigma.PosDef := theorem_11_5_posDef_weight hL2 hSig_pd.inv hQ_pd
  have hSig_sym : SigmaMatᵀ = SigmaMat := by
    simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hSig_pd.isHermitian
  have hQsym : Qᵀ = Q := by
    simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hQ_pd.isHermitian
  have hQinvsym : (Q⁻¹)ᵀ = Q⁻¹ := by rw [Matrix.transpose_nonsing_inv, hQsym]
  have hdSig : IsUnit SigmaMat.det := (Matrix.isUnit_iff_isUnit_det _).mp hSig_pd.isUnit
  have hdQ : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det _).mp hQ_pd.isUnit
  have hdM : IsUnit M_Sigma.det := (Matrix.isUnit_iff_isUnit_det _).mp hM_pd.isUnit
  set Omega0 := matExpect P (fun ω => (Xbar ω)ᵀ * SigmaMat * Xbar ω) with hOmega0
  let c : κ → ℝ := Q⁻¹ *ᵥ v
  let u : κ → ℝ := M_Sigma⁻¹ *ᵥ v
  let w : Ω → Fin m → ℝ := fun ω => (SigmaMat * Xbar ω) *ᵥ c - Xbar ω *ᵥ u
  have hpt_eq : ∀ ω : Ω,
      w ω ⬝ᵥ (SigmaMat⁻¹ *ᵥ w ω) =
        c ⬝ᵥ (((Xbar ω)ᵀ * SigmaMat * Xbar ω) *ᵥ c) -
          c ⬝ᵥ (((Xbar ω)ᵀ * Xbar ω) *ᵥ u) -
          u ⬝ᵥ (((Xbar ω)ᵀ * Xbar ω) *ᵥ c) +
          u ⬝ᵥ (((Xbar ω)ᵀ * SigmaMat⁻¹ * Xbar ω) *ᵥ u) := by
    intro ω
    have hSw : SigmaMat⁻¹ *ᵥ w ω = Xbar ω *ᵥ c - (SigmaMat⁻¹ * Xbar ω) *ᵥ u := by
      calc SigmaMat⁻¹ *ᵥ w ω
        _ = SigmaMat⁻¹ *ᵥ ((SigmaMat * Xbar ω) *ᵥ c) - SigmaMat⁻¹ *ᵥ (Xbar ω *ᵥ u) :=
          Matrix.mulVec_sub _ _ _
        _ = Xbar ω *ᵥ c - (SigmaMat⁻¹ * Xbar ω) *ᵥ u := by
          rw [Matrix.mulVec_mulVec (v := c) SigmaMat⁻¹ (SigmaMat * Xbar ω), ← Matrix.mul_assoc,
            Matrix.nonsing_inv_mul _ hdSig, Matrix.one_mul,
            Matrix.mulVec_mulVec (v := u) SigmaMat⁻¹ (Xbar ω)]
    rw [hSw]
    dsimp only [w]
    rw [dotProduct_sub, sub_dotProduct, sub_dotProduct]
    have t1 : ((SigmaMat * Xbar ω) *ᵥ c) ⬝ᵥ (Xbar ω *ᵥ c) =
        c ⬝ᵥ (((Xbar ω)ᵀ * SigmaMat * Xbar ω) *ᵥ c) := by
      rw [mulVec_dotProduct_eq_transpose, Matrix.transpose_mul, hSig_sym,
        Matrix.mulVec_mulVec]
    have t2 : ((SigmaMat * Xbar ω) *ᵥ c) ⬝ᵥ ((SigmaMat⁻¹ * Xbar ω) *ᵥ u) =
        c ⬝ᵥ (((Xbar ω)ᵀ * Xbar ω) *ᵥ u) := by
      rw [mulVec_dotProduct_eq_transpose, Matrix.transpose_mul, hSig_sym,
        Matrix.mulVec_mulVec]
      congr 2
      calc (Xbar ω)ᵀ * SigmaMat * (SigmaMat⁻¹ * Xbar ω)
        _ = (Xbar ω)ᵀ * (SigmaMat * SigmaMat⁻¹) * Xbar ω := by simp only [Matrix.mul_assoc]
        _ = (Xbar ω)ᵀ * Xbar ω := by rw [Matrix.mul_nonsing_inv _ hdSig, Matrix.mul_one]
    have t3 : (Xbar ω *ᵥ u) ⬝ᵥ (Xbar ω *ᵥ c) = u ⬝ᵥ (((Xbar ω)ᵀ * Xbar ω) *ᵥ c) := by
      rw [mulVec_dotProduct_eq_transpose, Matrix.mulVec_mulVec]
    have t4 : (Xbar ω *ᵥ u) ⬝ᵥ ((SigmaMat⁻¹ * Xbar ω) *ᵥ u) =
        u ⬝ᵥ (((Xbar ω)ᵀ * SigmaMat⁻¹ * Xbar ω) *ᵥ u) := by
      rw [mulVec_dotProduct_eq_transpose, Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
    rw [t1, t2, t3, t4]; ring
  have hXX_int : ∀ p q : κ, Integrable (fun ω => ((Xbar ω)ᵀ * Xbar ω) p q) P := fun p q => by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact integrable_finsetSum Finset.univ fun r _ => (hL2 r p).integrable_mul (hL2 r q)
  have hXWX_int : ∀ (W : Matrix (Fin m) (Fin m) ℝ) (p q : κ),
      Integrable (fun ω => ((Xbar ω)ᵀ * W * Xbar ω) p q) P :=
    fun W p q => theorem_11_5_integrable_weight hL2 W p q
  have q1 := theorem_11_5_integral_quad (fun ω => (Xbar ω)ᵀ * SigmaMat * Xbar ω) c c
    (hXWX_int SigmaMat)
  have q2 := theorem_11_5_integral_quad (fun ω => (Xbar ω)ᵀ * Xbar ω) c u hXX_int
  have q3 := theorem_11_5_integral_quad (fun ω => (Xbar ω)ᵀ * Xbar ω) u c hXX_int
  have q4 := theorem_11_5_integral_quad (fun ω => (Xbar ω)ᵀ * SigmaMat⁻¹ * Xbar ω) u u
    (hXWX_int SigmaMat⁻¹)
  have hint_split : (∫ ω,
      c ⬝ᵥ (((Xbar ω)ᵀ * SigmaMat * Xbar ω) *ᵥ c) -
        c ⬝ᵥ (((Xbar ω)ᵀ * Xbar ω) *ᵥ u) -
        u ⬝ᵥ (((Xbar ω)ᵀ * Xbar ω) *ᵥ c) +
        u ⬝ᵥ (((Xbar ω)ᵀ * SigmaMat⁻¹ * Xbar ω) *ᵥ u) ∂P) =
      c ⬝ᵥ (Omega0 *ᵥ c) - c ⬝ᵥ (Q *ᵥ u) - u ⬝ᵥ (Q *ᵥ c) + u ⬝ᵥ (M_Sigma *ᵥ u) := by
    have ha := integral_add (((q1.2.sub q2.2).sub q3.2)) q4.2
    have hb := integral_sub (q1.2.sub q2.2) q3.2
    have hc_sub := integral_sub q1.2 q2.2
    dsimp only [Pi.add_apply, Pi.sub_apply] at ha hb hc_sub
    rw [ha, hb, hc_sub, q1.1, q2.1, q3.1, q4.1]
  have hQc : Q *ᵥ c = v := by
    dsimp [c]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdQ, Matrix.one_mulVec]
  have hMu : M_Sigma *ᵥ u = v := by
    dsimp [u]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdM, Matrix.one_mulVec]
  have hterm1 : c ⬝ᵥ (Omega0 *ᵥ c) = v ⬝ᵥ ((Q⁻¹ * Omega0 * Q⁻¹) *ᵥ v) := by
    dsimp only [c]
    rw [mulVec_dotProduct_eq_transpose, hQinvsym, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_assoc]
  have hterm2 : c ⬝ᵥ (Q *ᵥ u) = v ⬝ᵥ (M_Sigma⁻¹ *ᵥ v) := by
    rw [dotProduct_comm, mulVec_dotProduct_eq_transpose, hQsym, hQc, dotProduct_comm]
  have hterm3 : u ⬝ᵥ (Q *ᵥ c) = v ⬝ᵥ (M_Sigma⁻¹ *ᵥ v) := by
    rw [hQc, dotProduct_comm]
  have hterm4 : u ⬝ᵥ (M_Sigma *ᵥ u) = v ⬝ᵥ (M_Sigma⁻¹ *ᵥ v) := by
    rw [hMu, dotProduct_comm]
  refine ⟨?_, ?_⟩
  · show Integrable (fun ω => w ω ⬝ᵥ (SigmaMat⁻¹ *ᵥ w ω)) P
    exact (((q1.2.sub q2.2).sub q3.2).add q4.2).congr (ae_of_all P fun ω => (hpt_eq ω).symm)
  · show (∫ ω, w ω ⬝ᵥ (SigmaMat⁻¹ *ᵥ w ω) ∂P) = v ⬝ᵥ ((Q⁻¹ * Omega0 * Q⁻¹ - M_Sigma⁻¹) *ᵥ v)
    simp_rw [hpt_eq]
    rw [hint_split, Matrix.sub_mulVec, dotProduct_sub]
    linarith [hterm1, hterm2, hterm3, hterm4]

/-- ECON Theorem 11.5.
Equality case of the efficiency ordering (equality holds iff `Ξ = 0` a.s.): under the
hypotheses of `theorem_11_5_of_posDef`, `V_β^* = V_β` (that is,
`M_Σ⁻¹ = Q⁻¹ 𝔼[X̄' Σ X̄] Q⁻¹`) if and only if `Σ X̄ = X̄ M_Σ⁻¹ Q` almost surely. -/
theorem theorem_11_5_eq_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Xbar : Ω → Matrix (Fin m) κ ℝ}
    (hL2 : ∀ (r : Fin m) (p : κ), MemLp (fun ω => Xbar ω r p) 2 P)
    {SigmaMat : Matrix (Fin m) (Fin m) ℝ} (hSig_pd : SigmaMat.PosDef)
    (hQ_pd : (matExpect P (fun ω => (Xbar ω)ᵀ * Xbar ω)).PosDef) :
    let Q := matExpect P (fun ω => (Xbar ω)ᵀ * Xbar ω)
    let M_Sigma := matExpect P (fun ω => (Xbar ω)ᵀ * SigmaMat⁻¹ * Xbar ω)
    M_Sigma⁻¹ = Q⁻¹ * matExpect P (fun ω => (Xbar ω)ᵀ * SigmaMat * Xbar ω) * Q⁻¹ ↔
      ∀ᵐ ω ∂P, SigmaMat * Xbar ω = Xbar ω * (M_Sigma⁻¹ * Q) := by
  intro Q M_Sigma
  set Omega0 := matExpect P (fun ω => (Xbar ω)ᵀ * SigmaMat * Xbar ω) with hOmega0
  let wv : (κ → ℝ) → Ω → Fin m → ℝ := fun v ω =>
    (SigmaMat * Xbar ω) *ᵥ (Q⁻¹ *ᵥ v) - Xbar ω *ᵥ (M_Sigma⁻¹ *ᵥ v)
  have hquad : ∀ v : κ → ℝ,
      Integrable (fun ω => wv v ω ⬝ᵥ (SigmaMat⁻¹ *ᵥ wv v ω)) P ∧
      (∫ ω, wv v ω ⬝ᵥ (SigmaMat⁻¹ *ᵥ wv v ω) ∂P) =
        v ⬝ᵥ ((Q⁻¹ * Omega0 * Q⁻¹ - M_Sigma⁻¹) *ᵥ v) :=
    theorem_11_5_quad_eq hL2 hSig_pd hQ_pd
  have hnn : ∀ (v : κ → ℝ) (ω : Ω), 0 ≤ wv v ω ⬝ᵥ (SigmaMat⁻¹ *ᵥ wv v ω) := fun v ω => by
    simpa [star_trivial] using hSig_pd.inv.posSemidef.dotProduct_mulVec_nonneg (wv v ω)
  have hdQ : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det _).mp hQ_pd.isUnit
  constructor
  · intro heq
    have hzero : ∀ v : κ → ℝ, ∀ᵐ ω ∂P,
        (SigmaMat * Xbar ω) *ᵥ (Q⁻¹ *ᵥ v) = Xbar ω *ᵥ (M_Sigma⁻¹ *ᵥ v) := by
      intro v
      have h0 : (∫ ω, wv v ω ⬝ᵥ (SigmaMat⁻¹ *ᵥ wv v ω) ∂P) = 0 := by
        rw [(hquad v).2, ← heq, sub_self, Matrix.zero_mulVec, dotProduct_zero]
      have hae := (integral_eq_zero_iff_of_nonneg (fun ω => hnn v ω) (hquad v).1).mp h0
      filter_upwards [hae] with ω hω
      have hω' : wv v ω ⬝ᵥ (SigmaMat⁻¹ *ᵥ wv v ω) = 0 := hω
      by_contra hne
      have hpos := hSig_pd.inv.dotProduct_mulVec_pos (x := wv v ω) (sub_ne_zero.mpr hne)
      rw [star_trivial] at hpos
      exact hpos.ne' hω'
    have hall : ∀ᵐ ω ∂P, ∀ q : κ,
        (SigmaMat * Xbar ω) *ᵥ (Q⁻¹ *ᵥ Pi.single q 1) =
          Xbar ω *ᵥ (M_Sigma⁻¹ *ᵥ Pi.single q 1) :=
      ae_all_iff.mpr fun q => hzero (Pi.single q 1)
    filter_upwards [hall] with ω hω
    have hmat : SigmaMat * Xbar ω * Q⁻¹ = Xbar ω * M_Sigma⁻¹ := by
      ext r q
      have h1 := congr_fun (hω q) r
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_single_one,
        Matrix.mulVec_single_one] at h1
      simpa only [Matrix.col_apply] using h1
    calc SigmaMat * Xbar ω = SigmaMat * Xbar ω * Q⁻¹ * Q := by
          rw [Matrix.mul_assoc (SigmaMat * Xbar ω), Matrix.nonsing_inv_mul _ hdQ, Matrix.mul_one]
      _ = Xbar ω * M_Sigma⁻¹ * Q := by rw [hmat]
      _ = Xbar ω * (M_Sigma⁻¹ * Q) := Matrix.mul_assoc _ _ _
  · intro hae
    have hle : M_Sigma⁻¹ ≤ Q⁻¹ * Omega0 * Q⁻¹ := theorem_11_5_of_posDef hL2 hSig_pd hQ_pd
    have hPSD : (Q⁻¹ * Omega0 * Q⁻¹ - M_Sigma⁻¹).PosSemidef := Matrix.le_iff.mp hle
    have hzero_quad : ∀ v : κ → ℝ, v ⬝ᵥ ((Q⁻¹ * Omega0 * Q⁻¹ - M_Sigma⁻¹) *ᵥ v) = 0 := by
      intro v
      rw [← (hquad v).2]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae] with ω hω
      have hw : wv v ω = 0 := by
        show (SigmaMat * Xbar ω) *ᵥ (Q⁻¹ *ᵥ v) - Xbar ω *ᵥ (M_Sigma⁻¹ *ᵥ v) = 0
        rw [Matrix.mulVec_mulVec (v := v) (SigmaMat * Xbar ω) Q⁻¹, hω,
          Matrix.mulVec_mulVec (v := v) (Xbar ω) M_Sigma⁻¹, Matrix.mul_assoc, Matrix.mul_assoc,
          Matrix.mul_nonsing_inv _ hdQ, Matrix.mul_one, sub_self]
      show wv v ω ⬝ᵥ (SigmaMat⁻¹ *ᵥ wv v ω) = 0
      rw [hw, Matrix.mulVec_zero, dotProduct_zero]
    have hmul : ∀ v : κ → ℝ, (Q⁻¹ * Omega0 * Q⁻¹ - M_Sigma⁻¹) *ᵥ v = 0 := by
      intro v
      have h0 : star v ⬝ᵥ ((Q⁻¹ * Omega0 * Q⁻¹ - M_Sigma⁻¹) *ᵥ v) = 0 := by
        rw [star_trivial]; exact hzero_quad v
      exact hPSD.dotProduct_mulVec_zero_iff.mp h0
    have hz : Q⁻¹ * Omega0 * Q⁻¹ - M_Sigma⁻¹ = 0 := by
      ext r q
      have h1 := congr_fun (hmul (Pi.single q 1)) r
      rw [Matrix.mulVec_single_one] at h1
      simpa only [Matrix.col_apply, Pi.zero_apply, Matrix.zero_apply] using h1
    exact (sub_eq_zero.mp hz).symm

/-! ### Result (11.8 equivalence of SUR and OLS with common regressors) -/

/-- ECON Result (11.8 equivalence of SUR and OLS with common regressors).
When regressors are common across equations (`X̄_i = commonDesignRow (X_i) = I_m ⊗ X_i'`), for any
nonsingular `m × m` weight matrix `W` (in particular `W = Σ̂⁻¹` for SUR and `W = Σ⁻¹` for GLS) and
nonsingular `∑_i X_i X_i'`, `(∑_i X̄_i' W X̄_i)⁻¹ (∑_i X̄_i' W Y_i) = (∑_i X̄_i' X̄_i)⁻¹ (∑_i X̄_i' Y_i)`,
so `β̂_sur = β̂_ols` identically in finite samples. -/
theorem result_11_8_equivalence_sur_ols_common {n m k : ℕ}
    (X : Fin n → Fin k → ℝ) (Y : Fin n → Fin m → ℝ)
    (W : Matrix (Fin m) (Fin m) ℝ)
    (hW : IsUnit W)
    (hXX : IsUnit (∑ i : Fin n, Matrix.vecMulVec (X i) (X i))) :
    let Xbar : Fin n → Matrix (Fin m) (Fin m × Fin k) ℝ := fun i => commonDesignRow (X i)
    (∑ i : Fin n, (Xbar i)ᵀ * W * Xbar i)⁻¹ *ᵥ (∑ i : Fin n, ((Xbar i)ᵀ * W) *ᵥ Y i) =
      (∑ i : Fin n, (Xbar i)ᵀ * Xbar i)⁻¹ *ᵥ (∑ i : Fin n, (Xbar i)ᵀ *ᵥ Y i) := by
  intro Xbar
  have hfactor_gram : (∑ i : Fin n, (Xbar i)ᵀ * W * Xbar i) =
      (W ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℝ)) * ∑ i : Fin n, (Xbar i)ᵀ * Xbar i := by
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [Xbar]
    rw [commonDesignRow_transpose_mul (X i) W, Matrix.mul_assoc]
  have hfactor_rhs : (∑ i : Fin n, ((Xbar i)ᵀ * W) *ᵥ Y i) =
      (W ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℝ)) *ᵥ ∑ i : Fin n, (Xbar i)ᵀ *ᵥ Y i := by
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [Xbar]
    rw [commonDesignRow_transpose_mul (X i) W, Matrix.mulVec_mulVec]
  have hdW : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det _).mp hW
  have hdXX : IsUnit (∑ i : Fin n, Matrix.vecMulVec (X i) (X i)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hXX
  let C : Matrix (Fin m × Fin k) (Fin m × Fin k) ℝ := W ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℝ)
  let D : Matrix (Fin m × Fin k) (Fin m × Fin k) ℝ := ∑ i : Fin n, (Xbar i)ᵀ * Xbar i
  have hC_unit : IsUnit C := by
    refine ⟨⟨C, W⁻¹ ⊗ₖ 1, ?_, ?_⟩, rfl⟩
    · dsimp [C]
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_nonsing_inv _ hdW, Matrix.mul_one,
        Matrix.one_kronecker_one]
    · dsimp [C]
      rw [← Matrix.mul_kronecker_mul, Matrix.nonsing_inv_mul _ hdW, Matrix.mul_one,
        Matrix.one_kronecker_one]
  let E_kr : Matrix (Fin m × Fin k) (Fin m × Fin k) ℝ :=
    (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ ∑ i : Fin n, Matrix.vecMulVec (X i) (X i)
  have hD_eq : D = E_kr := by
    dsimp [D, Xbar, E_kr]
    simp_rw [commonDesignRow_gram]
    ext ⟨j₁, a⟩ ⟨j₂, b⟩
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]
  have hD_unit : IsUnit D := by
    rw [hD_eq]
    refine ⟨⟨E_kr, (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ (∑ i, Matrix.vecMulVec (X i) (X i))⁻¹, ?_, ?_⟩, rfl⟩
    · dsimp [E_kr]
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_nonsing_inv _ hdXX,
        Matrix.one_kronecker_one]
    · dsimp [E_kr]
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.nonsing_inv_mul _ hdXX,
        Matrix.one_kronecker_one]
  have hdC : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det _).mp hC_unit
  rw [hfactor_gram, hfactor_rhs]
  change (C * D)⁻¹ *ᵥ (C *ᵥ ∑ i : Fin n, (Xbar i)ᵀ *ᵥ Y i) =
    D⁻¹ *ᵥ ∑ i : Fin n, (Xbar i)ᵀ *ᵥ Y i
  rw [Matrix.mul_inv_rev, ← Matrix.mulVec_mulVec _ D⁻¹ C⁻¹, Matrix.mulVec_mulVec _ C⁻¹ C,
    Matrix.nonsing_inv_mul _ hdC, Matrix.one_mulVec]

/-! ### Result (11.8 equivalence of SUR and OLS with diagonal error covariance) -/

/-- ECON Result (11.8 equivalence of SUR and OLS with diagonal error covariance).
When the error covariance matrix `Σ = diagonal d` is diagonal with nonzero diagonal entries
(`∀ j, d j ≠ 0`) and each equation Gram matrix `∑_i X_{ji} X_{ji}'` is nonsingular:
(1) `diagonal s * sysDesignRow x = sysDesignRow x * blockDiagonal' (fun j => s j • 1)` (correcting
the printed exponent to `s_j = σ_j⁻¹` when `d_j = σ_j²`).
(2) exact finite-sample GLS (or diagonal-restricted FGLS) coincides identically with systems OLS:
`(∑_i X̄_i' (diagonal d)⁻¹ X̄_i)⁻¹ (∑_i X̄_i' (diagonal d)⁻¹ Y_i) = (∑_i X̄_i' X̄_i)⁻¹ (∑_i X̄_i' Y_i)`.
(3) in population, `(𝔼[X̄' (diagonal d)⁻¹ X̄])⁻¹ = Q⁻¹ 𝔼[X̄' (diagonal d) X̄] Q⁻¹` (`V_β^* = V_β`). -/
theorem result_11_8_equivalence_sur_ols_diagonal {n m : ℕ} {k : Fin m → ℕ}
    (X : Fin n → ∀ j : Fin m, Fin (k j) → ℝ) (Y : Fin n → Fin m → ℝ)
    (d : Fin m → ℝ) (hd : ∀ j : Fin m, d j ≠ 0)
    (_hS : ∀ j : Fin m, IsUnit (∑ i : Fin n, Matrix.vecMulVec (X i j) (X i j))) :
    (∀ (s : Fin m → ℝ) (x : ∀ j : Fin m, Fin (k j) → ℝ),
      Matrix.diagonal s * sysDesignRow x =
        sysDesignRow x *
          Matrix.blockDiagonal' (fun j : Fin m => s j • (1 : Matrix (Fin (k j)) (Fin (k j)) ℝ))) ∧
    ((∑ i : Fin n, (sysDesignRow (X i))ᵀ * (Matrix.diagonal d)⁻¹ * sysDesignRow (X i))⁻¹ *ᵥ
        (∑ i : Fin n, ((sysDesignRow (X i))ᵀ * (Matrix.diagonal d)⁻¹) *ᵥ Y i) =
      (∑ i : Fin n, (sysDesignRow (X i))ᵀ * sysDesignRow (X i))⁻¹ *ᵥ
        (∑ i : Fin n, (sysDesignRow (X i))ᵀ *ᵥ Y i)) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
        (X0 : Ω → ∀ j : Fin m, Fin (k j) → ℝ),
      (∀ (j : Fin m) (a b : Fin (k j)), Integrable (fun ω => X0 ω j a * X0 ω j b) P) →
      (∀ j : Fin m, IsUnit (matExpect P (fun ω => Matrix.vecMulVec (X0 ω j) (X0 ω j)))) →
      let Q := matExpect P (fun ω => (sysDesignRow (X0 ω))ᵀ * sysDesignRow (X0 ω))
      (matExpect P (fun ω => (sysDesignRow (X0 ω))ᵀ * (Matrix.diagonal d)⁻¹ * sysDesignRow (X0 ω)))⁻¹ =
        Q⁻¹ * matExpect P (fun ω => (sysDesignRow (X0 ω))ᵀ * Matrix.diagonal d * sysDesignRow (X0 ω)) *
          Q⁻¹) := by
  have hintertwine : ∀ (s : Fin m → ℝ) (x : ∀ j : Fin m, Fin (k j) → ℝ),
      Matrix.diagonal s * sysDesignRow x =
        sysDesignRow x *
          Matrix.blockDiagonal' (fun j : Fin m => s j • (1 : Matrix (Fin (k j)) (Fin (k j)) ℝ)) := by
    intro s x
    ext r ⟨j, a⟩
    rw [Matrix.diagonal_mul, Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single a]
      · by_cases hjr : j = r <;> simp [sysDesignRow, hjr, Matrix.blockDiagonal'_apply_eq, mul_comm]
      · intro b _ hb
        simp [Matrix.blockDiagonal'_apply_eq, hb]
      · intro h; exact absurd (Finset.mem_univ a) h
    · intro j' _ hj'
      exact Finset.sum_eq_zero fun b _ => by simp [Matrix.blockDiagonal'_apply_ne _ _ _ hj']
    · intro h; exact absurd (Finset.mem_univ j) h
  have hdiag_inv : (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun j => (d j)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext j; exact mul_inv_cancel₀ (hd j)
  let D_inv : Matrix (Σ j : Fin m, Fin (k j)) (Σ j : Fin m, Fin (k j)) ℝ :=
    Matrix.blockDiagonal' (fun j : Fin m => (d j)⁻¹ • (1 : Matrix (Fin (k j)) (Fin (k j)) ℝ))
  have hD_unit : IsUnit D_inv := by
    refine (blockDiagonal'_inv_of_isUnit (S := fun j => (d j)⁻¹ • 1) (fun j => ?_)).1
    refine ⟨⟨(d j)⁻¹ • 1, d j • 1, ?_, ?_⟩, rfl⟩
    · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
        inv_mul_cancel₀ (hd j), one_smul]
    · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
        mul_inv_cancel₀ (hd j), one_smul]
  have hdD : IsUnit D_inv.det := (Matrix.isUnit_iff_isUnit_det _).mp hD_unit
  have hrow_pull : ∀ x : ∀ j : Fin m, Fin (k j) → ℝ,
      (sysDesignRow x)ᵀ * (Matrix.diagonal d)⁻¹ = D_inv * (sysDesignRow x)ᵀ := by
    intro x
    have ht := congr_arg Matrix.transpose (hintertwine (fun j => (d j)⁻¹) x)
    have hDsym : D_invᵀ = D_inv := by
      ext ⟨j₁, a⟩ ⟨j₂, b⟩
      by_cases hj : j₁ = j₂
      · subst hj; simp [D_inv, Matrix.blockDiagonal'_apply_eq, Matrix.one_apply, eq_comm]
      · simp [D_inv, Matrix.blockDiagonal'_apply_ne _ _ _ hj,
          Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hj)]
    rw [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.transpose_mul, hDsym] at ht
    rwa [hdiag_inv]
  refine ⟨hintertwine, ?_, ?_⟩
  · have hf1 : (∑ i : Fin n, (sysDesignRow (X i))ᵀ * (Matrix.diagonal d)⁻¹ * sysDesignRow (X i)) =
        D_inv * ∑ i : Fin n, (sysDesignRow (X i))ᵀ * sysDesignRow (X i) := by
      rw [Matrix.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [hrow_pull (X i), Matrix.mul_assoc]
    have hf2 : (∑ i : Fin n, ((sysDesignRow (X i))ᵀ * (Matrix.diagonal d)⁻¹) *ᵥ Y i) =
        D_inv *ᵥ ∑ i : Fin n, (sysDesignRow (X i))ᵀ *ᵥ Y i := by
      rw [Matrix.mulVec_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [hrow_pull (X i), Matrix.mulVec_mulVec]
    rw [hf1, hf2, Matrix.mul_inv_rev,
      ← Matrix.mulVec_mulVec _ (∑ i : Fin n, (sysDesignRow (X i))ᵀ * sysDesignRow (X i))⁻¹ D_inv⁻¹,
      Matrix.mulVec_mulVec _ D_inv⁻¹ D_inv,
      Matrix.nonsing_inv_mul _ hdD, Matrix.one_mulVec]
  · intro Ω _ P X0 _ hQj_unit Q
    let Q_j : ∀ j : Fin m, Matrix (Fin (k j)) (Fin (k j)) ℝ :=
      fun j => matExpect P (fun ω => Matrix.vecMulVec (X0 ω j) (X0 ω j))
    have hQ_blk : Q = Matrix.blockDiagonal' Q_j := by
      ext ⟨j₁, a⟩ ⟨j₂, b⟩
      simp only [Q, matExpect, Matrix.of_apply, sysDesignRow_gram]
      by_cases hj : j₁ = j₂
      · subst hj; simp [Q_j, matExpect, Matrix.blockDiagonal'_apply_eq]
      · simp [Matrix.blockDiagonal'_apply_ne _ _ _ hj]
    have hM_blk : matExpect P
        (fun ω => (sysDesignRow (X0 ω))ᵀ * (Matrix.diagonal d)⁻¹ * sysDesignRow (X0 ω)) =
        Matrix.blockDiagonal' (fun j => (d j)⁻¹ • Q_j j) := by
      ext ⟨j₁, a⟩ ⟨j₂, b⟩
      have hcell : ∀ ω, ((sysDesignRow (X0 ω))ᵀ * (Matrix.diagonal d)⁻¹ * sysDesignRow (X0 ω))
          ⟨j₁, a⟩ ⟨j₂, b⟩ =
          if j₁ = j₂ then (d j₁)⁻¹ * (X0 ω j₁ a * X0 ω j₂ b) else 0 := by
        intro ω
        rw [hrow_pull (X0 ω), Matrix.mul_assoc, sysDesignRow_gram]
        by_cases hj : j₁ = j₂
        · subst hj
          rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single j₁]
          · simp [D_inv, Matrix.blockDiagonal'_apply_eq, Matrix.one_apply, Matrix.vecMulVec_apply]
          · intro j' _ hj'
            exact Finset.sum_eq_zero fun c _ => by
              simp [D_inv, Matrix.blockDiagonal'_apply_ne _ _ _ hj'.symm]
          · intro h; exact absurd (Finset.mem_univ j₁) h
        · rw [Matrix.mul_apply, Fintype.sum_sigma]
          simp only [hj, ↓reduceIte]
          refine Finset.sum_eq_zero fun j' _ => Finset.sum_eq_zero fun c _ => ?_
          by_cases h1 : j₁ = j'
          · subst h1; simp [Matrix.blockDiagonal'_apply_ne _ _ _ hj]
          · simp [D_inv, Matrix.blockDiagonal'_apply_ne _ _ _ h1]
      simp only [matExpect, Matrix.of_apply, hcell]
      by_cases hj : j₁ = j₂
      · subst hj
        simp only [↓reduceIte, Q_j, matExpect, Matrix.blockDiagonal'_apply_eq, Matrix.smul_apply,
          Matrix.of_apply, Matrix.vecMulVec_apply, smul_eq_mul, integral_const_mul]
      · simp [hj, Matrix.blockDiagonal'_apply_ne _ _ _ hj]
    have hΩ_blk : matExpect P
        (fun ω => (sysDesignRow (X0 ω))ᵀ * Matrix.diagonal d * sysDesignRow (X0 ω)) =
        Matrix.blockDiagonal' (fun j => d j • Q_j j) := by
      ext ⟨j₁, a⟩ ⟨j₂, b⟩
      have hcell : ∀ ω, ((sysDesignRow (X0 ω))ᵀ * Matrix.diagonal d * sysDesignRow (X0 ω))
          ⟨j₁, a⟩ ⟨j₂, b⟩ =
          if j₁ = j₂ then d j₁ * (X0 ω j₁ a * X0 ω j₂ b) else 0 := by
        intro ω
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, sysDesignRow,
          Matrix.of_apply]
        rw [Finset.sum_eq_single j₂]
        · simp only [↓reduceIte]
          rw [Finset.sum_eq_single j₁]
          · by_cases hj : j₁ = j₂
            · subst hj; simp; ring
            · simp [hj]
          · intro r _ hr; simp [hr.symm]
          · intro h; exact absurd (Finset.mem_univ j₁) h
        · intro s _ hs; simp [hs.symm]
        · intro h; exact absurd (Finset.mem_univ j₂) h
      simp only [matExpect, Matrix.of_apply, hcell]
      by_cases hj : j₁ = j₂
      · subst hj
        simp only [↓reduceIte, Q_j, matExpect, Matrix.blockDiagonal'_apply_eq, Matrix.smul_apply,
          Matrix.of_apply, Matrix.vecMulVec_apply, smul_eq_mul, integral_const_mul]
      · simp [hj, Matrix.blockDiagonal'_apply_ne _ _ _ hj]
    obtain ⟨_, hQ_inv⟩ := blockDiagonal'_inv_of_isUnit hQj_unit
    have hdQj_unit : ∀ j : Fin m, IsUnit ((d j)⁻¹ • Q_j j) := by
      intro j
      have hdQ : IsUnit (Q_j j).det := (Matrix.isUnit_iff_isUnit_det _).mp (hQj_unit j)
      refine ⟨⟨(d j)⁻¹ • Q_j j, d j • (Q_j j)⁻¹, ?_, ?_⟩, rfl⟩
      · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ (hd j), one_smul,
          Matrix.mul_nonsing_inv _ hdQ]
      · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ (hd j), one_smul,
          Matrix.nonsing_inv_mul _ hdQ]
    obtain ⟨_, hM_inv⟩ := blockDiagonal'_inv_of_isUnit hdQj_unit
    rw [hM_blk, hM_inv, hQ_blk, hQ_inv, hΩ_blk, blockDiagonal'_mul_blockDiagonal',
      blockDiagonal'_mul_blockDiagonal']
    congr 1; funext j
    have hdQ : IsUnit (Q_j j).det := (Matrix.isUnit_iff_isUnit_det _).mp (hQj_unit j)
    rw [Ch07.matrix_smul_inv (inv_ne_zero (hd j)) (Q_j j), inv_inv, Matrix.mul_smul,
      Matrix.smul_mul]
    change d j • (Q_j j)⁻¹ = d j • ((Q_j j)⁻¹ * Q_j j * (Q_j j)⁻¹)
    rw [Matrix.nonsing_inv_mul _ hdQ, Matrix.one_mul]

/-! ### Result (11.9 Gaussian MLE first-order equations and equivalence to iterated SUR) -/

/-- ECON Result (11.9 Gaussian MLE first-order equations and equivalence to iterated SUR).
Gaussian precision-matrix profile maximization lemma: for any symmetric positive definite `m × m`
matrices `Sigma0` and `S`, `log(det S) - tr(S Sigma0) ≤ log(det Sigma0⁻¹) - m`, with equality if
and only if `S = Sigma0⁻¹`. -/
theorem gaussianPrecisionProfileMax {m : ℕ}
    {Sigma0 S : Matrix (Fin m) (Fin m) ℝ} (hSig0 : Sigma0.PosDef) (hS : S.PosDef) :
    Real.log S.det - Matrix.trace (S * Sigma0) ≤ Real.log (Sigma0⁻¹).det - (m : ℝ) ∧
      (Real.log S.det - Matrix.trace (S * Sigma0) = Real.log (Sigma0⁻¹).det - (m : ℝ) ↔
        S = Sigma0⁻¹) := by
  obtain ⟨H, lam, _, hHtH, _, hspec, _, _⟩ :=
    AppA.ordered_spectral_decomposition hSig0.isHermitian.isSymm
  have hlam_pos : ∀ i : Fin m, 0 < lam i := by
    intro i
    let v : Fin m → ℝ := H *ᵥ Pi.single i 1
    have hv_ne : v ≠ 0 := by
      intro h0
      have h1 : (Hᵀ *ᵥ v) i = 0 := by rw [h0, Matrix.mulVec_zero]; rfl
      rw [Matrix.mulVec_mulVec, hHtH, Matrix.one_mulVec, Pi.single_eq_same] at h1
      exact one_ne_zero h1
    have hp := hSig0.dotProduct_mulVec_pos hv_ne
    have hHtv : Hᵀ *ᵥ v = Pi.single i 1 := by
      dsimp [v]; rw [Matrix.mulVec_mulVec, hHtH, Matrix.one_mulVec]
    have hquad : v ⬝ᵥ (Sigma0 *ᵥ v) = lam i := by
      rw [hspec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hHtv,
        Matrix.diagonal_mulVec_single, mul_one]
      have hps : Pi.single i (lam i) = lam i • Pi.single i (1 : ℝ) := by
        ext j; simp [Pi.single_apply, mul_ite]
      rw [hps, Matrix.mulVec_smul]
      have hvv : v ⬝ᵥ v = 1 := by
        have hc := congr_fun (congr_fun hHtH i) i
        simpa [v, Matrix.mulVec_single_one, dotProduct, Matrix.mul_apply] using hc
      change v ⬝ᵥ (lam i • v) = lam i
      rw [dotProduct_smul, smul_eq_mul, hvv, mul_one]
    simpa [star_trivial, hquad] using hp
  let R : Matrix (Fin m) (Fin m) ℝ :=
    H * Matrix.diagonal (fun i => Real.sqrt (lam i)) * Hᵀ
  have hR_sym : Rᵀ = R := by
    dsimp [R]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hRR : R * R = Sigma0 := by
    dsimp [R]
    calc H * Matrix.diagonal (fun i => Real.sqrt (lam i)) * Hᵀ *
          (H * Matrix.diagonal (fun i => Real.sqrt (lam i)) * Hᵀ)
      _ = H * Matrix.diagonal (fun i => Real.sqrt (lam i)) * (Hᵀ * H) *
            Matrix.diagonal (fun i => Real.sqrt (lam i)) * Hᵀ := by simp only [Matrix.mul_assoc]
      _ = H * (Matrix.diagonal (fun i => Real.sqrt (lam i)) *
            Matrix.diagonal (fun i => Real.sqrt (lam i))) * Hᵀ := by
          rw [hHtH, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = H * Matrix.diagonal lam * Hᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
          have hd_eq : (fun i => Real.sqrt (lam i) * Real.sqrt (lam i)) = lam :=
            funext fun i => Real.mul_self_sqrt (hlam_pos i).le
          rw [hd_eq]
      _ = Sigma0 := hspec.symm
  have hdSig0_pos : 0 < Sigma0.det := hSig0.det_pos
  have hdS_pos : 0 < S.det := hS.det_pos
  have hR_unit : IsUnit R := by
    have hdetRR : R.det * R.det = Sigma0.det := by rw [← Matrix.det_mul, hRR]
    have hRdet_ne : R.det ≠ 0 := fun h0 => by rw [h0, zero_mul] at hdetRR; linarith
    exact (Matrix.isUnit_iff_isUnit_det R).mpr (Ne.isUnit hRdet_ne)
  let M : Matrix (Fin m) (Fin m) ℝ := R * S * R
  have hM_pd : M.PosDef := by
    have hinj : Function.Injective R.mulVec := Matrix.mulVec_injective_of_isUnit hR_unit
    have hc := hS.conjTranspose_mul_mul_same hinj
    rwa [conjTranspose_eq_transpose_of_trivial, hR_sym] at hc
  obtain ⟨U, μ, _, hUtU, hUUt, hM_spec, _, _⟩ :=
    AppA.ordered_spectral_decomposition hM_pd.isHermitian.isSymm
  have hμ_pos : ∀ i : Fin m, 0 < μ i := by
    intro i
    let v : Fin m → ℝ := U *ᵥ Pi.single i 1
    have hv_ne : v ≠ 0 := by
      intro h0
      have h1 : (Uᵀ *ᵥ v) i = 0 := by rw [h0, Matrix.mulVec_zero]; rfl
      rw [Matrix.mulVec_mulVec, hUtU, Matrix.one_mulVec, Pi.single_eq_same] at h1
      exact one_ne_zero h1
    have hp := hM_pd.dotProduct_mulVec_pos hv_ne
    have hUtv : Uᵀ *ᵥ v = Pi.single i 1 := by
      dsimp [v]; rw [Matrix.mulVec_mulVec, hUtU, Matrix.one_mulVec]
    have hquad : v ⬝ᵥ (M *ᵥ v) = μ i := by
      rw [hM_spec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUtv,
        Matrix.diagonal_mulVec_single, mul_one]
      have hps : Pi.single i (μ i) = μ i • Pi.single i (1 : ℝ) := by
        ext j; simp [Pi.single_apply, mul_ite]
      rw [hps, Matrix.mulVec_smul]
      have hvv : v ⬝ᵥ v = 1 := by
        have hc := congr_fun (congr_fun hUtU i) i
        simpa [v, Matrix.mulVec_single_one, dotProduct, Matrix.mul_apply] using hc
      change v ⬝ᵥ (μ i • v) = μ i
      rw [dotProduct_smul, smul_eq_mul, hvv, mul_one]
    simpa [star_trivial, hquad] using hp
  have hdet_M : M.det = S.det * Sigma0.det := by
    dsimp [M]
    rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hRR, mul_comm]
  have hdet_M_eig : M.det = ∏ i : Fin m, μ i := by
    rw [hM_spec, Matrix.det_mul_comm, ← Matrix.mul_assoc, hUtU, Matrix.one_mul, Matrix.det_diagonal]
  have htr_M : Matrix.trace (S * Sigma0) = ∑ i : Fin m, μ i := by
    rw [← hRR, ← Matrix.mul_assoc, Matrix.trace_mul_comm (S * R) R, ← Matrix.mul_assoc R S R]
    change M.trace = _
    rw [hM_spec, Matrix.trace_mul_comm (U * Matrix.diagonal μ) Uᵀ, ← Matrix.mul_assoc,
      hUtU, Matrix.one_mul, Matrix.trace_diagonal]
  have hlog_inv : Real.log (Sigma0⁻¹).det = -Real.log Sigma0.det := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', Real.log_inv]
  have hlog_M : Real.log S.det + Real.log Sigma0.det = ∑ i : Fin m, Real.log (μ i) := by
    rw [← Real.log_mul hdS_pos.ne' hdSig0_pos.ne', ← hdet_M, hdet_M_eig,
      Real.log_prod fun i _ => (hμ_pos i).ne']
  have hdiff : (Real.log S.det - Matrix.trace (S * Sigma0)) - (Real.log (Sigma0⁻¹).det - (m : ℝ)) =
      ∑ i : Fin m, (Real.log (μ i) - μ i + 1) := by
    have hm_sum : (m : ℝ) = ∑ _i : Fin m, (1 : ℝ) := by simp
    rw [hlog_inv, htr_M]
    have h1 : (Real.log S.det - ∑ i : Fin m, μ i) - (-Real.log Sigma0.det - (m : ℝ)) =
        (Real.log S.det + Real.log Sigma0.det) - (∑ i : Fin m, μ i) + (m : ℝ) := by ring
    rw [h1, hlog_M, hm_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  have hterm_le : ∀ i : Fin m, Real.log (μ i) - μ i + 1 ≤ 0 := fun i => by
    linarith [Real.log_le_sub_one_of_pos (hμ_pos i)]
  have hineq : Real.log S.det - Matrix.trace (S * Sigma0) ≤ Real.log (Sigma0⁻¹).det - (m : ℝ) := by
    linarith [Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) => hterm_le i, hdiff]
  refine ⟨hineq, ?_⟩
  constructor
  · intro heq
    have hsum0 : ∑ i : Fin m, (Real.log (μ i) - μ i + 1) = 0 := by linarith [hdiff, heq]
    have hall0 : ∀ i ∈ (Finset.univ : Finset (Fin m)), Real.log (μ i) - μ i + 1 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonpos fun i _ => hterm_le i).mp hsum0
    have hμ1 : ∀ i : Fin m, μ i = 1 := by
      intro i
      have h0 := hall0 i (Finset.mem_univ i)
      by_contra hne
      have hlt := Real.log_lt_sub_one_of_pos (hμ_pos i) hne
      linarith
    have hM1 : M = 1 := by
      have hdiag1 : Matrix.diagonal μ = 1 := by
        ext i j; by_cases h : i = j
        · subst h; simp [hμ1]
        · simp [h]
      rw [hM_spec, hdiag1, Matrix.mul_one, hUUt]
    have hdR : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR_unit
    have hS_eq : S = R⁻¹ * R⁻¹ := by
      calc S = (R⁻¹ * R) * S * (R * R⁻¹) := by
            rw [Matrix.nonsing_inv_mul _ hdR, Matrix.mul_nonsing_inv _ hdR,
              Matrix.one_mul, Matrix.mul_one]
        _ = R⁻¹ * (R * S * R) * R⁻¹ := by simp only [Matrix.mul_assoc]
        _ = R⁻¹ * R⁻¹ := by rw [show R * S * R = M from rfl, hM1, Matrix.mul_one]
    rw [hS_eq, ← Matrix.mul_inv_rev, hRR]
  · rintro rfl
    have hdSig0 : IsUnit Sigma0.det := (Matrix.isUnit_iff_isUnit_det _).mp hSig0.isUnit
    rw [Matrix.nonsing_inv_mul _ hdSig0, Matrix.trace_one, Fintype.card_fin]

private lemma sys_quad_trace_aux {n m : ℕ} (hn : 0 < n) {κ' : Type*} [Fintype κ']
    (Y : Fin n → Fin m → ℝ) (Xb : Fin n → Matrix (Fin m) κ' ℝ) (b : κ' → ℝ)
    (S : Matrix (Fin m) (Fin m) ℝ) :
    (∑ i : Fin n, (Y i - Xb i *ᵥ b) ⬝ᵥ (S *ᵥ (Y i - Xb i *ᵥ b))) =
      (n : ℝ) * Matrix.trace
        (S * ((n : ℝ)⁻¹ • ∑ i : Fin n, Matrix.vecMulVec (Y i - Xb i *ᵥ b) (Y i - Xb i *ᵥ b))) := by
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hn0, one_mul,
    Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [dotProduct, Matrix.mulVec, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.vecMulVec_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring

private lemma sys_beta_max_gen_aux {n m : ℕ} {κ' : Type*} [Fintype κ'] [DecidableEq κ']
    (Y : Fin n → Fin m → ℝ) (Xb : Fin n → Matrix (Fin m) κ' ℝ)
    (hG_pd : (∑ i : Fin n, (Xb i)ᵀ * Xb i).PosDef)
    (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef) :
    let G_S := ∑ i : Fin n, (Xb i)ᵀ * S * Xb i
    let b_hat := G_S⁻¹ *ᵥ (∑ i : Fin n, ((Xb i)ᵀ * S) *ᵥ Y i)
    G_S.PosDef ∧
    ∀ b : κ' → ℝ,
      sysGaussianLogLik Xb Y b S ≤ sysGaussianLogLik Xb Y b_hat S ∧
      (sysGaussianLogLik Xb Y b S = sysGaussianLogLik Xb Y b_hat S ↔ b = b_hat) := by
  intro G_S b_hat
  have hSsym : Sᵀ = S := by
    simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hS.isHermitian
  have hGS_pd : G_S.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v hv => ?_⟩
    · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
      ext p q
      simp only [G_S, Matrix.transpose_apply, Matrix.sum_apply, Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
      have hsr : S s r = S r s := congr_fun (congr_fun hSsym r) s
      rw [hsr]; ring
    · simp only [star_trivial]
      have hsum : v ⬝ᵥ (G_S *ᵥ v) = ∑ i : Fin n, (Xb i *ᵥ v) ⬝ᵥ (S *ᵥ (Xb i *ᵥ v)) := by
        dsimp [G_S]
        rw [Matrix.sum_mulVec, dotProduct_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          ← mulVec_dotProduct_eq_transpose]
      rw [hsum]
      have hGpos : 0 < v ⬝ᵥ ((∑ i : Fin n, (Xb i)ᵀ * Xb i) *ᵥ v) := by
        simpa [star_trivial] using hG_pd.dotProduct_mulVec_pos hv
      have hexists_i : ∃ i : Fin n, Xb i *ᵥ v ≠ 0 := by
        by_contra hall
        push Not at hall
        have h0 : v ⬝ᵥ ((∑ i : Fin n, (Xb i)ᵀ * Xb i) *ᵥ v) = 0 := by
          rw [Matrix.sum_mulVec, dotProduct_sum]
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [← Matrix.mulVec_mulVec, hall i, Matrix.mulVec_zero, dotProduct_zero]
        linarith
      obtain ⟨i₀, hi₀⟩ := hexists_i
      refine Finset.sum_pos' (fun i _ => ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
      · simpa [star_trivial] using hS.posSemidef.dotProduct_mulVec_nonneg (Xb i *ᵥ v)
      · simpa [star_trivial] using hS.dotProduct_mulVec_pos hi₀
  refine ⟨hGS_pd, fun b => ?_⟩
  have hdGS : IsUnit G_S.det := (Matrix.isUnit_iff_isUnit_det _).mp hGS_pd.isUnit
  have hnormal : ∑ i : Fin n, ((Xb i)ᵀ * S) *ᵥ (Y i - Xb i *ᵥ b_hat) = 0 := by
    have h1 : (∑ i : Fin n, ((Xb i)ᵀ * S) *ᵥ (Y i - Xb i *ᵥ b_hat)) =
        (∑ i : Fin n, ((Xb i)ᵀ * S) *ᵥ Y i) - G_S *ᵥ b_hat := by
      simp only [Matrix.mulVec_sub, Finset.sum_sub_distrib, G_S, Matrix.sum_mulVec,
        Matrix.mulVec_mulVec]
    rw [h1]
    dsimp [b_hat]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdGS, Matrix.one_mulVec, sub_self]
  have hrss_decomp : (∑ i : Fin n, (Y i - Xb i *ᵥ b) ⬝ᵥ (S *ᵥ (Y i - Xb i *ᵥ b))) =
      (∑ i : Fin n, (Y i - Xb i *ᵥ b_hat) ⬝ᵥ (S *ᵥ (Y i - Xb i *ᵥ b_hat))) +
        (b_hat - b) ⬝ᵥ (G_S *ᵥ (b_hat - b)) := by
    set δ := b_hat - b
    have hsplit : ∀ i : Fin n, Y i - Xb i *ᵥ b = (Y i - Xb i *ᵥ b_hat) + Xb i *ᵥ δ := by
      intro i; dsimp [δ]; rw [Matrix.mulVec_sub]; abel
    have hcross : ∑ i : Fin n,
        ((Y i - Xb i *ᵥ b_hat) ⬝ᵥ (S *ᵥ (Xb i *ᵥ δ)) +
          (Xb i *ᵥ δ) ⬝ᵥ (S *ᵥ (Y i - Xb i *ᵥ b_hat))) = 0 := by
      have hsym_i2 : ∀ i : Fin n,
          (Xb i *ᵥ δ) ⬝ᵥ (S *ᵥ (Y i - Xb i *ᵥ b_hat)) =
            δ ⬝ᵥ (((Xb i)ᵀ * S) *ᵥ (Y i - Xb i *ᵥ b_hat)) := by
        intro i
        rw [mulVec_dotProduct_eq_transpose, Matrix.mulVec_mulVec]
      have hsym_i : ∀ i : Fin n,
          (Y i - Xb i *ᵥ b_hat) ⬝ᵥ (S *ᵥ (Xb i *ᵥ δ)) =
            δ ⬝ᵥ (((Xb i)ᵀ * S) *ᵥ (Y i - Xb i *ᵥ b_hat)) := by
        intro i
        have h1 : (Y i - Xb i *ᵥ b_hat) ⬝ᵥ (S *ᵥ (Xb i *ᵥ δ)) =
            (Xb i *ᵥ δ) ⬝ᵥ (S *ᵥ (Y i - Xb i *ᵥ b_hat)) := by
          rw [dotProduct_comm, mulVec_dotProduct_eq_transpose, hSsym]
        rw [h1, hsym_i2 i]
      simp_rw [hsym_i, hsym_i2, ← two_mul, ← Finset.mul_sum, ← dotProduct_sum, hnormal,
        dotProduct_zero, mul_zero]
    have hquad_δ : ∑ i : Fin n, (Xb i *ᵥ δ) ⬝ᵥ (S *ᵥ (Xb i *ᵥ δ)) = δ ⬝ᵥ (G_S *ᵥ δ) := by
      dsimp [G_S]
      rw [Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mulVec_dotProduct_eq_transpose, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec (v := δ) ((Xb i)ᵀ * S) (Xb i)]
    calc ∑ i : Fin n, (Y i - Xb i *ᵥ b) ⬝ᵥ (S *ᵥ (Y i - Xb i *ᵥ b))
      _ = ∑ i : Fin n, ((Y i - Xb i *ᵥ b_hat) ⬝ᵥ (S *ᵥ (Y i - Xb i *ᵥ b_hat)) +
            ((Y i - Xb i *ᵥ b_hat) ⬝ᵥ (S *ᵥ (Xb i *ᵥ δ)) +
              (Xb i *ᵥ δ) ⬝ᵥ (S *ᵥ (Y i - Xb i *ᵥ b_hat))) +
            (Xb i *ᵥ δ) ⬝ᵥ (S *ᵥ (Xb i *ᵥ δ))) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hsplit i, Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct]; ring
      _ = (∑ i, (Y i - Xb i *ᵥ b_hat) ⬝ᵥ (S *ᵥ (Y i - Xb i *ᵥ b_hat))) + 0 + δ ⬝ᵥ (G_S *ᵥ δ) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hcross, hquad_δ]
      _ = _ := by ring
  have hll_diff : sysGaussianLogLik Xb Y b_hat S - sysGaussianLogLik Xb Y b S =
      (1 / 2 : ℝ) * ((b_hat - b) ⬝ᵥ (G_S *ᵥ (b_hat - b))) := by
    dsimp [sysGaussianLogLik]
    rw [hrss_decomp]; ring
  have hnn_δ : 0 ≤ (b_hat - b) ⬝ᵥ (G_S *ᵥ (b_hat - b)) := by
    simpa [star_trivial] using hGS_pd.posSemidef.dotProduct_mulVec_nonneg (b_hat - b)
  refine ⟨by linarith, ?_⟩
  constructor
  · intro heq
    have h0 : (b_hat - b) ⬝ᵥ (G_S *ᵥ (b_hat - b)) = 0 := by linarith [hll_diff, heq]
    by_contra hne
    have hsub_ne : b_hat - b ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have hpos := hGS_pd.dotProduct_mulVec_pos hsub_ne
    simp only [star_trivial] at hpos
    linarith
  · rintro rfl; rfl

/-- ECON Result (11.9 Gaussian MLE first-order equations and equivalence to iterated SUR).
Gaussian Maximum Likelihood Normal Equations, Monotonicity of Iterated SUR, and Exact Reduction to
OLS under Common Regressors:
(1) For any fixed `β` with positive definite `Σ̂(β) = n⁻¹ ∑_i (Y_i - X̄_i β)(Y_i - X̄_i β)'` (`0 < n`),
`S ↦ ℓ_n(β, S)` over `{S | S.PosDef}` achieves its unique global maximum at `S = Σ̂(β)⁻¹`, with
concentrated log-likelihood `-(n m / 2)(log(2π) + 1) - (n / 2) log(det Σ̂(β))`.
(2) For any fixed `S > 0` with `∑_i X̄_i' X̄_i > 0`, `β ↦ ℓ_n(β, S)` achieves its unique global
maximum at `β̂_gls(S) = (∑_i X̄_i' S X̄_i)⁻¹ (∑_i X̄_i' S Y_i)`, so every alternating-maximization
(iterated SUR) step monotonically increases `ℓ_n`, and `(β̂, Ŝ)` is a coordinatewise global maximizer
if and only if `β̂ = β̂_gls(Ŝ)` and `Ŝ⁻¹ = Σ̂(β̂)`.
(3) Under common regressors `X̄_i = commonDesignRow (X_i)` with `(∑_i X_i X_i').PosDef` and
`Σ̂(β̂_ols).PosDef`, `(β̂_ols, Σ̂(β̂_ols)⁻¹)` is the unique global maximizer of `ℓ_n(β, S)` over all
`β` and all `S > 0`. -/
theorem result_11_9_gaussian_mle_first_order {n m : ℕ} (hn : 0 < n)
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (Xbar : Fin n → Matrix (Fin m) κ ℝ) (Y : Fin n → Fin m → ℝ) :
    let sigHat : (κ → ℝ) → Matrix (Fin m) (Fin m) ℝ := fun β =>
      (n : ℝ)⁻¹ • ∑ i : Fin n, Matrix.vecMulVec (Y i - Xbar i *ᵥ β) (Y i - Xbar i *ᵥ β)
    let betaGLS : Matrix (Fin m) (Fin m) ℝ → (κ → ℝ) := fun S =>
      (∑ i : Fin n, (Xbar i)ᵀ * S * Xbar i)⁻¹ *ᵥ (∑ i : Fin n, ((Xbar i)ᵀ * S) *ᵥ Y i)
    -- (1) Exact concentration over precision matrix S > 0
    (∀ (β : κ → ℝ) (S : Matrix (Fin m) (Fin m) ℝ),
      (sigHat β).PosDef → S.PosDef →
        sysGaussianLogLik Xbar Y β S ≤ sysGaussianLogLik Xbar Y β (sigHat β)⁻¹ ∧
        (sysGaussianLogLik Xbar Y β S = sysGaussianLogLik Xbar Y β (sigHat β)⁻¹ ↔
          S = (sigHat β)⁻¹) ∧
        sysGaussianLogLik Xbar Y β (sigHat β)⁻¹ =
          -((n : ℝ) * (m : ℝ) / 2) * (Real.log (2 * Real.pi) + 1) -
            ((n : ℝ) / 2) * Real.log (sigHat β).det) ∧
    -- (2) Unique maximization over β for fixed S > 0, iterated SUR monotonicity & normal equations
    ((∑ i : Fin n, (Xbar i)ᵀ * Xbar i).PosDef →
      ∀ (S : Matrix (Fin m) (Fin m) ℝ), S.PosDef →
        (∑ i : Fin n, (Xbar i)ᵀ * S * Xbar i).PosDef ∧
        ∀ β : κ → ℝ,
          sysGaussianLogLik Xbar Y β S ≤ sysGaussianLogLik Xbar Y (betaGLS S) S ∧
          (sysGaussianLogLik Xbar Y β S = sysGaussianLogLik Xbar Y (betaGLS S) S ↔
            β = betaGLS S)) ∧
    -- (3) Under common regressors, (β̂_ols, Σ̂_ols⁻¹) is the unique global Gaussian MLE
    (∀ {k_c : ℕ} (X_c : Fin n → Fin k_c → ℝ),
      (∑ i : Fin n, Matrix.vecMulVec (X_c i) (X_c i)).PosDef →
      let Xb_c : Fin n → Matrix (Fin m) (Fin m × Fin k_c) ℝ := fun i => commonDesignRow (X_c i)
      let b_ols : Fin m × Fin k_c → ℝ :=
        (∑ i : Fin n, (Xb_c i)ᵀ * Xb_c i)⁻¹ *ᵥ (∑ i : Fin n, (Xb_c i)ᵀ *ᵥ Y i)
      let S_ols_hat : Matrix (Fin m) (Fin m) ℝ :=
        (n : ℝ)⁻¹ • ∑ i : Fin n, Matrix.vecMulVec (Y i - Xb_c i *ᵥ b_ols) (Y i - Xb_c i *ᵥ b_ols)
      S_ols_hat.PosDef →
      ∀ (β : Fin m × Fin k_c → ℝ) (S : Matrix (Fin m) (Fin m) ℝ), S.PosDef →
        sysGaussianLogLik Xb_c Y β S ≤ sysGaussianLogLik Xb_c Y b_ols S_ols_hat⁻¹ ∧
        (sysGaussianLogLik Xb_c Y β S = sysGaussianLogLik Xb_c Y b_ols S_ols_hat⁻¹ ↔
          β = b_ols ∧ S = S_ols_hat⁻¹)) := by
  intro sigHat betaGLS
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine ⟨?_, ?_, ?_⟩
  · intro β S hSig_pd hS_pd
    obtain ⟨hle, heq_iff⟩ := gaussianPrecisionProfileMax hSig_pd hS_pd
    have hll_eq : ∀ S' : Matrix (Fin m) (Fin m) ℝ,
        sysGaussianLogLik Xbar Y β S' =
          -((n : ℝ) * (m : ℝ) / 2) * Real.log (2 * Real.pi) +
            ((n : ℝ) / 2) * (Real.log S'.det - Matrix.trace (S' * sigHat β)) := by
      intro S'
      dsimp [sysGaussianLogLik]
      rw [sys_quad_trace_aux hn Y Xbar β S']; dsimp [sigHat]; ring
    have hconc : sysGaussianLogLik Xbar Y β (sigHat β)⁻¹ =
        -((n : ℝ) * (m : ℝ) / 2) * (Real.log (2 * Real.pi) + 1) -
          ((n : ℝ) / 2) * Real.log (sigHat β).det := by
      rw [hll_eq (sigHat β)⁻¹]
      have hd : IsUnit (sigHat β).det := (Matrix.isUnit_iff_isUnit_det _).mp hSig_pd.isUnit
      rw [Matrix.nonsing_inv_mul _ hd, Matrix.trace_one, Fintype.card_fin,
        Matrix.det_nonsing_inv, Ring.inverse_eq_inv', Real.log_inv]
      ring
    refine ⟨?_, ?_, hconc⟩
    · rw [hll_eq S, hll_eq (sigHat β)⁻¹]
      have hd : IsUnit (sigHat β).det := (Matrix.isUnit_iff_isUnit_det _).mp hSig_pd.isUnit
      rw [Matrix.nonsing_inv_mul _ hd, Matrix.trace_one, Fintype.card_fin]
      nlinarith
    · rw [← heq_iff, hll_eq S, hll_eq (sigHat β)⁻¹]
      have hd : IsUnit (sigHat β).det := (Matrix.isUnit_iff_isUnit_det _).mp hSig_pd.isUnit
      rw [Matrix.nonsing_inv_mul _ hd, Matrix.trace_one, Fintype.card_fin]
      constructor <;> intro h <;> nlinarith
  · intro hG_pd S hS_pd
    exact sys_beta_max_gen_aux Y Xbar hG_pd S hS_pd
  · intro k_c X_c hXX_pd Xb_c b_ols S_ols_hat hSols_pd β S hS_pd
    have hGc_pd : (∑ i : Fin n, (Xb_c i)ᵀ * Xb_c i).PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨?_, fun v hv => ?_⟩
      · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
        ext p q; simp [Matrix.sum_apply, Matrix.mul_apply, mul_comm]
      · simp only [star_trivial]
        let vj : Fin m → Fin k_c → ℝ := fun j a => v (j, a)
        have hex : ∃ j : Fin m, vj j ≠ 0 := by
          by_contra hall; push Not at hall; apply hv; ext ⟨j, a⟩; exact congr_fun (hall j) a
        have hsum_j : v ⬝ᵥ ((∑ i : Fin n, (Xb_c i)ᵀ * Xb_c i) *ᵥ v) =
            ∑ j : Fin m, vj j ⬝ᵥ ((∑ i : Fin n, Matrix.vecMulVec (X_c i) (X_c i)) *ᵥ vj j) := by
          have hGc_kr : (∑ i : Fin n, (Xb_c i)ᵀ * Xb_c i) =
              (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ ∑ i : Fin n, Matrix.vecMulVec (X_c i) (X_c i) := by
            dsimp [Xb_c]; simp_rw [commonDesignRow_gram]
            ext ⟨j₁, a⟩ ⟨j₂, b⟩; simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]
          rw [hGc_kr]
          simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
            Matrix.one_apply]
          refine Finset.sum_congr rfl fun j₁ _ => ?_
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_eq_single j₁]
          · simp [vj]
          · intro j₂ _ hj₂
            exact Finset.sum_eq_zero fun b _ => by simp [hj₂.symm]
          · intro h0; exact absurd (Finset.mem_univ j₁) h0
        rw [hsum_j]
        obtain ⟨j₀, hj₀⟩ := hex
        refine Finset.sum_pos' (fun j _ => ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
        · simpa [star_trivial] using hXX_pd.posSemidef.dotProduct_mulVec_nonneg (vj j)
        · simpa [star_trivial] using hXX_pd.dotProduct_mulVec_pos hj₀
    have hgls_eq_ols :
        (∑ i : Fin n, (Xb_c i)ᵀ * S * Xb_c i)⁻¹ *ᵥ (∑ i : Fin n, ((Xb_c i)ᵀ * S) *ᵥ Y i) = b_ols :=
      result_11_8_equivalence_sur_ols_common X_c Y S hS_pd.isUnit hXX_pd.isUnit
    obtain ⟨_, hbeta_S⟩ := sys_beta_max_gen_aux Y Xb_c hGc_pd S hS_pd
    have hb_step := hbeta_S β
    rw [hgls_eq_ols] at hb_step
    obtain ⟨hS_le, hS_iff⟩ := gaussianPrecisionProfileMax hSols_pd hS_pd
    have hll_b : ∀ S' : Matrix (Fin m) (Fin m) ℝ,
        sysGaussianLogLik Xb_c Y b_ols S' =
          -((n : ℝ) * (m : ℝ) / 2) * Real.log (2 * Real.pi) +
            ((n : ℝ) / 2) * (Real.log S'.det - Matrix.trace (S' * S_ols_hat)) := by
      intro S'
      dsimp [sysGaussianLogLik]
      rw [sys_quad_trace_aux hn Y Xb_c b_ols S']; dsimp [S_ols_hat]; ring
    have hdSols : IsUnit S_ols_hat.det := (Matrix.isUnit_iff_isUnit_det _).mp hSols_pd.isUnit
    have hS_step_le : sysGaussianLogLik Xb_c Y b_ols S ≤
        sysGaussianLogLik Xb_c Y b_ols S_ols_hat⁻¹ := by
      rw [hll_b S, hll_b S_ols_hat⁻¹, Matrix.nonsing_inv_mul _ hdSols, Matrix.trace_one,
        Fintype.card_fin]
      nlinarith
    have hS_step_iff : sysGaussianLogLik Xb_c Y b_ols S =
        sysGaussianLogLik Xb_c Y b_ols S_ols_hat⁻¹ ↔ S = S_ols_hat⁻¹ := by
      rw [← hS_iff, hll_b S, hll_b S_ols_hat⁻¹, Matrix.nonsing_inv_mul _ hdSols,
        Matrix.trace_one, Fintype.card_fin]
      constructor <;> intro h <;> nlinarith
    refine ⟨hb_step.1.trans hS_step_le, ?_⟩
    constructor
    · intro heq
      have h1 : sysGaussianLogLik Xb_c Y β S = sysGaussianLogLik Xb_c Y b_ols S :=
        le_antisymm hb_step.1 (by linarith [heq, hS_step_le])
      have h2 : sysGaussianLogLik Xb_c Y b_ols S = sysGaussianLogLik Xb_c Y b_ols S_ols_hat⁻¹ :=
        by linarith [heq, h1]
      exact ⟨hb_step.2.mp h1, hS_step_iff.mp h2⟩
    · rintro ⟨rfl, rfl⟩; rfl

end Hansen_METRICS.Ch11
