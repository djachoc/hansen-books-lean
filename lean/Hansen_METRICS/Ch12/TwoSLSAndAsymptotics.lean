import Hansen_METRICS.AppA
import Hansen_METRICS.AppB
import Hansen_METRICS.Ch02
import Hansen_METRICS.Ch03
import Hansen_METRICS.Ch04
import Hansen_METRICS.Ch05
import Hansen_METRICS.Ch05.NormalDistributionsAndMLE
import Hansen_METRICS.Ch06
import Hansen_METRICS.Ch07
import StatLean.CausalInference.IV.LinearIV
import Hansen_PSE.Ch05
import Hansen_PSE.Ch05.UnivariateNormalAndMills
import Hansen_PSE.Ch05.MultivariateNormal
import Hansen_PSE.Ch05.QuadraticFormsAndRatios
import Hansen_PSE.Ch07
import Hansen_PSE.Ch08
import Hansen_PSE.Ch09
import Hansen_PSE.Common.NoncentralChiSq
import Hansen_PSE.Common.MultivariateGaussian
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.ProductMeasure

/-!
Hansen (2022) Chapter 12, Part A: Instrumental Variables, 2SLS, LIML, Kinal Moments & Bootstrap.

Formalizes Sections 12.1-12.24:
OLS endogeneity bias, reduced-form rank identification, demeaned IV and Wald binary-IV formulas,
reduction of 2SLS to IV under just-identification, `k`-class representation and asymptotic
equivalence of LIML, `Assumption12_1` and `Assumption12_2`, consistency and asymptotic normality
of 2SLS, monotonicity of homoskedastic 2SLS variance in the instrument set, invalidity of naive
second-stage OLS residuals, covariance matrix estimation, delta-method and Wald inference,
Kinal's exact finite-sample moment theorem for 2SLS, Hahn's pairs bootstrap for 2SLS, and
infinite bootstrap variance under fewer than two overidentifying restrictions.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal NNReal Topology RealInnerProductSpace Matrix.Norms.Frobenius MatrixOrder

namespace Hansen_METRICS.Ch12

open Hansen_PSE.Common

/-! ### Core Population and Sample Instrumental Variables Definitions -/

/-- ECON Definition 12.1.
Population cross-moment matrix `Q_{UV} = E[U V'] : Matrix (Fin m) (Fin p) ℝ`. -/
def popCrossMat {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {m p : ℕ}
    (U₀ : Ω → EuclideanSpace ℝ (Fin m)) (V₀ : Ω → EuclideanSpace ℝ (Fin p)) :
    Matrix (Fin m) (Fin p) ℝ :=
  Matrix.of fun a b => ∫ ω, U₀ ω a * V₀ ω b ∂P

/-- ECON Definition (12.2 structural equation and endogeneity).
Structural equation error `e_i = Y_{1,i} - ⟪X_i, β⟫` at observation `i` for structural
parameter `β`. -/
def structError {Ω : Type*} {k : ℕ}
    (Y₁ : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (β : EuclideanSpace ℝ (Fin k)) (i : ℕ) (ω : Ω) : ℝ :=
  Y₁ i ω - ⟪X i ω, β⟫

/-- ECON Assumption 12.2.
Population instrument-error second-moment matrix `Ω = E[Z Z' e²]` for `e = Y₁ - ⟪X, β⟫`. -/
def scoreCov2SLS {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k ℓ : ℕ}
    (Y₁₀ : Ω → ℝ) (X₀ : Ω → EuclideanSpace ℝ (Fin k))
    (Z₀ : Ω → EuclideanSpace ℝ (Fin ℓ)) (β : EuclideanSpace ℝ (Fin k)) :
    Matrix (Fin ℓ) (Fin ℓ) ℝ :=
  Matrix.of fun a b => ∫ ω, Z₀ ω a * Z₀ ω b * (Y₁₀ ω - ⟪X₀ ω, β⟫) ^ 2 ∂P

/-- ECON Theorem 12.2.
Population structural error second moment `σ² = E[(Y₁ - ⟪X, β⟫)²]`. -/
def popStructErrorVar {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k : ℕ}
    (Y₁₀ : Ω → ℝ) (X₀ : Ω → EuclideanSpace ℝ (Fin k))
    (β : EuclideanSpace ℝ (Fin k)) : ℝ :=
  ∫ ω, (Y₁₀ ω - ⟪X₀ ω, β⟫) ^ 2 ∂P

/-- ECON Theorem 12.2.
Population 2SLS sandwich asymptotic covariance matrix
`V_β = (Q_{XZ} Q_{ZZ}⁻¹ Q_{ZX})⁻¹ (Q_{XZ} Q_{ZZ}⁻¹ Ω Q_{ZZ}⁻¹ Q_{ZX}) (Q_{XZ} Q_{ZZ}⁻¹ Q_{ZX})⁻¹`. -/
def asympVar2SLS {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k ℓ : ℕ}
    (Y₁₀ : Ω → ℝ) (X₀ : Ω → EuclideanSpace ℝ (Fin k))
    (Z₀ : Ω → EuclideanSpace ℝ (Fin ℓ)) (β : EuclideanSpace ℝ (Fin k)) :
    Matrix (Fin k) (Fin k) ℝ :=
  let QXZ := popCrossMat P X₀ Z₀
  let QZZ := popCrossMat P Z₀ Z₀
  let QZX := popCrossMat P Z₀ X₀
  let M := (QXZ * QZZ⁻¹ * QZX)⁻¹
  M * (QXZ * QZZ⁻¹ * scoreCov2SLS P Y₁₀ X₀ Z₀ β * QZZ⁻¹ * QZX) * M

/-- ECON Theorem 12.3.
Homoskedastic population 2SLS asymptotic covariance counterpart
`V_β⁰ = E[e²] • (Q_{XZ} Q_{ZZ}⁻¹ Q_{ZX})⁻¹`. -/
def asympVar2SLSHomo {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k ℓ : ℕ}
    (Y₁₀ : Ω → ℝ) (X₀ : Ω → EuclideanSpace ℝ (Fin k))
    (Z₀ : Ω → EuclideanSpace ℝ (Fin ℓ)) (β : EuclideanSpace ℝ (Fin k)) :
    Matrix (Fin k) (Fin k) ℝ :=
  popStructErrorVar P Y₁₀ X₀ β •
    (popCrossMat P X₀ Z₀ * (popCrossMat P Z₀ Z₀)⁻¹ * popCrossMat P Z₀ X₀)⁻¹

/-- ECON Definition (12.18 homoskedastic and heteroskedasticity-robust 2SLS covariance matrix estimators).
Sample cross-moment matrix `Q̂_{UV} = n⁻¹ ∑_{i < n} U_i V_i'`. -/
def sampleCrossMat {Ω : Type*} {m p : ℕ}
    (U : ℕ → Ω → EuclideanSpace ℝ (Fin m)) (V : ℕ → Ω → EuclideanSpace ℝ (Fin p))
    (n : ℕ) (ω : Ω) : Matrix (Fin m) (Fin p) ℝ :=
  (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Matrix.of fun a b => U i ω a * V i ω b

/-- ECON Definition (12.12 two-stage least squares estimator).
Two-stage least squares estimator
`β̂_{2sls} = (Q̂_{XZ} Q̂_{ZZ}⁻¹ Q̂_{ZX})⁻¹ Q̂_{XZ} Q̂_{ZZ}⁻¹ Q̂_{ZY₁}`. -/
def twoSLSEstimator {Ω : Type*} {k ℓ : ℕ}
    (Y₁ : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)) (n : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin k) :=
  let QXZ := sampleCrossMat X Z n ω
  let QZZ := sampleCrossMat Z Z n ω
  let QZX := sampleCrossMat Z X n ω
  let QZY := Ch07.sampleCross Z Y₁ n ω
  WithLp.toLp 2 (((QXZ * QZZ⁻¹ * QZX)⁻¹ * QXZ * QZZ⁻¹) *ᵥ QZY.ofLp)

/-- ECON Definition (12.12 projection-matrix and fitted-value representations of 2SLS).
Structural 2SLS residual `ê_i = Y_{1,i} - ⟪X_i, β̂_{2sls}⟫`. -/
def twoSLSResidual {Ω : Type*} {k ℓ : ℕ}
    (Y₁ : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)) (n i : ℕ) (ω : Ω) : ℝ :=
  Y₁ i ω - ⟪X i ω, twoSLSEstimator Y₁ X Z n ω⟫

/-- ECON Definition (12.18 homoskedastic and heteroskedasticity-robust 2SLS covariance matrix estimators).
Sample 2SLS residual variance estimator `σ̂² = n⁻¹ ∑_{i < n} ê_i²`. -/
def sigmaHatSq2SLS {Ω : Type*} {k ℓ : ℕ}
    (Y₁ : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)) (n : ℕ) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (twoSLSResidual Y₁ X Z n i ω) ^ 2

/-- ECON Definition (12.18 homoskedastic and heteroskedasticity-robust 2SLS covariance matrix estimators).
Sample 2SLS score-covariance estimator `Ω̂ = n⁻¹ ∑_{i < n} Z_i Z_i' ê_i²`. -/
def omegaHat2SLS {Ω : Type*} {k ℓ : ℕ}
    (Y₁ : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)) (n : ℕ) (ω : Ω) :
    Matrix (Fin ℓ) (Fin ℓ) ℝ :=
  (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
    (twoSLSResidual Y₁ X Z n i ω) ^ 2 • Matrix.of fun a b => Z i ω a * Z i ω b

/-- ECON Definition (12.18 homoskedastic and heteroskedasticity-robust 2SLS covariance matrix estimators).
Heteroskedasticity-robust 2SLS asymptotic covariance matrix estimator `V̂_β` (12.40). -/
def varHat2SLS {Ω : Type*} {k ℓ : ℕ}
    (Y₁ : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)) (n : ℕ) (ω : Ω) :
    Matrix (Fin k) (Fin k) ℝ :=
  let QXZ := sampleCrossMat X Z n ω
  let QZZ := sampleCrossMat Z Z n ω
  let QZX := sampleCrossMat Z X n ω
  let M := (QXZ * QZZ⁻¹ * QZX)⁻¹
  M * (QXZ * QZZ⁻¹ * omegaHat2SLS Y₁ X Z n ω * QZZ⁻¹ * QZX) * M

/-- ECON Definition (12.18 homoskedastic and heteroskedasticity-robust 2SLS covariance matrix estimators).
Homoskedastic 2SLS asymptotic covariance matrix estimator
`V̂_β⁰ = σ̂² • (Q̂_{XZ} Q̂_{ZZ}⁻¹ Q̂_{ZX})⁻¹`. -/
def varHat2SLSHomo {Ω : Type*} {k ℓ : ℕ}
    (Y₁ : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)) (n : ℕ) (ω : Ω) :
    Matrix (Fin k) (Fin k) ℝ :=
  sigmaHatSq2SLS Y₁ X Z n ω •
    (sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹ * sampleCrossMat Z X n ω)⁻¹

/-- ECON Definition (12.9 instrumental variables and indirect least squares estimators).
Deterministic sample-matrix just-identified IV estimator `β̂_{iv} = (Z' X)⁻¹ Z' Y₁` (12.24). -/
def ivMat {n k : ℕ} (X Z : Matrix (Fin n) (Fin k) ℝ) (Y₁ : Fin n → ℝ) : Fin k → ℝ :=
  (Zᵀ * X)⁻¹ *ᵥ (Zᵀ *ᵥ Y₁)

/-- ECON Definition (12.12 two-stage least squares estimator).
Deterministic sample-matrix 2SLS estimator
`β̂_{2sls} = (X' Z (Z' Z)⁻¹ Z' X)⁻¹ X' Z (Z' Z)⁻¹ Z' Y₁` (12.29). -/
def twoSLSMat {n k ℓ : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (Z : Matrix (Fin n) (Fin ℓ) ℝ)
    (Y₁ : Fin n → ℝ) : Fin k → ℝ :=
  (Xᵀ * Z * (Zᵀ * Z)⁻¹ * Zᵀ * X)⁻¹ *ᵥ ((Xᵀ * Z * (Zᵀ * Z)⁻¹ * Zᵀ) *ᵥ Y₁)

/-- ECON Definition (12.13 k-class estimator and IV representation of LIML).
Deterministic sample-matrix k-class estimator
`β̂_κ = (X' (I_n - κ M_Z) X)⁻¹ X' (I_n - κ M_Z) Y₁` (12.37). -/
def kClassMat {n k ℓ : ℕ} (κ : ℝ) (X : Matrix (Fin n) (Fin k) ℝ)
    (Z : Matrix (Fin n) (Fin ℓ) ℝ) (Y₁ : Fin n → ℝ) : Fin k → ℝ :=
  let MZ : Matrix (Fin n) (Fin n) ℝ := 1 - Z * (Zᵀ * Z)⁻¹ * Zᵀ
  (Xᵀ * (1 - κ • MZ) * X)⁻¹ *ᵥ ((Xᵀ * (1 - κ • MZ)) *ᵥ Y₁)

/-- ECON Definition (12.5 included and excluded exogenous variables and identification order).
Horizontal column concatenation `[A, B] : Matrix (Fin n) (Fin (m₁ + m₂)) ℝ`. -/
def stackCols {n m₁ m₂ : ℕ} (A : Matrix (Fin n) (Fin m₁) ℝ) (B : Matrix (Fin n) (Fin m₂) ℝ) :
    Matrix (Fin n) (Fin (m₁ + m₂)) ℝ :=
  Matrix.of fun i j =>
    if h : j.1 < m₁ then A i ⟨j.1, h⟩ else B i ⟨j.1 - m₁, by omega⟩

/-- ECON Definition (12.13 limited information maximum likelihood estimator).
Stacked endogenous matrix `Y⃗ = [Y₁, Y₂] : Matrix (Fin n) (Fin (1 + k₂)) ℝ`. -/
def endogMat {n k₂ : ℕ} (Y₁ : Fin n → ℝ) (Y₂ : Matrix (Fin n) (Fin k₂) ℝ) :
    Matrix (Fin n) (Fin (1 + k₂)) ℝ :=
  stackCols (Matrix.of fun i _ => Y₁ i) Y₂

/-- ECON Definition (12.12 projection-matrix and fitted-value representations of 2SLS).
Orthogonal projection matrix `P_A = A (A' A)⁻¹ A'`. -/
def projMat {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  A * (Aᵀ * A)⁻¹ * Aᵀ

/-- ECON Definition (12.13 limited information maximum likelihood estimator).
Residual-maker matrix `M_A = I_n - A (A' A)⁻¹ A'`. -/
def annihMat {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - projMat A

/-- ECON Result (12.19 asymptotic equivalence of LIML and 2SLS).
Shifted LIML minimum generalized Rayleigh quotient
`μ̂ = inf { (γ' Y⃗' P₂ Y⃗ γ) / (γ' Y⃗' M_Z Y⃗ γ) | γ' Y⃗' M_Z Y⃗ γ > 0 }`, where
`P₂ = M₁ Z₂ (Z₂' M₁ Z₂)⁻¹ Z₂' M₁`. -/
def limlMuMat {n k₁ k₂ ℓ₂ : ℕ} (Y₁ : Fin n → ℝ) (Z₁ : Matrix (Fin n) (Fin k₁) ℝ)
    (Y₂ : Matrix (Fin n) (Fin k₂) ℝ) (Z₂ : Matrix (Fin n) (Fin ℓ₂) ℝ) : ℝ :=
  let Z := stackCols Z₁ Z₂
  let Yvec := endogMat Y₁ Y₂
  let M₁ := annihMat Z₁
  let MZ := annihMat Z
  let P₂ := projMat (M₁ * Z₂)
  let W₂ := Yvecᵀ * P₂ * Yvec
  let WZ := Yvecᵀ * MZ * Yvec
  sInf {r : ℝ | ∃ γ : Fin (1 + k₂) → ℝ,
    0 < γ ⬝ᵥ (WZ *ᵥ γ) ∧ r = (γ ⬝ᵥ (W₂ *ᵥ γ)) / (γ ⬝ᵥ (WZ *ᵥ γ))}

/-- ECON Result (12.13 k-class representation of the LIML estimator).
LIML minimum generalized eigenvalue `κ̂ = 1 + μ̂` (equal to
`inf { (γ' Y⃗' M₁ Y⃗ γ) / (γ' Y⃗' M_Z Y⃗ γ) | γ ≠ 0 }` whenever `(Z' Z).PosDef` and
`(Y⃗' M_Z Y⃗).PosDef`). -/
def limlKappaMat {n k₁ k₂ ℓ₂ : ℕ} (Y₁ : Fin n → ℝ) (Z₁ : Matrix (Fin n) (Fin k₁) ℝ)
    (Y₂ : Matrix (Fin n) (Fin k₂) ℝ) (Z₂ : Matrix (Fin n) (Fin ℓ₂) ℝ) : ℝ :=
  1 + limlMuMat Y₁ Z₁ Y₂ Z₂

/-! ### Internal Algebraic & Measure-Theoretic Helpers -/

private lemma tendstoInMeasure_const_unique {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E]
    {f : ℕ → Ω → E} {a b : E}
    (ha : TendstoInMeasure P f atTop (fun _ => a))
    (hb : TendstoInMeasure P f atTop (fun _ => b)) : a = b := by
  by_contra hab
  have hpos : 0 < ‖a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
  set ε : ℝ := ‖a - b‖ / 2
  have hε : 0 < ε := half_pos hpos
  rw [tendstoInMeasure_iff_norm] at ha hb
  have hsum : Tendsto (fun n => P {ω | ε ≤ ‖f n ω - a‖} + P {ω | ε ≤ ‖f n ω - b‖})
      atTop (𝓝 0) := by
    simpa using (ha ε hε).add (hb ε hε)
  have hone : ∀ n : ℕ, (1 : ℝ≥0∞) ≤ P {ω | ε ≤ ‖f n ω - a‖} + P {ω | ε ≤ ‖f n ω - b‖} := by
    intro n
    have huniv : (Set.univ : Set Ω) ⊆ {ω | ε ≤ ‖f n ω - a‖} ∪ {ω | ε ≤ ‖f n ω - b‖} := by
      intro ω _
      by_contra hnot
      rw [Set.mem_union, not_or] at hnot
      have h1 : ‖f n ω - a‖ < ε := not_le.mp hnot.1
      have h2 : ‖f n ω - b‖ < ε := not_le.mp hnot.2
      have htri : ‖a - b‖ ≤ ‖f n ω - a‖ + ‖f n ω - b‖ := by
        calc ‖a - b‖ = ‖(a - f n ω) + (f n ω - b)‖ := by congr 1; abel
          _ ≤ ‖a - f n ω‖ + ‖f n ω - b‖ := norm_add_le _ _
          _ = ‖f n ω - a‖ + ‖f n ω - b‖ := by rw [norm_sub_rev]
      dsimp [ε] at h1 h2
      linarith
    calc (1 : ℝ≥0∞) = P Set.univ := measure_univ.symm
      _ ≤ P ({ω | ε ≤ ‖f n ω - a‖} ∪ {ω | ε ≤ ‖f n ω - b‖}) := measure_mono huniv
      _ ≤ P {ω | ε ≤ ‖f n ω - a‖} + P {ω | ε ≤ ‖f n ω - b‖} := measure_union_le _ _
  have hle0 : (1 : ℝ≥0∞) ≤ 0 := ge_of_tendsto' hsum hone
  exact one_ne_zero (le_antisymm hle0 zero_le)

/-! ### Result 12.2 (Inconsistency and Endogeneity Bias of OLS) -/

/-- ECON Result (12.2 inconsistency and endogeneity bias of OLS).
Under `Ch07.Assumption7_1 P Y X` (i.i.d. sampling with `Y_0 ∈ L²(P)`, `X_0 ∈ L²(P)`, and
`Q_{XX} = E[X X']` positive definite) and structural parameter `β` with endogeneity
`E[X e] ≠ 0` (`e = Y - ⟪X, β⟫`):
1. The linear projection coefficient satisfies `β* = β + Q_{XX}⁻¹ E[X e]`.
2. `β* ≠ β`.
3. `β̂_{ols} →p β*`.
4. `β̂_{ols}` is inconsistent for `β` (`¬ (β̂_{ols} →p β)`). -/
theorem result_12_2_inconsistency_endogeneity_bias_ols
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℕ} {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h : Ch07.Assumption7_1 P Y X)
    {β : EuclideanSpace ℝ (Fin k)}
    (hendog : Ch07.popCross P (X 0) (fun ω => Y 0 ω - ⟪X 0 ω, β⟫) ≠ 0) :
    let e₀ : Ω → ℝ := fun ω => Y 0 ω - ⟪X 0 ω, β⟫
    let β_star : EuclideanSpace ℝ (Fin k) := Ch07.projCoef P (Y 0) (X 0)
    β_star = β + WithLp.toLp 2 ((Ch07.popGram P (X 0))⁻¹ *ᵥ (Ch07.popCross P (X 0) e₀).ofLp) ∧
      β_star ≠ β ∧
      TendstoInMeasure P (Ch07.olsEstimator Y X) atTop (fun _ => β_star) ∧
      ¬ TendstoInMeasure P (Ch07.olsEstimator Y X) atTop (fun _ => β) := by
  intro e₀ β_star
  set Q := Ch07.popGram P (X 0)
  have hQdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp h.posDef_Q.isUnit
  -- Cross-moment decomposition E[X Y] = Q *ᵥ β + E[X e]
  have hXY_eq : (Ch07.popCross P (X 0) (Y 0)).ofLp =
      Q *ᵥ β.ofLp + (Ch07.popCross P (X 0) e₀).ofLp := by
    ext a
    have hXX_int : ∀ b : Fin k, Integrable (fun ω => X 0 ω a * X 0 ω b) P :=
      fun b => (h.memLp_X.eval_piLp a).integrable_mul (h.memLp_X.eval_piLp b)
    have hXY_int : Integrable (fun ω => X 0 ω a * Y 0 ω) P :=
      (h.memLp_X.eval_piLp a).integrable_mul h.memLp_Y
    have hXbeta_int : Integrable (fun ω => ∑ b : Fin k, β b * (X 0 ω a * X 0 ω b)) P :=
      integrable_finsetSum Finset.univ fun b _ => (hXX_int b).const_mul (β b)
    have hXe_eq : (fun ω => X 0 ω a * e₀ ω) =
        fun ω => X 0 ω a * Y 0 ω - ∑ b : Fin k, β b * (X 0 ω a * X 0 ω b) := by
      ext ω
      simp only [e₀, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_sub, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun b _ => by ring
    have hXe_val : (Ch07.popCross P (X 0) e₀).ofLp a =
        (Ch07.popCross P (X 0) (Y 0)).ofLp a - (Q *ᵥ β.ofLp) a := by
      change (∫ ω, X 0 ω a * e₀ ω ∂P) = (∫ ω, X 0 ω a * Y 0 ω ∂P) - (Q *ᵥ β.ofLp) a
      rw [hXe_eq, integral_sub hXY_int hXbeta_int,
        integral_finsetSum Finset.univ fun b _ => (hXX_int b).const_mul (β b)]
      congr 1
      simp only [Q, Ch07.popGram, Matrix.mulVec, dotProduct, Matrix.of_apply]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [integral_const_mul, mul_comm]
    simp only [Pi.add_apply, hXe_val]
    ring
  have hbias_eq : β_star =
      β + WithLp.toLp 2 (Q⁻¹ *ᵥ (Ch07.popCross P (X 0) e₀).ofLp) := by
    ext a
    simp only [β_star, Ch07.projCoef, PiLp.add_apply]
    change (Q⁻¹ *ᵥ (Ch07.popCross P (X 0) (Y 0)).ofLp) a =
      β a + (Q⁻¹ *ᵥ (Ch07.popCross P (X 0) e₀).ofLp) a
    rw [hXY_eq, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul Q hQdet, Matrix.one_mulVec, Pi.add_apply]
  have hne : β_star ≠ β := by
    intro heq
    rw [hbias_eq] at heq
    have h0_lp : WithLp.toLp 2 (Q⁻¹ *ᵥ (Ch07.popCross P (X 0) e₀).ofLp) = 0 :=
      add_eq_left.mp heq
    have h0_vec : Q⁻¹ *ᵥ (Ch07.popCross P (X 0) e₀).ofLp = 0 :=
      congrArg WithLp.ofLp h0_lp
    have hXe0 : (Ch07.popCross P (X 0) e₀).ofLp = 0 := by
      calc (Ch07.popCross P (X 0) e₀).ofLp
          = (Q * Q⁻¹) *ᵥ (Ch07.popCross P (X 0) e₀).ofLp := by
              rw [Matrix.mul_nonsing_inv Q hQdet, Matrix.one_mulVec]
        _ = Q *ᵥ (Q⁻¹ *ᵥ (Ch07.popCross P (X 0) e₀).ofLp) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [h0_vec, Matrix.mulVec_zero]
    exact hendog ((WithLp.ofLp_injective 2) hXe0)
  have hcons := (Ch07.theorem_7_1 h).2.2.2.2
  refine ⟨hbias_eq, hne, hcons, fun hbad => hne (tendstoInMeasure_const_unique hcons hbad)⟩

/-- ECON Result (12.2 inconsistency and endogeneity bias of OLS).
Population part without sampling assumptions: for `Y₀ ∈ L²(P)`, `X₀ ∈ L²(P)` with
`Q_{XX} = E[X X']` positive definite and a structural parameter `β` with `E[X e] ≠ 0`
(`e = Y₀ - ⟪X₀, β⟫`), the projection coefficient satisfies `β* = β + Q_{XX}⁻¹ E[X e]` and
`β* ≠ β`. -/
theorem result_12_2_inconsistency_endogeneity_bias_ols_population
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} {Y₀ : Ω → ℝ} {X₀ : Ω → EuclideanSpace ℝ (Fin k)}
    (hY : MemLp Y₀ 2 P) (hX : MemLp X₀ 2 P) (hQ : (Ch07.popGram P X₀).PosDef)
    {β : EuclideanSpace ℝ (Fin k)}
    (hendog : Ch07.popCross P X₀ (fun ω => Y₀ ω - ⟪X₀ ω, β⟫) ≠ 0) :
    Ch07.projCoef P Y₀ X₀ = β + WithLp.toLp 2 ((Ch07.popGram P X₀)⁻¹ *ᵥ
        (Ch07.popCross P X₀ (fun ω => Y₀ ω - ⟪X₀ ω, β⟫)).ofLp) ∧
      Ch07.projCoef P Y₀ X₀ ≠ β := by
  set e₀ : Ω → ℝ := fun ω => Y₀ ω - ⟪X₀ ω, β⟫
  set Q := Ch07.popGram P X₀
  have hQdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ.isUnit
  have hXY_eq : (Ch07.popCross P X₀ Y₀).ofLp =
      Q *ᵥ β.ofLp + (Ch07.popCross P X₀ e₀).ofLp := by
    ext a
    have hXX_int : ∀ b : Fin k, Integrable (fun ω => X₀ ω a * X₀ ω b) P :=
      fun b => (hX.eval_piLp a).integrable_mul (hX.eval_piLp b)
    have hXY_int : Integrable (fun ω => X₀ ω a * Y₀ ω) P :=
      (hX.eval_piLp a).integrable_mul hY
    have hXbeta_int : Integrable (fun ω => ∑ b : Fin k, β b * (X₀ ω a * X₀ ω b)) P :=
      integrable_finsetSum Finset.univ fun b _ => (hXX_int b).const_mul (β b)
    have hXe_eq : (fun ω => X₀ ω a * e₀ ω) =
        fun ω => X₀ ω a * Y₀ ω - ∑ b : Fin k, β b * (X₀ ω a * X₀ ω b) := by
      ext ω
      simp only [e₀, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_sub, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun b _ => by ring
    have hXe_val : (Ch07.popCross P X₀ e₀).ofLp a =
        (Ch07.popCross P X₀ Y₀).ofLp a - (Q *ᵥ β.ofLp) a := by
      change (∫ ω, X₀ ω a * e₀ ω ∂P) = (∫ ω, X₀ ω a * Y₀ ω ∂P) - (Q *ᵥ β.ofLp) a
      rw [hXe_eq, integral_sub hXY_int hXbeta_int,
        integral_finsetSum Finset.univ fun b _ => (hXX_int b).const_mul (β b)]
      congr 1
      simp only [Q, Ch07.popGram, Matrix.mulVec, dotProduct, Matrix.of_apply]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [integral_const_mul, mul_comm]
    simp only [Pi.add_apply, hXe_val]
    ring
  have hbias_eq : Ch07.projCoef P Y₀ X₀ =
      β + WithLp.toLp 2 (Q⁻¹ *ᵥ (Ch07.popCross P X₀ e₀).ofLp) := by
    ext a
    simp only [Ch07.projCoef, PiLp.add_apply]
    change (Q⁻¹ *ᵥ (Ch07.popCross P X₀ Y₀).ofLp) a =
      β a + (Q⁻¹ *ᵥ (Ch07.popCross P X₀ e₀).ofLp) a
    rw [hXY_eq, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul Q hQdet, Matrix.one_mulVec, Pi.add_apply]
  refine ⟨hbias_eq, fun heq => ?_⟩
  rw [hbias_eq] at heq
  have h0_lp : WithLp.toLp 2 (Q⁻¹ *ᵥ (Ch07.popCross P X₀ e₀).ofLp) = 0 :=
    add_eq_left.mp heq
  have h0_vec : Q⁻¹ *ᵥ (Ch07.popCross P X₀ e₀).ofLp = 0 :=
    congrArg WithLp.ofLp h0_lp
  have hXe0 : (Ch07.popCross P X₀ e₀).ofLp = 0 := by
    calc (Ch07.popCross P X₀ e₀).ofLp
        = (Q * Q⁻¹) *ᵥ (Ch07.popCross P X₀ e₀).ofLp := by
            rw [Matrix.mul_nonsing_inv Q hQdet, Matrix.one_mulVec]
      _ = Q *ᵥ (Q⁻¹ *ᵥ (Ch07.popCross P X₀ e₀).ofLp) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [h0_vec, Matrix.mulVec_zero]
  exact hendog ((WithLp.ofLp_injective 2) hXe0)

/-! ### Result 12.8 (Rank Condition and Identification of Structural Parameters) -/

private lemma rank_fromBlocks_one_upper {k₁ k₂ ℓ₂ : ℕ}
    (Γ₁₂ : Matrix (Fin k₁) (Fin k₂) ℝ) (Γ₂₂ : Matrix (Fin ℓ₂) (Fin k₂) ℝ) :
    (Matrix.fromBlocks (1 : Matrix (Fin k₁) (Fin k₁) ℝ) Γ₁₂
      (0 : Matrix (Fin ℓ₂) (Fin k₁) ℝ) Γ₂₂).rank = k₁ + Γ₂₂.rank := by
  set Gbar := Matrix.fromBlocks (1 : Matrix (Fin k₁) (Fin k₁) ℝ) Γ₁₂
    (0 : Matrix (Fin ℓ₂) (Fin k₁) ℝ) Γ₂₂
  set B := Matrix.fromBlocks (1 : Matrix (Fin k₁) (Fin k₁) ℝ) (0 : Matrix (Fin k₁) (Fin k₂) ℝ)
    (0 : Matrix (Fin ℓ₂) (Fin k₁) ℝ) Γ₂₂
  let R : Matrix (Fin k₁ ⊕ Fin k₂) (Fin k₁ ⊕ Fin k₂) ℝ :=
    Matrix.fromBlocks 1 (-Γ₁₂) 0 1
  let Rinv : Matrix (Fin k₁ ⊕ Fin k₂) (Fin k₁ ⊕ Fin k₂) ℝ :=
    Matrix.fromBlocks 1 Γ₁₂ 0 1
  have hRR : R * Rinv = 1 := by
    dsimp [R, Rinv]
    rw [Matrix.fromBlocks_multiply]
    simp [Matrix.fromBlocks_one]
  have hRinvR : Rinv * R = 1 := by
    dsimp [R, Rinv]
    rw [Matrix.fromBlocks_multiply]
    simp [Matrix.fromBlocks_one]
  have hR_unit : IsUnit R := ⟨⟨R, Rinv, hRR, hRinvR⟩, rfl⟩
  have hR_det : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR_unit
  have hGR : Gbar * R = B := by
    dsimp [Gbar, R, B]
    rw [Matrix.fromBlocks_multiply]
    simp
  have hrank_eq_B : Gbar.rank = B.rank := by
    rw [← Matrix.rank_mul_eq_left_of_isUnit_det R Gbar hR_det, hGR]
  rw [hrank_eq_B]
  -- Compare kernels of B.mulVecLin and Γ₂₂.mulVecLin
  let kerEquiv : LinearMap.ker Γ₂₂.mulVecLin ≃ₗ[ℝ] LinearMap.ker B.mulVecLin :=
    { toFun := fun d₂ => ⟨Sum.elim 0 d₂.1, by
        rw [LinearMap.mem_ker]
        change B *ᵥ Sum.elim 0 d₂.1 = 0
        have hd₂ : Γ₂₂ *ᵥ d₂.1 = 0 := d₂.2
        simp [B, Matrix.fromBlocks_mulVec, hd₂]⟩
      map_add' := fun a b => by
        apply Subtype.ext
        ext x; cases x <;> simp
      map_smul' := fun c a => by
        apply Subtype.ext
        ext x; cases x <;> simp
      invFun := fun d => ⟨d.1 ∘ Sum.inr, by
        rw [LinearMap.mem_ker]
        have hd : B *ᵥ d.1 = 0 := d.2
        have hsplit : d.1 = Sum.elim (d.1 ∘ Sum.inl) (d.1 ∘ Sum.inr) := by
          ext x; cases x <;> rfl
        rw [hsplit] at hd
        dsimp [B] at hd
        rw [Matrix.fromBlocks_mulVec] at hd
        have hinr := congrArg (· ∘ Sum.inr) hd
        simpa using hinr⟩
      left_inv := fun d₂ => by
        apply Subtype.ext; ext j; rfl
      right_inv := fun d => by
        apply Subtype.ext
        have hd : B *ᵥ d.1 = 0 := d.2
        have hsplit : d.1 = Sum.elim (d.1 ∘ Sum.inl) (d.1 ∘ Sum.inr) := by
          ext x; cases x <;> rfl
        rw [hsplit] at hd
        dsimp [B] at hd
        rw [Matrix.fromBlocks_mulVec] at hd
        have hinl : d.1 ∘ Sum.inl = 0 := by
          have h1 := congrArg (· ∘ Sum.inl) hd
          simpa using h1
        ext x
        cases x with
        | inl i =>
          have hi := congrFun hinl i
          simpa using hi.symm
        | inr j => rfl }
  have hker_eq : Module.finrank ℝ (LinearMap.ker Γ₂₂.mulVecLin) =
      Module.finrank ℝ (LinearMap.ker B.mulVecLin) := kerEquiv.finrank_eq
  have hdim_B := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin] at hdim_B
  have hdim_22 := LinearMap.finrank_range_add_finrank_ker Γ₂₂.mulVecLin
  rw [Module.finrank_fin_fun] at hdim_22
  change Module.finrank ℝ (LinearMap.range B.mulVecLin) =
    k₁ + Module.finrank ℝ (LinearMap.range Γ₂₂.mulVecLin)
  omega

/-- ECON Result (12.8 rank condition and identification of structural parameters from reduced form).
Suppose `(Y₁, Z₁, Y₂, Z₂)` are `L²(P)` random variables with partitioned regressor
`X = (Z₁, Y₂)` (`dim = k₁ + k₂`), instrument `Z = (Z₁, Z₂)` (`dim = k₁ + ℓ₂`), positive definite
`Q_{ZZ} = E[Z Z']`, and structural error `e = Y₁ - Z₁' β₁ - Y₂' β₂` satisfying `E[Z e] = 0`.
Let `Γ = Q_{ZZ}⁻¹ Q_{Z Y₂}` be partitioned into `(Γ₁₂, Γ₂₂)` and `λ = Q_{ZZ}⁻¹ E[Z Y₁]` into
`(λ₁, λ₂)`, with `Γ̄ = [[I_{k₁}, Γ₁₂], [0, Γ₂₂]]`. Then:
1. `Q_{ZZ}⁻¹ Q_{ZX} = Γ̄` and `λ = Γ̄ *ᵥ (β₁, β₂)` (so `λ₁ = β₁ + Γ₁₂ β₂` and `λ₂ = Γ₂₂ β₂`).
2. `(∃! b, Q_{ZX} *ᵥ b = E[Z Y₁]) ↔ Q_{ZX}.rank = k₁ + k₂`,
   `Q_{ZX}.rank = k₁ + k₂ ↔ Γ̄.rank = k₁ + k₂`, and
   `Γ̄.rank = k₁ + k₂ ↔ Γ₂₂.rank = k₂`.
3. Under `Γ₂₂.rank = k₂`, `(Γ̄ᵀ * Γ̄).PosDef`, `(Γ₂₂ᵀ * Γ₂₂).PosDef`,
   `β = (Γ̄ᵀ * Γ̄)⁻¹ *ᵥ (Γ̄ᵀ *ᵥ λ)`,
   `β₂ = (Γ₂₂ᵀ * Γ₂₂)⁻¹ *ᵥ (Γ₂₂ᵀ *ᵥ λ₂)`, and
   `β₁ = λ₁ - Γ₁₂ *ᵥ ((Γ₂₂ᵀ * Γ₂₂)⁻¹ *ᵥ (Γ₂₂ᵀ *ᵥ λ₂))`. -/
theorem result_12_8_rank_condition_identification_structural
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k₁ k₂ ℓ₂ : ℕ}
    {Y₁ : Ω → ℝ}
    {Z₁ : Ω → EuclideanSpace ℝ (Fin k₁)}
    {Y₂ : Ω → EuclideanSpace ℝ (Fin k₂)}
    {Z₂ : Ω → EuclideanSpace ℝ (Fin ℓ₂)}
    (hY₁ : MemLp Y₁ 2 P) (hZ₁ : MemLp Z₁ 2 P) (hY₂ : MemLp Y₂ 2 P) (hZ₂ : MemLp Z₂ 2 P)
    {β₁ : Fin k₁ → ℝ} {β₂ : Fin k₂ → ℝ}
    (hQZZ_pd : (Matrix.of fun (a b : Fin k₁ ⊕ Fin ℓ₂) =>
      ∫ ω, Sum.elim (Z₁ ω).ofLp (Z₂ ω).ofLp a * Sum.elim (Z₁ ω).ofLp (Z₂ ω).ofLp b ∂P).PosDef)
    (hexog : ∀ a : Fin k₁ ⊕ Fin ℓ₂,
      ∫ ω, Sum.elim (Z₁ ω).ofLp (Z₂ ω).ofLp a *
        (Y₁ ω - (Z₁ ω).ofLp ⬝ᵥ β₁ - (Y₂ ω).ofLp ⬝ᵥ β₂) ∂P = 0) :
    let Z_fn : Ω → Fin k₁ ⊕ Fin ℓ₂ → ℝ := fun ω => Sum.elim (Z₁ ω).ofLp (Z₂ ω).ofLp
    let X_fn : Ω → Fin k₁ ⊕ Fin k₂ → ℝ := fun ω => Sum.elim (Z₁ ω).ofLp (Y₂ ω).ofLp
    let β_fn : Fin k₁ ⊕ Fin k₂ → ℝ := Sum.elim β₁ β₂
    let QZZ : Matrix (Fin k₁ ⊕ Fin ℓ₂) (Fin k₁ ⊕ Fin ℓ₂) ℝ :=
      Matrix.of fun a b => ∫ ω, Z_fn ω a * Z_fn ω b ∂P
    let QZX : Matrix (Fin k₁ ⊕ Fin ℓ₂) (Fin k₁ ⊕ Fin k₂) ℝ :=
      Matrix.of fun a b => ∫ ω, Z_fn ω a * X_fn ω b ∂P
    let QZY₂ : Matrix (Fin k₁ ⊕ Fin ℓ₂) (Fin k₂) ℝ :=
      Matrix.of fun a j => ∫ ω, Z_fn ω a * Y₂ ω j ∂P
    let QZY₁ : Fin k₁ ⊕ Fin ℓ₂ → ℝ := fun a => ∫ ω, Z_fn ω a * Y₁ ω ∂P
    let Γ : Matrix (Fin k₁ ⊕ Fin ℓ₂) (Fin k₂) ℝ := QZZ⁻¹ * QZY₂
    let Γ₁₂ : Matrix (Fin k₁) (Fin k₂) ℝ := Matrix.of fun i j => Γ (Sum.inl i) j
    let Γ₂₂ : Matrix (Fin ℓ₂) (Fin k₂) ℝ := Matrix.of fun m j => Γ (Sum.inr m) j
    let Γ_bar : Matrix (Fin k₁ ⊕ Fin ℓ₂) (Fin k₁ ⊕ Fin k₂) ℝ :=
      Matrix.fromBlocks 1 Γ₁₂ 0 Γ₂₂
    let lam : Fin k₁ ⊕ Fin ℓ₂ → ℝ := QZZ⁻¹ *ᵥ QZY₁
    let lam₁ : Fin k₁ → ℝ := lam ∘ Sum.inl
    let lam₂ : Fin ℓ₂ → ℝ := lam ∘ Sum.inr
    (QZZ⁻¹ * QZX = Γ_bar ∧ lam = Γ_bar *ᵥ β_fn ∧
      lam₁ = β₁ + Γ₁₂ *ᵥ β₂ ∧ lam₂ = Γ₂₂ *ᵥ β₂) ∧
    (((∃! b : Fin k₁ ⊕ Fin k₂ → ℝ, QZX *ᵥ b = QZY₁) ↔ QZX.rank = k₁ + k₂) ∧
      (QZX.rank = k₁ + k₂ ↔ Γ_bar.rank = k₁ + k₂) ∧
      (Γ_bar.rank = k₁ + k₂ ↔ Γ₂₂.rank = k₂)) ∧
    (Γ₂₂.rank = k₂ →
      (Γ_barᵀ * Γ_bar).PosDef ∧
      (Γ₂₂ᵀ * Γ₂₂).PosDef ∧
      β_fn = (Γ_barᵀ * Γ_bar)⁻¹ *ᵥ (Γ_barᵀ *ᵥ lam) ∧
      β₂ = (Γ₂₂ᵀ * Γ₂₂)⁻¹ *ᵥ (Γ₂₂ᵀ *ᵥ lam₂) ∧
      β₁ = lam₁ - Γ₁₂ *ᵥ ((Γ₂₂ᵀ * Γ₂₂)⁻¹ *ᵥ (Γ₂₂ᵀ *ᵥ lam₂))) := by
  intro Z_fn X_fn β_fn QZZ QZX QZY₂ QZY₁ Γ Γ₁₂ Γ₂₂ Γ_bar lam lam₁ lam₂
  have hQZZ_det : IsUnit QZZ.det := (Matrix.isUnit_iff_isUnit_det QZZ).mp hQZZ_pd.isUnit
  have hQZZinv_det : IsUnit QZZ⁻¹.det :=
    (Matrix.isUnit_iff_isUnit_det QZZ⁻¹).mp hQZZ_pd.inv.isUnit
  -- Integrability of Z_fn a and X_fn b in L²(P)
  have hZ_L2 : ∀ a : Fin k₁ ⊕ Fin ℓ₂, MemLp (fun ω => Z_fn ω a) 2 P := by
    intro a; cases a with
    | inl i => exact hZ₁.eval_piLp i
    | inr m => exact hZ₂.eval_piLp m
  have hX_L2 : ∀ b : Fin k₁ ⊕ Fin k₂, MemLp (fun ω => X_fn ω b) 2 P := by
    intro b; cases b with
    | inl i => exact hZ₁.eval_piLp i
    | inr j => exact hY₂.eval_piLp j
  -- 1a. QZZ * Γ_bar = QZX, hence QZZ⁻¹ * QZX = Γ_bar
  have hQZZ_Gbar : QZZ * Γ_bar = QZX := by
    ext a b
    cases b with
    | inl i =>
      -- Column Sum.inl i of Γ_bar is 1 at Sum.inl i and 0 elsewhere
      have hcol : ∀ c : Fin k₁ ⊕ Fin ℓ₂,
          Γ_bar c (Sum.inl i) = if c = Sum.inl i then 1 else 0 := by
        intro c; cases c with
        | inl i' => simp [Γ_bar, Matrix.one_apply]
        | inr m => simp [Γ_bar]
      calc (QZZ * Γ_bar) a (Sum.inl i)
          = ∑ c, QZZ a c * Γ_bar c (Sum.inl i) := rfl
        _ = ∑ c, (if c = Sum.inl i then QZZ a c else 0) :=
            Finset.sum_congr rfl fun c _ => by rw [hcol c]; split_ifs <;> ring
        _ = QZZ a (Sum.inl i) := by simp
        _ = QZX a (Sum.inl i) := rfl
    | inr j =>
      -- Column Sum.inr j of Γ_bar is column j of Γ = QZZ⁻¹ * QZY₂
      have hcol : ∀ c : Fin k₁ ⊕ Fin ℓ₂, Γ_bar c (Sum.inr j) = Γ c j := by
        intro c; cases c <;> rfl
      have hmul : (QZZ * Γ) a j = QZY₂ a j := by
        dsimp [Γ]
        rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv QZZ hQZZ_det, Matrix.one_mul]
      calc (QZZ * Γ_bar) a (Sum.inr j)
          = ∑ c, QZZ a c * Γ_bar c (Sum.inr j) := rfl
        _ = ∑ c, QZZ a c * Γ c j := Finset.sum_congr rfl fun c _ => by rw [hcol c]
        _ = (QZZ * Γ) a j := rfl
        _ = QZY₂ a j := hmul
        _ = QZX a (Sum.inr j) := rfl
  have hGbar_eq : QZZ⁻¹ * QZX = Γ_bar := by
    rw [← hQZZ_Gbar, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul QZZ hQZZ_det, Matrix.one_mul]
  -- 1b. QZY₁ = QZX *ᵥ β_fn from hexog
  have hQZY₁_eq : QZY₁ = QZX *ᵥ β_fn := by
    ext a
    have h0 := hexog a
    have hZY_int : Integrable (fun ω => Z_fn ω a * Y₁ ω) P :=
      (hZ_L2 a).integrable_mul hY₁
    have hZX_int : ∀ b : Fin k₁ ⊕ Fin k₂, Integrable (fun ω => Z_fn ω a * X_fn ω b) P :=
      fun b => (hZ_L2 a).integrable_mul (hX_L2 b)
    have hsum_int : Integrable (fun ω => ∑ b : Fin k₁ ⊕ Fin k₂, β_fn b * (Z_fn ω a * X_fn ω b)) P :=
      integrable_finsetSum Finset.univ fun b _ => (hZX_int b).const_mul (β_fn b)
    have hpt : (fun ω => Z_fn ω a * (Y₁ ω - (Z₁ ω).ofLp ⬝ᵥ β₁ - (Y₂ ω).ofLp ⬝ᵥ β₂)) =
        fun ω => Z_fn ω a * Y₁ ω - ∑ b : Fin k₁ ⊕ Fin k₂, β_fn b * (Z_fn ω a * X_fn ω b) := by
      ext ω
      rw [Fintype.sum_sum_type]
      simp only [X_fn, β_fn, dotProduct, Sum.elim_inl, Sum.elim_inr]
      rw [mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum]
      have h1 : ∑ i : Fin k₁, Z_fn ω a * (Z₁ ω i * β₁ i) =
          ∑ i : Fin k₁, β₁ i * (Z_fn ω a * Z₁ ω i) :=
        Finset.sum_congr rfl fun i _ => by ring
      have h2 : ∑ j : Fin k₂, Z_fn ω a * (Y₂ ω j * β₂ j) =
          ∑ j : Fin k₂, β₂ j * (Z_fn ω a * Y₂ ω j) :=
        Finset.sum_congr rfl fun j _ => by ring
      rw [h1, h2]
      ring
    rw [hpt, integral_sub hZY_int hsum_int,
      integral_finsetSum Finset.univ fun b _ => (hZX_int b).const_mul (β_fn b)] at h0
    have hval : QZY₁ a - (QZX *ᵥ β_fn) a = 0 := by
      rw [← h0]
      congr 1
      simp only [QZX, Matrix.mulVec, dotProduct, Matrix.of_apply]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [integral_const_mul, mul_comm]
    exact sub_eq_zero.mp hval
  have hlam_eq : lam = Γ_bar *ᵥ β_fn := by
    dsimp [lam]
    rw [hQZY₁_eq, Matrix.mulVec_mulVec, hGbar_eq]
  have hlam₁_eq : lam₁ = β₁ + Γ₁₂ *ᵥ β₂ := by
    dsimp [lam₁]
    rw [hlam_eq]
    dsimp [Γ_bar, β_fn]
    rw [Matrix.fromBlocks_mulVec]
    simp
  have hlam₂_eq : lam₂ = Γ₂₂ *ᵥ β₂ := by
    dsimp [lam₂]
    rw [hlam_eq]
    dsimp [Γ_bar, β_fn]
    rw [Matrix.fromBlocks_mulVec]
    simp
  -- 2. Rank equivalences
  have hinj_iff_rank : ∀ {R C : Type} [Fintype R] [Fintype C] (M : Matrix R C ℝ),
      Function.Injective M.mulVec ↔ M.rank = Fintype.card C := by
    intro R C _ _ M
    have hdim := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [Module.finrank_fintype_fun_eq_card] at hdim
    change Function.Injective M.mulVec ↔ Module.finrank ℝ (LinearMap.range M.mulVecLin) = Fintype.card C
    have hker : Module.finrank ℝ (LinearMap.ker M.mulVecLin) = 0 ↔ Function.Injective M.mulVec := by
      rw [Submodule.finrank_eq_zero, LinearMap.ker_eq_bot]
      rfl
    exact ⟨fun hi => by have := hker.mpr hi; omega, fun hr => hker.mp (by omega)⟩
  have hcard_k : Fintype.card (Fin k₁ ⊕ Fin k₂) = k₁ + k₂ := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  have huniq_iff : (∃! b : Fin k₁ ⊕ Fin k₂ → ℝ, QZX *ᵥ b = QZY₁) ↔ QZX.rank = k₁ + k₂ := by
    rw [← hcard_k, ← hinj_iff_rank QZX]
    constructor
    · rintro ⟨b₀, hb₀, huniq⟩ u v huv
      have hu : QZX *ᵥ (β_fn + (u - v)) = QZY₁ := by
        rw [Matrix.mulVec_add, Matrix.mulVec_sub, huv, sub_self, add_zero, hQZY₁_eq]
      have hβ : QZX *ᵥ β_fn = QZY₁ := hQZY₁_eq.symm
      have heq : β_fn + (u - v) = β_fn := (huniq _ hu).trans (huniq _ hβ).symm
      exact sub_eq_zero.mp (add_eq_left.mp heq)
    · intro hinj
      exact ⟨β_fn, hQZY₁_eq.symm, fun b hb => hinj (hb.trans hQZY₁_eq)⟩
  have hrank_QZX_Gbar : QZX.rank = k₁ + k₂ ↔ Γ_bar.rank = k₁ + k₂ := by
    have h1 : Γ_bar.rank = QZX.rank := by
      rw [← hGbar_eq]
      exact Matrix.rank_mul_eq_right_of_isUnit_det QZZ⁻¹ QZX hQZZinv_det
    rw [h1]
  have hrank_Gbar_G22 : Γ_bar.rank = k₁ + k₂ ↔ Γ₂₂.rank = k₂ := by
    have h1 : Γ_bar.rank = k₁ + Γ₂₂.rank := rank_fromBlocks_one_upper Γ₁₂ Γ₂₂
    rw [h1]
    omega
  -- 3. Closed-form solutions under Γ₂₂.rank = k₂
  refine ⟨⟨hGbar_eq, hlam_eq, hlam₁_eq, hlam₂_eq⟩,
    ⟨huniq_iff, hrank_QZX_Gbar, hrank_Gbar_G22⟩, fun hrk₂ => ?_⟩
  have hrk_bar : Γ_bar.rank = k₁ + k₂ := hrank_Gbar_G22.mpr hrk₂
  have hinj_bar : Function.Injective Γ_bar.mulVec :=
    (hinj_iff_rank Γ_bar).mpr (by rw [hcard_k]; exact hrk_bar)
  have hinj_22 : Function.Injective Γ₂₂.mulVec :=
    (hinj_iff_rank Γ₂₂).mpr (by rw [Fintype.card_fin]; exact hrk₂)
  have hpd_bar : (Γ_barᵀ * Γ_bar).PosDef := by
    have h1 : (1 : Matrix (Fin k₁ ⊕ Fin ℓ₂) (Fin k₁ ⊕ Fin ℓ₂) ℝ).PosDef := Matrix.PosDef.one
    simpa [conjTranspose_eq_transpose_of_trivial] using h1.conjTranspose_mul_mul_same hinj_bar
  have hpd_22 : (Γ₂₂ᵀ * Γ₂₂).PosDef := by
    have h1 : (1 : Matrix (Fin ℓ₂) (Fin ℓ₂) ℝ).PosDef := Matrix.PosDef.one
    simpa [conjTranspose_eq_transpose_of_trivial] using h1.conjTranspose_mul_mul_same hinj_22
  have hdet_bar : IsUnit (Γ_barᵀ * Γ_bar).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hpd_bar.isUnit
  have hdet_22 : IsUnit (Γ₂₂ᵀ * Γ₂₂).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hpd_22.isUnit
  have hsol_bar : β_fn = (Γ_barᵀ * Γ_bar)⁻¹ *ᵥ (Γ_barᵀ *ᵥ lam) := by
    rw [hlam_eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hdet_bar, Matrix.one_mulVec]
  have hsol_22 : β₂ = (Γ₂₂ᵀ * Γ₂₂)⁻¹ *ᵥ (Γ₂₂ᵀ *ᵥ lam₂) := by
    rw [hlam₂_eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hdet_22, Matrix.one_mulVec]
  have hsol_1 : β₁ = lam₁ - Γ₁₂ *ᵥ ((Γ₂₂ᵀ * Γ₂₂)⁻¹ *ᵥ (Γ₂₂ᵀ *ᵥ lam₂)) := by
    rw [← hsol_22, hlam₁_eq, add_sub_cancel_right]
  exact ⟨hpd_bar, hpd_22, hsol_bar, hsol_22, hsol_1⟩

/-! ### Result 12.10 (Demeaned Representation of the IV Estimator) -/

/-- ECON Result (12.10 demeaned representation of the IV estimator).
In a sample of size `n ≥ 1` with intercept column `1` included in both regressor
`X_aug = [1, X]` and instrument `Z_aug = [1, Z]` (`X, Z : Matrix (Fin n) (Fin k) ℝ`),
let `X̄, Z̄, Ȳ₁` be the sample means and `X_dem, Z_dem, Y₁_dem` the centered variables. Then:
1. `Zᵀ * X_dem = Z_demᵀ * X_dem` and `Zᵀ *ᵥ Y₁_dem = Z_demᵀ *ᵥ Y₁_dem`.
2. `(Z_augᵀ * X_aug).det = (n : ℝ) * (Z_demᵀ * X_dem).det`.
3. If `(Z_demᵀ * X_dem).det ≠ 0`, then the slope subvector of `(Z_augᵀ * X_aug)⁻¹ *ᵥ (Z_augᵀ *ᵥ Y₁)`
   equals both `(Zᵀ * X_dem)⁻¹ *ᵥ (Zᵀ *ᵥ Y₁_dem)` and `(Z_demᵀ * X_dem)⁻¹ *ᵥ (Z_demᵀ *ᵥ Y₁_dem)`
   (12.26), and the intercept coordinate equals `Ȳ₁ - X̄ ⬝ᵥ β̂_{iv}`. -/
theorem result_12_10_demeaned_representation_iv_estimator
    {n k : ℕ} (hn : 1 ≤ n)
    (X Z : Matrix (Fin n) (Fin k) ℝ) (Y₁ : Fin n → ℝ) :
    let X_aug : Matrix (Fin n) (Fin 1 ⊕ Fin k) ℝ :=
      Matrix.of fun i => Sum.elim (fun _ => 1) (X i)
    let Z_aug : Matrix (Fin n) (Fin 1 ⊕ Fin k) ℝ :=
      Matrix.of fun i => Sum.elim (fun _ => 1) (Z i)
    let X_bar : Fin k → ℝ := fun j => (n : ℝ)⁻¹ * ∑ i : Fin n, X i j
    let Z_bar : Fin k → ℝ := fun j => (n : ℝ)⁻¹ * ∑ i : Fin n, Z i j
    let Y₁_bar : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, Y₁ i
    let X_dem : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun i j => X i j - X_bar j
    let Z_dem : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun i j => Z i j - Z_bar j
    let Y₁_dem : Fin n → ℝ := fun i => Y₁ i - Y₁_bar
    (Zᵀ * X_dem = Z_demᵀ * X_dem ∧ Zᵀ *ᵥ Y₁_dem = Z_demᵀ *ᵥ Y₁_dem) ∧
      (Z_augᵀ * X_aug).det = (n : ℝ) * (Z_demᵀ * X_dem).det ∧
      ((Z_demᵀ * X_dem).det ≠ 0 →
        let β_iv := (Z_demᵀ * X_dem)⁻¹ *ᵥ (Z_demᵀ *ᵥ Y₁_dem)
        (fun j : Fin k => ((Z_augᵀ * X_aug)⁻¹ *ᵥ (Z_augᵀ *ᵥ Y₁)) (Sum.inr j)) =
            (Zᵀ * X_dem)⁻¹ *ᵥ (Zᵀ *ᵥ Y₁_dem) ∧
          (fun j : Fin k => ((Z_augᵀ * X_aug)⁻¹ *ᵥ (Z_augᵀ *ᵥ Y₁)) (Sum.inr j)) = β_iv ∧
          ((Z_augᵀ * X_aug)⁻¹ *ᵥ (Z_augᵀ *ᵥ Y₁)) (Sum.inl 0) = Y₁_bar - X_bar ⬝ᵥ β_iv) := by
  intro X_aug Z_aug X_bar Z_bar Y₁_bar X_dem Z_dem Y₁_dem
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hsum_Xdem : ∀ j : Fin k, ∑ i : Fin n, X_dem i j = 0 := by
    intro j
    dsimp [X_dem, X_bar]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_ne]
    ring
  have hsum_Ydem : ∑ i : Fin n, Y₁_dem i = 0 := by
    dsimp [Y₁_dem, Y₁_bar]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_ne]
    ring
  -- 1. Demeaning identities
  have hZX_dem : Zᵀ * X_dem = Z_demᵀ * X_dem := by
    ext a b
    simp only [Z_dem, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, sub_mul,
      Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_Xdem b, mul_zero, sub_zero]
  have hZY_dem : Zᵀ *ᵥ Y₁_dem = Z_demᵀ *ᵥ Y₁_dem := by
    ext a
    simp only [Z_dem, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply, sub_mul,
      Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_Ydem, mul_zero, sub_zero]
  have hZX_expand : Z_demᵀ * X_dem = Zᵀ * X - (n : ℝ) • Matrix.vecMulVec Z_bar X_bar := by
    rw [← hZX_dem]
    ext a b
    simp only [X_dem, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, mul_sub,
      Finset.sum_sub_distrib, ← Finset.sum_mul]
    congr 1
    dsimp [Z_bar]
    field_simp [hn_ne]
  have hZY_expand : Z_demᵀ *ᵥ Y₁_dem = Zᵀ *ᵥ Y₁ - ((n : ℝ) * Y₁_bar) • Z_bar := by
    rw [← hZY_dem]
    ext a
    simp only [Y₁_dem, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    congr 1
    dsimp [Z_bar]
    field_simp [hn_ne]
  -- 2. Block form and Schur determinant of Z_augᵀ * X_aug
  let A₁₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ => (n : ℝ)
  let A₁₂ : Matrix (Fin 1) (Fin k) ℝ := Matrix.of fun _ j => (n : ℝ) * X_bar j
  let A₂₁ : Matrix (Fin k) (Fin 1) ℝ := Matrix.of fun a _ => (n : ℝ) * Z_bar a
  have hblock_eq : Z_augᵀ * X_aug = Matrix.fromBlocks A₁₁ A₁₂ A₂₁ (Zᵀ * X) := by
    ext r c
    cases r with
    | inl u =>
      have hu : u = 0 := Subsingleton.elim u 0; subst hu
      cases c with
      | inl v =>
        have hv : v = 0 := Subsingleton.elim v 0; subst hv
        simp [Z_aug, X_aug, A₁₁, Matrix.mul_apply]
      | inr j =>
        simp only [Z_aug, X_aug, A₁₂, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
          Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₂, one_mul]
        dsimp [X_bar]
        field_simp [hn_ne]
    | inr a =>
      cases c with
      | inl v =>
        have hv : v = 0 := Subsingleton.elim v 0; subst hv
        simp only [Z_aug, X_aug, A₂₁, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
          Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₂₁, mul_one]
        dsimp [Z_bar]
        field_simp [hn_ne]
      | inr j =>
        simp [Z_aug, X_aug, Matrix.mul_apply]
  let hA11_inv : Invertible A₁₁ :=
    ⟨Matrix.of fun _ _ => (n : ℝ)⁻¹,
      by ext a b; fin_cases a; fin_cases b; simp [A₁₁, Matrix.mul_apply, inv_mul_cancel₀ hn_ne],
      by ext a b; fin_cases a; fin_cases b; simp [A₁₁, Matrix.mul_apply, mul_inv_cancel₀ hn_ne]⟩
  have hschur_eq : Zᵀ * X - A₂₁ * ⅟A₁₁ * A₁₂ = Z_demᵀ * X_dem := by
    rw [hZX_expand]
    congr 1
    ext a b
    have hinv_val : (⅟A₁₁ : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = (n : ℝ)⁻¹ := rfl
    simp only [A₂₁, A₁₂, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_one, hinv_val,
      Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    field_simp [hn_ne]
  have hdet_aug : (Z_augᵀ * X_aug).det = (n : ℝ) * (Z_demᵀ * X_dem).det := by
    rw [hblock_eq, @Matrix.det_fromBlocks₁₁ _ _ _ _ _ _ _ _ A₁₁ A₁₂ A₂₁ (Zᵀ * X) hA11_inv,
      hschur_eq, Matrix.det_fin_one]
    rfl
  refine ⟨⟨hZX_dem, hZY_dem⟩, hdet_aug, fun hdet_dem => ?_⟩
  intro β_iv
  have hdet_aug_ne : (Z_augᵀ * X_aug).det ≠ 0 := by
    rw [hdet_aug]
    exact mul_ne_zero hn_ne hdet_dem
  have hdet_aug_u : IsUnit (Z_augᵀ * X_aug).det := isUnit_iff_ne_zero.mpr hdet_aug_ne
  have hdet_dem_u : IsUnit (Z_demᵀ * X_dem).det := isUnit_iff_ne_zero.mpr hdet_dem
  set α_iv : ℝ := Y₁_bar - X_bar ⬝ᵥ β_iv
  -- Verify (Z_augᵀ * X_aug) *ᵥ Sum.elim (fun _ => α_iv) β_iv = Z_augᵀ *ᵥ Y₁
  have hsys : (Z_augᵀ * X_aug) *ᵥ Sum.elim (fun _ : Fin 1 => α_iv) β_iv = Z_augᵀ *ᵥ Y₁ := by
    rw [hblock_eq, Matrix.fromBlocks_mulVec]
    ext r
    cases r with
    | inl u =>
      have hu : u = 0 := Subsingleton.elim u 0; subst hu
      simp only [Sum.elim_inl, Sum.elim_comp_inl, Sum.elim_comp_inr, Pi.add_apply, A₁₁, A₁₂, Z_aug,
        Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_one,
        one_mul]
      have h1 : (∑ j : Fin k, (n : ℝ) * X_bar j * β_iv j) = (n : ℝ) * (X_bar ⬝ᵥ β_iv) := by
        simp only [dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [h1]
      dsimp [α_iv, Y₁_bar]
      field_simp [hn_ne]
      ring
    | inr a =>
      simp only [Sum.elim_inr, Pi.add_apply, A₂₁, Z_aug, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_one]
      change (n : ℝ) * Z_bar a * α_iv + ((Zᵀ * X) *ᵥ β_iv) a = (Zᵀ *ᵥ Y₁) a
      have hdem_sol : (Z_demᵀ * X_dem) *ᵥ β_iv = Z_demᵀ *ᵥ Y₁_dem := by
        dsimp [β_iv]
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet_dem_u, Matrix.one_mulVec]
      rw [hZX_expand, hZY_expand, Matrix.sub_mulVec, Matrix.smul_mulVec] at hdem_sol
      have ha_sol := congrFun hdem_sol a
      have hvecMulVec : (Matrix.vecMulVec Z_bar X_bar *ᵥ β_iv) a = Z_bar a * (X_bar ⬝ᵥ β_iv) := by
        simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hvecMulVec] at ha_sol
      dsimp [α_iv]
      linarith
  have hfull_sol : (Z_augᵀ * X_aug)⁻¹ *ᵥ (Z_augᵀ *ᵥ Y₁) =
      Sum.elim (fun _ : Fin 1 => α_iv) β_iv := by
    rw [← hsys, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet_aug_u, Matrix.one_mulVec]
  have heq_two : (Zᵀ * X_dem)⁻¹ *ᵥ (Zᵀ *ᵥ Y₁_dem) = β_iv := by
    dsimp [β_iv]
    rw [hZX_dem, hZY_dem]
  refine ⟨?_, ?_, ?_⟩
  · rw [hfull_sol, heq_two]; rfl
  · rw [hfull_sol]; rfl
  · rw [hfull_sol]; rfl

/-! ### Result 12.11 (Wald Binary-Instrument Identification Formula) -/

/-- ECON Result (12.11 Wald binary-instrument identification formula).
In the bivariate structural model `Y = X * β + α + e` on a probability space `(Ω, P)` with
`Integrable Y P`, `Integrable X P`, binary instrument `Z ∈ {0, 1}` `P`-a.e., positive arm
probabilities `P {Z = 1} ≠ 0` and `P {Z = 0} ≠ 0`, constant conditional error mean
`E[e | Z = 1] = E[e | Z = 0]` (implied in particular by `P[e | σ(Z)] =ᵐ[P] 0`), and non-zero
first stage `E[X | Z = 1] ≠ E[X | Z = 0]`:
1. `β = (E[Y | Z = 1] - E[Y | Z = 0]) / (E[X | Z = 1] - E[X | Z = 0])` (12.27).
2. Under `MemLp Y 2 P` and `MemLp X 2 P`, `cov[Z, X; P] ≠ 0`, `cov[Z, e; P] = 0`, and
   `β = cov[Z, Y; P] / cov[Z, X; P]`. -/
theorem result_12_11_wald_binary_instrument_identification
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y X Z : Ω → ℝ} {α β : ℝ}
    (hY : Integrable Y P) (hX : Integrable X P) (hZ_meas : Measurable Z)
    (hZ_bin : ∀ᵐ ω ∂P, Z ω = 0 ∨ Z ω = 1)
    (hZ1 : P {ω | Z ω = 1} ≠ 0) (hZ0 : P {ω | Z ω = 0} ≠ 0)
    (hexog : ∫ ω, (Y ω - X ω * β - α) ∂(P[|{ω | Z ω = 1}]) =
      ∫ ω, (Y ω - X ω * β - α) ∂(P[|{ω | Z ω = 0}]))
    (hrel : ∫ ω, X ω ∂(P[|{ω | Z ω = 1}]) ≠ ∫ ω, X ω ∂(P[|{ω | Z ω = 0}])) :
    β = (∫ ω, Y ω ∂(P[|{ω | Z ω = 1}]) - ∫ ω, Y ω ∂(P[|{ω | Z ω = 0}])) /
          (∫ ω, X ω ∂(P[|{ω | Z ω = 1}]) - ∫ ω, X ω ∂(P[|{ω | Z ω = 0}])) ∧
      (MemLp Y 2 P → MemLp X 2 P →
        cov[Z, X; P] ≠ 0 ∧
        cov[Z, fun ω => Y ω - X ω * β - α; P] = 0 ∧
        β = cov[Z, Y; P] / cov[Z, X; P]) := by
  set S₁ : Set Ω := {ω | Z ω = 1}
  set S₀ : Set Ω := {ω | Z ω = 0}
  have hS₁_meas : MeasurableSet S₁ := hZ_meas (measurableSet_singleton 1)
  have hS₀_meas : MeasurableSet S₀ := hZ_meas (measurableSet_singleton 0)
  have : IsProbabilityMeasure (P[|S₁]) := ProbabilityTheory.cond_isProbabilityMeasure hZ1
  have : IsProbabilityMeasure (P[|S₀]) := ProbabilityTheory.cond_isProbabilityMeasure hZ0
  have hint_cond : ∀ {W : Ω → ℝ}, Integrable W P → ∀ {S : Set Ω}, P S ≠ 0 →
      Integrable W (P[|S]) := by
    intro W hW S hS
    rw [ProbabilityTheory.cond]
    exact hW.integrableOn.smul_measure (ENNReal.inv_ne_top.mpr hS)
  set e : Ω → ℝ := fun ω => Y ω - X ω * β - α
  have he_int : Integrable e P := (hY.sub (hX.mul_const β)).sub (integrable_const α)
  have hY_arm : ∀ {S : Set Ω} (hS : P S ≠ 0) [IsProbabilityMeasure (P[|S])],
      ∫ ω, Y ω ∂(P[|S]) = (∫ ω, X ω ∂(P[|S])) * β + α + ∫ ω, e ω ∂(P[|S]) := by
    intro S hS _
    have hY_S := hint_cond hY hS
    have hX_S := hint_cond hX hS
    have he_S := hint_cond he_int hS
    have hpt : ∀ ω, Y ω = (X ω * β + α) + e ω := fun ω => by dsimp [e]; ring
    have hXβa : Integrable (fun ω => X ω * β + α) (P[|S]) :=
      (hX_S.mul_const β).add (integrable_const α)
    simp_rw [hpt]
    rw [integral_add hXβa he_S,
      integral_add (hX_S.mul_const β) (integrable_const α),
      integral_mul_const, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hdiff_Y : ∫ ω, Y ω ∂(P[|S₁]) - ∫ ω, Y ω ∂(P[|S₀]) =
      (∫ ω, X ω ∂(P[|S₁]) - ∫ ω, X ω ∂(P[|S₀])) * β := by
    rw [hY_arm hZ1, hY_arm hZ0, hexog]
    ring
  have hden_ne : ∫ ω, X ω ∂(P[|S₁]) - ∫ ω, X ω ∂(P[|S₀]) ≠ 0 := sub_ne_zero.mpr hrel
  have hwald : β = (∫ ω, Y ω ∂(P[|S₁]) - ∫ ω, Y ω ∂(P[|S₀])) /
      (∫ ω, X ω ∂(P[|S₁]) - ∫ ω, X ω ∂(P[|S₀])) := by
    rw [hdiff_Y, mul_div_cancel_left₀ β hden_ne]
  refine ⟨hwald, fun hY2 hX2 => ?_⟩
  -- Binary covariance bridge via a.e.-indicator Z =ᵐ S₁.indicator 1
  let Z_bool : Ω → Bool := fun ω => decide (Z ω = 1)
  have hZb_meas : Measurable Z_bool :=
    (measurable_of_countable (fun b : Bool => b)).comp
      (Measurable.ite hS₁_meas measurable_const measurable_const)
  have hZ_ae_ind : Z =ᵐ[P] fun ω => StatLean.CausalInference.ind (Z_bool ω) := by
    filter_upwards [hZ_bin] with ω hω
    rcases hω with h0 | h1
    · simp [Z_bool, StatLean.CausalInference.ind, h0]
    · simp [Z_bool, StatLean.CausalInference.ind, h1]
  have hS1_eq : {ω | Z_bool ω = true} = S₁ := by ext ω; simp [Z_bool, S₁]
  have hS0_ae : ({ω | Z_bool ω = false} : Set Ω) =ᵐ[P] S₀ := by
    filter_upwards [hZ_bin] with ω hω
    change (Z_bool ω = false) = (Z ω = 0)
    rcases hω with h0 | h1
    · simp [Z_bool, h0]
    · simp [Z_bool, h1]
  have hZb1 : P {ω | Z_bool ω = true} ≠ 0 := by rwa [hS1_eq]
  have hZb0 : P {ω | Z_bool ω = false} ≠ 0 := by rwa [measure_congr hS0_ae]
  have hcond0_eq : P[|{ω | Z_bool ω = false}] = P[|S₀] := by
    rw [ProbabilityTheory.cond, ProbabilityTheory.cond, measure_congr hS0_ae,
      Measure.restrict_congr_set hS0_ae]
  have hcond1_eq : P[|{ω | Z_bool ω = true}] = P[|S₁] := by rw [hS1_eq]
  have hitt_eq : ∀ W : Ω → ℝ,
      StatLean.CausalInference.ittContrast P Z_bool W =
        ∫ ω, W ω ∂(P[|S₁]) - ∫ ω, W ω ∂(P[|S₀]) := by
    intro W
    simp only [StatLean.CausalInference.ittContrast, StatLean.CausalInference.primaFacie,
      StatLean.CausalInference.treatedEvent, hcond1_eq, hcond0_eq]
  have hcov_congr : ∀ {W : Ω → ℝ}, MemLp W 2 P →
      cov[Z, W; P] = (P S₁).toReal * (P S₀).toReal *
        (∫ ω, W ω ∂(P[|S₁]) - ∫ ω, W ω ∂(P[|S₀])) := by
    intro W hW2
    have hcov_ae : cov[Z, W; P] = cov[fun ω => StatLean.CausalInference.ind (Z_bool ω), W; P] := by
      rw [ProbabilityTheory.covariance, ProbabilityTheory.covariance, integral_congr_ae hZ_ae_ind]
      refine integral_congr_ae ?_
      filter_upwards [hZ_ae_ind] with ω hω
      rw [hω]
    rw [hcov_ae,
      StatLean.CausalInference.cov_bool_eq_prob_mul_ittContrast hZb_meas hW2 hZb1 hZb0,
      hS1_eq, measure_congr hS0_ae, hitt_eq]
  have he2 : MemLp e 2 P := (hY2.sub (hX2.mul_const β)).sub (memLp_const α)
  have hp1_ne : (P S₁).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨hZ1, measure_ne_top P S₁⟩
  have hp0_ne : (P S₀).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨hZ0, measure_ne_top P S₀⟩
  have hprod_ne : (P S₁).toReal * (P S₀).toReal ≠ 0 := mul_ne_zero hp1_ne hp0_ne
  have hcovX : cov[Z, X; P] ≠ 0 := by
    rw [hcov_congr hX2]
    exact mul_ne_zero hprod_ne hden_ne
  have hcove : cov[Z, e; P] = 0 := by
    rw [hcov_congr he2, hexog, sub_self, mul_zero]
  have hratio : β = cov[Z, Y; P] / cov[Z, X; P] := by
    rw [hcov_congr hY2, hcov_congr hX2, mul_div_mul_left _ _ hprod_ne, ← hwald]
  exact ⟨hcovX, hcove, hratio⟩

/-! ### Result 12.12 (Reduction of 2SLS to IV under Just-Identification) -/

/-- ECON Result (12.12 reduction of 2SLS to IV under just-identification).
In the just-identified case (`ℓ = k`) where `X, Z : Matrix (Fin n) (Fin k) ℝ` satisfy
`(Zᵀ * X).det ≠ 0`:
1. `(Zᵀ * Z).PosDef` and `(Zᵀ * Z).det ≠ 0` follow automatically.
2. `(Xᵀ * Z * (Zᵀ * Z)⁻¹ * Zᵀ * X)⁻¹ = (Zᵀ * X)⁻¹ * (Zᵀ * Z) * (Xᵀ * Z)⁻¹`.
3. `twoSLSMat X Z Y₁ = ivMat X Z Y₁`. -/
theorem result_12_12_reduction_2sls_iv_just
    {n k : ℕ} (X Z : Matrix (Fin n) (Fin k) ℝ) (Y₁ : Fin n → ℝ)
    (hdet : (Zᵀ * X).det ≠ 0) :
    (Zᵀ * Z).PosDef ∧
      (Zᵀ * Z).det ≠ 0 ∧
      (Xᵀ * Z * (Zᵀ * Z)⁻¹ * Zᵀ * X)⁻¹ = (Zᵀ * X)⁻¹ * (Zᵀ * Z) * (Xᵀ * Z)⁻¹ ∧
      twoSLSMat X Z Y₁ = ivMat X Z Y₁ := by
  have hZX_unit : IsUnit (Zᵀ * X) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hZX_det : IsUnit (Zᵀ * X).det := isUnit_iff_ne_zero.mpr hdet
  have hXZ_det : IsUnit (Xᵀ * Z).det := by
    have htr : Xᵀ * Z = (Zᵀ * X)ᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [htr, Matrix.det_transpose]
    exact hZX_det
  -- Deduce Z has full column rank k, hence (Zᵀ * Z).PosDef
  have hinj_Z : Function.Injective Z.mulVec := by
    have hrk_ZX : (Zᵀ * X).rank = k := by
      simpa using Matrix.rank_of_isUnit (Zᵀ * X) hZX_unit
    have hle1 : (Zᵀ * X).rank ≤ Zᵀ.rank := Matrix.rank_mul_le_left Zᵀ X
    rw [hrk_ZX, Matrix.rank_transpose] at hle1
    have hle2 : Z.rank ≤ k := by simpa using Matrix.rank_le_width Z
    have hrk_Z : Z.rank = k := le_antisymm hle2 hle1
    exact (Ch07.matrix_rank_eq_iff_injective_mulVec Z).mp hrk_Z
  have hZZ_pd : (Zᵀ * Z).PosDef := by
    have h1 : (1 : Matrix (Fin n) (Fin n) ℝ).PosDef := Matrix.PosDef.one
    simpa [conjTranspose_eq_transpose_of_trivial] using h1.conjTranspose_mul_mul_same hinj_Z
  have hZZ_det_ne : (Zᵀ * Z).det ≠ 0 := hZZ_pd.det_pos.ne'
  have hZZ_det : IsUnit (Zᵀ * Z).det := isUnit_iff_ne_zero.mpr hZZ_det_ne
  have hZZ_inv_inv : ((Zᵀ * Z)⁻¹)⁻¹ = Zᵀ * Z :=
    Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul (Zᵀ * Z) hZZ_det)
  have hprod_inv : (Xᵀ * Z * (Zᵀ * Z)⁻¹ * Zᵀ * X)⁻¹ =
      (Zᵀ * X)⁻¹ * (Zᵀ * Z) * (Xᵀ * Z)⁻¹ := by
    have hassoc : Xᵀ * Z * (Zᵀ * Z)⁻¹ * Zᵀ * X = (Xᵀ * Z * (Zᵀ * Z)⁻¹) * (Zᵀ * X) := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, Matrix.mul_inv_rev, Matrix.mul_inv_rev, hZZ_inv_inv]
    simp only [Matrix.mul_assoc]
  have heq_est : twoSLSMat X Z Y₁ = ivMat X Z Y₁ := by
    unfold twoSLSMat ivMat
    have hemat : (Zᵀ * X)⁻¹ * (Zᵀ * Z) * (Xᵀ * Z)⁻¹ * (Xᵀ * Z * (Zᵀ * Z)⁻¹ * Zᵀ) =
        (Zᵀ * X)⁻¹ * Zᵀ := by
      calc (Zᵀ * X)⁻¹ * (Zᵀ * Z) * (Xᵀ * Z)⁻¹ * (Xᵀ * Z * (Zᵀ * Z)⁻¹ * Zᵀ)
          = (Zᵀ * X)⁻¹ * (Zᵀ * Z) * ((Xᵀ * Z)⁻¹ * (Xᵀ * Z)) * (Zᵀ * Z)⁻¹ * Zᵀ := by
              simp only [Matrix.mul_assoc]
        _ = (Zᵀ * X)⁻¹ * ((Zᵀ * Z) * (Zᵀ * Z)⁻¹) * Zᵀ := by
              rw [Matrix.nonsing_inv_mul _ hXZ_det, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
        _ = (Zᵀ * X)⁻¹ * Zᵀ := by
              rw [Matrix.mul_nonsing_inv _ hZZ_det, Matrix.mul_one]
    rw [hprod_inv,
      Matrix.mulVec_mulVec Y₁ ((Zᵀ * X)⁻¹ * (Zᵀ * Z) * (Xᵀ * Z)⁻¹) (Xᵀ * Z * (Zᵀ * Z)⁻¹ * Zᵀ),
      Matrix.mulVec_mulVec Y₁ (Zᵀ * X)⁻¹ Zᵀ, hemat]
  exact ⟨hZZ_pd, hZZ_det_ne, hprod_inv, heq_est⟩

/-! ### Result 12.13 (k-Class Representation of the LIML Estimator) -/

private lemma stackCols_mulVec {n m₁ m₂ : ℕ}
    (A : Matrix (Fin n) (Fin m₁) ℝ) (B : Matrix (Fin n) (Fin m₂) ℝ)
    (v : Fin (m₁ + m₂) → ℝ) :
    stackCols A B *ᵥ v =
      A *ᵥ (fun j : Fin m₁ => v (Fin.castAdd m₂ j)) +
        B *ᵥ (fun j : Fin m₂ => v (Fin.natAdd m₁ j)) := by
  ext i
  simp only [stackCols, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.add_apply]
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hj : ¬ ((Fin.natAdd m₁ j).1 < m₁) := by simp
    simp only [hj, ↓reduceDIte]
    congr 2
    ext; simp

private lemma transpose_stackCols_mulVec {n m₁ m₂ : ℕ}
    (A : Matrix (Fin n) (Fin m₁) ℝ) (B : Matrix (Fin n) (Fin m₂) ℝ)
    (y : Fin n → ℝ) (j : Fin (m₁ + m₂)) :
    ((stackCols A B)ᵀ *ᵥ y) j =
      if h : j.1 < m₁ then (Aᵀ *ᵥ y) ⟨j.1, h⟩ else (Bᵀ *ᵥ y) ⟨j.1 - m₁, by omega⟩ := by
  simp only [stackCols, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply]
  split_ifs with h <;> rfl

/-- ECON Result (12.13 k-class representation of the LIML estimator).
Orthogonal decomposition of instrument projections: under `(Z' Z).PosDef` where
`Z = stackCols Z₁ Z₂`, `(Z₁' Z₁).PosDef`, `(Z₂' M₁ Z₂).PosDef`,
`projMat Z = projMat Z₁ + projMat (annihMat Z₁ * Z₂)`, and
`annihMat Z₁ - annihMat Z = projMat (annihMat Z₁ * Z₂)`. -/
theorem instrument_proj_decomp {n k₁ ℓ₂ : ℕ}
    (Z₁ : Matrix (Fin n) (Fin k₁) ℝ) (Z₂ : Matrix (Fin n) (Fin ℓ₂) ℝ)
    (hZZ : ((stackCols Z₁ Z₂)ᵀ * stackCols Z₁ Z₂).PosDef) :
    let Z := stackCols Z₁ Z₂
    let M₁ := annihMat Z₁
    let Z₂_tilde := M₁ * Z₂
    (Z₁ᵀ * Z₁).PosDef ∧
      (Z₂_tildeᵀ * Z₂_tilde).PosDef ∧
      Z₂_tildeᵀ * Z₂_tilde = Z₂ᵀ * M₁ * Z₂ ∧
      projMat Z = projMat Z₁ + projMat Z₂_tilde ∧
      annihMat Z₁ - annihMat Z = projMat Z₂_tilde := by
  intro Z M₁ Z₂_tilde
  have hinj_Z : Function.Injective Z.mulVec := by
    rw [← Ch07.matrix_rank_eq_iff_injective_mulVec]
    have hunit := hZZ.isUnit
    have hrk : (Zᵀ * Z).rank = k₁ + ℓ₂ := by simpa using Matrix.rank_of_isUnit (Zᵀ * Z) hunit
    rwa [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.rank_conjTranspose_mul_self] at hrk
  have hinj_Z₁ : Function.Injective Z₁.mulVec := by
    intro u v huv
    let w : Fin (k₁ + ℓ₂) → ℝ := fun q => if h : q.1 < k₁ then u ⟨q.1, h⟩ - v ⟨q.1, h⟩ else 0
    have hZw : Z *ᵥ w = 0 := by
      rw [stackCols_mulVec]
      have h1 : (fun j : Fin k₁ => w (Fin.castAdd ℓ₂ j)) = u - v := by
        ext j; simp [w, j.isLt]
      have h2 : (fun j : Fin ℓ₂ => w (Fin.natAdd k₁ j)) = 0 := by
        ext j; simp [w]
      rw [h1, h2, Matrix.mulVec_sub, huv, sub_self, Matrix.mulVec_zero, add_zero]
    have hw0 : w = 0 := hinj_Z (hZw.trans (Matrix.mulVec_zero Z).symm)
    ext j
    have hj := congrFun hw0 (Fin.castAdd ℓ₂ j)
    simp only [w, Fin.val_castAdd, j.isLt, ↓reduceDIte, Pi.zero_apply] at hj
    exact sub_eq_zero.mp hj
  have hZ₁_pd : (Z₁ᵀ * Z₁).PosDef := by
    have h1 : (1 : Matrix (Fin n) (Fin n) ℝ).PosDef := Matrix.PosDef.one
    simpa [conjTranspose_eq_transpose_of_trivial] using h1.conjTranspose_mul_mul_same hinj_Z₁
  have hZ₁_det : IsUnit (Z₁ᵀ * Z₁).det := (Matrix.isUnit_iff_isUnit_det _).mp hZ₁_pd.isUnit
  have hZZ_det : IsUnit (Zᵀ * Z).det := (Matrix.isUnit_iff_isUnit_det _).mp hZZ.isUnit
  have hP₁_symm : (projMat Z₁)ᵀ = projMat Z₁ := by
    unfold projMat
    have hs : ((Z₁ᵀ * Z₁)⁻¹)ᵀ = (Z₁ᵀ * Z₁)⁻¹ := by
      rw [← conjTranspose_eq_transpose_of_trivial]; exact hZ₁_pd.inv.isHermitian
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hs, Matrix.mul_assoc]
  have hM₁_symm : M₁ᵀ = M₁ := by
    dsimp [M₁, annihMat]; rw [Matrix.transpose_sub, Matrix.transpose_one, hP₁_symm]
  have hP₁_Z₁ : projMat Z₁ * Z₁ = Z₁ := by
    unfold projMat
    calc Z₁ * (Z₁ᵀ * Z₁)⁻¹ * Z₁ᵀ * Z₁
        = Z₁ * ((Z₁ᵀ * Z₁)⁻¹ * (Z₁ᵀ * Z₁)) := by simp only [Matrix.mul_assoc]
      _ = Z₁ := by rw [Matrix.nonsing_inv_mul _ hZ₁_det, Matrix.mul_one]
  have hM₁_Z₁ : M₁ * Z₁ = 0 := by
    dsimp [M₁, annihMat]; rw [Matrix.sub_mul, Matrix.one_mul, hP₁_Z₁, sub_self]
  have hP₁_idem : projMat Z₁ * projMat Z₁ = projMat Z₁ := by
    unfold projMat
    calc (Z₁ * (Z₁ᵀ * Z₁)⁻¹ * Z₁ᵀ) * (Z₁ * (Z₁ᵀ * Z₁)⁻¹ * Z₁ᵀ)
        = Z₁ * ((Z₁ᵀ * Z₁)⁻¹ * (Z₁ᵀ * Z₁)) * (Z₁ᵀ * Z₁)⁻¹ * Z₁ᵀ := by simp only [Matrix.mul_assoc]
      _ = Z₁ * (Z₁ᵀ * Z₁)⁻¹ * Z₁ᵀ := by rw [Matrix.nonsing_inv_mul _ hZ₁_det, Matrix.mul_one]
  have hM₁_idem : M₁ * M₁ = M₁ := by
    dsimp [M₁, annihMat]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hP₁_idem, sub_self, sub_zero]
  have hZ₂_gram : Z₂_tildeᵀ * Z₂_tilde = Z₂ᵀ * M₁ * Z₂ := by
    dsimp [Z₂_tilde]
    rw [Matrix.transpose_mul, hM₁_symm]
    calc Z₂ᵀ * M₁ * (M₁ * Z₂)
        = Z₂ᵀ * (M₁ * M₁) * Z₂ := by simp only [Matrix.mul_assoc]
      _ = Z₂ᵀ * M₁ * Z₂ := by rw [hM₁_idem]
  -- Injectivity of Z₂_tilde.mulVec from hinj_Z
  have hinj_Z₂t : Function.Injective Z₂_tilde.mulVec := by
    intro u v huv
    have hsub : Z₂_tilde *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
    set γ₁ : Fin k₁ → ℝ := -((Z₁ᵀ * Z₁)⁻¹ *ᵥ ((Z₁ᵀ * Z₂) *ᵥ (u - v)))
    have hrel_vec : Z₁ *ᵥ γ₁ + Z₂ *ᵥ (u - v) = 0 := by
      have h1 : Z₁ *ᵥ γ₁ = -(projMat Z₁ *ᵥ (Z₂ *ᵥ (u - v))) := by
        dsimp [γ₁, projMat]
        rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
          Matrix.mulVec_mulVec]
        simp only [Matrix.mul_assoc]
      have h2 : Z₂_tilde *ᵥ (u - v) = Z₂ *ᵥ (u - v) - projMat Z₁ *ᵥ (Z₂ *ᵥ (u - v)) := by
        dsimp [Z₂_tilde, M₁, annihMat]
        rw [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
      rw [h1, neg_add_eq_sub, ← h2, hsub]
    let w : Fin (k₁ + ℓ₂) → ℝ :=
      fun q => if h : q.1 < k₁ then γ₁ ⟨q.1, h⟩ else (u - v) ⟨q.1 - k₁, by omega⟩
    have hZw : Z *ᵥ w = 0 := by
      dsimp [Z]
      rw [stackCols_mulVec]
      have hw1 : (fun j : Fin k₁ => w (Fin.castAdd ℓ₂ j)) = γ₁ := by
        ext j; simp [w, j.isLt]
      have hw2 : (fun j : Fin ℓ₂ => w (Fin.natAdd k₁ j)) = u - v := by
        ext j
        have hj : ¬ ((Fin.natAdd k₁ j).1 < k₁) := by simp
        simp only [w, hj, ↓reduceDIte]
        exact congrArg (u - v) (by ext; simp)
      rw [hw1, hw2, hrel_vec]
    have hw0 : w = 0 := hinj_Z (hZw.trans (Matrix.mulVec_zero Z).symm)
    ext j
    have hj := congrFun hw0 (Fin.natAdd k₁ j)
    have hnot : ¬ ((Fin.natAdd k₁ j).1 < k₁) := by simp
    simp only [w, hnot, ↓reduceDIte, Pi.zero_apply] at hj
    have hj' : (⟨(Fin.natAdd k₁ j).1 - k₁, by omega⟩ : Fin ℓ₂) = j := by ext; simp
    rw [hj'] at hj
    exact sub_eq_zero.mp hj
  have hZ₂t_pd : (Z₂_tildeᵀ * Z₂_tilde).PosDef := by
    have h1 : (1 : Matrix (Fin n) (Fin n) ℝ).PosDef := Matrix.PosDef.one
    simpa [conjTranspose_eq_transpose_of_trivial] using h1.conjTranspose_mul_mul_same hinj_Z₂t
  have hZ₂t_det : IsUnit (Z₂_tildeᵀ * Z₂_tilde).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hZ₂t_pd.isUnit
  -- Show projMat Z = projMat Z₁ + projMat Z₂_tilde
  have hPZ_symm : (projMat Z)ᵀ = projMat Z := by
    unfold projMat
    have hs : ((Zᵀ * Z)⁻¹)ᵀ = (Zᵀ * Z)⁻¹ := by
      rw [← conjTranspose_eq_transpose_of_trivial]; exact hZZ.inv.isHermitian
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hs, Matrix.mul_assoc]
  have hP₂_symm : (projMat Z₂_tilde)ᵀ = projMat Z₂_tilde := by
    unfold projMat
    have hs : ((Z₂_tildeᵀ * Z₂_tilde)⁻¹)ᵀ = (Z₂_tildeᵀ * Z₂_tilde)⁻¹ := by
      rw [← conjTranspose_eq_transpose_of_trivial]; exact hZ₂t_pd.inv.isHermitian
    rw [Matrix.transpose_mul (Z₂_tilde * (Z₂_tildeᵀ * Z₂_tilde)⁻¹) Z₂_tildeᵀ,
      Matrix.transpose_transpose Z₂_tilde,
      Matrix.transpose_mul Z₂_tilde (Z₂_tildeᵀ * Z₂_tilde)⁻¹, hs, ← Matrix.mul_assoc]
  have hZ₂t_Z₁ : Z₂_tildeᵀ * Z₁ = 0 := by
    dsimp [Z₂_tilde]
    rw [Matrix.transpose_mul, hM₁_symm, Matrix.mul_assoc, hM₁_Z₁, Matrix.mul_zero]
  have hP₂_Z₁ : projMat Z₂_tilde * Z₁ = 0 := by
    unfold projMat
    rw [Matrix.mul_assoc, hZ₂t_Z₁, Matrix.mul_zero]
  have hP₂_Z₂t : projMat Z₂_tilde * Z₂_tilde = Z₂_tilde := by
    unfold projMat
    calc Z₂_tilde * (Z₂_tildeᵀ * Z₂_tilde)⁻¹ * Z₂_tildeᵀ * Z₂_tilde
        = Z₂_tilde * ((Z₂_tildeᵀ * Z₂_tilde)⁻¹ * (Z₂_tildeᵀ * Z₂_tilde)) := by
            simp only [Matrix.mul_assoc]
      _ = Z₂_tilde := by rw [Matrix.nonsing_inv_mul _ hZ₂t_det, Matrix.mul_one]
  have hP₂_P₁ : projMat Z₂_tilde * projMat Z₁ = 0 := by
    unfold projMat
    calc Z₂_tilde * (Z₂_tildeᵀ * Z₂_tilde)⁻¹ * Z₂_tildeᵀ * (Z₁ * (Z₁ᵀ * Z₁)⁻¹ * Z₁ᵀ)
        = Z₂_tilde * (Z₂_tildeᵀ * Z₂_tilde)⁻¹ * (Z₂_tildeᵀ * Z₁) * ((Z₁ᵀ * Z₁)⁻¹ * Z₁ᵀ) := by
            simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hZ₂t_Z₁, Matrix.mul_zero, Matrix.zero_mul]
  have hP₂_Z₂ : projMat Z₂_tilde * Z₂ = Z₂_tilde := by
    have hsplit : Z₂ = projMat Z₁ * Z₂ + Z₂_tilde := by
      dsimp [Z₂_tilde, M₁, annihMat]
      rw [Matrix.sub_mul, Matrix.one_mul, add_sub_cancel]
    conv_lhs => rw [hsplit]
    rw [Matrix.mul_add, ← Matrix.mul_assoc (projMat Z₂_tilde) (projMat Z₁) Z₂, hP₂_P₁,
      Matrix.zero_mul, zero_add, hP₂_Z₂t]
  have hsum_Z : (projMat Z₁ + projMat Z₂_tilde) * Z = Z := by
    ext i q
    have h1 : ((projMat Z₁ + projMat Z₂_tilde) * Z₁) = Z₁ := by
      rw [Matrix.add_mul, hP₁_Z₁, hP₂_Z₁, add_zero]
    have h2 : ((projMat Z₁ + projMat Z₂_tilde) * Z₂) = Z₂ := by
      rw [Matrix.add_mul, hP₂_Z₂]
      dsimp [Z₂_tilde, M₁, annihMat]
      rw [Matrix.sub_mul, Matrix.one_mul, add_sub_cancel]
    by_cases hq : q.1 < k₁
    · have hcol : ∀ r, Z r q = Z₁ r ⟨q.1, hq⟩ := fun r => by simp [Z, stackCols, hq]
      have hent := congrFun (congrFun h1 i) ⟨q.1, hq⟩
      simp_rw [Matrix.mul_apply, hcol]
      exact hent
    · have hcol : ∀ r, Z r q = Z₂ r ⟨q.1 - k₁, by omega⟩ := fun r => by simp [Z, stackCols, hq]
      have hent := congrFun (congrFun h2 i) ⟨q.1 - k₁, by omega⟩
      simp_rw [Matrix.mul_apply, hcol]
      exact hent
  have hPZ_Z : projMat Z * Z = Z := by
    unfold projMat
    calc Z * (Zᵀ * Z)⁻¹ * Zᵀ * Z
        = Z * ((Zᵀ * Z)⁻¹ * (Zᵀ * Z)) := by simp only [Matrix.mul_assoc]
      _ = Z := by rw [Matrix.nonsing_inv_mul _ hZZ_det, Matrix.mul_one]
  have hZ₁_in_Z : ∃ E₁ : Matrix (Fin (k₁ + ℓ₂)) (Fin k₁) ℝ, Z₁ = Z * E₁ := by
    refine ⟨Matrix.of fun q j => if h : q.1 < k₁ then (if (⟨q.1, h⟩ : Fin k₁) = j then 1 else 0) else 0, ?_⟩
    ext i j
    simp only [Z, stackCols, Matrix.mul_apply, Matrix.of_apply]
    rw [Fin.sum_univ_add]
    have hs1 : (∑ a : Fin k₁,
        (if h : (Fin.castAdd ℓ₂ a).1 < k₁ then Z₁ i ⟨(Fin.castAdd ℓ₂ a).1, h⟩
          else Z₂ i ⟨(Fin.castAdd ℓ₂ a).1 - k₁, by omega⟩) *
        (if h : (Fin.castAdd ℓ₂ a).1 < k₁ then if (⟨(Fin.castAdd ℓ₂ a).1, h⟩ : Fin k₁) = j then 1 else 0 else 0)) =
        Z₁ i j := by
      have heq : ∀ a : Fin k₁,
          (if h : (Fin.castAdd ℓ₂ a).1 < k₁ then Z₁ i ⟨(Fin.castAdd ℓ₂ a).1, h⟩
            else Z₂ i ⟨(Fin.castAdd ℓ₂ a).1 - k₁, by omega⟩) *
          (if h : (Fin.castAdd ℓ₂ a).1 < k₁ then if (⟨(Fin.castAdd ℓ₂ a).1, h⟩ : Fin k₁) = j then 1 else 0 else 0) =
          if a = j then Z₁ i j else 0 := by
        intro a
        have ha : (Fin.castAdd ℓ₂ a).1 < k₁ := a.isLt
        simp only [ha, ↓reduceDIte]
        have ha' : (⟨(Fin.castAdd ℓ₂ a).1, ha⟩ : Fin k₁) = a := rfl
        rw [ha']
        by_cases haj : a = j
        · subst haj; simp
        · simp [haj]
      simp_rw [heq]
      simp
    have hs2 : (∑ b : Fin ℓ₂,
        (if h : (Fin.natAdd k₁ b).1 < k₁ then Z₁ i ⟨(Fin.natAdd k₁ b).1, h⟩
          else Z₂ i ⟨(Fin.natAdd k₁ b).1 - k₁, by omega⟩) *
        (if h : (Fin.natAdd k₁ b).1 < k₁ then if (⟨(Fin.natAdd k₁ b).1, h⟩ : Fin k₁) = j then 1 else 0 else 0)) = 0 := by
      refine Finset.sum_eq_zero fun b _ => ?_
      simp
    rw [hs1, hs2, add_zero]
  have hZ₂_in_Z : ∃ E₂ : Matrix (Fin (k₁ + ℓ₂)) (Fin ℓ₂) ℝ, Z₂ = Z * E₂ := by
    refine ⟨Matrix.of fun q j => if h : q.1 < k₁ then 0 else (if (⟨q.1 - k₁, by omega⟩ : Fin ℓ₂) = j then 1 else 0), ?_⟩
    ext i j
    simp only [Z, stackCols, Matrix.mul_apply, Matrix.of_apply]
    rw [Fin.sum_univ_add]
    have hs1 : (∑ a : Fin k₁,
        (if h : (Fin.castAdd ℓ₂ a).1 < k₁ then Z₁ i ⟨(Fin.castAdd ℓ₂ a).1, h⟩
          else Z₂ i ⟨(Fin.castAdd ℓ₂ a).1 - k₁, by omega⟩) *
        (if h : (Fin.castAdd ℓ₂ a).1 < k₁ then 0
          else if (⟨(Fin.castAdd ℓ₂ a).1 - k₁, by omega⟩ : Fin ℓ₂) = j then 1 else 0)) = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      simp
    have hs2 : (∑ b : Fin ℓ₂,
        (if h : (Fin.natAdd k₁ b).1 < k₁ then Z₁ i ⟨(Fin.natAdd k₁ b).1, h⟩
          else Z₂ i ⟨(Fin.natAdd k₁ b).1 - k₁, by omega⟩) *
        (if h : (Fin.natAdd k₁ b).1 < k₁ then 0
          else if (⟨(Fin.natAdd k₁ b).1 - k₁, by omega⟩ : Fin ℓ₂) = j then 1 else 0)) = Z₂ i j := by
      have heq : ∀ b : Fin ℓ₂,
          (if h : (Fin.natAdd k₁ b).1 < k₁ then Z₁ i ⟨(Fin.natAdd k₁ b).1, h⟩
            else Z₂ i ⟨(Fin.natAdd k₁ b).1 - k₁, by omega⟩) *
          (if h : (Fin.natAdd k₁ b).1 < k₁ then 0
            else if (⟨(Fin.natAdd k₁ b).1 - k₁, by omega⟩ : Fin ℓ₂) = j then 1 else 0) =
          if b = j then Z₂ i j else 0 := by
        intro b
        have hb : ¬ ((Fin.natAdd k₁ b).1 < k₁) := by simp
        simp only [hb, ↓reduceDIte]
        have hb' : (⟨(Fin.natAdd k₁ b).1 - k₁, by omega⟩ : Fin ℓ₂) = b := by ext; simp
        rw [hb']
        by_cases hbj : b = j
        · subst hbj; simp
        · simp [hbj]
      simp_rw [heq]
      simp
    rw [hs1, hs2, zero_add]
  obtain ⟨E₁, hE₁⟩ := hZ₁_in_Z
  obtain ⟨E₂, hE₂⟩ := hZ₂_in_Z
  have hPZ_Z₁ : projMat Z * Z₁ = Z₁ := by rw [hE₁, ← Matrix.mul_assoc, hPZ_Z]
  have hPZ_Z₂ : projMat Z * Z₂ = Z₂ := by rw [hE₂, ← Matrix.mul_assoc, hPZ_Z]
  have hPZ_Z₂t : projMat Z * Z₂_tilde = Z₂_tilde := by
    dsimp only [Z₂_tilde, M₁, annihMat]
    have hPZ_P₁ : projMat Z * projMat Z₁ = projMat Z₁ := by
      unfold projMat at hPZ_Z₁ ⊢
      calc (Z * (Zᵀ * Z)⁻¹ * Zᵀ) * (Z₁ * (Z₁ᵀ * Z₁)⁻¹ * Z₁ᵀ)
          = ((Z * (Zᵀ * Z)⁻¹ * Zᵀ) * Z₁) * ((Z₁ᵀ * Z₁)⁻¹ * Z₁ᵀ) := by simp only [Matrix.mul_assoc]
        _ = Z₁ * (Z₁ᵀ * Z₁)⁻¹ * Z₁ᵀ := by rw [hPZ_Z₁]; simp only [Matrix.mul_assoc]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, hPZ_Z₂,
      ← Matrix.mul_assoc (projMat Z) (projMat Z₁) Z₂, hPZ_P₁]
  have hPZ_mul_sum : projMat Z * (projMat Z₁ + projMat Z₂_tilde) =
      projMat Z₁ + projMat Z₂_tilde := by
    rw [Matrix.mul_add]
    have h1 : projMat Z * projMat Z₁ = projMat Z₁ := by
      unfold projMat at hPZ_Z₁ ⊢
      calc (Z * (Zᵀ * Z)⁻¹ * Zᵀ) * (Z₁ * (Z₁ᵀ * Z₁)⁻¹ * Z₁ᵀ)
          = ((Z * (Zᵀ * Z)⁻¹ * Zᵀ) * Z₁) * ((Z₁ᵀ * Z₁)⁻¹ * Z₁ᵀ) := by simp only [Matrix.mul_assoc]
        _ = Z₁ * (Z₁ᵀ * Z₁)⁻¹ * Z₁ᵀ := by rw [hPZ_Z₁]; simp only [Matrix.mul_assoc]
    have h2 : projMat Z * projMat Z₂_tilde = projMat Z₂_tilde := by
      unfold projMat at hPZ_Z₂t ⊢
      calc (Z * (Zᵀ * Z)⁻¹ * Zᵀ) * (Z₂_tilde * (Z₂_tildeᵀ * Z₂_tilde)⁻¹ * Z₂_tildeᵀ)
          = ((Z * (Zᵀ * Z)⁻¹ * Zᵀ) * Z₂_tilde) * ((Z₂_tildeᵀ * Z₂_tilde)⁻¹ * Z₂_tildeᵀ) := by
              simp only [Matrix.mul_assoc]
        _ = Z₂_tilde * (Z₂_tildeᵀ * Z₂_tilde)⁻¹ * Z₂_tildeᵀ := by
              rw [hPZ_Z₂t]; simp only [Matrix.mul_assoc]
    rw [h1, h2]
  have hsum_mul_PZ : (projMat Z₁ + projMat Z₂_tilde) * projMat Z = projMat Z := by
    unfold projMat at hsum_Z ⊢
    calc (Z₁ * (Z₁ᵀ * Z₁)⁻¹ * Z₁ᵀ + Z₂_tilde * (Z₂_tildeᵀ * Z₂_tilde)⁻¹ * Z₂_tildeᵀ) *
            (Z * (Zᵀ * Z)⁻¹ * Zᵀ)
        = ((Z₁ * (Z₁ᵀ * Z₁)⁻¹ * Z₁ᵀ + Z₂_tilde * (Z₂_tildeᵀ * Z₂_tilde)⁻¹ * Z₂_tildeᵀ) * Z) *
            ((Zᵀ * Z)⁻¹ * Zᵀ) := by simp only [Matrix.mul_assoc]
      _ = Z * (Zᵀ * Z)⁻¹ * Zᵀ := by rw [hsum_Z]; simp only [Matrix.mul_assoc]
  have hPZ_eq : projMat Z = projMat Z₁ + projMat Z₂_tilde := by
    have hsym_sum : (projMat Z₁ + projMat Z₂_tilde)ᵀ = projMat Z₁ + projMat Z₂_tilde := by
      rw [Matrix.transpose_add, hP₁_symm, hP₂_symm]
    calc projMat Z
        = (projMat Z)ᵀ := hPZ_symm.symm
      _ = ((projMat Z₁ + projMat Z₂_tilde) * projMat Z)ᵀ := by rw [hsum_mul_PZ]
      _ = projMat Z * (projMat Z₁ + projMat Z₂_tilde) := by
            rw [Matrix.transpose_mul, hPZ_symm, hsym_sum]
      _ = projMat Z₁ + projMat Z₂_tilde := hPZ_mul_sum
  have hannih_sub : annihMat Z₁ - annihMat Z = projMat Z₂_tilde := by
    unfold annihMat
    rw [hPZ_eq]
    abel
  exact ⟨hZ₁_pd, hZ₂t_pd, hZ₂_gram, hPZ_eq, hannih_sub⟩

/-- ECON Result (12.13 k-class representation of the LIML estimator).
Suppose `Z = stackCols Z₁ Z₂`, `X = stackCols Z₁ Y₂`, and `Y⃗ = endogMat Y₁ Y₂` satisfy
`(Zᵀ * Z).PosDef` and `W_Z := Y⃗ᵀ * annihMat Z * Y⃗` positive definite, and let
`κ̂ := limlKappaMat Y₁ Z₁ Y₂ Z₂`. Then:
1. `κ̂` equals the global Rayleigh-quotient minimum
   `sInf {r | ∃ γ ≠ 0, r = (γ ⬝ᵥ (W₁ *ᵥ γ)) / (γ ⬝ᵥ (W_Z *ᵥ γ))}`, is attained at a non-zero
   generalized eigenvector `γ̂`, satisfies `1 ≤ κ̂`, and satisfies `κ̂ = 1` when `ℓ₂ = k₂`
   (in which case `kClassMat κ̂ X Z Y₁ = twoSLSMat X Z Y₁`).
2. Under the strict eigenvalue separation condition
   `∀ v : Fin k₂ → ℝ, v ≠ 0 → κ̂ < (v ⬝ᵥ ((Y₂ᵀ * annihMat Z₁ * Y₂) *ᵥ v)) / (v ⬝ᵥ ((Y₂ᵀ * annihMat Z * Y₂) *ᵥ v))`:
   (a) Every Rayleigh-quotient minimizer `γ̂ ≠ 0` has non-zero leading coordinate
     `γ̂ (Fin.castAdd k₂ 0) ≠ 0`.
   (b) The k-class matrix `Xᵀ * (1 - κ̂ • annihMat Z) * X` is strictly positive definite.
   (c) For every minimizer `γ̂ ≠ 0`, setting `β̂₂ j = -γ̂ (Fin.natAdd 1 j) / γ̂ (Fin.castAdd k₂ 0)` and
     `β̂₁ = (Z₁ᵀ * Z₁)⁻¹ *ᵥ (Z₁ᵀ *ᵥ (Y₁ - Y₂ *ᵥ β̂₂))` (12.35), the stacked LIML solution equals
     `kClassMat κ̂ X Z Y₁` (12.37). -/
theorem result_12_13_k_class_representation_liml
    {n k₁ k₂ ℓ₂ : ℕ}
    (Y₁ : Fin n → ℝ) (Z₁ : Matrix (Fin n) (Fin k₁) ℝ)
    (Y₂ : Matrix (Fin n) (Fin k₂) ℝ) (Z₂ : Matrix (Fin n) (Fin ℓ₂) ℝ)
    (hZZ : ((stackCols Z₁ Z₂)ᵀ * stackCols Z₁ Z₂).PosDef)
    (hWZ : ((endogMat Y₁ Y₂)ᵀ * annihMat (stackCols Z₁ Z₂) * endogMat Y₁ Y₂).PosDef) :
    let Z := stackCols Z₁ Z₂
    let X := stackCols Z₁ Y₂
    let Yvec := endogMat Y₁ Y₂
    let M₁ := annihMat Z₁
    let MZ := annihMat Z
    let W₁ := Yvecᵀ * M₁ * Yvec
    let WZ := Yvecᵀ * MZ * Yvec
    let κ_hat := limlKappaMat Y₁ Z₁ Y₂ Z₂
    (κ_hat = sInf {r : ℝ | ∃ γ : Fin (1 + k₂) → ℝ,
        γ ≠ 0 ∧ r = (γ ⬝ᵥ (W₁ *ᵥ γ)) / (γ ⬝ᵥ (WZ *ᵥ γ))} ∧
      (∃ γ_hat : Fin (1 + k₂) → ℝ,
        γ_hat ≠ 0 ∧ (γ_hat ⬝ᵥ (W₁ *ᵥ γ_hat)) / (γ_hat ⬝ᵥ (WZ *ᵥ γ_hat)) = κ_hat) ∧
      (∀ γ : Fin (1 + k₂) → ℝ, γ ≠ 0 →
        κ_hat ≤ (γ ⬝ᵥ (W₁ *ᵥ γ)) / (γ ⬝ᵥ (WZ *ᵥ γ))) ∧
      1 ≤ κ_hat ∧
      (ℓ₂ = k₂ → κ_hat = 1 ∧ kClassMat κ_hat X Z Y₁ = twoSLSMat X Z Y₁)) ∧
    ((∀ v : Fin k₂ → ℝ, v ≠ 0 →
        κ_hat < (v ⬝ᵥ ((Y₂ᵀ * M₁ * Y₂) *ᵥ v)) / (v ⬝ᵥ ((Y₂ᵀ * MZ * Y₂) *ᵥ v))) →
      (Xᵀ * (1 - κ_hat • MZ) * X).PosDef ∧
      ∀ γ_hat : Fin (1 + k₂) → ℝ, γ_hat ≠ 0 →
        (γ_hat ⬝ᵥ (W₁ *ᵥ γ_hat)) / (γ_hat ⬝ᵥ (WZ *ᵥ γ_hat)) = κ_hat →
        γ_hat (Fin.castAdd k₂ 0) ≠ 0 ∧
        let β₂_hat : Fin k₂ → ℝ :=
          fun j => -γ_hat (Fin.natAdd 1 j) / γ_hat (Fin.castAdd k₂ 0)
        let β₁_hat : Fin k₁ → ℝ := (Z₁ᵀ * Z₁)⁻¹ *ᵥ (Z₁ᵀ *ᵥ (Y₁ - Y₂ *ᵥ β₂_hat))
        (fun q : Fin (k₁ + k₂) =>
          if h : q.1 < k₁ then β₁_hat ⟨q.1, h⟩ else β₂_hat ⟨q.1 - k₁, by omega⟩) =
          kClassMat κ_hat X Z Y₁) := by
  intro Z X Yvec M₁ MZ W₁ WZ κ_hat
  obtain ⟨hZ₁_pd, hZ₂t_pd, hZ₂t_gram, hPZ_eq, hM_sub⟩ := instrument_proj_decomp Z₁ Z₂ hZZ
  set Z₂_tilde := M₁ * Z₂
  set P₂ := projMat Z₂_tilde
  set W₂ := Yvecᵀ * P₂ * Yvec
  have hP₂_symm : P₂ᵀ = P₂ := by
    dsimp only [P₂, projMat]
    have hs : ((Z₂_tildeᵀ * Z₂_tilde)⁻¹)ᵀ = (Z₂_tildeᵀ * Z₂_tilde)⁻¹ := by
      rw [← conjTranspose_eq_transpose_of_trivial]; exact hZ₂t_pd.inv.isHermitian
    rw [Matrix.transpose_mul (Z₂_tilde * (Z₂_tildeᵀ * Z₂_tilde)⁻¹) Z₂_tildeᵀ,
      Matrix.transpose_transpose Z₂_tilde,
      Matrix.transpose_mul Z₂_tilde (Z₂_tildeᵀ * Z₂_tilde)⁻¹, hs, ← Matrix.mul_assoc]
  have hP₂_idem : P₂ * P₂ = P₂ := by
    dsimp [P₂, projMat]
    have hd : IsUnit (Z₂_tildeᵀ * Z₂_tilde).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hZ₂t_pd.isUnit
    calc (Z₂_tilde * (Z₂_tildeᵀ * Z₂_tilde)⁻¹ * Z₂_tildeᵀ) *
            (Z₂_tilde * (Z₂_tildeᵀ * Z₂_tilde)⁻¹ * Z₂_tildeᵀ)
        = Z₂_tilde * ((Z₂_tildeᵀ * Z₂_tilde)⁻¹ * (Z₂_tildeᵀ * Z₂_tilde)) *
            (Z₂_tildeᵀ * Z₂_tilde)⁻¹ * Z₂_tildeᵀ := by simp only [Matrix.mul_assoc]
      _ = Z₂_tilde * (Z₂_tildeᵀ * Z₂_tilde)⁻¹ * Z₂_tildeᵀ := by
            rw [Matrix.nonsing_inv_mul _ hd, Matrix.mul_one]
  have hW₁_split : W₁ = WZ + W₂ := by
    have hM₁_eq : M₁ = MZ + P₂ := eq_add_of_sub_eq' hM_sub
    dsimp [W₁, WZ, W₂]
    rw [hM₁_eq, Matrix.mul_add, Matrix.add_mul]
  have hW₂_symm : W₂.IsSymm := by
    dsimp [W₂]
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hP₂_symm, Matrix.mul_assoc]
  have hW₂_quad_nn : ∀ γ : Fin (1 + k₂) → ℝ, 0 ≤ γ ⬝ᵥ (W₂ *ᵥ γ) := by
    intro γ
    have h1 : γ ⬝ᵥ (W₂ *ᵥ γ) = (P₂ *ᵥ (Yvec *ᵥ γ)) ⬝ᵥ (P₂ *ᵥ (Yvec *ᵥ γ)) := by
      dsimp [W₂]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
      conv_lhs => rw [← hP₂_idem, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, hP₂_symm]
    rw [h1]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  -- Apply AppA generalized Rayleigh-Ritz to (W₂, WZ)
  obtain ⟨mu, V, _, _, hVWZV, _, _, hmu_ratio, _, ⟨hV_last_B, hV_last_A⟩, _, _, _, _, _, _⟩ :=
    AppA.result_A_15_generalized_extrema_quadratic_forms
      (by omega : 1 ≤ 1) (by omega : 1 ≤ 1 + k₂) hW₂_symm hWZ
  set μ_min := mu ⟨(1 + k₂) - 1, by omega⟩
  set γ_min : Fin (1 + k₂) → ℝ := fun r => V r ⟨(1 + k₂) - 1, by omega⟩
  have hγ_min_ne : γ_min ≠ 0 := by
    intro h0
    rw [h0, Matrix.mulVec_zero, dotProduct_zero] at hV_last_B
    exact zero_ne_one hV_last_B
  have hWZ_pos : ∀ γ : Fin (1 + k₂) → ℝ, γ ≠ 0 → 0 < γ ⬝ᵥ (WZ *ᵥ γ) :=
    fun γ hγ => by simpa [star_trivial] using hWZ.dotProduct_mulVec_pos hγ
  have hWZ_pos_iff : ∀ γ : Fin (1 + k₂) → ℝ, 0 < γ ⬝ᵥ (WZ *ᵥ γ) ↔ γ ≠ 0 := by
    intro γ
    refine ⟨fun hp h0 => ?_, hWZ_pos γ⟩
    rw [h0, Matrix.mulVec_zero, dotProduct_zero] at hp
    exact lt_irrefl 0 hp
  set S_mu : Set ℝ := {r : ℝ | ∃ γ : Fin (1 + k₂) → ℝ,
    0 < γ ⬝ᵥ (WZ *ᵥ γ) ∧ r = (γ ⬝ᵥ (W₂ *ᵥ γ)) / (γ ⬝ᵥ (WZ *ᵥ γ))}
  set S_kap : Set ℝ := {r : ℝ | ∃ γ : Fin (1 + k₂) → ℝ,
    γ ≠ 0 ∧ r = (γ ⬝ᵥ (W₁ *ᵥ γ)) / (γ ⬝ᵥ (WZ *ᵥ γ))}
  have hμ_min_mem : μ_min ∈ S_mu := by
    refine ⟨γ_min, by rw [hV_last_B]; exact zero_lt_one, ?_⟩
    rw [hV_last_A, hV_last_B, div_one]
  have hμ_lb : ∀ r ∈ S_mu, μ_min ≤ r := by
    rintro r ⟨γ, hγ_pos, rfl⟩
    exact (hmu_ratio γ ((hWZ_pos_iff γ).mp hγ_pos)).1
  have hsInf_mu : limlMuMat Y₁ Z₁ Y₂ Z₂ = μ_min :=
    le_antisymm (csInf_le ⟨μ_min, hμ_lb⟩ hμ_min_mem) (le_csInf ⟨μ_min, hμ_min_mem⟩ hμ_lb)
  have hκ_eq_1mu : κ_hat = 1 + μ_min := by
    dsimp [κ_hat, limlKappaMat]; rw [hsInf_mu]
  have hμ_nn : 0 ≤ μ_min := by
    have hnn : 0 ≤ (γ_min ⬝ᵥ (W₂ *ᵥ γ_min)) / (γ_min ⬝ᵥ (WZ *ᵥ γ_min)) :=
      div_nonneg (hW₂_quad_nn γ_min) (le_of_lt (by rw [hV_last_B]; exact zero_lt_one))
    rwa [hV_last_A, hV_last_B, div_one] at hnn
  have h1_le_κ : 1 ≤ κ_hat := by linarith
  have hκ_ratio_le : ∀ γ : Fin (1 + k₂) → ℝ, γ ≠ 0 →
      κ_hat ≤ (γ ⬝ᵥ (W₁ *ᵥ γ)) / (γ ⬝ᵥ (WZ *ᵥ γ)) := by
    intro γ hγ
    have hpos := hWZ_pos γ hγ
    have hsplit_q : (γ ⬝ᵥ (W₁ *ᵥ γ)) / (γ ⬝ᵥ (WZ *ᵥ γ)) =
        1 + (γ ⬝ᵥ (W₂ *ᵥ γ)) / (γ ⬝ᵥ (WZ *ᵥ γ)) := by
      rw [hW₁_split, Matrix.add_mulVec, dotProduct_add, add_div, div_self hpos.ne']
    rw [hsplit_q, hκ_eq_1mu]
    linarith [(hmu_ratio γ hγ).1]
  have hγ_min_kap : (γ_min ⬝ᵥ (W₁ *ᵥ γ_min)) / (γ_min ⬝ᵥ (WZ *ᵥ γ_min)) = κ_hat := by
    rw [hW₁_split, Matrix.add_mulVec, dotProduct_add, hV_last_B, hV_last_A, div_one, hκ_eq_1mu]
  have hsInf_kap : κ_hat = sInf S_kap := by
    have hmem : κ_hat ∈ S_kap := ⟨γ_min, hγ_min_ne, hγ_min_kap.symm⟩
    have hlb : ∀ r ∈ S_kap, κ_hat ≤ r := by rintro r ⟨γ, hγ, rfl⟩; exact hκ_ratio_le γ hγ
    exact (le_antisymm (csInf_le ⟨κ_hat, hlb⟩ hmem) (le_csInf ⟨κ_hat, hmem⟩ hlb)).symm
  -- Just-identified case ℓ₂ = k₂
  have hjust : ℓ₂ = k₂ → κ_hat = 1 ∧ kClassMat κ_hat X Z Y₁ = twoSLSMat X Z Y₁ := by
    intro hℓk
    subst hℓk
    let M_map : Matrix (Fin ℓ₂) (Fin (1 + ℓ₂)) ℝ := Z₂_tildeᵀ * Yvec
    have hdim := LinearMap.finrank_range_add_finrank_ker M_map.mulVecLin
    rw [Module.finrank_fin_fun] at hdim
    have hle_rk : Module.finrank ℝ (LinearMap.range M_map.mulVecLin) ≤ ℓ₂ :=
      Matrix.rank_le_height M_map
    have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker M_map.mulVecLin) := by omega
    have hker_nt : Nontrivial (LinearMap.ker M_map.mulVecLin) :=
      (Module.finrank_pos_iff (R := ℝ)).mp hker_pos
    obtain ⟨⟨γ₀, hγ₀_ker⟩, hγ₀_ne_sub⟩ := exists_ne (0 : LinearMap.ker M_map.mulVecLin)
    have hγ₀_ne : γ₀ ≠ 0 := fun h0 => hγ₀_ne_sub (Subtype.ext h0)
    have hW₂_γ₀ : γ₀ ⬝ᵥ (W₂ *ᵥ γ₀) = 0 := by
      have hm0 : (Z₂_tildeᵀ * Yvec) *ᵥ γ₀ = 0 := hγ₀_ker
      dsimp [W₂, P₂, projMat]
      have hmv : (Yvecᵀ * (Z₂_tilde * (Z₂_tildeᵀ * Z₂_tilde)⁻¹ * Z₂_tildeᵀ) * Yvec) *ᵥ γ₀ =
          (Yvecᵀ * Z₂_tilde * (Z₂_tildeᵀ * Z₂_tilde)⁻¹) *ᵥ ((Z₂_tildeᵀ * Yvec) *ᵥ γ₀) := by
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [hmv, hm0, Matrix.mulVec_zero, dotProduct_zero]
    have hle1 : κ_hat ≤ 1 := by
      have hle := hκ_ratio_le γ₀ hγ₀_ne
      rw [hW₁_split, Matrix.add_mulVec, dotProduct_add, hW₂_γ₀, add_zero,
        div_self (hWZ_pos γ₀ hγ₀_ne).ne'] at hle
      exact hle
    have hκ1 : κ_hat = 1 := le_antisymm hle1 h1_le_κ
    refine ⟨hκ1, ?_⟩
    rw [hκ1]
    unfold kClassMat twoSLSMat
    dsimp only
    have h1MZ : (1 : Matrix (Fin n) (Fin n) ℝ) - (1 : ℝ) • (1 - Z * (Zᵀ * Z)⁻¹ * Zᵀ) =
        Z * (Zᵀ * Z)⁻¹ * Zᵀ := by
      rw [one_smul]; abel
    rw [h1MZ]
    simp only [Matrix.mul_assoc]
  -- Part 2: Strict eigenvalue separation ⇒ γ̂_0 ≠ 0, PosDef of k-class matrix, and closed form
  refine ⟨⟨hsInf_kap, ⟨γ_min, hγ_min_ne, hγ_min_kap⟩, hκ_ratio_le, h1_le_κ, hjust⟩, fun hsep => ?_⟩
  -- Helper: embed v : Fin k₂ → ℝ as (0, v) : Fin (1 + k₂) → ℝ
  let emb₂ : (Fin k₂ → ℝ) → (Fin (1 + k₂) → ℝ) :=
    fun v q => if h : q.1 < 1 then 0 else v ⟨q.1 - 1, by omega⟩
  have hemb_Yvec : ∀ v : Fin k₂ → ℝ, Yvec *ᵥ emb₂ v = Y₂ *ᵥ v := by
    intro v
    dsimp [Yvec, endogMat]
    rw [stackCols_mulVec]
    have h0 : (fun j : Fin 1 => emb₂ v (Fin.castAdd k₂ j)) = 0 := by
      ext j
      have hj : (Fin.castAdd k₂ j).1 < 1 := j.isLt
      simp only [emb₂, hj, ↓reduceDIte, Pi.zero_apply]
    have hv : (fun j : Fin k₂ => emb₂ v (Fin.natAdd 1 j)) = v := by
      ext j
      have hj : ¬ ((Fin.natAdd 1 j).1 < 1) := by simp
      simp only [emb₂, hj, ↓reduceDIte]
      congr 1; ext; simp
    rw [h0, hv, Matrix.mulVec_zero, zero_add]
  have hemb_ne : ∀ {v : Fin k₂ → ℝ}, v ≠ 0 → emb₂ v ≠ 0 := by
    intro v hv h0
    apply hv
    ext j
    have hj := congrFun h0 (Fin.natAdd 1 j)
    have hnot : ¬ ((Fin.natAdd 1 j).1 < 1) := by simp
    simp only [emb₂, hnot, ↓reduceDIte, Pi.zero_apply] at hj
    have hj' : (⟨(Fin.natAdd 1 j).1 - 1, by omega⟩ : Fin k₂) = j := by ext; simp
    rwa [hj'] at hj
  -- Show S₂₂ := Y₂ᵀ * (M₁ - κ_hat • MZ) * Y₂ is PosDef
  set S₂₂ : Matrix (Fin k₂) (Fin k₂) ℝ := Y₂ᵀ * (M₁ - κ_hat • MZ) * Y₂
  have hMZ_symm : MZᵀ = MZ := by
    dsimp [MZ, annihMat, projMat]
    have hs : ((Zᵀ * Z)⁻¹)ᵀ = (Zᵀ * Z)⁻¹ := by
      rw [← conjTranspose_eq_transpose_of_trivial]; exact hZZ.inv.isHermitian
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hs, Matrix.mul_assoc]
  have hM₁_symm : M₁ᵀ = M₁ := by
    dsimp [M₁, annihMat, projMat]
    have hs : ((Z₁ᵀ * Z₁)⁻¹)ᵀ = (Z₁ᵀ * Z₁)⁻¹ := by
      rw [← conjTranspose_eq_transpose_of_trivial]; exact hZ₁_pd.inv.isHermitian
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hs, Matrix.mul_assoc]
  have hS₂₂_pd : S₂₂.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v hv => ?_⟩
    · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
      dsimp [S₂₂]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.transpose_sub, hM₁_symm, Matrix.transpose_smul, hMZ_symm, Matrix.mul_assoc]
    · simp only [star_trivial]
      have hv_WZ_pos : 0 < v ⬝ᵥ ((Y₂ᵀ * MZ * Y₂) *ᵥ v) := by
        have hp := hWZ_pos (emb₂ v) (hemb_ne hv)
        have h1 : emb₂ v ⬝ᵥ (WZ *ᵥ emb₂ v) = v ⬝ᵥ ((Y₂ᵀ * MZ * Y₂) *ᵥ v) := by
          dsimp [WZ]
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hemb_Yvec,
            Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
            hemb_Yvec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          symm
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
        rwa [h1] at hp
      have hlt := (lt_div_iff₀ hv_WZ_pos).mp (hsep v hv)
      have hexp : v ⬝ᵥ (S₂₂ *ᵥ v) =
          v ⬝ᵥ ((Y₂ᵀ * M₁ * Y₂) *ᵥ v) - κ_hat * (v ⬝ᵥ ((Y₂ᵀ * MZ * Y₂) *ᵥ v)) := by
        dsimp [S₂₂]
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mulVec, dotProduct_sub,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      linarith
  -- Show MZ * Z₁ = 0 and Xᵀ * (1 - κ_hat • MZ) * X is PosDef via Schur complement
  have hMZ_Z₁ : MZ * Z₁ = 0 := by
    dsimp [MZ, annihMat]
    rw [hPZ_eq, Matrix.sub_mul, Matrix.one_mul, Matrix.add_mul]
    have hP₁_Z₁ : projMat Z₁ * Z₁ = Z₁ := by
      dsimp [projMat]
      have hd : IsUnit (Z₁ᵀ * Z₁).det := (Matrix.isUnit_iff_isUnit_det _).mp hZ₁_pd.isUnit
      calc Z₁ * (Z₁ᵀ * Z₁)⁻¹ * Z₁ᵀ * Z₁
          = Z₁ * ((Z₁ᵀ * Z₁)⁻¹ * (Z₁ᵀ * Z₁)) := by simp only [Matrix.mul_assoc]
        _ = Z₁ := by rw [Matrix.nonsing_inv_mul _ hd, Matrix.mul_one]
    have hP₂_Z₁ : P₂ * Z₁ = 0 := by
      dsimp [P₂, projMat, Z₂_tilde]
      have hM₁_Z₁ : M₁ * Z₁ = 0 := by
        dsimp [M₁, annihMat]; rw [Matrix.sub_mul, Matrix.one_mul, hP₁_Z₁, sub_self]
      rw [Matrix.transpose_mul, hM₁_symm, Matrix.mul_assoc, Matrix.mul_assoc,
        Matrix.mul_assoc Z₂ᵀ M₁ Z₁, hM₁_Z₁,
        Matrix.mul_zero, Matrix.mul_zero, Matrix.mul_zero]
    rw [hP₁_Z₁, hP₂_Z₁, add_zero, sub_self]
  set K_mat := Xᵀ * (1 - κ_hat • MZ) * X
  have hK_symm : K_mat.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    dsimp [K_mat]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, hMZ_symm, Matrix.mul_assoc]
  have hK_pd : K_mat.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hK_symm, fun c hc => ?_⟩
    simp only [star_trivial]
    let c₁ : Fin k₁ → ℝ := fun i => c (Fin.castAdd k₂ i)
    let c₂ : Fin k₂ → ℝ := fun j => c (Fin.natAdd k₁ j)
    have hXc : X *ᵥ c = Z₁ *ᵥ c₁ + Y₂ *ᵥ c₂ := stackCols_mulVec Z₁ Y₂ c
    have h1MZ_Z₁ : (1 - κ_hat • MZ) * Z₁ = Z₁ := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, hMZ_Z₁, smul_zero, sub_zero]
    -- Complete the square in c₁: Z₁ c₁ + Y₂ c₂ = Z₁ (c₁ + (Z₁'Z₁)⁻¹ Z₁' Y₂ c₂) + M₁ Y₂ c₂
    set d₁ : Fin k₁ → ℝ := c₁ + (Z₁ᵀ * Z₁)⁻¹ *ᵥ ((Z₁ᵀ * Y₂) *ᵥ c₂)
    have hP₁_Y₂ : Z₁ *ᵥ ((Z₁ᵀ * Z₁)⁻¹ *ᵥ ((Z₁ᵀ * Y₂) *ᵥ c₂)) = projMat Z₁ *ᵥ (Y₂ *ᵥ c₂) := by
      dsimp [projMat]
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hquad_decomp : c ⬝ᵥ (K_mat *ᵥ c) =
        d₁ ⬝ᵥ ((Z₁ᵀ * Z₁) *ᵥ d₁) + c₂ ⬝ᵥ (S₂₂ *ᵥ c₂) := by
      have hK_quad : c ⬝ᵥ (K_mat *ᵥ c) = (X *ᵥ c) ⬝ᵥ ((1 - κ_hat • MZ) *ᵥ (X *ᵥ c)) := by
        dsimp [K_mat]
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
      rw [hK_quad, hXc, Matrix.mulVec_add, Matrix.mulVec_mulVec c₁ (1 - κ_hat • MZ) Z₁, h1MZ_Z₁]
      -- Expand both sides via dotProduct bilinear identities
      have hZ₁_d₁ : Z₁ *ᵥ d₁ = Z₁ *ᵥ c₁ + projMat Z₁ *ᵥ (Y₂ *ᵥ c₂) := by
        dsimp [d₁]; rw [Matrix.mulVec_add, hP₁_Y₂]
      have hd₁_quad : d₁ ⬝ᵥ ((Z₁ᵀ * Z₁) *ᵥ d₁) = (Z₁ *ᵥ d₁) ⬝ᵥ (Z₁ *ᵥ d₁) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          Matrix.transpose_transpose]
      have hP₁_symm : (projMat Z₁)ᵀ = projMat Z₁ := by
        dsimp [projMat]
        have hs : ((Z₁ᵀ * Z₁)⁻¹)ᵀ = (Z₁ᵀ * Z₁)⁻¹ := by
          rw [← conjTranspose_eq_transpose_of_trivial]; exact hZ₁_pd.inv.isHermitian
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hs, Matrix.mul_assoc]
      have hP₁_idem : projMat Z₁ * projMat Z₁ = projMat Z₁ := by
        dsimp [projMat]
        have hd : IsUnit (Z₁ᵀ * Z₁).det := (Matrix.isUnit_iff_isUnit_det _).mp hZ₁_pd.isUnit
        calc (Z₁ * (Z₁ᵀ * Z₁)⁻¹ * Z₁ᵀ) * (Z₁ * (Z₁ᵀ * Z₁)⁻¹ * Z₁ᵀ)
            = Z₁ * ((Z₁ᵀ * Z₁)⁻¹ * (Z₁ᵀ * Z₁)) * (Z₁ᵀ * Z₁)⁻¹ * Z₁ᵀ := by simp only [Matrix.mul_assoc]
          _ = Z₁ * (Z₁ᵀ * Z₁)⁻¹ * Z₁ᵀ := by rw [Matrix.nonsing_inv_mul _ hd, Matrix.mul_one]
      have hP₁_Z₁ : projMat Z₁ * Z₁ = Z₁ := by
        dsimp [projMat]
        have hd : IsUnit (Z₁ᵀ * Z₁).det := (Matrix.isUnit_iff_isUnit_det _).mp hZ₁_pd.isUnit
        calc Z₁ * (Z₁ᵀ * Z₁)⁻¹ * Z₁ᵀ * Z₁
            = Z₁ * ((Z₁ᵀ * Z₁)⁻¹ * (Z₁ᵀ * Z₁)) := by simp only [Matrix.mul_assoc]
          _ = Z₁ := by rw [Matrix.nonsing_inv_mul _ hd, Matrix.mul_one]
      have hMZ_c₁ : (Z₁ *ᵥ c₁) ⬝ᵥ (MZ *ᵥ (Y₂ *ᵥ c₂)) = 0 := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hMZ_symm, Matrix.mulVec_mulVec,
          hMZ_Z₁, Matrix.zero_mulVec, zero_dotProduct]
      have hc₂_S : c₂ ⬝ᵥ (S₂₂ *ᵥ c₂) =
          (Y₂ *ᵥ c₂) ⬝ᵥ (Y₂ *ᵥ c₂) - (projMat Z₁ *ᵥ (Y₂ *ᵥ c₂)) ⬝ᵥ (projMat Z₁ *ᵥ (Y₂ *ᵥ c₂)) -
            κ_hat * ((Y₂ *ᵥ c₂) ⬝ᵥ (MZ *ᵥ (Y₂ *ᵥ c₂))) := by
        dsimp [S₂₂, M₁, annihMat]
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
        rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
          dotProduct_sub, dotProduct_sub, dotProduct_smul, smul_eq_mul]
        congr 2
        conv_rhs => rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hP₁_symm,
          Matrix.mulVec_mulVec, hP₁_idem, dotProduct_comm]
      have hp_cross : (Z₁ *ᵥ c₁) ⬝ᵥ (projMat Z₁ *ᵥ (Y₂ *ᵥ c₂)) = (Z₁ *ᵥ c₁) ⬝ᵥ (Y₂ *ᵥ c₂) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hP₁_symm,
          Matrix.mulVec_mulVec, hP₁_Z₁]
      rw [hd₁_quad, hZ₁_d₁, hc₂_S]
      simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        add_dotProduct, dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul,
        hMZ_c₁, hp_cross]
      have hcomm1 : (Y₂ *ᵥ c₂) ⬝ᵥ (Z₁ *ᵥ c₁) = (Z₁ *ᵥ c₁) ⬝ᵥ (Y₂ *ᵥ c₂) := dotProduct_comm _ _
      have hcomm2 : (projMat Z₁ *ᵥ (Y₂ *ᵥ c₂)) ⬝ᵥ (Z₁ *ᵥ c₁) = (Z₁ *ᵥ c₁) ⬝ᵥ (Y₂ *ᵥ c₂) := by
        rw [dotProduct_comm, hp_cross]
      linarith
    rw [hquad_decomp]
    by_cases hc₂0 : c₂ = 0
    · have hd₁_ne : d₁ ≠ 0 := by
        have hd₁_eq : d₁ = c₁ := by dsimp [d₁]; rw [hc₂0, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]
        rw [hd₁_eq]
        intro hc₁0
        apply hc
        ext q
        by_cases hq : q.1 < k₁
        · exact congrFun hc₁0 ⟨q.1, hq⟩
        · have hj := congrFun hc₂0 ⟨q.1 - k₁, by omega⟩
          dsimp only [c₂] at hj
          have hq_eq : Fin.natAdd k₁ ⟨q.1 - k₁, by omega⟩ = q := by
            apply Fin.ext; simp only [Fin.val_natAdd]; omega
          rwa [hq_eq] at hj
      have hp1 : 0 < d₁ ⬝ᵥ ((Z₁ᵀ * Z₁) *ᵥ d₁) := by
        simpa [star_trivial] using hZ₁_pd.dotProduct_mulVec_pos hd₁_ne
      have hp2 : c₂ ⬝ᵥ (S₂₂ *ᵥ c₂) = 0 := by rw [hc₂0, Matrix.mulVec_zero, dotProduct_zero]
      linarith
    · have hp1 : 0 ≤ d₁ ⬝ᵥ ((Z₁ᵀ * Z₁) *ᵥ d₁) := by
        simpa [star_trivial] using hZ₁_pd.posSemidef.dotProduct_mulVec_nonneg d₁
      have hp2 : 0 < c₂ ⬝ᵥ (S₂₂ *ᵥ c₂) := by
        simpa [star_trivial] using hS₂₂_pd.dotProduct_mulVec_pos hc₂0
      linarith
  refine ⟨hK_pd, fun γ_hat hγ_ne hγ_opt => ?_⟩
  -- 1. γ_hat 0 ≠ 0
  have hγ0_ne : γ_hat (Fin.castAdd k₂ 0) ≠ 0 := by
    intro h0
    let v : Fin k₂ → ℝ := fun j => γ_hat (Fin.natAdd 1 j)
    have hγ_eq : γ_hat = emb₂ v := by
      ext q
      by_cases hq : q.1 < 1
      · have hq0 : q = Fin.castAdd k₂ 0 := by
          apply Fin.ext
          simp only [Fin.val_castAdd, Fin.val_zero]
          omega
        have hemb_q : emb₂ v q = 0 := by simp only [emb₂, hq, ↓reduceDIte]
        rw [hemb_q, hq0, h0]
      · simp only [emb₂, hq, ↓reduceDIte, v]
        exact congrArg γ_hat (by ext; simp; omega)
    have hv_ne' : v ≠ 0 := by
      intro hv0
      apply hγ_ne
      rw [hγ_eq, hv0]
      ext q; simp [emb₂]
    have h1 : γ_hat ⬝ᵥ (W₁ *ᵥ γ_hat) = v ⬝ᵥ ((Y₂ᵀ * M₁ * Y₂) *ᵥ v) := by
      rw [hγ_eq]
      dsimp [W₁]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hemb_Yvec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose, hemb_Yvec,
        Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      symm
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
    have h2 : γ_hat ⬝ᵥ (WZ *ᵥ γ_hat) = v ⬝ᵥ ((Y₂ᵀ * MZ * Y₂) *ᵥ v) := by
      rw [hγ_eq]
      dsimp [WZ]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hemb_Yvec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose, hemb_Yvec,
        Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      symm
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
    rw [h1, h2] at hγ_opt
    exact (ne_of_lt (hsep v hv_ne')) hγ_opt.symm
  refine ⟨hγ0_ne, ?_⟩
  intro β₂_hat β₁_hat
  -- 2. Since S_full := W₁ - κ_hat • WZ is symmetric and positive semidefinite,
  -- γ_hat ⬝ᵥ (S_full *ᵥ γ_hat) = 0 implies S_full *ᵥ γ_hat = 0 (discriminant / Cauchy-Schwarz)!
  set S_full := W₁ - κ_hat • WZ
  have hSfull_symm : S_fullᵀ = S_full := by
    dsimp [S_full, W₁, WZ]
    rw [Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hM₁_symm,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hMZ_symm,
      Matrix.mul_assoc, Matrix.mul_assoc]
  have hSfull_nn : ∀ x : Fin (1 + k₂) → ℝ, 0 ≤ x ⬝ᵥ (S_full *ᵥ x) := by
    intro x
    by_cases hx : x = 0
    · subst hx; simp
    · have hle := (le_div_iff₀ (hWZ_pos x hx)).mp (hκ_ratio_le x hx)
      dsimp [S_full]
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      linarith
  have hSfull_zero_quad : γ_hat ⬝ᵥ (S_full *ᵥ γ_hat) = 0 := by
    have hpos := hWZ_pos γ_hat hγ_ne
    have heq := (div_eq_iff hpos.ne').mp hγ_opt
    dsimp [S_full]
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    linarith
  have hSfull_mulVec_zero : S_full *ᵥ γ_hat = 0 := by
    set u := S_full *ᵥ γ_hat
    have huu : u ⬝ᵥ u = 0 := by
      by_contra hne
      have huu_pos : 0 < u ⬝ᵥ u := by
        obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp (fun hu0 : u = 0 => hne (by rw [hu0, dotProduct_zero]))
        exact Finset.sum_pos' (fun i _ => mul_self_nonneg _) ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
      -- Test x = γ_hat + t • u at t = -(u ⬝ᵥ u) / (u ⬝ᵥ S_full *ᵥ u + 1)
      set denom := u ⬝ᵥ (S_full *ᵥ u) + 1
      have hden_pos : 0 < denom := by linarith [hSfull_nn u]
      set t := -(u ⬝ᵥ u) / denom
      have hnn_t := hSfull_nn (γ_hat + t • u)
      have hexp : (γ_hat + t • u) ⬝ᵥ (S_full *ᵥ (γ_hat + t • u)) =
          2 * t * (u ⬝ᵥ u) + t ^ 2 * (u ⬝ᵥ (S_full *ᵥ u)) := by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
          dotProduct_add, smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, hSfull_zero_quad]
        have hsym_u : γ_hat ⬝ᵥ (S_full *ᵥ u) = u ⬝ᵥ u := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSfull_symm]
        have hsym_u2 : u ⬝ᵥ (S_full *ᵥ γ_hat) = u ⬝ᵥ u := rfl
        rw [hsym_u, hsym_u2]
        ring
      rw [hexp] at hnn_t
      have hneg : 2 * t * (u ⬝ᵥ u) + t ^ 2 * (u ⬝ᵥ (S_full *ᵥ u)) < 0 := by
        have hle_d : u ⬝ᵥ (S_full *ᵥ u) ≤ denom := by dsimp [denom]; linarith
        have ht2 : t ^ 2 * (u ⬝ᵥ (S_full *ᵥ u)) ≤ t ^ 2 * denom :=
          mul_le_mul_of_nonneg_left hle_d (sq_nonneg t)
        have hval : 2 * t * (u ⬝ᵥ u) + t ^ 2 * denom = -((u ⬝ᵥ u) ^ 2 / denom) := by
          dsimp [t]
          field_simp [hden_pos.ne']
          ring
        have hpos_div : 0 < (u ⬝ᵥ u) ^ 2 / denom := div_pos (sq_pos_of_pos huu_pos) hden_pos
        linarith
      linarith
    ext i
    have hi_le : u i * u i ≤ u ⬝ᵥ u :=
      Finset.single_le_sum (fun j _ => mul_self_nonneg (u j)) (Finset.mem_univ i)
    rw [huu] at hi_le
    exact mul_self_eq_zero.mp (le_antisymm hi_le (mul_self_nonneg _))
  -- Rescale by (γ_hat 0)⁻¹: γ_norm = (1, -β₂_hat) satisfies S_full *ᵥ γ_norm = 0
  let γ_norm : Fin (1 + k₂) → ℝ := (γ_hat (Fin.castAdd k₂ 0))⁻¹ • γ_hat
  have hS_norm : S_full *ᵥ γ_norm = 0 := by
    dsimp [γ_norm]; rw [Matrix.mulVec_smul, hSfull_mulVec_zero, smul_zero]
  have hYvec_γnorm : Yvec *ᵥ γ_norm = Y₁ - Y₂ *ᵥ β₂_hat := by
    dsimp [Yvec, endogMat]
    rw [stackCols_mulVec]
    have h1 : (fun j : Fin 1 => γ_norm (Fin.castAdd k₂ j)) = fun _ => 1 := by
      ext j
      have hj : j = 0 := Subsingleton.elim j 0; subst hj
      simp [γ_norm, inv_mul_cancel₀ hγ0_ne]
    have h2 : (fun j : Fin k₂ => γ_norm (Fin.natAdd 1 j)) = -β₂_hat := by
      ext j
      simp [γ_norm, β₂_hat, div_eq_inv_mul]
    rw [h1, h2, Matrix.mulVec_neg, sub_eq_add_neg]
    congr 1
    ext i; simp [Matrix.mulVec, dotProduct]
  -- Extract bottom k₂ equations of S_full *ᵥ γ_norm = 0 -> equation (12.38)
  have heq_12_38 : (Y₂ᵀ * (M₁ - κ_hat • MZ)) *ᵥ (Y₁ - Y₂ *ᵥ β₂_hat) = 0 := by
    ext j
    have hj := congrFun hS_norm (Fin.natAdd 1 j)
    have hS_mat : S_full = Yvecᵀ * (M₁ - κ_hat • MZ) * Yvec := by
      symm
      dsimp [S_full, W₁, WZ]
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    have hS_rew : S_full *ᵥ γ_norm = Yvecᵀ *ᵥ ((M₁ - κ_hat • MZ) *ᵥ (Yvec *ᵥ γ_norm)) := by
      rw [hS_mat, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [hS_rew, hYvec_γnorm] at hj
    dsimp [Yvec, endogMat] at hj
    rw [transpose_stackCols_mulVec] at hj
    have hnot : ¬ ((Fin.natAdd 1 j).1 < 1) := by simp
    simp only [hnot, ↓reduceDIte] at hj
    have hj' : (⟨(Fin.natAdd 1 j).1 - 1, by omega⟩ : Fin k₂) = j := by ext; simp
    rw [hj'] at hj
    rw [← Matrix.mulVec_mulVec]
    exact hj
  -- Verify K_mat *ᵥ β_stack = (Xᵀ * (1 - κ_hat • MZ)) *ᵥ Y₁
  let β_stack : Fin (k₁ + k₂) → ℝ :=
    fun q => if h : q.1 < k₁ then β₁_hat ⟨q.1, h⟩ else β₂_hat ⟨q.1 - k₁, by omega⟩
  have hX_β : X *ᵥ β_stack = Z₁ *ᵥ β₁_hat + Y₂ *ᵥ β₂_hat := by
    dsimp [X]
    rw [stackCols_mulVec]
    congr 1
    · congr 1; ext i; simp [β_stack, i.isLt]
    · congr 1; ext j
      have hj : ¬ ((Fin.natAdd k₁ j).1 < k₁) := by simp
      simp only [β_stack, hj, ↓reduceDIte]
      exact congrArg β₂_hat (by ext; simp)
  have hZ₁_β₁ : Z₁ *ᵥ β₁_hat = projMat Z₁ *ᵥ (Y₁ - Y₂ *ᵥ β₂_hat) := by
    dsimp [β₁_hat, projMat]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hZ₁_det : IsUnit (Z₁ᵀ * Z₁).det := (Matrix.isUnit_iff_isUnit_det _).mp hZ₁_pd.isUnit
  have hnormal_K : K_mat *ᵥ β_stack = (Xᵀ * (1 - κ_hat • MZ)) *ᵥ Y₁ := by
    have hres_eq : Y₁ - X *ᵥ β_stack = M₁ *ᵥ (Y₁ - Y₂ *ᵥ β₂_hat) := by
      rw [hX_β, hZ₁_β₁]
      dsimp [M₁, annihMat]
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      abel
    suffices h0 : (Xᵀ * (1 - κ_hat • MZ)) *ᵥ (Y₁ - X *ᵥ β_stack) = 0 by
      rw [Matrix.mulVec_sub, sub_eq_zero] at h0
      dsimp [K_mat]
      rw [← Matrix.mulVec_mulVec, h0]
    rw [hres_eq]
    ext q
    rw [← Matrix.mulVec_mulVec]
    dsimp [X]
    rw [transpose_stackCols_mulVec]
    by_cases hq : q.1 < k₁
    · simp only [hq, ↓reduceDIte]
      -- Z₁ᵀ * (1 - κ_hat • MZ) * M₁ = Z₁ᵀ * M₁ = 0
      have hZ₁T_1MZ : Z₁ᵀ *ᵥ ((1 - κ_hat • MZ) *ᵥ (M₁ *ᵥ (Y₁ - Y₂ *ᵥ β₂_hat))) = 0 := by
        have h1 : Z₁ᵀ * (1 - κ_hat • MZ) = Z₁ᵀ := by
          have htr := congrArg Matrix.transpose
            (show (1 - κ_hat • MZ) * Z₁ = Z₁ by
              rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, hMZ_Z₁, smul_zero, sub_zero])
          rw [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one,
            Matrix.transpose_smul, hMZ_symm] at htr
          exact htr
        have h2 : Z₁ᵀ * M₁ = 0 := by
          dsimp [M₁, annihMat, projMat]
          rw [Matrix.mul_sub, Matrix.mul_one]
          have hcancel : Z₁ᵀ * (Z₁ * (Z₁ᵀ * Z₁)⁻¹ * Z₁ᵀ) = Z₁ᵀ := by
            calc Z₁ᵀ * (Z₁ * (Z₁ᵀ * Z₁)⁻¹ * Z₁ᵀ)
                = ((Z₁ᵀ * Z₁) * (Z₁ᵀ * Z₁)⁻¹) * Z₁ᵀ := by simp only [Matrix.mul_assoc]
              _ = Z₁ᵀ := by rw [Matrix.mul_nonsing_inv _ hZ₁_det, Matrix.one_mul]
          rw [hcancel, sub_self]
        rw [Matrix.mulVec_mulVec, h1, Matrix.mulVec_mulVec, h2, Matrix.zero_mulVec]
      exact congrFun hZ₁T_1MZ ⟨q.1, hq⟩
    · simp only [hq, ↓reduceDIte]
      -- (1 - κ_hat • MZ) * M₁ = M₁ - κ_hat • MZ since MZ * M₁ = MZ
      have hMZ_M₁ : MZ * M₁ = MZ := by
        have hMZ_P₁ : MZ * projMat Z₁ = 0 := by
          dsimp [projMat]
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hMZ_Z₁, Matrix.zero_mul, Matrix.zero_mul]
        dsimp [M₁, annihMat]
        rw [Matrix.mul_sub, Matrix.mul_one, hMZ_P₁, sub_zero]
      have hprod_M : (1 - κ_hat • MZ) * M₁ = M₁ - κ_hat • MZ := by
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, hMZ_M₁]
      have hY₂_eq : Y₂ᵀ *ᵥ ((1 - κ_hat • MZ) *ᵥ (M₁ *ᵥ (Y₁ - Y₂ *ᵥ β₂_hat))) = 0 := by
        rw [Matrix.mulVec_mulVec (Y₁ - Y₂ *ᵥ β₂_hat) (1 - κ_hat • MZ) M₁, hprod_M,
          Matrix.mulVec_mulVec, heq_12_38]
      exact congrFun hY₂_eq ⟨q.1 - k₁, by omega⟩
  have hK_det : IsUnit K_mat.det := (Matrix.isUnit_iff_isUnit_det _).mp hK_pd.isUnit
  unfold kClassMat
  change β_stack = K_mat⁻¹ *ᵥ ((Xᵀ * (1 - κ_hat • MZ)) *ᵥ Y₁)
  rw [← hnormal_K, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hK_det, Matrix.one_mulVec]


private lemma euclideanSpace_sum_apply {ι : Type*} {d : ℕ} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin d)) (a : Fin d) :
    (∑ i ∈ s, f i).ofLp a = ∑ i ∈ s, (f i).ofLp a := by
  simp

private lemma continuous_inner_const {d : ℕ} (β : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) => ⟪x, β⟫) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin d) => ⟪x, β⟫) =
      fun x => ∑ a : Fin d, β a * x a := by
    ext x; simp [PiLp.inner_apply]
  rw [heq]
  exact continuous_finsetSum Finset.univ fun a _ =>
    continuous_const.mul (PiLp.continuous_apply 2 _ a)

private lemma tendsto_probReal_Iic_of_tendstoInDistribution
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W : ℕ → Ω → ℝ} {W₀ : Ω' → ℝ}
    (hW : TendstoInDistribution W atTop W₀ (fun _ => P) P')
    {c : ℝ} (hnull : (P'.map W₀) {c} = 0) :
    Tendsto (fun n => P.real {ω | W n ω ≤ c}) atTop (𝓝 ((P'.map W₀).real (Iic c))) := by
  have h1 : ∀ n, IsProbabilityMeasure (P.map (W n)) :=
    fun n => isProbabilityMeasure_map_of_aemeasurable (hW.forall_aemeasurable n)
  have h0 : IsProbabilityMeasure (P'.map W₀) :=
    isProbabilityMeasure_map_of_aemeasurable hW.aemeasurable_limit
  have hfr : (((⟨P'.map W₀, h0⟩ : ProbabilityMeasure ℝ) : Measure ℝ)) (frontier (Iic c)) = 0 := by
    change (P'.map W₀) (frontier (Iic c)) = 0
    rwa [frontier_Iic]
  have hport := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hW.tendsto hfr
  have hreal : Tendsto
      (fun n => ((((⟨P.map (W n), h1 n⟩ : ProbabilityMeasure ℝ) : Measure ℝ)) (Iic c)).toReal)
      atTop (𝓝 ((P'.map W₀).real (Iic c))) := by
    have hfin : (((⟨P'.map W₀, h0⟩ : ProbabilityMeasure ℝ) : Measure ℝ)) (Iic c) ≠ ⊤ :=
      measure_ne_top _ _
    simpa [Measure.real, Function.comp_def] using (ENNReal.tendsto_toReal hfin).comp hport
  refine hreal.congr fun n => ?_
  change ((P.map (W n)) (Iic c)).toReal = P.real {ω | W n ω ≤ c}
  rw [Measure.map_apply_of_aemeasurable (hW.forall_aemeasurable n) measurableSet_Iic,
    ← measureReal_def]
  rfl

/-! ### Additional Public Definitions for Sections 12.18-12.21 -/

/-- ECON Result (12.18 invalidity of second-stage OLS residuals and standard errors in 2SLS).
Naive second-stage OLS residual `v̂_i = Y_{1,i} - ⟪X̂_i, β̂_{2sls}⟫` (12.41), where
`X̂_i = Γ̂' Z_i` and `Γ̂ = Q̂_{ZZ}⁻¹ Q̂_{ZX}`. -/
def secondStageOLSResidual {Ω : Type*} {k ℓ : ℕ}
    (Y₁ : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)) (n i : ℕ) (ω : Ω) : ℝ :=
  let Γ_hat := (sampleCrossMat Z Z n ω)⁻¹ * sampleCrossMat Z X n ω
  let X_hat_i : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (Γ_hatᵀ *ᵥ (Z i ω).ofLp)
  Y₁ i ω - ⟪X_hat_i, twoSLSEstimator Y₁ X Z n ω⟫

/-- ECON Result (12.18 invalidity of second-stage OLS residuals and standard errors in 2SLS).
Naive second-stage OLS error-variance estimator `σ̂_v² = n⁻¹ ∑_{i < n} v̂_i²`. -/
def sigmaHatSqSecondStage {Ω : Type*} {k ℓ : ℕ}
    (Y₁ : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)) (n : ℕ) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (secondStageOLSResidual Y₁ X Z n i ω) ^ 2

/-- ECON Result (12.19 asymptotic equivalence of LIML and 2SLS).
Sample-process k-class estimator
`β̂_κ = (Q̂_{XZ} Q̂_{ZZ}⁻¹ Q̂_{ZX} - (κ - 1) (Q̂_{XX} - Q̂_{XZ} Q̂_{ZZ}⁻¹ Q̂_{ZX}))⁻¹ ...`,
defined directly from `kClassMat` on the first `n` observations. -/
def kClassEstimator {Ω : Type*} {k ℓ : ℕ}
    (κ : ℕ → Ω → ℝ)
    (Y₁ : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)) (n : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (kClassMat (κ n ω)
    (Matrix.of fun (i : Fin n) (a : Fin k) => X i.1 ω a)
    (Matrix.of fun (i : Fin n) (b : Fin ℓ) => Z i.1 ω b)
    (fun i : Fin n => Y₁ i.1 ω))

/-- ECON Definition (12.20 delta-method 2SLS covariance matrix estimator).
Population delta-method asymptotic covariance matrix `V_θ = R' V_β R` for `θ = r(β)`. -/
def asympVarTheta2SLS {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k ℓ q : ℕ}
    (Y₁₀ : Ω → ℝ) (X₀ : Ω → EuclideanSpace ℝ (Fin k))
    (Z₀ : Ω → EuclideanSpace ℝ (Fin ℓ)) (β : EuclideanSpace ℝ (Fin k))
    (r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q)) :
    Matrix (Fin q) (Fin q) ℝ :=
  (Ch07.gradTransposed r β)ᵀ * asympVar2SLS P Y₁₀ X₀ Z₀ β * Ch07.gradTransposed r β

/-- ECON Definition (12.20 delta-method 2SLS covariance matrix estimator).
Sample delta-method 2SLS covariance matrix estimator `V̂_θ = R̂' V̂_β R̂`. -/
def varHatTheta2SLS {Ω : Type*} {k ℓ q : ℕ}
    (Y₁ : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ))
    (r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q))
    (n : ℕ) (ω : Ω) : Matrix (Fin q) (Fin q) ℝ :=
  let β_hat := twoSLSEstimator Y₁ X Z n ω
  (Ch07.gradTransposed r β_hat)ᵀ * varHat2SLS Y₁ X Z n ω * Ch07.gradTransposed r β_hat

/-- ECON Definition (12.21 Wald statistic for 2SLS).
Heteroskedasticity-robust 2SLS Wald statistic `W(θ₀) = n (r(β̂_{2sls}) - θ₀)' V̂_θ⁻¹ (r(β̂_{2sls}) - θ₀)`. -/
def waldStatistic2SLS {Ω : Type*} {k ℓ q : ℕ}
    (Y₁ : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ))
    (r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q))
    (θ₀ : EuclideanSpace ℝ (Fin q)) (n : ℕ) (ω : Ω) : ℝ :=
  let θ_hat := r (twoSLSEstimator Y₁ X Z n ω)
  (n : ℝ) * ((θ_hat - θ₀).ofLp ⬝ᵥ ((varHatTheta2SLS Y₁ X Z r n ω)⁻¹ *ᵥ (θ_hat - θ₀).ofLp))

/-! ### Assumptions 12.1 and 12.2 -/

/-- ECON Assumption 12.1.
i.i.d. sampling of `(Y_{1,i}, X_i, Z_i)` with finite second moments (`MemLp` 2), positive definite
instrument Gram matrix `Q_{ZZ} = E[Z Z']`, full column rank `rank(Q_{ZX}) = k`, and instrument
orthogonality `E[Z e] = 0` for `e = Y₁ - ⟪X, β⟫`. -/
structure Assumption12_1 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {k ℓ : ℕ} (Y₁ : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)) (β : EuclideanSpace ℝ (Fin k)) : Prop where
  indep : iIndepFun (fun i ω => (Y₁ i ω, X i ω, Z i ω)) P
  ident : ∀ i : ℕ, IdentDistrib (fun ω => (Y₁ i ω, X i ω, Z i ω))
    (fun ω => (Y₁ 0 ω, X 0 ω, Z 0 ω)) P P
  memLp_Y₁ : MemLp (Y₁ 0) 2 P
  memLp_X : MemLp (X 0) 2 P
  memLp_Z : MemLp (Z 0) 2 P
  posDef_QZZ : (popCrossMat P (Z 0) (Z 0)).PosDef
  rank_QZX : (popCrossMat P (Z 0) (X 0)).rank = k
  exog : ∀ a : Fin ℓ, ∫ ω, Z 0 ω a * (Y₁ 0 ω - ⟪X 0 ω, β⟫) ∂P = 0

/-- ECON Assumption 12.2.
Strengthens `Assumption12_1` with finite fourth moments (`MemLp` 4) of `Y_{1,0}`, `X_0`, and `Z_0`,
and positive definite score covariance matrix `Ω = E[Z Z' e²]`. -/
structure Assumption12_2 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {k ℓ : ℕ} (Y₁ : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)) (β : EuclideanSpace ℝ (Fin k)) : Prop where
  indep : iIndepFun (fun i ω => (Y₁ i ω, X i ω, Z i ω)) P
  ident : ∀ i : ℕ, IdentDistrib (fun ω => (Y₁ i ω, X i ω, Z i ω))
    (fun ω => (Y₁ 0 ω, X 0 ω, Z 0 ω)) P P
  memLp_Y₁ : MemLp (Y₁ 0) 4 P
  memLp_X : MemLp (X 0) 4 P
  memLp_Z : MemLp (Z 0) 4 P
  posDef_QZZ : (popCrossMat P (Z 0) (Z 0)).PosDef
  rank_QZX : (popCrossMat P (Z 0) (X 0)).rank = k
  exog : ∀ a : Fin ℓ, ∫ ω, Z 0 ω a * (Y₁ 0 ω - ⟪X 0 ω, β⟫) ∂P = 0
  posDef_Ω : (scoreCov2SLS P (Y₁ 0) (X 0) (Z 0) β).PosDef

/-- ECON Assumption 12.2.
`Assumption12_2` implies `Assumption12_1` on a probability space via `L⁴(P) ⊆ L²(P)`. -/
theorem Assumption12_2.toAssumption12_1 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {k ℓ : ℕ} {Y₁ : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)} {β : EuclideanSpace ℝ (Fin k)}
    (h : Assumption12_2 P Y₁ X Z β) : Assumption12_1 P Y₁ X Z β where
  indep := h.indep
  ident := h.ident
  memLp_Y₁ := h.memLp_Y₁.mono_exponent (by norm_num)
  memLp_X := h.memLp_X.mono_exponent (by norm_num)
  memLp_Z := h.memLp_Z.mono_exponent (by norm_num)
  posDef_QZZ := h.posDef_QZZ
  rank_QZX := h.rank_QZX
  exog := h.exog

/-! ### Internal Helpers for WLLN, CMT, and 2SLS Algebra -/

private lemma popCrossMat_transpose {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {m p : ℕ}
    (U₀ : Ω → EuclideanSpace ℝ (Fin m)) (V₀ : Ω → EuclideanSpace ℝ (Fin p)) :
    (popCrossMat P U₀ V₀)ᵀ = popCrossMat P V₀ U₀ := by
  ext a b
  simp only [popCrossMat, Matrix.transpose_apply, Matrix.of_apply]
  exact integral_congr_ae (ae_of_all P fun ω => mul_comm _ _)

private lemma sampleCrossMat_transpose {Ω : Type*} {m p : ℕ}
    (U : ℕ → Ω → EuclideanSpace ℝ (Fin m)) (V : ℕ → Ω → EuclideanSpace ℝ (Fin p))
    (n : ℕ) (ω : Ω) :
    (sampleCrossMat U V n ω)ᵀ = sampleCrossMat V U n ω := by
  ext a b
  simp [sampleCrossMat, Matrix.sum_apply, mul_comm]

private lemma posDef_bread2SLS {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k ℓ : ℕ} {X₀ : Ω → EuclideanSpace ℝ (Fin k)} {Z₀ : Ω → EuclideanSpace ℝ (Fin ℓ)}
    (hQZZ : (popCrossMat P Z₀ Z₀).PosDef)
    (hrank : (popCrossMat P Z₀ X₀).rank = k) :
    (popCrossMat P X₀ Z₀ * (popCrossMat P Z₀ Z₀)⁻¹ * popCrossMat P Z₀ X₀).PosDef := by
  have hinj : Function.Injective (popCrossMat P Z₀ X₀).mulVec :=
    (Ch07.matrix_rank_eq_iff_injective_mulVec _).mp hrank
  have hpd := hQZZ.inv.conjTranspose_mul_mul_same hinj
  rwa [conjTranspose_eq_transpose_of_trivial, popCrossMat_transpose] at hpd

private lemma continuous_matMul {a b c : ℕ} :
    Continuous (fun p : Matrix (Fin a) (Fin b) ℝ × Matrix (Fin b) (Fin c) ℝ => p.1 * p.2) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [Matrix.mul_apply]
  refine continuous_finsetSum Finset.univ fun m _ => ?_
  fun_prop

private lemma tendstoInMeasure_matMul_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a b c : ℕ} {A : ℕ → Ω → Matrix (Fin a) (Fin b) ℝ} {B : ℕ → Ω → Matrix (Fin b) (Fin c) ℝ}
    {A₀ : Matrix (Fin a) (Fin b) ℝ} {B₀ : Matrix (Fin b) (Fin c) ℝ}
    (hA : TendstoInMeasure P A atTop (fun _ => A₀))
    (hB : TendstoInMeasure P B atTop (fun _ => B₀)) :
    TendstoInMeasure P (fun n ω => A n ω * B n ω) atTop (fun _ => A₀ * B₀) := by
  have hm := tendstoInMeasure_comp_continuousAt_const
    (h := fun p : Matrix (Fin a) (Fin b) ℝ × Matrix (Fin b) (Fin c) ℝ => p.1 * p.2)
    continuous_matMul.continuousAt (tendstoInMeasure_prodMk_const hA hB)
  exact hm.congr (fun _ => Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)

private lemma tendstoInMeasure_matVec_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a b : ℕ} {A : ℕ → Ω → Matrix (Fin a) (Fin b) ℝ} {v : ℕ → Ω → EuclideanSpace ℝ (Fin b)}
    {A₀ : Matrix (Fin a) (Fin b) ℝ} {v₀ : EuclideanSpace ℝ (Fin b)}
    (hA : TendstoInMeasure P A atTop (fun _ => A₀))
    (hv : TendstoInMeasure P v atTop (fun _ => v₀)) :
    TendstoInMeasure P (fun n ω => WithLp.toLp 2 (A n ω *ᵥ (v n ω).ofLp)) atTop
      (fun _ => WithLp.toLp 2 (A₀ *ᵥ v₀.ofLp)) := by
  let mv : Matrix (Fin a) (Fin b) ℝ × EuclideanSpace ℝ (Fin b) → EuclideanSpace ℝ (Fin a) :=
    fun p => WithLp.toLp 2 (p.1 *ᵥ p.2.ofLp)
  have hmv_cont : Continuous mv := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum Finset.univ fun j _ =>
      ((continuous_apply j).comp ((continuous_apply i).comp continuous_fst)).mul
        ((PiLp.continuous_apply 2 _ j).comp continuous_snd)
  have hm := tendstoInMeasure_comp_continuousAt_const (h := mv) hmv_cont.continuousAt
    (tendstoInMeasure_prodMk_const hA hv)
  exact hm.congr (fun _ => Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)

private lemma wlln_from_iid_triple {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k ℓ : ℕ}
    {Y₁ : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)}
    (hindep : iIndepFun (fun i ω => (Y₁ i ω, X i ω, Z i ω)) P)
    (hident : ∀ i : ℕ, IdentDistrib (fun ω => (Y₁ i ω, X i ω, Z i ω))
      (fun ω => (Y₁ 0 ω, X 0 ω, Z 0 ω)) P P)
    {g : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin ℓ) → ℝ}
    (hg_meas : Measurable g)
    (hg_int : Integrable (fun ω => g (Y₁ 0 ω, X 0 ω, Z 0 ω)) P) :
    TendstoInMeasure P
      (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (Y₁ i ω, X i ω, Z i ω))
      atTop (fun _ => ∫ ω, g (Y₁ 0 ω, X 0 ω, Z 0 ω) ∂P) := by
  have hind := hindep.comp (fun _ => g) (fun _ => hg_meas)
  have hid : ∀ i, IdentDistrib (fun ω => g (Y₁ i ω, X i ω, Z i ω))
      (fun ω => g (Y₁ 0 ω, X 0 ω, Z 0 ω)) P P := fun i => (hident i).comp hg_meas
  exact Hansen_PSE.Ch07.theorem_7_4 hind hid hg_int

private lemma memLp_structError {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} {Y₁₀ : Ω → ℝ} {X₀ : Ω → EuclideanSpace ℝ (Fin k)}
    {β : EuclideanSpace ℝ (Fin k)} {p : ℝ≥0∞}
    (hY : MemLp Y₁₀ p P) (hX : MemLp X₀ p P) :
    MemLp (fun ω => Y₁₀ ω - ⟪X₀ ω, β⟫) p P := by
  have hinner : MemLp (fun ω => ⟪X₀ ω, β⟫) p P := by
    have heq : (fun ω => ⟪X₀ ω, β⟫) = fun ω => ∑ a : Fin k, β a * X₀ ω a := by
      ext ω; simp [PiLp.inner_apply]
    rw [heq]
    exact memLp_finsetSum Finset.univ fun a _ => (hX.eval_piLp a).const_mul (β a)
  exact hY.sub hinner

/-! ### Theorem 12.1 (Consistency of 2SLS) -/

/-- ECON Theorem 12.1.
Consistency of Two-Stage Least Squares: under `Assumption12_1 P Y₁ X Z β`:
1. `Q_{XZ} Q_{ZZ}⁻¹ Q_{ZX}` is strictly positive definite.
2. `Q̂_{ZZ} →p Q_{ZZ}`, `Q̂_{XZ} →p Q_{XZ}`, `Q̂_{ZX} →p Q_{ZX}`, `Q̂_{ZY₁} →p Q_{ZY₁}`, and
   `Q̂_{Ze} →p 0`.
3. `(Q̂_{XZ} Q̂_{ZZ}⁻¹ Q̂_{ZX})⁻¹ →p (Q_{XZ} Q_{ZZ}⁻¹ Q_{ZX})⁻¹`.
4. `twoSLSEstimator Y₁ X Z →p β`, and more generally any sequence `β_tilde` that agrees with
   `twoSLSEstimator Y₁ X Z n ω` whenever `(sampleCrossMat Z Z n ω).det ≠ 0` and
   `(sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹ * sampleCrossMat Z X n ω).det ≠ 0`
   satisfies `β_tilde →p β`. -/
theorem theorem_12_1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k ℓ : ℕ} {Y₁ : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)} {β : EuclideanSpace ℝ (Fin k)}
    (h : Assumption12_1 P Y₁ X Z β) :
    let QZZ := popCrossMat P (Z 0) (Z 0)
    let QXZ := popCrossMat P (X 0) (Z 0)
    let QZX := popCrossMat P (Z 0) (X 0)
    (QXZ * QZZ⁻¹ * QZX).PosDef ∧
      TendstoInMeasure P (sampleCrossMat Z Z) atTop (fun _ => QZZ) ∧
      TendstoInMeasure P (sampleCrossMat X Z) atTop (fun _ => QXZ) ∧
      TendstoInMeasure P (sampleCrossMat Z X) atTop (fun _ => QZX) ∧
      TendstoInMeasure P (Ch07.sampleCross Z Y₁) atTop
        (fun _ => Ch07.popCross P (Z 0) (Y₁ 0)) ∧
      TendstoInMeasure P (Ch07.sampleCross Z (structError Y₁ X β)) atTop (fun _ => 0) ∧
      TendstoInMeasure P
        (fun n ω => (sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹ *
          sampleCrossMat Z X n ω)⁻¹)
        atTop (fun _ => (QXZ * QZZ⁻¹ * QZX)⁻¹) ∧
      TendstoInMeasure P (twoSLSEstimator Y₁ X Z) atTop (fun _ => β) ∧
      (∀ β_tilde : ℕ → Ω → EuclideanSpace ℝ (Fin k),
        (∀ n ω, (sampleCrossMat Z Z n ω).det ≠ 0 →
          (sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹ *
            sampleCrossMat Z X n ω).det ≠ 0 →
          β_tilde n ω = twoSLSEstimator Y₁ X Z n ω) →
        TendstoInMeasure P β_tilde atTop (fun _ => β)) := by
  intro QZZ QXZ QZX
  have hM_pd : (QXZ * QZZ⁻¹ * QZX).PosDef := posDef_bread2SLS h.posDef_QZZ h.rank_QZX
  -- 1. Matrix and vector WLLNs
  have hQZZ_inm : TendstoInMeasure P (sampleCrossMat Z Z) atTop (fun _ => QZZ) := by
    rw [Ch07.tendstoInMeasure_matrix_iff_entry]
    intro a b
    have hm : Measurable (fun t : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin ℓ) =>
        t.2.2 a * t.2.2 b) :=
      (by fun_prop : Continuous fun t : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin ℓ) =>
        t.2.2 a * t.2.2 b).measurable
    have hint : Integrable (fun ω => Z 0 ω a * Z 0 ω b) P :=
      (h.memLp_Z.eval_piLp a).integrable_mul (h.memLp_Z.eval_piLp b)
    exact (wlln_from_iid_triple h.indep h.ident hm hint).congr
      (fun n => Eventually.of_forall fun ω => by
        simp [sampleCrossMat, Matrix.sum_apply])
      (Eventually.of_forall fun _ => rfl)
  have hQXZ_inm : TendstoInMeasure P (sampleCrossMat X Z) atTop (fun _ => QXZ) := by
    rw [Ch07.tendstoInMeasure_matrix_iff_entry]
    intro a b
    have hm : Measurable (fun t : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin ℓ) =>
        t.2.1 a * t.2.2 b) :=
      (by fun_prop : Continuous fun t : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin ℓ) =>
        t.2.1 a * t.2.2 b).measurable
    have hint : Integrable (fun ω => X 0 ω a * Z 0 ω b) P :=
      (h.memLp_X.eval_piLp a).integrable_mul (h.memLp_Z.eval_piLp b)
    exact (wlln_from_iid_triple h.indep h.ident hm hint).congr
      (fun n => Eventually.of_forall fun ω => by
        simp [sampleCrossMat, Matrix.sum_apply])
      (Eventually.of_forall fun _ => rfl)
  have hQZX_inm : TendstoInMeasure P (sampleCrossMat Z X) atTop (fun _ => QZX) := by
    rw [Ch07.tendstoInMeasure_matrix_iff_entry]
    intro a b
    have hm : Measurable (fun t : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin ℓ) =>
        t.2.2 a * t.2.1 b) :=
      (by fun_prop : Continuous fun t : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin ℓ) =>
        t.2.2 a * t.2.1 b).measurable
    have hint : Integrable (fun ω => Z 0 ω a * X 0 ω b) P :=
      (h.memLp_Z.eval_piLp a).integrable_mul (h.memLp_X.eval_piLp b)
    exact (wlln_from_iid_triple h.indep h.ident hm hint).congr
      (fun n => Eventually.of_forall fun ω => by
        simp [sampleCrossMat, Matrix.sum_apply])
      (Eventually.of_forall fun _ => rfl)
  have hQZY_inm : TendstoInMeasure P (Ch07.sampleCross Z Y₁) atTop
      (fun _ => Ch07.popCross P (Z 0) (Y₁ 0)) := by
    rw [tendstoInMeasure_euclideanSpace_iff_coord]
    intro a
    have hm : Measurable (fun t : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin ℓ) =>
        t.2.2 a * t.1) :=
      (by fun_prop : Continuous fun t : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin ℓ) =>
        t.2.2 a * t.1).measurable
    have hint : Integrable (fun ω => Z 0 ω a * Y₁ 0 ω) P :=
      (h.memLp_Z.eval_piLp a).integrable_mul h.memLp_Y₁
    exact (wlln_from_iid_triple h.indep h.ident hm hint).congr
      (fun n => Eventually.of_forall fun ω => by
        have hsc := euclideanSpace_sum_apply (Finset.range n) (fun i => Y₁ i ω • Z i ω) a
        simp only [Ch07.sampleCross, PiLp.smul_apply, hsc, smul_eq_mul]
        congr 1; exact Finset.sum_congr rfl fun i _ => mul_comm _ _)
      (Eventually.of_forall fun _ => rfl)
  have he_L2 : MemLp (structError Y₁ X β 0) 2 P := memLp_structError h.memLp_Y₁ h.memLp_X
  have hQZe_inm : TendstoInMeasure P (Ch07.sampleCross Z (structError Y₁ X β)) atTop
      (fun _ => 0) := by
    rw [tendstoInMeasure_euclideanSpace_iff_coord]
    intro a
    have hm : Measurable (fun t : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin ℓ) =>
        t.2.2 a * (t.1 - ⟪t.2.1, β⟫)) :=
      (by fun_prop : Continuous fun t : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin ℓ) =>
        t.2.2 a * (t.1 - ⟪t.2.1, β⟫)).measurable
    have hint : Integrable (fun ω => Z 0 ω a * structError Y₁ X β 0 ω) P :=
      (h.memLp_Z.eval_piLp a).integrable_mul he_L2
    have hw := wlln_from_iid_triple h.indep h.ident hm hint
    have hmean0 : (∫ ω, Z 0 ω a * (Y₁ 0 ω - ⟪X 0 ω, β⟫) ∂P) = 0 := h.exog a
    rw [hmean0] at hw
    exact hw.congr
      (fun n => Eventually.of_forall fun ω => by
        have hsc := euclideanSpace_sum_apply (Finset.range n)
          (fun i => structError Y₁ X β i ω • Z i ω) a
        dsimp only [Ch07.sampleCross]
        rw [PiLp.smul_apply, hsc]
        simp only [structError, PiLp.smul_apply, smul_eq_mul]
        congr 1; exact Finset.sum_congr rfl fun i _ => mul_comm _ _)
      (Eventually.of_forall fun _ => rfl)
  -- 2. Bread inverse and projector matrix convergence
  have hQZZ_inv_inm : TendstoInMeasure P (fun n ω => (sampleCrossMat Z Z n ω)⁻¹) atTop
      (fun _ => QZZ⁻¹) :=
    tendstoInMeasure_comp_continuousAt_const (h := Inv.inv)
      (Ch07.continuousAt_inv_of_posDef h.posDef_QZZ) hQZZ_inm
  have hbread_inm : TendstoInMeasure P
      (fun n ω => sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹ * sampleCrossMat Z X n ω)
      atTop (fun _ => QXZ * QZZ⁻¹ * QZX) :=
    tendstoInMeasure_matMul_const (tendstoInMeasure_matMul_const hQXZ_inm hQZZ_inv_inm) hQZX_inm
  have hbread_inv_inm : TendstoInMeasure P
      (fun n ω => (sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹ *
        sampleCrossMat Z X n ω)⁻¹)
      atTop (fun _ => (QXZ * QZZ⁻¹ * QZX)⁻¹) :=
    tendstoInMeasure_comp_continuousAt_const (h := Inv.inv)
      (Ch07.continuousAt_inv_of_posDef hM_pd) hbread_inm
  -- Population identity: Q_{ZY₁} = Q_{ZX} *ᵥ β (from E[Z e] = 0)
  have hQZY_eq : (Ch07.popCross P (Z 0) (Y₁ 0)).ofLp = QZX *ᵥ β.ofLp := by
    ext a
    have h0 := h.exog a
    have hZY_int : Integrable (fun ω => Z 0 ω a * Y₁ 0 ω) P :=
      (h.memLp_Z.eval_piLp a).integrable_mul h.memLp_Y₁
    have hZX_int : ∀ b : Fin k, Integrable (fun ω => Z 0 ω a * X 0 ω b) P :=
      fun b => (h.memLp_Z.eval_piLp a).integrable_mul (h.memLp_X.eval_piLp b)
    have hsum_int : Integrable (fun ω => ∑ b : Fin k, β b * (Z 0 ω a * X 0 ω b)) P :=
      integrable_finsetSum Finset.univ fun b _ => (hZX_int b).const_mul (β b)
    have hpt : (fun ω => Z 0 ω a * (Y₁ 0 ω - ⟪X 0 ω, β⟫)) =
        fun ω => Z 0 ω a * Y₁ 0 ω - ∑ b : Fin k, β b * (Z 0 ω a * X 0 ω b) := by
      ext ω
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_sub, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun b _ => by ring
    rw [hpt, integral_sub hZY_int hsum_int,
      integral_finsetSum Finset.univ fun b _ => (hZX_int b).const_mul (β b)] at h0
    have hval : (Ch07.popCross P (Z 0) (Y₁ 0)).ofLp a - (QZX *ᵥ β.ofLp) a = 0 := by
      rw [← h0]
      congr 1
      simp only [QZX, popCrossMat, Matrix.mulVec, dotProduct, Matrix.of_apply]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [integral_const_mul, mul_comm]
    exact sub_eq_zero.mp hval
  have hG_inm : TendstoInMeasure P
      (fun n ω => (sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹ *
        sampleCrossMat Z X n ω)⁻¹ * sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹)
      atTop (fun _ => (QXZ * QZZ⁻¹ * QZX)⁻¹ * QXZ * QZZ⁻¹) :=
    tendstoInMeasure_matMul_const
      (tendstoInMeasure_matMul_const hbread_inv_inm hQXZ_inm) hQZZ_inv_inm
  have h2sls_raw := tendstoInMeasure_matVec_const hG_inm hQZY_inm
  have hM_det : IsUnit (QXZ * QZZ⁻¹ * QZX).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hM_pd.isUnit
  have hlim_β : WithLp.toLp 2
      (((QXZ * QZZ⁻¹ * QZX)⁻¹ * QXZ * QZZ⁻¹) *ᵥ (Ch07.popCross P (Z 0) (Y₁ 0)).ofLp) = β := by
    ext a
    change (((QXZ * QZZ⁻¹ * QZX)⁻¹ * QXZ * QZZ⁻¹) *ᵥ (Ch07.popCross P (Z 0) (Y₁ 0)).ofLp) a = β a
    rw [hQZY_eq, Matrix.mulVec_mulVec]
    have hassoc : (QXZ * QZZ⁻¹ * QZX)⁻¹ * QXZ * QZZ⁻¹ * QZX =
        (QXZ * QZZ⁻¹ * QZX)⁻¹ * (QXZ * QZZ⁻¹ * QZX) := by simp only [Matrix.mul_assoc]
    rw [hassoc, Matrix.nonsing_inv_mul _ hM_det, Matrix.one_mulVec]
  have h2sls_inm : TendstoInMeasure P (twoSLSEstimator Y₁ X Z) atTop (fun _ => β) := by
    rw [hlim_β] at h2sls_raw
    exact h2sls_raw.congr (fun _ => Eventually.of_forall fun _ => rfl)
      (Eventually.of_forall fun _ => rfl)
  -- 3. Any estimator agreeing with twoSLSEstimator on the nonsingular event also →p β
  have hdet_ZZ_inm : TendstoInMeasure P (fun n ω => (sampleCrossMat Z Z n ω).det) atTop
      (fun _ => QZZ.det) :=
    tendstoInMeasure_comp_continuousAt_const (h := Matrix.det)
      continuous_id.matrix_det.continuousAt hQZZ_inm
  have hdet_M_inm : TendstoInMeasure P
      (fun n ω => (sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹ *
        sampleCrossMat Z X n ω).det)
      atTop (fun _ => (QXZ * QZZ⁻¹ * QZX).det) :=
    tendstoInMeasure_comp_continuousAt_const (h := Matrix.det)
      continuous_id.matrix_det.continuousAt hbread_inm
  refine ⟨hM_pd, hQZZ_inm, hQXZ_inm, hQZX_inm, hQZY_inm, hQZe_inm, hbread_inv_inm, h2sls_inm,
    fun β_tilde hagree => ?_⟩
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have h1 := (tendstoInMeasure_iff_norm.mp hdet_ZZ_inm) (QZZ.det / 2)
    (half_pos h.posDef_QZZ.det_pos)
  have h2 := (tendstoInMeasure_iff_norm.mp hdet_M_inm) ((QXZ * QZZ⁻¹ * QZX).det / 2)
    (half_pos hM_pd.det_pos)
  have h3 := (tendstoInMeasure_iff_norm.mp h2sls_inm) ε hε
  have hsum : Tendsto (fun n =>
      P {ω | QZZ.det / 2 ≤ ‖(sampleCrossMat Z Z n ω).det - QZZ.det‖} +
      P {ω | (QXZ * QZZ⁻¹ * QZX).det / 2 ≤
        ‖(sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹ * sampleCrossMat Z X n ω).det -
          (QXZ * QZZ⁻¹ * QZX).det‖} +
      P {ω | ε ≤ ‖twoSLSEstimator Y₁ X Z n ω - β‖}) atTop (𝓝 0) := by
    simpa using (h1.add h2).add h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) fun n => ?_
  have hsub : {ω | ε ≤ ‖β_tilde n ω - β‖} ⊆
      ({ω | QZZ.det / 2 ≤ ‖(sampleCrossMat Z Z n ω).det - QZZ.det‖} ∪
        {ω | (QXZ * QZZ⁻¹ * QZX).det / 2 ≤
          ‖(sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹ * sampleCrossMat Z X n ω).det -
            (QXZ * QZZ⁻¹ * QZX).det‖}) ∪
      {ω | ε ≤ ‖twoSLSEstimator Y₁ X Z n ω - β‖} := by
    intro ω hω
    by_contra hnot
    rw [Set.mem_union, Set.mem_union, not_or, not_or] at hnot
    rcases hnot with ⟨⟨hzz_lt, hm_lt⟩, h2sls_lt⟩
    have hzz_close : |(sampleCrossMat Z Z n ω).det - QZZ.det| < QZZ.det / 2 := by
      simpa [Real.norm_eq_abs] using not_le.mp hzz_lt
    have hm_close : |(sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹ *
        sampleCrossMat Z X n ω).det - (QXZ * QZZ⁻¹ * QZX).det| <
        (QXZ * QZZ⁻¹ * QZX).det / 2 := by
      simpa [Real.norm_eq_abs] using not_le.mp hm_lt
    have hzz_ne : (sampleCrossMat Z Z n ω).det ≠ 0 := by
      linarith [(abs_lt.mp hzz_close).1, h.posDef_QZZ.det_pos]
    have hm_ne : (sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹ *
        sampleCrossMat Z X n ω).det ≠ 0 := by
      linarith [(abs_lt.mp hm_close).1, hM_pd.det_pos]
    rw [Set.mem_ofPred_eq, hagree n ω hzz_ne hm_ne] at hω
    exact h2sls_lt hω
  calc P {ω | ε ≤ ‖β_tilde n ω - β‖}
      ≤ P (({ω | QZZ.det / 2 ≤ ‖(sampleCrossMat Z Z n ω).det - QZZ.det‖} ∪
          {ω | (QXZ * QZZ⁻¹ * QZX).det / 2 ≤
            ‖(sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹ * sampleCrossMat Z X n ω).det -
              (QXZ * QZZ⁻¹ * QZX).det‖}) ∪
          {ω | ε ≤ ‖twoSLSEstimator Y₁ X Z n ω - β‖}) := measure_mono hsub
    _ ≤ P ({ω | QZZ.det / 2 ≤ ‖(sampleCrossMat Z Z n ω).det - QZZ.det‖} ∪
          {ω | (QXZ * QZZ⁻¹ * QZX).det / 2 ≤
            ‖(sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹ * sampleCrossMat Z X n ω).det -
              (QXZ * QZZ⁻¹ * QZX).det‖}) +
        P {ω | ε ≤ ‖twoSLSEstimator Y₁ X Z n ω - β‖} := measure_union_le _ _
    _ ≤ P {ω | QZZ.det / 2 ≤ ‖(sampleCrossMat Z Z n ω).det - QZZ.det‖} +
        P {ω | (QXZ * QZZ⁻¹ * QZX).det / 2 ≤
          ‖(sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹ * sampleCrossMat Z X n ω).det -
            (QXZ * QZZ⁻¹ * QZX).det‖} +
        P {ω | ε ≤ ‖twoSLSEstimator Y₁ X Z n ω - β‖} :=
          add_le_add (measure_union_le _ _) le_rfl

/-! ### Theorem 12.2 (Asymptotic Normality of 2SLS) -/

private lemma integrable_norm_pow_four {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {P : Measure Ω} {f : Ω → E} (hf : MemLp f 4 P) :
    Integrable (fun ω => ‖f ω‖ ^ 4) P := by
  have hr := hf.integrable_norm_rpow (by norm_num) (by norm_num)
  simpa using hr

private lemma moments_of_assumption12_2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k ℓ : ℕ}
    {Y₁ : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)} {β : EuclideanSpace ℝ (Fin k)}
    (h : Assumption12_2 P Y₁ X Z β) :
    MemLp (structError Y₁ X β 0) 4 P ∧
      MemLp (fun ω => structError Y₁ X β 0 ω • Z 0 ω) 2 P ∧
      (∀ a b : Fin ℓ, Integrable (fun ω => Z 0 ω a * Z 0 ω b * (structError Y₁ X β 0 ω) ^ 2) P) ∧
      Integrable (fun ω => ‖Z 0 ω‖ ^ 2 * ‖X 0 ω‖ * |structError Y₁ X β 0 ω|) P ∧
      Integrable (fun ω => ‖Z 0 ω‖ ^ 2 * ‖X 0 ω‖ ^ 2) P := by
  have he4 : MemLp (structError Y₁ X β 0) 4 P := memLp_structError h.memLp_Y₁ h.memLp_X
  have hZ4 : Integrable (fun ω => ‖Z 0 ω‖ ^ 4) P := integrable_norm_pow_four h.memLp_Z
  have hX4 : Integrable (fun ω => ‖X 0 ω‖ ^ 4) P := integrable_norm_pow_four h.memLp_X
  have he4_int : Integrable (fun ω => |structError Y₁ X β 0 ω| ^ 4) P := by
    simpa [Real.norm_eq_abs] using integrable_norm_pow_four he4
  have hZ2e2 : Integrable (fun ω => ‖Z 0 ω‖ ^ 2 * (structError Y₁ X β 0 ω) ^ 2) P := by
    refine (hZ4.add he4_int).mono'
      ((h.memLp_Z.aestronglyMeasurable.norm.pow 2).mul (he4.aestronglyMeasurable.pow 2))
      (ae_of_all P fun ω => ?_)
    dsimp only [Pi.add_apply]
    set u := ‖Z 0 ω‖
    set v := structError Y₁ X β 0 ω
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg u) (sq_nonneg v))]
    have habs : |v| ^ 4 = (v ^ 2) ^ 2 := by
      calc |v| ^ 4 = (|v| ^ 2) ^ 2 := by ring
        _ = (v ^ 2) ^ 2 := by rw [sq_abs]
    nlinarith [sq_nonneg (u ^ 2 - v ^ 2), habs]
  have hscore_aem : AEStronglyMeasurable (fun ω => structError Y₁ X β 0 ω • Z 0 ω) P :=
    he4.aestronglyMeasurable.smul h.memLp_Z.aestronglyMeasurable
  have hscore_L2 : MemLp (fun ω => structError Y₁ X β 0 ω • Z 0 ω) 2 P := by
    refine (memLp_two_iff_integrable_sq_norm hscore_aem).mpr ?_
    refine hZ2e2.congr (ae_of_all P fun ω => ?_)
    dsimp only
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_comm]
  have hentry : ∀ a b : Fin ℓ,
      Integrable (fun ω => Z 0 ω a * Z 0 ω b * (structError Y₁ X β 0 ω) ^ 2) P := by
    intro a b
    exact ((hscore_L2.eval_piLp a).integrable_mul (hscore_L2.eval_piLp b)).congr
      (ae_of_all P fun ω => by simp [PiLp.smul_apply]; ring)
  have he_abs_aem : AEStronglyMeasurable (fun ω => |structError Y₁ X β 0 ω|) P := by
    simpa [Real.norm_eq_abs] using he4.aestronglyMeasurable.norm
  have hZ2Xe : Integrable (fun ω => ‖Z 0 ω‖ ^ 2 * ‖X 0 ω‖ * |structError Y₁ X β 0 ω|) P := by
    refine ((hZ4.add hX4).add he4_int).mono'
      (((h.memLp_Z.aestronglyMeasurable.norm.pow 2).mul h.memLp_X.aestronglyMeasurable.norm).mul
        he_abs_aem)
      (ae_of_all P fun ω => ?_)
    dsimp only [Pi.add_apply]
    set u := ‖Z 0 ω‖
    set v := ‖X 0 ω‖
    set w := |structError Y₁ X β 0 ω|
    have hu : 0 ≤ u := norm_nonneg _
    have hv : 0 ≤ v := norm_nonneg _
    have hw : 0 ≤ w := abs_nonneg _
    have hv4 : 0 ≤ v ^ 4 := by positivity
    have hw4 : 0 ≤ w ^ 4 := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    nlinarith [sq_nonneg (u ^ 2 - v * w), sq_nonneg (v ^ 2 - w ^ 2)]
  have hZ2X2 : Integrable (fun ω => ‖Z 0 ω‖ ^ 2 * ‖X 0 ω‖ ^ 2) P := by
    refine (hZ4.add hX4).mono'
      ((h.memLp_Z.aestronglyMeasurable.norm.pow 2).mul
        (h.memLp_X.aestronglyMeasurable.norm.pow 2))
      (ae_of_all P fun ω => ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    nlinarith [sq_nonneg (‖Z 0 ω‖ ^ 2 - ‖X 0 ω‖ ^ 2)]
  exact ⟨he4, hscore_L2, hentry, hZ2Xe, hZ2X2⟩

private lemma scoreCov2SLS_eq_covMatrix {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k ℓ : ℕ}
    {Y₁ : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)} {β : EuclideanSpace ℝ (Fin k)}
    (h : Assumption12_2 P Y₁ X Z β) :
    scoreCov2SLS P (Y₁ 0) (X 0) (Z 0) β =
      covMatrix (fun ω => structError Y₁ X β 0 ω • Z 0 ω) P := by
  have hmean0 : ∀ a : Fin ℓ, ∫ ω, structError Y₁ X β 0 ω * Z 0 ω a ∂P = 0 := by
    intro a
    have hz := h.exog a
    simpa [structError, mul_comm] using hz
  rw [covMatrix_eq_integral_outer]
  ext a b
  simp only [scoreCov2SLS, Matrix.of_apply, PiLp.smul_apply, smul_eq_mul,
    hmean0 a, hmean0 b, sub_zero]
  refine integral_congr_ae (ae_of_all P fun ω => ?_)
  dsimp [structError]
  ring

private lemma posDef_asympVar2SLS {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k ℓ : ℕ}
    {Y₁ : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)} {β : EuclideanSpace ℝ (Fin k)}
    (h : Assumption12_2 P Y₁ X Z β) :
    (asympVar2SLS P (Y₁ 0) (X 0) (Z 0) β).PosDef := by
  set QXZ := popCrossMat P (X 0) (Z 0)
  set QZZ := popCrossMat P (Z 0) (Z 0)
  set QZX := popCrossMat P (Z 0) (X 0)
  set M := QXZ * QZZ⁻¹ * QZX
  have hM_pd : M.PosDef := posDef_bread2SLS h.posDef_QZZ h.rank_QZX
  have hM_det : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det _).mp hM_pd.isUnit
  have hQZZinv_symm : (QZZ⁻¹)ᵀ = QZZ⁻¹ := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact h.posDef_QZZ.inv.isHermitian
  have hMinv_symm : (M⁻¹)ᵀ = M⁻¹ := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact hM_pd.inv.isHermitian
  set G : Matrix (Fin k) (Fin ℓ) ℝ := M⁻¹ * QXZ * QZZ⁻¹
  have hG_QZX : G * QZX = 1 := by
    dsimp [G, M]
    have ha : M⁻¹ * QXZ * QZZ⁻¹ * QZX = M⁻¹ * (QXZ * QZZ⁻¹ * QZX) := by
      simp only [Matrix.mul_assoc]
    rw [ha, Matrix.nonsing_inv_mul _ hM_det]
  have hinj_GT : Function.Injective Gᵀ.mulVec := by
    intro u v huv
    have hsub : Gᵀ *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
    have h1 : QZXᵀ *ᵥ (Gᵀ *ᵥ (u - v)) = 0 := by rw [hsub, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hG_QZX, Matrix.transpose_one,
      Matrix.one_mulVec] at h1
    exact sub_eq_zero.mp h1
  have hpd := h.posDef_Ω.conjTranspose_mul_mul_same hinj_GT
  rw [conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] at hpd
  have hG_tr : Gᵀ = QZZ⁻¹ * QZX * M⁻¹ := by
    dsimp [G]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hQZZinv_symm, hMinv_symm,
      popCrossMat_transpose, ← Matrix.mul_assoc]
  have hV_eq : G * scoreCov2SLS P (Y₁ 0) (X 0) (Z 0) β * Gᵀ =
      asympVar2SLS P (Y₁ 0) (X 0) (Z 0) β := by
    rw [hG_tr]
    dsimp [G, asympVar2SLS, QXZ, QZZ, QZX, M]
    simp only [Matrix.mul_assoc]
  rwa [hV_eq] at hpd

private lemma aemeasurable_matrix_inv_entry {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {M : Ω → Matrix (Fin m) (Fin m) ℝ}
    (hM : ∀ r s : Fin m, AEMeasurable (fun ω => M ω r s) P) (r s : Fin m) :
    AEMeasurable (fun ω => (M ω)⁻¹ r s) P := by
  let vecToMat : EuclideanSpace ℝ (Fin m × Fin m) → Matrix (Fin m) (Fin m) ℝ :=
    fun v => Matrix.of fun a b => v (a, b)
  have hvm_cont : Continuous vecToMat :=
    continuous_pi fun a => continuous_pi fun b => PiLp.continuous_apply 2 _ (a, b)
  have hinv_meas : Measurable (fun v : EuclideanSpace ℝ (Fin m × Fin m) => (vecToMat v)⁻¹ r s) := by
    have heq : (fun v : EuclideanSpace ℝ (Fin m × Fin m) => (vecToMat v)⁻¹ r s) =
        fun v => ((vecToMat v).det)⁻¹ * (vecToMat v).adjugate r s := by
      ext v; simp [Matrix.inv_def, Ring.inverse_eq_inv]
    rw [heq]
    exact hvm_cont.matrix_det.measurable.inv.mul
      (((continuous_apply s).comp ((continuous_apply r).comp hvm_cont.matrix_adjugate)).measurable)
  let M_vec : Ω → EuclideanSpace ℝ (Fin m × Fin m) :=
    fun ω => WithLp.toLp 2 fun p => M ω p.1 p.2
  have hM_vec_aem : AEMeasurable M_vec P :=
    (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable
      (AEMeasurable.of_eval fun p => hM p.1 p.2)
  have hcomp_eq : (fun ω => (M ω)⁻¹ r s) = (fun v => (vecToMat v)⁻¹ r s) ∘ M_vec := by
    ext ω
    dsimp only [Function.comp_apply]
    have hvm : vecToMat (M_vec ω) = M ω := by ext a b; rfl
    rw [hvm]
  rw [hcomp_eq]
  exact hinv_meas.comp_aemeasurable hM_vec_aem

private lemma aemeasurable_sampleCrossMat_entry {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m p : ℕ} {U : ℕ → Ω → EuclideanSpace ℝ (Fin m)} {V : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hU : ∀ i, AEMeasurable (U i) P) (hV : ∀ i, AEMeasurable (V i) P)
    (n : ℕ) (a : Fin m) (b : Fin p) :
    AEMeasurable (fun ω => sampleCrossMat U V n ω a b) P := by
  simp only [sampleCrossMat, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul]
  exact (Finset.aemeasurable_fun_sum (Finset.range n) fun i _ =>
    ((PiLp.continuous_apply 2 _ a).measurable.comp_aemeasurable (hU i)).mul
      ((PiLp.continuous_apply 2 _ b).measurable.comp_aemeasurable (hV i))).const_mul _

private lemma score_clt_2sls {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {k ℓ : ℕ} {Y₁ : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)} {β : EuclideanSpace ℝ (Fin k)}
    (h : Assumption12_2 P Y₁ X Z β)
    {W : Ω' → EuclideanSpace ℝ (Fin ℓ)}
    (hW : HasLaw W (multivariateGaussian 0 (scoreCov2SLS P (Y₁ 0) (X 0) (Z 0) β)) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω => (Real.sqrt (n : ℝ))⁻¹ •
        ∑ i ∈ Finset.range n, structError Y₁ X β i ω • Z i ω)
      atTop W (fun _ => P) P' := by
  obtain ⟨_, hscore_L2, _, _, _⟩ := moments_of_assumption12_2 h
  let scMap : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin ℓ) →
      EuclideanSpace ℝ (Fin ℓ) :=
    fun t => (t.1 - ⟪t.2.1, β⟫) • t.2.2
  have hsc_meas : Measurable scMap := (by fun_prop : Continuous scMap).measurable
  let U : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ) := fun i ω => structError Y₁ X β i ω • Z i ω
  have hU_indep : iIndepFun U P := h.indep.comp (fun _ => scMap) (fun _ => hsc_meas)
  have hU_ident : ∀ i, IdentDistrib (U i) (U 0) P P := fun i => (h.ident i).comp hsc_meas
  have hW' : HasLaw W (multivariateGaussian 0 (covMatrix (U 0) P)) P' := by
    rwa [← scoreCov2SLS_eq_covMatrix h]
  have hclt := Hansen_PSE.Ch08.theorem_8_5 hU_indep hU_ident hscore_L2 hW'
  have hmean0 : P[U 0] = 0 := by
    ext a
    rw [PiLp.zero_apply, eval_integral_piLp (fun b => (hscore_L2.eval_piLp b).integrable one_le_two)]
    have hz := h.exog a
    simpa [U, structError, PiLp.smul_apply, mul_comm] using hz
  refine hclt.congr (fun n => Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun _ => rfl)
  simp [U, hmean0]

private lemma clt_twoSLSEstimator {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {k ℓ : ℕ} {Y₁ : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)} {β : EuclideanSpace ℝ (Fin k)}
    (h : Assumption12_2 P Y₁ X Z β)
    {Ξ : Ω' → EuclideanSpace ℝ (Fin k)}
    (hΞ : HasLaw Ξ (multivariateGaussian 0 (asympVar2SLS P (Y₁ 0) (X 0) (Z 0) β)) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (twoSLSEstimator Y₁ X Z n ω - β))
      atTop Ξ (fun _ => P) P' := by
  have h1 := h.toAssumption12_1
  obtain ⟨hM_pd, hQZZ_inm, hQXZ_inm, hQZX_inm, _, _, hbread_inv_inm, _, _⟩ := theorem_12_1 h1
  set QZZ := popCrossMat P (Z 0) (Z 0)
  set QXZ := popCrossMat P (X 0) (Z 0)
  set QZX := popCrossMat P (Z 0) (X 0)
  set M := QXZ * QZZ⁻¹ * QZX
  set Ω_mat := scoreCov2SLS P (Y₁ 0) (X 0) (Z 0) β
  set G : Matrix (Fin k) (Fin ℓ) ℝ := M⁻¹ * QXZ * QZZ⁻¹
  let P_sc : Measure (EuclideanSpace ℝ (Fin ℓ)) := multivariateGaussian 0 Ω_mat
  have hW_law : HasLaw (id : EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin ℓ)) P_sc P_sc :=
    ⟨aemeasurable_id, Measure.map_id⟩
  let S : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ) :=
    fun n ω => (Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, structError Y₁ X β i ω • Z i ω
  have hS_clt : TendstoInDistribution S atTop id (fun _ => P) P_sc := score_clt_2sls h hW_law
  let Ghat : ℕ → Ω → Matrix (Fin k) (Fin ℓ) ℝ := fun n ω =>
    (sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹ * sampleCrossMat Z X n ω)⁻¹ *
      sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹
  have hQZZ_inv_inm : TendstoInMeasure P (fun n ω => (sampleCrossMat Z Z n ω)⁻¹) atTop
      (fun _ => QZZ⁻¹) :=
    tendstoInMeasure_comp_continuousAt_const (h := Inv.inv)
      (Ch07.continuousAt_inv_of_posDef h.posDef_QZZ) hQZZ_inm
  have hGhat_inm : TendstoInMeasure P Ghat atTop (fun _ => G) :=
    tendstoInMeasure_matMul_const
      (tendstoInMeasure_matMul_const hbread_inv_inm hQXZ_inm) hQZZ_inv_inm
  let matToVec : Matrix (Fin k) (Fin ℓ) ℝ → EuclideanSpace ℝ (Fin k × Fin ℓ) :=
    fun A => WithLp.toLp 2 fun p => A p.1 p.2
  have hB_inm : TendstoInMeasure P (fun n ω => matToVec (Ghat n ω)) atTop
      (fun _ => matToVec G) := by
    rw [tendstoInMeasure_euclideanSpace_iff_coord]
    intro p
    exact (Ch07.tendstoInMeasure_matrix_iff_entry.mp hGhat_inm) p.1 p.2
  have hY_aem : ∀ i, AEMeasurable (Y₁ i) P :=
    fun i => ((h.ident i).comp measurable_fst).aemeasurable_fst
  have hX_aem : ∀ i, AEMeasurable (X i) P :=
    fun i => ((h.ident i).comp (measurable_fst.comp measurable_snd)).aemeasurable_fst
  have hZ_aem : ∀ i, AEMeasurable (Z i) P :=
    fun i => ((h.ident i).comp (measurable_snd.comp measurable_snd)).aemeasurable_fst
  have hZZ_aem : ∀ n r s, AEMeasurable (fun ω => sampleCrossMat Z Z n ω r s) P :=
    fun n r s => aemeasurable_sampleCrossMat_entry hZ_aem hZ_aem n r s
  have hXZ_aem : ∀ n r s, AEMeasurable (fun ω => sampleCrossMat X Z n ω r s) P :=
    fun n r s => aemeasurable_sampleCrossMat_entry hX_aem hZ_aem n r s
  have hZX_aem : ∀ n r s, AEMeasurable (fun ω => sampleCrossMat Z X n ω r s) P :=
    fun n r s => aemeasurable_sampleCrossMat_entry hZ_aem hX_aem n r s
  have hZZinv_aem : ∀ n r s, AEMeasurable (fun ω => (sampleCrossMat Z Z n ω)⁻¹ r s) P :=
    fun n r s => aemeasurable_matrix_inv_entry (hZZ_aem n) r s
  have hbread_aem : ∀ n r s, AEMeasurable (fun ω =>
      (sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹ *
        sampleCrossMat Z X n ω) r s) P := by
    intro n r s
    simp only [Matrix.mul_apply]
    exact Finset.aemeasurable_fun_sum Finset.univ fun c _ =>
      (Finset.aemeasurable_fun_sum Finset.univ fun d _ =>
        (hXZ_aem n r d).mul (hZZinv_aem n d c)).mul (hZX_aem n c s)
  have hbreadinv_aem : ∀ n r s, AEMeasurable (fun ω =>
      (sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹ *
        sampleCrossMat Z X n ω)⁻¹ r s) P :=
    fun n r s => aemeasurable_matrix_inv_entry (hbread_aem n) r s
  have hGhat_entry_aem : ∀ n a b, AEMeasurable (fun ω => Ghat n ω a b) P := by
    intro n a b
    simp only [Ghat, Matrix.mul_apply]
    exact Finset.aemeasurable_fun_sum Finset.univ fun c _ =>
      (Finset.aemeasurable_fun_sum Finset.univ fun d _ =>
        (hbreadinv_aem n a d).mul (hXZ_aem n d c)).mul (hZZinv_aem n c b)
  have hB_aem : ∀ n, AEMeasurable (fun ω => matToVec (Ghat n ω)) P := fun n =>
    (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable
      (AEMeasurable.of_eval fun p => hGhat_entry_aem n p.1 p.2)
  let action : EuclideanSpace ℝ (Fin ℓ) × EuclideanSpace ℝ (Fin k × Fin ℓ) →
      EuclideanSpace ℝ (Fin k) :=
    fun p => WithLp.toLp 2 ((Matrix.of fun a b => p.2 (a, b)) *ᵥ p.1.ofLp)
  have hact_cont : Continuous action := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a => ?_)
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    exact continuous_finsetSum Finset.univ fun b _ =>
      ((PiLp.continuous_apply 2 _ (a, b)).comp continuous_snd).mul
        ((PiLp.continuous_apply 2 _ b).comp continuous_fst)
  have hprod_clt := hS_clt.continuous_comp_prodMk_of_tendstoInMeasure_const hact_cont hB_inm hB_aem
  let R_rem : ℕ → Ω → EuclideanSpace ℝ (Fin k) := fun n ω =>
    Real.sqrt (n : ℝ) • (twoSLSEstimator Y₁ X Z n ω - β) -
      action (S n ω, matToVec (Ghat n ω))
  have hbread_inm : TendstoInMeasure P
      (fun n ω => sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹ * sampleCrossMat Z X n ω)
      atTop (fun _ => M) :=
    tendstoInMeasure_matMul_const (tendstoInMeasure_matMul_const hQXZ_inm hQZZ_inv_inm) hQZX_inm
  have hdet_M_inm : TendstoInMeasure P
      (fun n ω => (sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹ *
        sampleCrossMat Z X n ω).det)
      atTop (fun _ => M.det) :=
    tendstoInMeasure_comp_continuousAt_const (h := Matrix.det)
      continuous_id.matrix_det.continuousAt hbread_inm
  have hR_inm : TendstoInMeasure P R_rem atTop (fun _ => 0) := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have hbad := (tendstoInMeasure_iff_norm.mp hdet_M_inm) (M.det / 2) (half_pos hM_pd.det_pos)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbad
      (fun _ => zero_le) fun n => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hempty : {ω : Ω | ε ≤ ‖R_rem 0 ω - 0‖} = ∅ := by
        ext ω; simp [R_rem, S, action, matToVec, hε.not_ge]
      rw [hempty, measure_empty]; exact zero_le
    · refine measure_mono fun ω hω => ?_
      by_contra hlt
      have hclose : |(sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹ *
          sampleCrossMat Z X n ω).det - M.det| < M.det / 2 := by
        simpa [Real.norm_eq_abs] using not_le.mp hlt
      have hdet_pos : 0 < (sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹ *
          sampleCrossMat Z X n ω).det := by linarith [(abs_lt.mp hclose).1, hM_pd.det_pos]
      have hdet_u : IsUnit (sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹ *
          sampleCrossMat Z X n ω).det := Ne.isUnit hdet_pos.ne'
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
      have hZY_decomp : (Ch07.sampleCross Z Y₁ n ω).ofLp =
          sampleCrossMat Z X n ω *ᵥ β.ofLp +
            (Ch07.sampleCross Z (structError Y₁ X β) n ω).ofLp := by
        ext c
        have hsc1 := euclideanSpace_sum_apply (Finset.range n) (fun i => Y₁ i ω • Z i ω) c
        have hsc2 := euclideanSpace_sum_apply (Finset.range n)
          (fun i => structError Y₁ X β i ω • Z i ω) c
        dsimp only [Ch07.sampleCross, Pi.add_apply]
        rw [PiLp.smul_apply, PiLp.smul_apply, hsc1, hsc2]
        simp only [structError, sampleCrossMat, PiLp.smul_apply, Matrix.mulVec, dotProduct,
          Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul, Finset.mul_sum,
          Finset.sum_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
        rw [Finset.sum_comm, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h2 : ∑ b : Fin k, (n : ℝ)⁻¹ * (Z i ω c * X i ω b) * β b =
            (n : ℝ)⁻¹ * ((∑ b : Fin k, β b * X i ω b) * Z i ω c) := by
          rw [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ => by ring
        rw [h2]; ring
      have hdiff_β : twoSLSEstimator Y₁ X Z n ω - β =
          WithLp.toLp 2 (Ghat n ω *ᵥ (Ch07.sampleCross Z (structError Y₁ X β) n ω).ofLp) := by
        ext a
        simp only [twoSLSEstimator, Ghat, PiLp.sub_apply]
        change (Ghat n ω *ᵥ (Ch07.sampleCross Z Y₁ n ω).ofLp) a - β a = _
        have hG_ZX : Ghat n ω * sampleCrossMat Z X n ω = 1 := by
          dsimp [Ghat]
          have ha : (sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹ *
              sampleCrossMat Z X n ω)⁻¹ * sampleCrossMat X Z n ω *
              (sampleCrossMat Z Z n ω)⁻¹ * sampleCrossMat Z X n ω =
              (sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹ *
              sampleCrossMat Z X n ω)⁻¹ *
              (sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹ *
              sampleCrossMat Z X n ω) := by simp only [Matrix.mul_assoc]
          rw [ha, Matrix.nonsing_inv_mul _ hdet_u]
        rw [hZY_decomp, Matrix.mulVec_add, Matrix.mulVec_mulVec, hG_ZX, Matrix.one_mulVec,
          Pi.add_apply, add_sub_cancel_left]
      have hsqrt_scale : Real.sqrt (n : ℝ) • Ch07.sampleCross Z (structError Y₁ X β) n ω =
          S n ω := by
        ext c
        have hsc := euclideanSpace_sum_apply (Finset.range n)
          (fun i => structError Y₁ X β i ω • Z i ω) c
        simp only [Ch07.sampleCross, S, PiLp.smul_apply, hsc, smul_eq_mul]
        have hsq : Real.sqrt (n : ℝ) * (n : ℝ)⁻¹ = (Real.sqrt (n : ℝ))⁻¹ := by
          have hp : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)
          have hsqn : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
            Real.mul_self_sqrt (Nat.cast_nonneg n)
          field_simp [hn0, hp.ne']
          linarith
        rw [← mul_assoc, hsq]
      have hR0 : R_rem n ω = 0 := by
        dsimp [R_rem]
        rw [hdiff_β, ← hsqrt_scale]
        ext a
        simp only [action, matToVec, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply,
          Matrix.of_apply, Matrix.mulVec, dotProduct]
        change Real.sqrt (n : ℝ) *
            (∑ c : Fin ℓ, Ghat n ω a c * Ch07.sampleCross Z (structError Y₁ X β) n ω c) -
            ∑ c : Fin ℓ, Ghat n ω a c *
              (Real.sqrt (n : ℝ) * Ch07.sampleCross Z (structError Y₁ X β) n ω c) = 0
        rw [Finset.mul_sum]
        have hs : (∑ c : Fin ℓ, Real.sqrt (n : ℝ) *
            (Ghat n ω a c * Ch07.sampleCross Z (structError Y₁ X β) n ω c)) =
            ∑ c : Fin ℓ, Ghat n ω a c *
              (Real.sqrt (n : ℝ) * Ch07.sampleCross Z (structError Y₁ X β) n ω c) :=
          Finset.sum_congr rfl fun c _ => by ring
        rw [hs, sub_self]
      simp [hR0, hε.not_ge] at hω
  have hZY_aem : ∀ n, AEMeasurable (Ch07.sampleCross Z Y₁ n) P := fun n =>
    (Finset.aemeasurable_fun_sum (Finset.range n) fun i _ =>
      (hY_aem i).smul (hZ_aem i)).const_smul (n : ℝ)⁻¹
  have h2sls_aem : ∀ n, AEMeasurable (twoSLSEstimator Y₁ X Z n) P := fun n =>
    (hact_cont.measurable.comp_aemeasurable ((hZY_aem n).prodMk (hB_aem n))).congr
      (ae_of_all P fun ω => by
        ext a
        simp [twoSLSEstimator, Ghat, action, matToVec, Matrix.mulVec, dotProduct])
  have hR_aem : ∀ n, AEMeasurable (R_rem n) P := fun n =>
    ((((h2sls_aem n).sub_const β).const_smul (Real.sqrt (n : ℝ)))).sub
      (hprod_clt.forall_aemeasurable n)
  have hsum_clt := hprod_clt.add_of_tendstoInMeasure_const hR_inm hR_aem
  have hlhs_eq : (fun n => (fun ω => action (S n ω, matToVec (Ghat n ω))) + R_rem n) =
      fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (twoSLSEstimator Y₁ X Z n ω - β) := by
    ext n ω a; simp [R_rem]
  rw [hlhs_eq] at hsum_clt
  let L : EuclideanSpace ℝ (Fin ℓ) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    ProbabilityTheory.matrixToEuclideanCLMRect G
  have hlim_eq : (fun w : EuclideanSpace ℝ (Fin ℓ) => action (id w, matToVec G) + 0) = L := by
    ext w a
    simp only [action, matToVec, L, id_eq, add_zero, ProbabilityTheory.ofLp_matrixToEuclideanCLMRect]
    rfl
  rw [hlim_eq] at hsum_clt
  have hQZZinv_symm : (QZZ⁻¹)ᵀ = QZZ⁻¹ := by
    rw [← conjTranspose_eq_transpose_of_trivial]; exact h.posDef_QZZ.inv.isHermitian
  have hMinv_symm : (M⁻¹)ᵀ = M⁻¹ := by
    rw [← conjTranspose_eq_transpose_of_trivial]; exact hM_pd.inv.isHermitian
  have hG_tr : Gᵀ = QZZ⁻¹ * QZX * M⁻¹ := by
    dsimp [G]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hQZZinv_symm, hMinv_symm,
      popCrossMat_transpose, ← Matrix.mul_assoc]
  have hV_eq : G * Ω_mat * Gᵀ = asympVar2SLS P (Y₁ 0) (X 0) (Z 0) β := by
    rw [hG_tr]
    dsimp [G, asympVar2SLS, QXZ, QZZ, QZX, M, Ω_mat]
    simp only [Matrix.mul_assoc]
  have hmap_law : P_sc.map L = P'.map Ξ := by
    dsimp [P_sc]
    rw [multivariateGaussian_map_clm L 0 h.posDef_Ω.posSemidef, map_zero,
      clmToMatrix_matrixToEuclideanCLMRect, hV_eq, hΞ.map_eq]
  have : IsProbabilityMeasure (P_sc.map L) :=
    isProbabilityMeasure_map_of_aemeasurable hsum_clt.aemeasurable_limit
  have : IsProbabilityMeasure (P'.map Ξ) :=
    isProbabilityMeasure_map_of_aemeasurable hΞ.aemeasurable
  refine ⟨hsum_clt.forall_aemeasurable, hΞ.aemeasurable, ?_⟩
  have hpt : (⟨P_sc.map L, inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ (Fin k))) =
      ⟨P'.map Ξ, inferInstance⟩ := Subtype.ext hmap_law
  rw [← hpt]
  exact hsum_clt.tendsto

/-- ECON Theorem 12.2.
Asymptotic Normality of Two-Stage Least Squares: under `Assumption12_2 P Y₁ X Z β`:
1. `asympVar2SLS P (Y₁ 0) (X 0) (Z 0) β` is strictly positive definite and the score second
   moment `Ω = E[Z Z' e²]` has integrable entries.
2. Score CLT: `n^{-1/2} ∑_{i < n} e_i • Z_i →d N(0, Ω)`.
3. 2SLS CLT: `√n (twoSLSEstimator Y₁ X Z n ω - β) →d N(0, V_β)`.
4. Conditional homoskedasticity simplification: if `Measurable (Z 0)` and
   `P[e_0² | σ(Z 0)] =ᵐ[P] σ²`, then `popStructErrorVar = σ²`, `Ω = σ² • Q_{ZZ}`, and
   `asympVar2SLS = asympVar2SLSHomo`. -/
theorem theorem_12_2 {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k ℓ : ℕ} {Y₁ : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)} {β : EuclideanSpace ℝ (Fin k)}
    (h : Assumption12_2 P Y₁ X Z β) :
    (asympVar2SLS P (Y₁ 0) (X 0) (Z 0) β).PosDef ∧
      (∀ a b : Fin ℓ, Integrable (fun ω => Z 0 ω a * Z 0 ω b * (structError Y₁ X β 0 ω) ^ 2) P) ∧
      (∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
        {W : Ω' → EuclideanSpace ℝ (Fin ℓ)},
        HasLaw W (multivariateGaussian 0 (scoreCov2SLS P (Y₁ 0) (X 0) (Z 0) β)) P' →
        TendstoInDistribution
          (fun (n : ℕ) ω => (Real.sqrt (n : ℝ))⁻¹ •
            ∑ i ∈ Finset.range n, structError Y₁ X β i ω • Z i ω)
          atTop W (fun _ => P) P') ∧
      (∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
        {Ξ : Ω' → EuclideanSpace ℝ (Fin k)},
        HasLaw Ξ (multivariateGaussian 0 (asympVar2SLS P (Y₁ 0) (X 0) (Z 0) β)) P' →
        TendstoInDistribution
          (fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (twoSLSEstimator Y₁ X Z n ω - β))
          atTop Ξ (fun _ => P) P') ∧
      (∀ {σ2 : ℝ}, Measurable (Z 0) →
        P[fun ω => (structError Y₁ X β 0 ω) ^ 2 |
          MeasurableSpace.comap (Z 0) inferInstance] =ᵐ[P] (fun _ => σ2) →
        popStructErrorVar P (Y₁ 0) (X 0) β = σ2 ∧
          scoreCov2SLS P (Y₁ 0) (X 0) (Z 0) β = σ2 • popCrossMat P (Z 0) (Z 0) ∧
          asympVar2SLS P (Y₁ 0) (X 0) (Z 0) β = asympVar2SLSHomo P (Y₁ 0) (X 0) (Z 0) β) := by
  obtain ⟨he4, _, hentry, _, _⟩ := moments_of_assumption12_2 h
  refine ⟨posDef_asympVar2SLS h, hentry, fun hW => score_clt_2sls h hW,
    fun hΞ => clt_twoSLSEstimator h hΞ, fun {σ2} hZ0_meas hhomo => ?_⟩
  let mZ0 : Unit → MeasurableSpace Ω := fun _ => MeasurableSpace.comap (Z 0) inferInstance
  have hmZ0_le : mZ0 () ≤ mΩ := hZ0_meas.comap_le
  have he2_int : Integrable (fun ω => (structError Y₁ X β 0 ω) ^ 2) P :=
    (he4.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).integrable_sq
  have hpop_var : popStructErrorVar P (Y₁ 0) (X 0) β = σ2 := by
    change ∫ ω, (structError Y₁ X β 0 ω) ^ 2 ∂P = σ2
    rw [← integral_condExp hmZ0_le, integral_congr_ae hhomo, integral_const,
      probReal_univ, smul_eq_mul, one_mul]
  have hscore_eq : scoreCov2SLS P (Y₁ 0) (X 0) (Z 0) β = σ2 • popCrossMat P (Z 0) (Z 0) := by
    ext a b
    have hf_mZ : StronglyMeasurable[mZ0 ()] (fun ω => Z 0 ω a * Z 0 ω b) := by
      let pairFn : EuclideanSpace ℝ (Fin ℓ) → ℝ := fun v => v a * v b
      have hp_meas : Measurable pairFn :=
        (PiLp.continuous_apply 2 _ a).measurable.mul (PiLp.continuous_apply 2 _ b).measurable
      exact (hp_meas.comp (@Measurable.of_comap_le Ω _ (mZ0 ()) _ (Z 0) le_rfl)).stronglyMeasurable
    let f_ab : Ω → ℝ := fun ω => Z 0 ω a * Z 0 ω b
    let g_e : Ω → ℝ := fun ω => (structError Y₁ X β 0 ω) ^ 2
    have hpull := condExp_mul_of_stronglyMeasurable_left (m := mZ0 ()) hf_mZ (hentry a b) he2_int
    have hae : P[f_ab * g_e | mZ0 ()] =ᵐ[P] fun ω => σ2 * (Z 0 ω a * Z 0 ω b) := by
      refine hpull.trans ?_
      filter_upwards [hhomo] with ω hω
      change f_ab ω * P[fun ω => (structError Y₁ X β 0 ω) ^ 2 |
        MeasurableSpace.comap (Z 0) inferInstance] ω = σ2 * (Z 0 ω a * Z 0 ω b)
      rw [hω]; dsimp only [f_ab]; ring
    change ∫ ω, (f_ab * g_e) ω ∂P = σ2 * ∫ ω, Z 0 ω a * Z 0 ω b ∂P
    rw [← integral_condExp hmZ0_le, integral_congr_ae hae, integral_const_mul]
  have hV_homo : asympVar2SLS P (Y₁ 0) (X 0) (Z 0) β =
      asympVar2SLSHomo P (Y₁ 0) (X 0) (Z 0) β := by
    unfold asympVar2SLS asympVar2SLSHomo
    dsimp only
    rw [hscore_eq, hpop_var]
    set QXZ := popCrossMat P (X 0) (Z 0)
    set QZZ := popCrossMat P (Z 0) (Z 0)
    set QZX := popCrossMat P (Z 0) (X 0)
    set M := QXZ * QZZ⁻¹ * QZX
    have hQZZ_det : IsUnit QZZ.det := (Matrix.isUnit_iff_isUnit_det _).mp h.posDef_QZZ.isUnit
    have hM_pd : M.PosDef := posDef_bread2SLS h.posDef_QZZ h.rank_QZX
    have hM_det : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det _).mp hM_pd.isUnit
    have hmid : QXZ * QZZ⁻¹ * (σ2 • QZZ) * QZZ⁻¹ * QZX = σ2 • M := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]
      congr 1
      calc QXZ * QZZ⁻¹ * QZZ * QZZ⁻¹ * QZX
          = QXZ * (QZZ⁻¹ * QZZ) * QZZ⁻¹ * QZX := by simp only [Matrix.mul_assoc]
        _ = QXZ * QZZ⁻¹ * QZX := by rw [Matrix.nonsing_inv_mul _ hQZZ_det, Matrix.mul_one]
    rw [hmid, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    rw [Matrix.nonsing_inv_mul _ hM_det, Matrix.one_mul]
  exact ⟨hpop_var, hscore_eq, hV_homo⟩

/-! ### Result 12.17 (Monotonicity of Homoskedastic 2SLS Asymptotic Variance) -/

/-- ECON Result (12.17 monotonicity of homoskedastic 2SLS asymptotic variance in the instrument set).
Let `X₀ ∈ L²(P)` (`dim = k`), `Za₀ ∈ L²(P)` (`dim = ℓ_a`), and `Zb₀ ∈ L²(P)` (`dim = ℓ_b`), with
full instrument `Z₀ = (Za₀, Zb₀)` satisfying `(popCrossMat P Z₀ Z₀).PosDef`, subset rank
`(popCrossMat P Za₀ X₀).rank = k`, and `0 < σ2`. Define the residualized instrument
`Z̃_b = Zb₀ - Q_{Z_b Z_a} Q_{Z_a Z_a}⁻¹ Za₀`, `M_a = Q_{X Z_a} Q_{Z_a Z_a}⁻¹ Q_{Z_a X}`,
`Δ_b = Q_{X Z̃_b} Q_{Z̃_b Z̃_b}⁻¹ Q_{Z̃_b X}`, `M = Q_{X Z} Q_{Z Z}⁻¹ Q_{Z X}`,
`V_a = σ2 • M_a⁻¹`, and `V_full = σ2 • M⁻¹`. Then:
1. `(popCrossMat P Za₀ Za₀).PosDef`, `(popCrossMat P Z̃_b Z̃_b).PosDef`, `popCrossMat P Za₀ Z̃_b = 0`,
   `M_a.PosDef`, `Δ_b.PosSemidef`, and `M = M_a + Δ_b` (hence `M.PosDef`).
2. Loewner order monotonicity: `(V_a - V_full).PosSemidef` (equivalently `V_full ≤ V_a`).
3. If `popCrossMat P X₀ Z̃_b ≠ 0`, then `V_full ≠ V_a` and `V_full.trace < V_a.trace`.
4. Strict Loewner definiteness `(V_a - V_full).PosDef` holds if and only if
   `(popCrossMat P X₀ Z̃_b).rank = k`. -/
theorem result_12_17_monotonicity_homoskedastic_2sls_asymptotic
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k ℓ_a ℓ_b : ℕ}
    {X₀ : Ω → EuclideanSpace ℝ (Fin k)}
    {Za₀ : Ω → EuclideanSpace ℝ (Fin ℓ_a)}
    {Zb₀ : Ω → EuclideanSpace ℝ (Fin ℓ_b)}
    (hX : MemLp X₀ 2 P) (hZa : MemLp Za₀ 2 P) (hZb : MemLp Zb₀ 2 P)
    (hQZZ : (popCrossMat P
      (fun ω => WithLp.toLp 2 fun q : Fin (ℓ_a + ℓ_b) =>
        if h : q.1 < ℓ_a then Za₀ ω ⟨q.1, h⟩ else Zb₀ ω ⟨q.1 - ℓ_a, by omega⟩)
      (fun ω => WithLp.toLp 2 fun q : Fin (ℓ_a + ℓ_b) =>
        if h : q.1 < ℓ_a then Za₀ ω ⟨q.1, h⟩ else Zb₀ ω ⟨q.1 - ℓ_a, by omega⟩)).PosDef)
    (hrank_a : (popCrossMat P Za₀ X₀).rank = k)
    {σ2 : ℝ} (hσ2 : 0 < σ2) :
    let Z₀ : Ω → EuclideanSpace ℝ (Fin (ℓ_a + ℓ_b)) := fun ω =>
      WithLp.toLp 2 fun q : Fin (ℓ_a + ℓ_b) =>
        if h : q.1 < ℓ_a then Za₀ ω ⟨q.1, h⟩ else Zb₀ ω ⟨q.1 - ℓ_a, by omega⟩
    let Zb_tilde : Ω → EuclideanSpace ℝ (Fin ℓ_b) := fun ω =>
      WithLp.toLp 2 ((Zb₀ ω).ofLp -
        (popCrossMat P Zb₀ Za₀ * (popCrossMat P Za₀ Za₀)⁻¹) *ᵥ (Za₀ ω).ofLp)
    let M_a := popCrossMat P X₀ Za₀ * (popCrossMat P Za₀ Za₀)⁻¹ * popCrossMat P Za₀ X₀
    let Δ_b := popCrossMat P X₀ Zb_tilde * (popCrossMat P Zb_tilde Zb_tilde)⁻¹ *
      popCrossMat P Zb_tilde X₀
    let M := popCrossMat P X₀ Z₀ * (popCrossMat P Z₀ Z₀)⁻¹ * popCrossMat P Z₀ X₀
    let V_a := σ2 • M_a⁻¹
    let V_full := σ2 • M⁻¹
    ((popCrossMat P Za₀ Za₀).PosDef ∧
      (popCrossMat P Zb_tilde Zb_tilde).PosDef ∧
      popCrossMat P Za₀ Zb_tilde = 0 ∧
      M_a.PosDef ∧
      Δ_b.PosSemidef ∧
      M = M_a + Δ_b ∧
      M.PosDef) ∧
    ((V_a - V_full).PosSemidef ∧ V_full ≤ V_a) ∧
    (popCrossMat P X₀ Zb_tilde ≠ 0 → V_full ≠ V_a ∧ V_full.trace < V_a.trace) ∧
    ((V_a - V_full).PosDef ↔ (popCrossMat P X₀ Zb_tilde).rank = k) := by
  intro Z₀ Zb_tilde M_a Δ_b M V_a V_full
  set Qaa := popCrossMat P Za₀ Za₀
  set Qba := popCrossMat P Zb₀ Za₀
  set Qab := popCrossMat P Za₀ Zb₀
  set QZZ := popCrossMat P Z₀ Z₀
  -- 1a. Qaa.PosDef by restricting QZZ to Fin.castAdd ℓ_b
  have hQaa_pd : Qaa.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun u hu => ?_⟩
    · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
      exact popCrossMat_transpose P Za₀ Za₀
    · simp only [star_trivial]
      let u_ext : Fin (ℓ_a + ℓ_b) → ℝ :=
        fun q => if h : q.1 < ℓ_a then u ⟨q.1, h⟩ else 0
      have hu_ne : u_ext ≠ 0 := by
        intro h0; apply hu; ext i
        have hi := congrFun h0 (Fin.castAdd ℓ_b i)
        simpa [u_ext, i.isLt] using hi
      have hp : 0 < u_ext ⬝ᵥ (QZZ *ᵥ u_ext) := by
        simpa [star_trivial] using hQZZ.dotProduct_mulVec_pos hu_ne
      have heq : u_ext ⬝ᵥ (QZZ *ᵥ u_ext) = u ⬝ᵥ (Qaa *ᵥ u) := by
        simp only [dotProduct, Matrix.mulVec]
        rw [Fin.sum_univ_add]
        have hs2 : (∑ j : Fin ℓ_b, u_ext (Fin.natAdd ℓ_a j) *
            ∑ r : Fin (ℓ_a + ℓ_b), QZZ (Fin.natAdd ℓ_a j) r * u_ext r) = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          simp [u_ext]
        rw [hs2, add_zero]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hi : (Fin.castAdd ℓ_b i).1 < ℓ_a := i.isLt
        have hu_i : u_ext (Fin.castAdd ℓ_b i) = u i := by
          simp only [u_ext, hi, ↓reduceDIte]
          rfl
        rw [hu_i]
        congr 1
        rw [Fin.sum_univ_add]
        have hr2 : (∑ j : Fin ℓ_b, QZZ (Fin.castAdd ℓ_b i) (Fin.natAdd ℓ_a j) *
            u_ext (Fin.natAdd ℓ_a j)) = 0 :=
          Finset.sum_eq_zero fun j _ => by simp [u_ext]
        rw [hr2, add_zero]
        refine Finset.sum_congr rfl fun i' _ => ?_
        have hi' : (Fin.castAdd ℓ_b i').1 < ℓ_a := i'.isLt
        have hu_i' : u_ext (Fin.castAdd ℓ_b i') = u i' := by
          simp only [u_ext, hi', ↓reduceDIte]
          rfl
        rw [hu_i']
        congr 1
        simp [QZZ, Qaa, Z₀, popCrossMat, i.isLt, i'.isLt]
      rwa [heq] at hp
  have hQaa_det : IsUnit Qaa.det := (Matrix.isUnit_iff_isUnit_det _).mp hQaa_pd.isUnit
  have hQaainv_symm : (Qaa⁻¹)ᵀ = Qaa⁻¹ := by
    rw [← conjTranspose_eq_transpose_of_trivial]; exact hQaa_pd.inv.isHermitian
  -- Lower-triangular transformation matrix C mapping Z₀ to Z_tilde = (Za₀, Zb_tilde)
  set F := Qba * Qaa⁻¹
  let Z_tilde : Ω → EuclideanSpace ℝ (Fin (ℓ_a + ℓ_b)) := fun ω =>
    WithLp.toLp 2 fun q : Fin (ℓ_a + ℓ_b) =>
      if h : q.1 < ℓ_a then Za₀ ω ⟨q.1, h⟩ else Zb_tilde ω ⟨q.1 - ℓ_a, by omega⟩
  let C_mat : Matrix (Fin (ℓ_a + ℓ_b)) (Fin (ℓ_a + ℓ_b)) ℝ :=
    Matrix.of fun r c =>
      if hr : r.1 < ℓ_a then
        if hc : c.1 < ℓ_a then (if (⟨r.1, hr⟩ : Fin ℓ_a) = ⟨c.1, hc⟩ then 1 else 0) else 0
      else
        if hc : c.1 < ℓ_a then -F ⟨r.1 - ℓ_a, by omega⟩ ⟨c.1, hc⟩
        else (if (⟨r.1 - ℓ_a, by omega⟩ : Fin ℓ_b) = ⟨c.1 - ℓ_a, by omega⟩ then 1 else 0)
  let C_inv : Matrix (Fin (ℓ_a + ℓ_b)) (Fin (ℓ_a + ℓ_b)) ℝ :=
    Matrix.of fun r c =>
      if hr : r.1 < ℓ_a then
        if hc : c.1 < ℓ_a then (if (⟨r.1, hr⟩ : Fin ℓ_a) = ⟨c.1, hc⟩ then 1 else 0) else 0
      else
        if hc : c.1 < ℓ_a then F ⟨r.1 - ℓ_a, by omega⟩ ⟨c.1, hc⟩
        else (if (⟨r.1 - ℓ_a, by omega⟩ : Fin ℓ_b) = ⟨c.1 - ℓ_a, by omega⟩ then 1 else 0)
  have hC_mul_inv : C_mat * C_inv = 1 := by
    ext r c
    simp only [C_mat, C_inv, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Fin.sum_univ_add]
    by_cases hr : r.1 < ℓ_a <;> by_cases hc : c.1 < ℓ_a
    · refine (congrArg₂ (· + ·)
        (x' := if (⟨r.1, hr⟩ : Fin ℓ_a) = ⟨c.1, hc⟩ then 1 else 0) (y' := 0)
        ?_ (Finset.sum_eq_zero fun b _ => by simp [hr])).trans ?_
      · refine (Finset.sum_congr rfl fun a _ => ?_).trans
          (Finset.sum_ite_eq (Finset.univ : Finset (Fin ℓ_a)) (⟨r.1, hr⟩ : Fin ℓ_a)
            (fun a => if a = ⟨c.1, hc⟩ then (1 : ℝ) else 0) |>.trans (by simp))
        have ha : (Fin.castAdd ℓ_b a).1 < ℓ_a := a.isLt
        simp only [hr, hc, ha, ↓reduceDIte]
        have ha' : (⟨(Fin.castAdd ℓ_b a).1, ha⟩ : Fin ℓ_a) = a := rfl
        rw [ha']
        split_ifs with h1 h2 <;> simp_all
      · rw [add_zero]
        by_cases hrc : r = c
        · subst hrc; simp
        · have hne : (⟨r.1, hr⟩ : Fin ℓ_a) ≠ ⟨c.1, hc⟩ :=
            fun (he : (⟨r.1, hr⟩ : Fin ℓ_a) = ⟨c.1, hc⟩) =>
              hrc (Fin.ext (by simpa using congrArg Fin.val he))
          simp [hrc, hne]
    · have hrc : r ≠ c := fun (he : r = c) => hc (he ▸ hr)
      refine (congrArg₂ (· + ·)
        (Finset.sum_eq_zero fun a _ => by simp [hr, hc, a.isLt])
        (Finset.sum_eq_zero fun b _ => by simp [hr])).trans ?_
      simp [hrc]
    · have hrc : r ≠ c := fun (he : r = c) => hr (he ▸ hc)
      refine (congrArg₂ (· + ·)
        (x' := -F ⟨r.1 - ℓ_a, by omega⟩ ⟨c.1, hc⟩)
        (y' := F ⟨r.1 - ℓ_a, by omega⟩ ⟨c.1, hc⟩) ?_ ?_).trans ?_
      · refine (Finset.sum_congr rfl fun a _ => ?_).trans
          (Finset.sum_ite_eq' (Finset.univ : Finset (Fin ℓ_a)) (⟨c.1, hc⟩ : Fin ℓ_a)
            (fun a => -F ⟨r.1 - ℓ_a, by omega⟩ a) |>.trans (by simp))
        have ha : (Fin.castAdd ℓ_b a).1 < ℓ_a := a.isLt
        simp only [hr, hc, ha, ↓reduceDIte]
        have ha' : (⟨(Fin.castAdd ℓ_b a).1, ha⟩ : Fin ℓ_a) = a := rfl
        rw [ha']; split_ifs <;> ring
      · refine (Finset.sum_congr rfl fun b _ => ?_).trans
          (Finset.sum_ite_eq (Finset.univ : Finset (Fin ℓ_b)) (⟨r.1 - ℓ_a, by omega⟩ : Fin ℓ_b)
            (fun b => F b ⟨c.1, hc⟩) |>.trans (by simp))
        have hb : ¬ ((Fin.natAdd ℓ_a b).1 < ℓ_a) := by simp
        simp only [hr, hc, hb, ↓reduceDIte]
        have hb' : (⟨(Fin.natAdd ℓ_a b).1 - ℓ_a, by omega⟩ : Fin ℓ_b) = b := by ext; simp
        rw [hb']
        split_ifs <;> ring
      · simp [hrc]
    · refine (congrArg₂ (· + ·)
        (x' := 0) (y' := if (⟨r.1 - ℓ_a, by omega⟩ : Fin ℓ_b) = ⟨c.1 - ℓ_a, by omega⟩ then 1 else 0)
        (Finset.sum_eq_zero fun a _ => by simp [hc, a.isLt]) ?_).trans ?_
      · refine (Finset.sum_congr rfl fun b _ => ?_).trans
          (Finset.sum_ite_eq (Finset.univ : Finset (Fin ℓ_b)) (⟨r.1 - ℓ_a, by omega⟩ : Fin ℓ_b)
            (fun b => if b = ⟨c.1 - ℓ_a, by omega⟩ then (1 : ℝ) else 0) |>.trans (by simp))
        have hb : ¬ ((Fin.natAdd ℓ_a b).1 < ℓ_a) := by simp
        simp only [hr, hc, hb, ↓reduceDIte]
        have hb' : (⟨(Fin.natAdd ℓ_a b).1 - ℓ_a, by omega⟩ : Fin ℓ_b) = b := by ext; simp
        rw [hb']
        split_ifs <;> ring
      · rw [zero_add]
        by_cases hrc : r = c
        · subst hrc; simp
        · have hne : (⟨r.1 - ℓ_a, by omega⟩ : Fin ℓ_b) ≠ ⟨c.1 - ℓ_a, by omega⟩ := by
            intro he
            have hv := congrArg Fin.val he
            dsimp at hv
            exact hrc (Fin.ext (by omega))
          simp [hrc, hne]
  have hC_det : IsUnit C_mat.det := by
    have hd := congrArg Matrix.det hC_mul_inv
    rw [Matrix.det_mul, Matrix.det_one] at hd
    exact IsUnit.of_mul_eq_one _ hd
  -- Pointwise Z_tilde ω = C_mat *ᵥ Z₀ ω
  have hZt_eq : ∀ ω, (Z_tilde ω).ofLp = C_mat *ᵥ (Z₀ ω).ofLp := by
    intro ω
    ext r
    simp only [Z_tilde, Z₀, C_mat, Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [Fin.sum_univ_add]
    by_cases hr : r.1 < ℓ_a
    · simp only [hr, ↓reduceDIte]
      symm
      refine (congrArg₂ (· + ·) (x' := Za₀ ω ⟨r.1, hr⟩) (y' := 0) ?_
        (Finset.sum_eq_zero fun b _ => by simp)).trans (add_zero _)
      refine (Finset.sum_congr rfl fun a _ => ?_).trans
        (Finset.sum_ite_eq (Finset.univ : Finset (Fin ℓ_a)) ⟨r.1, hr⟩ (fun a => Za₀ ω a) |>.trans
          (by simp))
      have ha : (Fin.castAdd ℓ_b a).1 < ℓ_a := a.isLt
      simp only [ha, ↓reduceDIte]
      have ha' : (⟨(Fin.castAdd ℓ_b a).1, ha⟩ : Fin ℓ_a) = a := rfl
      rw [ha']
      split_ifs <;> ring
    · simp only [hr, ↓reduceDIte, Zb_tilde, Pi.sub_apply, Matrix.mulVec, dotProduct]
      symm
      refine (congrArg₂ (· + ·)
        (x' := -∑ a : Fin ℓ_a,
          (popCrossMat P Zb₀ Za₀ * (popCrossMat P Za₀ Za₀)⁻¹) ⟨r.1 - ℓ_a, by omega⟩ a * Za₀ ω a)
        (y' := Zb₀ ω ⟨r.1 - ℓ_a, by omega⟩) ?_ ?_).trans (by ring)
      · rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        have ha : (Fin.castAdd ℓ_b a).1 < ℓ_a := a.isLt
        simp only [ha, ↓reduceDIte]
        have ha' : (⟨(Fin.castAdd ℓ_b a).1, ha⟩ : Fin ℓ_a) = a := rfl
        rw [ha']
        dsimp only [F, Qba, Qaa]
        ring
      · refine (Finset.sum_congr rfl fun b _ => ?_).trans
          (Finset.sum_ite_eq (Finset.univ : Finset (Fin ℓ_b)) ⟨r.1 - ℓ_a, by omega⟩
            (fun b => Zb₀ ω b) |>.trans (by simp))
        have hb : ¬ ((Fin.natAdd ℓ_a b).1 < ℓ_a) := by simp
        simp only [hb, ↓reduceDIte]
        have hb' : (⟨(Fin.natAdd ℓ_a b).1 - ℓ_a, by omega⟩ : Fin ℓ_b) = b := by ext; simp
        rw [hb']
        split_ifs <;> ring
  -- Cross-moment orthogonality popCrossMat P Za₀ Zb_tilde = 0
  have hZa_Zbt_zero : popCrossMat P Za₀ Zb_tilde = 0 := by
    ext i j
    simp only [popCrossMat, Zb_tilde, Matrix.of_apply, Matrix.zero_apply, Pi.sub_apply,
      Matrix.mulVec, dotProduct]
    have hZ_L2 : ∀ q : Fin (ℓ_a + ℓ_b), MemLp (fun ω => Z₀ ω q) 2 P := by
      intro q; by_cases hq : q.1 < ℓ_a
      · simpa [Z₀, hq] using hZa.eval_piLp ⟨q.1, hq⟩
      · simpa [Z₀, hq] using hZb.eval_piLp ⟨q.1 - ℓ_a, by omega⟩
    have h1_int : Integrable (fun ω => Za₀ ω i * Zb₀ ω j) P :=
      (hZa.eval_piLp i).integrable_mul (hZb.eval_piLp j)
    have h2_int : ∀ a : Fin ℓ_a, Integrable (fun ω => F j a * (Za₀ ω i * Za₀ ω a)) P :=
      fun a => ((hZa.eval_piLp i).integrable_mul (hZa.eval_piLp a)).const_mul (F j a)
    have hsum_int : Integrable (fun ω => ∑ a : Fin ℓ_a, F j a * (Za₀ ω i * Za₀ ω a)) P :=
      integrable_finsetSum Finset.univ fun a _ => h2_int a
    have hpt : (fun ω => Za₀ ω i * (Zb₀ ω j - ∑ a : Fin ℓ_a, F j a * Za₀ ω a)) =
        fun ω => Za₀ ω i * Zb₀ ω j - ∑ a : Fin ℓ_a, F j a * (Za₀ ω i * Za₀ ω a) := by
      ext ω; rw [mul_sub, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun a _ => by ring
    change (∫ ω, Za₀ ω i * (Zb₀ ω j - ∑ a : Fin ℓ_a, F j a * Za₀ ω a) ∂P) = 0
    rw [hpt, integral_sub h1_int hsum_int, integral_finsetSum Finset.univ fun a _ => h2_int a]
    have hF_Qaa : (Qaa * Fᵀ) i j = Qab i j := by
      dsimp [F]
      rw [Matrix.transpose_mul, hQaainv_symm, popCrossMat_transpose]
      have ha : Qaa * (Qaa⁻¹ * Qab) = (Qaa * Qaa⁻¹) * Qab := by simp only [Matrix.mul_assoc]
      rw [ha, Matrix.mul_nonsing_inv _ hQaa_det, Matrix.one_mul]
    have hsum_eq : (∑ a : Fin ℓ_a, ∫ ω, F j a * (Za₀ ω i * Za₀ ω a) ∂P) = (Qaa * Fᵀ) i j := by
      simp only [Qaa, popCrossMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [integral_const_mul, mul_comm]
    rw [hsum_eq, hF_Qaa]
    exact sub_self (Qab i j)
  -- Express popCrossMat P Z_tilde Z_tilde = C_mat * QZZ * C_matᵀ and popCrossMat P X₀ Z_tilde = popCrossMat P X₀ Z₀ * C_matᵀ
  have hZ₀_coord : ∀ q : Fin (ℓ_a + ℓ_b), MemLp (fun ω => Z₀ ω q) 2 P := by
    intro q
    by_cases hq : q.1 < ℓ_a
    · simpa [Z₀, hq] using hZa.eval_piLp ⟨q.1, hq⟩
    · simpa [Z₀, hq] using hZb.eval_piLp ⟨q.1 - ℓ_a, by omega⟩
  have hQZt_eq : popCrossMat P Z_tilde Z_tilde = C_mat * QZZ * C_matᵀ := by
    ext r c
    have hZprod_int : ∀ a b : Fin (ℓ_a + ℓ_b),
        Integrable (fun ω => (C_mat r a * C_mat c b) * (Z₀ ω a * Z₀ ω b)) P :=
      fun a b => (((hZ₀_coord a).integrable_mul (hZ₀_coord b)).congr
        (ae_of_all P fun _ => rfl)).const_mul _
    have hpt : ∀ ω, Z_tilde ω r * Z_tilde ω c =
        ∑ a, ∑ b, (C_mat r a * C_mat c b) * (Z₀ ω a * Z₀ ω b) := by
      intro ω
      have hr_w := congrFun (hZt_eq ω) r
      have hc_w := congrFun (hZt_eq ω) c
      change (Z_tilde ω).ofLp r * (Z_tilde ω).ofLp c = _
      rw [hr_w, hc_w]
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    change (∫ ω, Z_tilde ω r * Z_tilde ω c ∂P) = (C_mat * QZZ * C_matᵀ) r c
    simp_rw [hpt]
    rw [integral_finsetSum Finset.univ fun a _ =>
      integrable_finsetSum Finset.univ fun b _ => hZprod_int a b]
    have h1 : (∑ a, ∫ ω, ∑ b, (C_mat r a * C_mat c b) * (Z₀ ω a * Z₀ ω b) ∂P) =
        ∑ a, ∑ b, (C_mat r a * C_mat c b) * QZZ a b := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [integral_finsetSum Finset.univ fun b _ => hZprod_int a b]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [integral_const_mul]
      rfl
    rw [h1]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hQXZt_eq : popCrossMat P X₀ Z_tilde = popCrossMat P X₀ Z₀ * C_matᵀ := by
    ext i c
    have hXZ_int : ∀ b : Fin (ℓ_a + ℓ_b),
        Integrable (fun ω => C_mat c b * (X₀ ω i * Z₀ ω b)) P :=
      fun b => (((hX.eval_piLp i).integrable_mul (hZ₀_coord b)).congr
        (ae_of_all P fun _ => rfl)).const_mul _
    have hpt : ∀ ω, X₀ ω i * Z_tilde ω c =
        ∑ b, C_mat c b * (X₀ ω i * Z₀ ω b) := by
      intro ω
      have hc_w := congrFun (hZt_eq ω) c
      change X₀ ω i * (Z_tilde ω).ofLp c = _
      rw [hc_w]
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    change (∫ ω, X₀ ω i * Z_tilde ω c ∂P) = (popCrossMat P X₀ Z₀ * C_matᵀ) i c
    simp_rw [hpt]
    rw [integral_finsetSum Finset.univ fun b _ => hXZ_int b]
    simp only [popCrossMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [integral_const_mul, mul_comm]
  -- QZt := popCrossMat P Z_tilde Z_tilde is PosDef and block-diagonal (Qaa, Qbb_tilde)
  set QZt := popCrossMat P Z_tilde Z_tilde
  set Qbb_t := popCrossMat P Zb_tilde Zb_tilde
  have hinj_CT : Function.Injective C_matᵀ.mulVec := by
    have hCT_det : IsUnit C_matᵀ.det := by rwa [Matrix.det_transpose]
    exact Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr hCT_det)
  have hQZt_pd : QZt.PosDef := by
    rw [hQZt_eq]
    have hp := hQZZ.conjTranspose_mul_mul_same hinj_CT
    rwa [conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] at hp
  have hQbb_t_pd : Qbb_t.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v hv => ?_⟩
    · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
      exact popCrossMat_transpose P Zb_tilde Zb_tilde
    · simp only [star_trivial]
      let v_ext : Fin (ℓ_a + ℓ_b) → ℝ :=
        fun q => if h : q.1 < ℓ_a then 0 else v ⟨q.1 - ℓ_a, by omega⟩
      have hv_ne : v_ext ≠ 0 := by
        intro h0; apply hv; ext j
        have hj := congrFun h0 (Fin.natAdd ℓ_a j)
        have hnot : ¬ ((Fin.natAdd ℓ_a j).1 < ℓ_a) := by simp
        simp only [v_ext, hnot, ↓reduceDIte, Pi.zero_apply] at hj
        have hj' : (⟨(Fin.natAdd ℓ_a j).1 - ℓ_a, by omega⟩ : Fin ℓ_b) = j := by ext; simp
        rwa [hj'] at hj
      have hp : 0 < v_ext ⬝ᵥ (QZt *ᵥ v_ext) := by
        simpa [star_trivial] using hQZt_pd.dotProduct_mulVec_pos hv_ne
      have heq : v_ext ⬝ᵥ (QZt *ᵥ v_ext) = v ⬝ᵥ (Qbb_t *ᵥ v) := by
        simp only [dotProduct, Matrix.mulVec]
        rw [Fin.sum_univ_add]
        have hs1 : (∑ i : Fin ℓ_a, v_ext (Fin.castAdd ℓ_b i) *
            ∑ r : Fin (ℓ_a + ℓ_b), QZt (Fin.castAdd ℓ_b i) r * v_ext r) = 0 :=
          Finset.sum_eq_zero fun i _ => by simp [v_ext, i.isLt]
        rw [hs1, zero_add]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hj : ¬ ((Fin.natAdd ℓ_a j).1 < ℓ_a) := by simp
        have hj' : (⟨(Fin.natAdd ℓ_a j).1 - ℓ_a, by omega⟩ : Fin ℓ_b) = j := by ext; simp
        simp only [v_ext, hj, ↓reduceDIte, hj']
        congr 1
        rw [Fin.sum_univ_add]
        refine (congrArg₂ (· + ·) (Finset.sum_eq_zero fun i _ => by simp [i.isLt]) rfl).trans ?_
        rw [zero_add]
        refine Finset.sum_congr rfl fun j' _ => ?_
        have hj2 : ¬ ((Fin.natAdd ℓ_a j').1 < ℓ_a) := by simp
        have hj2' : (⟨(Fin.natAdd ℓ_a j').1 - ℓ_a, by omega⟩ : Fin ℓ_b) = j' := by ext; simp
        simp only [hj2, ↓reduceDIte, hj2']
        congr 1
        simp [QZt, Qbb_t, Z_tilde, popCrossMat]
      rwa [heq] at hp
  have hQbb_t_det : IsUnit Qbb_t.det := (Matrix.isUnit_iff_isUnit_det _).mp hQbb_t_pd.isUnit
  have hZbt_Za_zero : popCrossMat P Zb_tilde Za₀ = 0 := by
    rw [← popCrossMat_transpose, hZa_Zbt_zero, Matrix.transpose_zero]
  -- Explicit block-diagonal inverse of QZt
  let QZt_inv_cand : Matrix (Fin (ℓ_a + ℓ_b)) (Fin (ℓ_a + ℓ_b)) ℝ :=
    Matrix.of fun r c =>
      if hr : r.1 < ℓ_a then
        if hc : c.1 < ℓ_a then Qaa⁻¹ ⟨r.1, hr⟩ ⟨c.1, hc⟩ else 0
      else
        if hc : c.1 < ℓ_a then 0 else Qbb_t⁻¹ ⟨r.1 - ℓ_a, by omega⟩ ⟨c.1 - ℓ_a, by omega⟩
  have hQZt_mul_cand : QZt * QZt_inv_cand = 1 := by
    ext r c
    simp only [QZt_inv_cand, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Fin.sum_univ_add]
    by_cases hr : r.1 < ℓ_a <;> by_cases hc : c.1 < ℓ_a
    · refine (congrArg₂ (· + ·) rfl (Finset.sum_eq_zero fun j _ => by simp [hc])).trans ?_
      rw [add_zero]
      have hs1 : (∑ i : Fin ℓ_a, QZt r (Fin.castAdd ℓ_b i) *
          (if hm : (Fin.castAdd ℓ_b i).1 < ℓ_a then
            if hc' : c.1 < ℓ_a then Qaa⁻¹ ⟨(Fin.castAdd ℓ_b i).1, hm⟩ ⟨c.1, hc'⟩ else 0
          else
            if hc' : c.1 < ℓ_a then 0
            else Qbb_t⁻¹ ⟨(Fin.castAdd ℓ_b i).1 - ℓ_a, by omega⟩ ⟨c.1 - ℓ_a, by omega⟩)) =
          (Qaa * Qaa⁻¹) ⟨r.1, hr⟩ ⟨c.1, hc⟩ := by
        simp only [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hi : (Fin.castAdd ℓ_b i).1 < ℓ_a := i.isLt
        simp only [hi, hc, ↓reduceDIte]
        congr 1
        simp [QZt, Qaa, Z_tilde, popCrossMat, hr]
      rw [hs1, Matrix.mul_nonsing_inv _ hQaa_det, Matrix.one_apply]
      by_cases hrc : r = c
      · subst hrc; simp
      · have hne : (⟨r.1, hr⟩ : Fin ℓ_a) ≠ ⟨c.1, hc⟩ :=
          fun (he : (⟨r.1, hr⟩ : Fin ℓ_a) = ⟨c.1, hc⟩) =>
            hrc (Fin.ext (congrArg (Fin.val : Fin ℓ_a → ℕ) he))
        simp [hrc, hne]
    · have hrc : r ≠ c := fun he => hc (he ▸ hr)
      simp only [hrc, ↓reduceIte]
      refine (congrArg₂ (· + ·)
        (Finset.sum_eq_zero fun i _ => by simp [hc, i.isLt])
        (Finset.sum_eq_zero fun j _ => ?_)).trans (add_zero 0)
      have hzero : QZt r (Fin.natAdd ℓ_a j) = 0 := by
        have hj : ¬ ((Fin.natAdd ℓ_a j).1 < ℓ_a) := by simp
        have hj' : (⟨(Fin.natAdd ℓ_a j).1 - ℓ_a, by omega⟩ : Fin ℓ_b) = j := by ext; simp
        have h0 := congrFun (congrFun hZa_Zbt_zero ⟨r.1, hr⟩) j
        simpa [QZt, Z_tilde, popCrossMat, hr, hj, hj'] using h0
      rw [hzero, zero_mul]
    · have hrc : r ≠ c := fun he => hr (he ▸ hc)
      simp only [hrc, ↓reduceIte]
      refine (congrArg₂ (· + ·)
        (Finset.sum_eq_zero fun i _ => ?_)
        (Finset.sum_eq_zero fun j _ => by simp [hc])).trans (add_zero 0)
      have hzero : QZt r (Fin.castAdd ℓ_b i) = 0 := by
        have hi : (Fin.castAdd ℓ_b i).1 < ℓ_a := i.isLt
        have h0 := congrFun (congrFun hZbt_Za_zero ⟨r.1 - ℓ_a, by omega⟩) i
        simpa [QZt, Z_tilde, popCrossMat, hr, hi] using h0
      rw [hzero, zero_mul]
    · refine (congrArg₂ (· + ·)
        (Finset.sum_eq_zero fun i _ => by simp [hc, i.isLt]) rfl).trans ?_
      rw [zero_add]
      have hs2 : (∑ j : Fin ℓ_b, QZt r (Fin.natAdd ℓ_a j) *
          (if hm : (Fin.natAdd ℓ_a j).1 < ℓ_a then
            if hc' : c.1 < ℓ_a then Qaa⁻¹ ⟨(Fin.natAdd ℓ_a j).1, hm⟩ ⟨c.1, hc'⟩ else 0
          else
            if hc' : c.1 < ℓ_a then 0
            else Qbb_t⁻¹ ⟨(Fin.natAdd ℓ_a j).1 - ℓ_a, by omega⟩ ⟨c.1 - ℓ_a, by omega⟩)) =
          (Qbb_t * Qbb_t⁻¹) ⟨r.1 - ℓ_a, by omega⟩ ⟨c.1 - ℓ_a, by omega⟩ := by
        simp only [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hj : ¬ ((Fin.natAdd ℓ_a j).1 < ℓ_a) := by simp
        have hj' : (⟨(Fin.natAdd ℓ_a j).1 - ℓ_a, by omega⟩ : Fin ℓ_b) = j := by ext; simp
        simp only [hj, hc, ↓reduceDIte, hj']
        congr 1
        simp [QZt, Qbb_t, Z_tilde, popCrossMat, hr]
      rw [hs2, Matrix.mul_nonsing_inv _ hQbb_t_det, Matrix.one_apply]
      by_cases hrc : r = c
      · subst hrc; simp
      · have hne : (⟨r.1 - ℓ_a, by omega⟩ : Fin ℓ_b) ≠ ⟨c.1 - ℓ_a, by omega⟩ := by
          intro he
          have hv := congrArg Fin.val he; dsimp at hv
          exact hrc (Fin.ext (by omega))
        simp [hrc, hne]
  have hQZt_inv_eq : QZt⁻¹ = QZt_inv_cand :=
    Matrix.inv_eq_right_inv hQZt_mul_cand
  -- Deduce M = popCrossMat P X₀ Z_tilde * QZt⁻¹ * popCrossMat P Z_tilde X₀ = M_a + Δ_b
  have hM_via_Zt : M = popCrossMat P X₀ Z_tilde * QZt⁻¹ * popCrossMat P Z_tilde X₀ := by
    have hCT_det : IsUnit C_matᵀ.det := by rwa [Matrix.det_transpose]
    have hC_mul : C_matᵀ * (C_matᵀ)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hCT_det
    have hQZt_inv2 : QZt⁻¹ = (C_matᵀ)⁻¹ * QZZ⁻¹ * C_mat⁻¹ := by
      rw [hQZt_eq, Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.mul_assoc]
    have hQZtX_eq : popCrossMat P Z_tilde X₀ = C_mat * popCrossMat P Z₀ X₀ := by
      rw [← popCrossMat_transpose P X₀ Z_tilde, hQXZt_eq, Matrix.transpose_mul,
        Matrix.transpose_transpose, popCrossMat_transpose]
    symm
    calc popCrossMat P X₀ Z_tilde * QZt⁻¹ * popCrossMat P Z_tilde X₀
        = (popCrossMat P X₀ Z₀ * C_matᵀ) * ((C_matᵀ)⁻¹ * QZZ⁻¹ * C_mat⁻¹) *
            (C_mat * popCrossMat P Z₀ X₀) := by rw [hQXZt_eq, hQZt_inv2, hQZtX_eq]
      _ = popCrossMat P X₀ Z₀ * (C_matᵀ * (C_matᵀ)⁻¹) * QZZ⁻¹ *
            (C_mat⁻¹ * C_mat) * popCrossMat P Z₀ X₀ := by simp only [Matrix.mul_assoc]
      _ = M := by
            rw [hC_mul, Matrix.nonsing_inv_mul _ hC_det, Matrix.mul_one, Matrix.mul_one]
  have hM_eq_add : M = M_a + Δ_b := by
    rw [hM_via_Zt, hQZt_inv_eq]
    ext u v
    simp only [M_a, Δ_b, QZt_inv_cand, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply]
    rw [Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun a' _ => ?_
      have ha' : (Fin.castAdd ℓ_b a').1 < ℓ_a := a'.isLt
      have hz1 : popCrossMat P Z_tilde X₀ (Fin.castAdd ℓ_b a') v = popCrossMat P Za₀ X₀ a' v := by
        simp [Z_tilde, popCrossMat]
      rw [hz1]
      congr 1
      rw [Fin.sum_univ_add]
      refine (congrArg₂ (· + ·) rfl (Finset.sum_eq_zero fun i _ => by simp)).trans ?_
      rw [add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : (Fin.castAdd ℓ_b i).1 < ℓ_a := i.isLt
      simp only [hi, ha', ↓reduceDIte]
      congr 1
      simp [Z_tilde, popCrossMat]
    · refine Finset.sum_congr rfl fun b' _ => ?_
      have hb' : ¬ ((Fin.natAdd ℓ_a b').1 < ℓ_a) := by simp
      have hb'_eq : (⟨(Fin.natAdd ℓ_a b').1 - ℓ_a, by omega⟩ : Fin ℓ_b) = b' := by ext; simp
      have hz2 : popCrossMat P Z_tilde X₀ (Fin.natAdd ℓ_a b') v =
          popCrossMat P Zb_tilde X₀ b' v := by
        simp [Z_tilde, popCrossMat]
      rw [hz2]
      congr 1
      rw [Fin.sum_univ_add]
      refine (congrArg₂ (· + ·) (Finset.sum_eq_zero fun i _ => by simp [i.isLt]) rfl).trans ?_
      rw [zero_add]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj : ¬ ((Fin.natAdd ℓ_a j).1 < ℓ_a) := by simp
      have hj_eq : (⟨(Fin.natAdd ℓ_a j).1 - ℓ_a, by omega⟩ : Fin ℓ_b) = j := by ext; simp
      simp only [hj, hb', ↓reduceDIte, hj_eq, hb'_eq]
      congr 1
      simp [Z_tilde, popCrossMat]
  have hMa_pd : M_a.PosDef := posDef_bread2SLS hQaa_pd hrank_a
  have hΔb_psd : Δ_b.PosSemidef := by
    have hp := hQbb_t_pd.inv.posSemidef.conjTranspose_mul_mul_same (popCrossMat P Zb_tilde X₀)
    rwa [conjTranspose_eq_transpose_of_trivial, popCrossMat_transpose] at hp
  have hM_pd : M.PosDef := by rw [hM_eq_add]; exact hMa_pd.add_posSemidef hΔb_psd
  -- 2. Woodbury identity M_a⁻¹ - M⁻¹ = Bᵀ * S⁻¹ * B with S = Qbb_t + Q_{Z̃_b X} M_a⁻¹ Q_{X Z̃_b} PosDef
  set QXb := popCrossMat P X₀ Zb_tilde
  set QZbX := popCrossMat P Zb_tilde X₀
  have hQZbX_tr : QZbXᵀ = QXb := popCrossMat_transpose P Zb_tilde X₀
  have hQXb_tr : QXbᵀ = QZbX := popCrossMat_transpose P X₀ Zb_tilde
  have hMainv_symm : (M_a⁻¹)ᵀ = M_a⁻¹ := by
    rw [← conjTranspose_eq_transpose_of_trivial]; exact hMa_pd.inv.isHermitian
  set S_wood := Qbb_t + QZbX * M_a⁻¹ * QXb
  have hS_pd : S_wood.PosDef := by
    have hmid_psd : (QZbX * M_a⁻¹ * QXb).PosSemidef := by
      have hp := hMa_pd.inv.posSemidef.conjTranspose_mul_mul_same QXb
      rwa [conjTranspose_eq_transpose_of_trivial, hQXb_tr] at hp
    exact hQbb_t_pd.add_posSemidef hmid_psd
  have hMa_det : IsUnit M_a.det := (Matrix.isUnit_iff_isUnit_det _).mp hMa_pd.isUnit
  have hS_det : IsUnit S_wood.det := (Matrix.isUnit_iff_isUnit_det _).mp hS_pd.isUnit
  set B_mat : Matrix (Fin ℓ_b) (Fin k) ℝ := QZbX * M_a⁻¹
  have hB_tr : B_matᵀ = M_a⁻¹ * QXb := by
    dsimp [B_mat]; rw [Matrix.transpose_mul, hMainv_symm, hQZbX_tr]
  have hinv_diff : M_a⁻¹ - M⁻¹ = B_matᵀ * S_wood⁻¹ * B_mat := by
    have hM_mul : M * (M_a⁻¹ - B_matᵀ * S_wood⁻¹ * B_mat) = 1 := by
      have hsub_S : QZbX * M_a⁻¹ * QXb = S_wood - Qbb_t := by
        dsimp [S_wood]; abel
      have ht1 : M_a * M_a⁻¹ = 1 := Matrix.mul_nonsing_inv _ hMa_det
      have ht2 : M_a * (B_matᵀ * S_wood⁻¹ * B_mat) = QXb * S_wood⁻¹ * B_mat := by
        rw [hB_tr]
        calc M_a * (M_a⁻¹ * QXb * S_wood⁻¹ * B_mat)
            = (M_a * M_a⁻¹) * QXb * S_wood⁻¹ * B_mat := by simp only [Matrix.mul_assoc]
          _ = QXb * S_wood⁻¹ * B_mat := by rw [ht1, Matrix.one_mul]
      have ht3 : (QXb * Qbb_t⁻¹ * QZbX) * M_a⁻¹ = QXb * Qbb_t⁻¹ * B_mat := by
        dsimp [B_mat]; simp only [Matrix.mul_assoc]
      have ht4 : (QXb * Qbb_t⁻¹ * QZbX) * (B_matᵀ * S_wood⁻¹ * B_mat) =
          QXb * Qbb_t⁻¹ * B_mat - QXb * S_wood⁻¹ * B_mat := by
        rw [hB_tr]
        calc (QXb * Qbb_t⁻¹ * QZbX) * (M_a⁻¹ * QXb * S_wood⁻¹ * B_mat)
            = QXb * Qbb_t⁻¹ * (QZbX * M_a⁻¹ * QXb) * S_wood⁻¹ * B_mat := by
                simp only [Matrix.mul_assoc]
          _ = QXb * Qbb_t⁻¹ * (S_wood - Qbb_t) * S_wood⁻¹ * B_mat := by rw [hsub_S]
          _ = QXb * Qbb_t⁻¹ * (S_wood * S_wood⁻¹) * B_mat -
                QXb * (Qbb_t⁻¹ * Qbb_t) * S_wood⁻¹ * B_mat := by
                rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul]
                simp only [Matrix.mul_assoc]
          _ = QXb * Qbb_t⁻¹ * B_mat - QXb * S_wood⁻¹ * B_mat := by
                rw [Matrix.mul_nonsing_inv _ hS_det, Matrix.nonsing_inv_mul _ hQbb_t_det,
                  Matrix.mul_one, Matrix.mul_one]
      rw [hM_eq_add]
      dsimp only [Δ_b]
      rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, ht1, ht2, ht3, ht4]
      abel
    have hMinv : M⁻¹ = M_a⁻¹ - B_matᵀ * S_wood⁻¹ * B_mat := Matrix.inv_eq_right_inv hM_mul
    rw [hMinv]
    abel
  have hVa_diff : V_a - V_full = σ2 • (B_matᵀ * S_wood⁻¹ * B_mat) := by
    dsimp [V_a, V_full]
    rw [← smul_sub, hinv_diff]
  have hdiff_psd : (V_a - V_full).PosSemidef := by
    rw [hVa_diff]
    have hp := hS_pd.inv.posSemidef.conjTranspose_mul_mul_same B_mat
    rw [conjTranspose_eq_transpose_of_trivial] at hp
    exact hp.smul hσ2.le
  have hle_order : V_full ≤ V_a := Matrix.le_iff.mpr hdiff_psd
  -- 3. Strict trace inequality and V_full ≠ V_a when QXb ≠ 0
  have hstrict_trace : QXb ≠ 0 → V_full ≠ V_a ∧ V_full.trace < V_a.trace := by
    intro hQXb_ne
    have hB_ne : B_mat ≠ 0 := by
      intro hB0
      apply hQXb_ne
      have hQZbX0 : QZbX = 0 := by
        calc QZbX = (QZbX * M_a⁻¹) * M_a := by
              rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hMa_det, Matrix.mul_one]
          _ = B_mat * M_a := rfl
          _ = (0 : Matrix (Fin ℓ_b) (Fin k) ℝ) * M_a := by rw [hB0]
          _ = 0 := Matrix.zero_mul _
      rw [← hQZbX_tr, hQZbX0, Matrix.transpose_zero]
    obtain ⟨r₀, j₀, hrj₀⟩ : ∃ r₀ j₀, B_mat r₀ j₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hB_ne (by ext r j; exact hall r j)
    let col_j : Fin k → Fin ℓ_b → ℝ := fun j r => B_mat r j
    have hdiag_eq : ∀ j : Fin k, (B_matᵀ * S_wood⁻¹ * B_mat) j j =
        col_j j ⬝ᵥ (S_wood⁻¹ *ᵥ col_j j) := by
      intro j
      simp only [col_j, Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    have hdiag_nn : ∀ j : Fin k, 0 ≤ (B_matᵀ * S_wood⁻¹ * B_mat) j j := by
      intro j
      rw [hdiag_eq j]
      simpa [star_trivial] using hS_pd.inv.posSemidef.dotProduct_mulVec_nonneg (col_j j)
    have hcol_j0_ne : col_j j₀ ≠ 0 := fun h0 => hrj₀ (congrFun h0 r₀)
    have hdiag_pos : 0 < (B_matᵀ * S_wood⁻¹ * B_mat) j₀ j₀ := by
      rw [hdiag_eq j₀]
      simpa [star_trivial] using hS_pd.inv.dotProduct_mulVec_pos hcol_j0_ne
    have htr_pos : 0 < (B_matᵀ * S_wood⁻¹ * B_mat).trace :=
      Finset.sum_pos' (fun j _ => hdiag_nn j) ⟨j₀, Finset.mem_univ j₀, hdiag_pos⟩
    have htr_diff : (V_a - V_full).trace = σ2 * (B_matᵀ * S_wood⁻¹ * B_mat).trace := by
      rw [hVa_diff, Matrix.trace_smul, smul_eq_mul]
    have htr_lt : V_full.trace < V_a.trace := by
      have hp : 0 < (V_a - V_full).trace := by rw [htr_diff]; exact mul_pos hσ2 htr_pos
      rw [Matrix.trace_sub] at hp
      linarith
    exact ⟨fun heq => (ne_of_lt htr_lt) (congrArg Matrix.trace heq), htr_lt⟩
  -- 4. (V_a - V_full).PosDef ↔ QXb.rank = k
  have hpd_iff : (V_a - V_full).PosDef ↔ QXb.rank = k := by
    rw [hVa_diff]
    have hMainv_det : IsUnit (M_a⁻¹).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hMa_pd.inv.isUnit
    have hrk_eq : B_mat.rank = QXb.rank := by
      dsimp [B_mat]
      rw [Matrix.rank_mul_eq_left_of_isUnit_det (M_a⁻¹) QZbX hMainv_det,
        ← hQZbX_tr, Matrix.rank_transpose]
    rw [← hrk_eq, Ch07.matrix_rank_eq_iff_injective_mulVec]
    constructor
    · intro hpd u v huv
      have hsub : B_mat *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
      by_contra hne
      have hp : 0 < (u - v) ⬝ᵥ ((σ2 • (B_matᵀ * S_wood⁻¹ * B_mat)) *ᵥ (u - v)) := by
        simpa [star_trivial] using hpd.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
      have h0v : (σ2 • (B_matᵀ * S_wood⁻¹ * B_mat)) *ᵥ (u - v) = 0 := by
        rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec (u - v) (B_matᵀ * S_wood⁻¹) B_mat,
          hsub, Matrix.mulVec_zero, smul_zero]
      rw [h0v, dotProduct_zero] at hp
      exact lt_irrefl 0 hp
    · intro hinj
      have hp := hS_pd.inv.conjTranspose_mul_mul_same hinj
      rw [conjTranspose_eq_transpose_of_trivial] at hp
      exact hp.smul hσ2
  exact ⟨⟨hQaa_pd, hQbb_t_pd, hZa_Zbt_zero, hMa_pd, hΔb_psd, hM_eq_add, hM_pd⟩,
    ⟨hdiff_psd, hle_order⟩, hstrict_trace, hpd_iff⟩

/-! ### Theorem 12.3 (Consistency of 2SLS Covariance Estimators) -/

/-- ECON Theorem 12.3.
Consistency of 2SLS Variance and Score-Covariance Estimators: under `Assumption12_2 P Y₁ X Z β`:
1. `sigmaHatSq2SLS Y₁ X Z →p popStructErrorVar P (Y₁ 0) (X 0) β`.
2. `omegaHat2SLS Y₁ X Z →p scoreCov2SLS P (Y₁ 0) (X 0) (Z 0) β`.
3. `varHat2SLSHomo Y₁ X Z →p asympVar2SLSHomo P (Y₁ 0) (X 0) (Z 0) β`.
4. `varHat2SLS Y₁ X Z →p asympVar2SLS P (Y₁ 0) (X 0) (Z 0) β`. -/
theorem theorem_12_3 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k ℓ : ℕ} {Y₁ : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)} {β : EuclideanSpace ℝ (Fin k)}
    (h : Assumption12_2 P Y₁ X Z β) :
    TendstoInMeasure P (sigmaHatSq2SLS Y₁ X Z) atTop
        (fun _ => popStructErrorVar P (Y₁ 0) (X 0) β) ∧
      TendstoInMeasure P (omegaHat2SLS Y₁ X Z) atTop
        (fun _ => scoreCov2SLS P (Y₁ 0) (X 0) (Z 0) β) ∧
      TendstoInMeasure P (varHat2SLSHomo Y₁ X Z) atTop
        (fun _ => asympVar2SLSHomo P (Y₁ 0) (X 0) (Z 0) β) ∧
      TendstoInMeasure P (varHat2SLS Y₁ X Z) atTop
        (fun _ => asympVar2SLS P (Y₁ 0) (X 0) (Z 0) β) := by
  obtain ⟨he4, _, hentry, hZ2Xe_int, hZ2X2_int⟩ := moments_of_assumption12_2 h
  have h1 := h.toAssumption12_1
  obtain ⟨_, hQZZ_inm, hQXZ_inm, hQZX_inm, _, _, hbread_inv_inm, h2sls_inm, _⟩ := theorem_12_1 h1
  have he2 : MemLp (structError Y₁ X β 0) 2 P := he4.mono_exponent (by norm_num)
  -- Δ_n = ‖twoSLSEstimator - β‖ →p 0
  let Δ_norm : ℕ → Ω → ℝ := fun n ω => ‖twoSLSEstimator Y₁ X Z n ω - β‖
  have hΔ_inm : TendstoInMeasure P Δ_norm atTop (fun _ => 0) := by
    have hm := tendstoInMeasure_comp_continuousAt_const (h := fun v : EuclideanSpace ℝ (Fin k) => ‖v - β‖)
      (continuous_id.sub continuous_const).norm.continuousAt h2sls_inm
    simpa [Δ_norm] using hm
  -- 1. Consistency of sigmaHatSq2SLS
  have hσ2_inm : TendstoInMeasure P (sigmaHatSq2SLS Y₁ X Z) atTop
      (fun _ => popStructErrorVar P (Y₁ 0) (X 0) β) := by
    let eSqAvg : ℕ → Ω → ℝ := fun n ω =>
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (structError Y₁ X β i ω) ^ 2
    have heSq_wlln : TendstoInMeasure P eSqAvg atTop
        (fun _ => popStructErrorVar P (Y₁ 0) (X 0) β) := by
      have hm : Measurable (fun t : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin ℓ) =>
          (t.1 - ⟪t.2.1, β⟫) ^ 2) :=
        ((continuous_fst.sub ((continuous_inner_const β).comp (continuous_fst.comp continuous_snd))).pow 2).measurable
      have hint : Integrable (fun ω => (Y₁ 0 ω - ⟪X 0 ω, β⟫) ^ 2) P :=
        he2.integrable_sq.congr (ae_of_all P fun _ => rfl)
      have hw := wlln_from_iid_triple h.indep h.ident hm hint
      exact hw.congr (fun _ => Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)
    let XeAvg : ℕ → Ω → ℝ := fun n ω =>
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ‖X i ω‖ * |structError Y₁ X β i ω|
    have hXe_wlln : TendstoInMeasure P XeAvg atTop
        (fun _ => ∫ ω, ‖X 0 ω‖ * |structError Y₁ X β 0 ω| ∂P) := by
      have hm : Measurable (fun t : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin ℓ) =>
          ‖t.2.1‖ * |t.1 - ⟪t.2.1, β⟫|) :=
        (((continuous_fst.comp continuous_snd).norm).mul
          ((continuous_fst.sub ((continuous_inner_const β).comp (continuous_fst.comp continuous_snd))).abs)).measurable
      have hint : Integrable (fun ω => ‖X 0 ω‖ * |Y₁ 0 ω - ⟪X 0 ω, β⟫|) P :=
        (h1.memLp_X.norm.integrable_mul he2.abs).congr (ae_of_all P fun _ => rfl)
      have hw := wlln_from_iid_triple h.indep h.ident hm hint
      exact hw.congr (fun _ => Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)
    let X2Avg : ℕ → Ω → ℝ := fun n ω =>
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ‖X i ω‖ ^ 2
    have hX2_wlln : TendstoInMeasure P X2Avg atTop (fun _ => ∫ ω, ‖X 0 ω‖ ^ 2 ∂P) := by
      have hm : Measurable (fun t : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin ℓ) =>
          ‖t.2.1‖ ^ 2) :=
        (((continuous_fst.comp continuous_snd).norm).pow 2).measurable
      have hint : Integrable (fun ω => ‖X 0 ω‖ ^ 2) P :=
        h1.memLp_X.integrable_norm_pow'.congr (ae_of_all P fun _ => rfl)
      have hw := wlln_from_iid_triple h.indep h.ident hm hint
      exact hw.congr (fun _ => Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)
    -- Bound |sigmaHatSq2SLS - eSqAvg| ≤ 2 * Δ_norm * XeAvg + Δ_norm^2 * X2Avg →p 0
    let maj : ℕ → Ω → ℝ := fun n ω => 2 * Δ_norm n ω * XeAvg n ω + (Δ_norm n ω) ^ 2 * X2Avg n ω
    have hmaj_inm : TendstoInMeasure P maj atTop (fun _ => 0) := by
      let comb : ℝ × (ℝ × ℝ) → ℝ := fun p => 2 * p.1 * p.2.1 + p.1 ^ 2 * p.2.2
      have hcomb_cont : Continuous comb := by
        exact ((continuous_const.mul continuous_fst).mul (continuous_fst.comp continuous_snd)).add
          ((continuous_fst.pow 2).mul (continuous_snd.comp continuous_snd))
      have hm := tendstoInMeasure_comp_continuousAt_const (h := comb) hcomb_cont.continuousAt
        (tendstoInMeasure_prodMk_const hΔ_inm (tendstoInMeasure_prodMk_const hXe_wlln hX2_wlln))
      have h0 : comb (0, (∫ ω, ‖X 0 ω‖ * |structError Y₁ X β 0 ω| ∂P, ∫ ω, ‖X 0 ω‖ ^ 2 ∂P)) = 0 := by
        simp [comb]
      rw [h0] at hm
      exact hm.congr (fun _ => Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)
    have hrem_inm : TendstoInMeasure P (fun n ω => sigmaHatSq2SLS Y₁ X Z n ω - eSqAvg n ω)
        atTop (fun _ => 0) := by
      rw [tendstoInMeasure_iff_norm]
      intro ε hε
      have hb := (tendstoInMeasure_iff_norm.mp hmaj_inm) ε hε
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
        (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
      have hle : |sigmaHatSq2SLS Y₁ X Z n ω - eSqAvg n ω| ≤ maj n ω := by
        dsimp only [sigmaHatSq2SLS, eSqAvg, maj, XeAvg, X2Avg, Δ_norm]
        rw [← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)),
          ← Finset.sum_sub_distrib]
        have hstep1 : |∑ i ∈ Finset.range n,
            ((twoSLSResidual Y₁ X Z n i ω) ^ 2 - (structError Y₁ X β i ω) ^ 2)| ≤
            ∑ i ∈ Finset.range n,
              (2 * ‖twoSLSEstimator Y₁ X Z n ω - β‖ * (‖X i ω‖ * |structError Y₁ X β i ω|) +
                ‖twoSLSEstimator Y₁ X Z n ω - β‖ ^ 2 * ‖X i ω‖ ^ 2) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          have hres : twoSLSResidual Y₁ X Z n i ω =
              structError Y₁ X β i ω - ⟪X i ω, twoSLSEstimator Y₁ X Z n ω - β⟫ := by
            simp only [twoSLSResidual, structError, inner_sub_right]
            ring
          rw [hres]
          set ei := structError Y₁ X β i ω
          set d := ⟪X i ω, twoSLSEstimator Y₁ X Z n ω - β⟫
          have hcs : |d| ≤ ‖X i ω‖ * ‖twoSLSEstimator Y₁ X Z n ω - β‖ := abs_real_inner_le_norm _ _
          have hsq_d : d ^ 2 ≤ ‖twoSLSEstimator Y₁ X Z n ω - β‖ ^ 2 * ‖X i ω‖ ^ 2 := by
            have h1 : |d| ^ 2 ≤ (‖X i ω‖ * ‖twoSLSEstimator Y₁ X Z n ω - β‖) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg d) hcs 2
            rw [sq_abs] at h1
            linarith [show (‖X i ω‖ * ‖twoSLSEstimator Y₁ X Z n ω - β‖) ^ 2 =
              ‖twoSLSEstimator Y₁ X Z n ω - β‖ ^ 2 * ‖X i ω‖ ^ 2 by ring]
          have hid_sq : (ei - d) ^ 2 - ei ^ 2 = -2 * ei * d + d ^ 2 := by ring
          rw [hid_sq]
          have htri : |-2 * ei * d + d ^ 2| ≤ 2 * |ei| * |d| + d ^ 2 := by
            calc |-2 * ei * d + d ^ 2|
                ≤ |-2 * ei * d| + |d ^ 2| := abs_add_le _ _
              _ = 2 * |ei| * |d| + d ^ 2 := by
                  rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
                    abs_of_nonneg (sq_nonneg d)]
          have hmul1 : 2 * |ei| * |d| ≤
              2 * ‖twoSLSEstimator Y₁ X Z n ω - β‖ * (‖X i ω‖ * |ei|) := by
            have hm := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ 2 * |ei|)
            linarith [show 2 * |ei| * (‖X i ω‖ * ‖twoSLSEstimator Y₁ X Z n ω - β‖) =
              2 * ‖twoSLSEstimator Y₁ X Z n ω - β‖ * (‖X i ω‖ * |ei|) by ring]
          linarith
        have hstep2 : (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
            (2 * ‖twoSLSEstimator Y₁ X Z n ω - β‖ * (‖X i ω‖ * |structError Y₁ X β i ω|) +
              ‖twoSLSEstimator Y₁ X Z n ω - β‖ ^ 2 * ‖X i ω‖ ^ 2) =
            2 * ‖twoSLSEstimator Y₁ X Z n ω - β‖ *
              ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ‖X i ω‖ * |structError Y₁ X β i ω|) +
            ‖twoSLSEstimator Y₁ X Z n ω - β‖ ^ 2 *
              ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ‖X i ω‖ ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          ring
        exact (mul_le_mul_of_nonneg_left hstep1 (inv_nonneg.mpr (Nat.cast_nonneg n))).trans
          (le_of_eq hstep2)
      have hmaj_nn : 0 ≤ maj n ω :=
        (abs_nonneg _).trans hle
      simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs] at hω ⊢
      rw [abs_of_nonneg hmaj_nn]
      exact hω.trans hle
    have hsum := tendstoInMeasure_comp_continuousAt_const
      (h := fun p : ℝ × ℝ => p.1 + p.2) (continuous_fst.add continuous_snd).continuousAt
      (tendstoInMeasure_prodMk_const heSq_wlln hrem_inm)
    rw [add_zero] at hsum
    exact hsum.congr (fun n => Eventually.of_forall fun ω => by dsimp; ring)
      (Eventually.of_forall fun _ => rfl)
  -- 2. Consistency of omegaHat2SLS entrywise
  have hΩ_inm : TendstoInMeasure P (omegaHat2SLS Y₁ X Z) atTop
      (fun _ => scoreCov2SLS P (Y₁ 0) (X 0) (Z 0) β) := by
    let Z2XeAvg : ℕ → Ω → ℝ := fun n ω =>
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ‖Z i ω‖ ^ 2 * ‖X i ω‖ * |structError Y₁ X β i ω|
    have hZ2Xe_wlln : TendstoInMeasure P Z2XeAvg atTop
        (fun _ => ∫ ω, ‖Z 0 ω‖ ^ 2 * ‖X 0 ω‖ * |structError Y₁ X β 0 ω| ∂P) := by
      have hm : Measurable (fun t : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin ℓ) =>
          ‖t.2.2‖ ^ 2 * ‖t.2.1‖ * |t.1 - ⟪t.2.1, β⟫|) :=
        ((((continuous_snd.comp continuous_snd).norm.pow 2).mul
          ((continuous_fst.comp continuous_snd).norm)).mul
          ((continuous_fst.sub ((continuous_inner_const β).comp (continuous_fst.comp continuous_snd))).abs)).measurable
      have hw := wlln_from_iid_triple h.indep h.ident hm hZ2Xe_int
      exact hw.congr (fun _ => Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)
    let Z2X2Avg : ℕ → Ω → ℝ := fun n ω =>
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ‖Z i ω‖ ^ 2 * ‖X i ω‖ ^ 2
    have hZ2X2_wlln : TendstoInMeasure P Z2X2Avg atTop
        (fun _ => ∫ ω, ‖Z 0 ω‖ ^ 2 * ‖X 0 ω‖ ^ 2 ∂P) := by
      have hm : Measurable (fun t : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin ℓ) =>
          ‖t.2.2‖ ^ 2 * ‖t.2.1‖ ^ 2) :=
        (((continuous_snd.comp continuous_snd).norm.pow 2).mul
          ((continuous_fst.comp continuous_snd).norm.pow 2)).measurable
      have hw := wlln_from_iid_triple h.indep h.ident hm hZ2X2_int
      exact hw.congr (fun _ => Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)
    let majΩ : ℕ → Ω → ℝ := fun n ω =>
      2 * Δ_norm n ω * Z2XeAvg n ω + (Δ_norm n ω) ^ 2 * Z2X2Avg n ω
    have hmajΩ_inm : TendstoInMeasure P majΩ atTop (fun _ => 0) := by
      let comb : ℝ × (ℝ × ℝ) → ℝ := fun p => 2 * p.1 * p.2.1 + p.1 ^ 2 * p.2.2
      have hcomb_cont : Continuous comb :=
        ((continuous_const.mul continuous_fst).mul (continuous_fst.comp continuous_snd)).add
          ((continuous_fst.pow 2).mul (continuous_snd.comp continuous_snd))
      have hm := tendstoInMeasure_comp_continuousAt_const (h := comb) hcomb_cont.continuousAt
        (tendstoInMeasure_prodMk_const hΔ_inm (tendstoInMeasure_prodMk_const hZ2Xe_wlln hZ2X2_wlln))
      have h0 : comb (0, (∫ ω, ‖Z 0 ω‖ ^ 2 * ‖X 0 ω‖ * |structError Y₁ X β 0 ω| ∂P,
          ∫ ω, ‖Z 0 ω‖ ^ 2 * ‖X 0 ω‖ ^ 2 ∂P)) = 0 := by simp [comb]
      rw [h0] at hm
      exact hm.congr (fun _ => Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)
    rw [Ch07.tendstoInMeasure_matrix_iff_entry]
    intro a b
    let Ω_true : ℕ → Ω → ℝ := fun n ω =>
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Z i ω a * Z i ω b * (structError Y₁ X β i ω) ^ 2
    have hΩ_wlln : TendstoInMeasure P Ω_true atTop
        (fun _ => scoreCov2SLS P (Y₁ 0) (X 0) (Z 0) β a b) := by
      have hm : Measurable (fun t : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin ℓ) =>
          t.2.2 a * t.2.2 b * (t.1 - ⟪t.2.1, β⟫) ^ 2) :=
        ((((PiLp.continuous_apply 2 _ a).comp (continuous_snd.comp continuous_snd)).mul
          ((PiLp.continuous_apply 2 _ b).comp (continuous_snd.comp continuous_snd))).mul
          ((continuous_fst.sub ((continuous_inner_const β).comp (continuous_fst.comp continuous_snd))).pow 2)).measurable
      have hw := wlln_from_iid_triple h.indep h.ident hm (hentry a b)
      exact hw.congr (fun _ => Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)
    have hrem_inm : TendstoInMeasure P (fun n ω => omegaHat2SLS Y₁ X Z n ω a b - Ω_true n ω)
        atTop (fun _ => 0) := by
      rw [tendstoInMeasure_iff_norm]
      intro ε hε
      have hb := (tendstoInMeasure_iff_norm.mp hmajΩ_inm) ε hε
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
        (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
      have hle : |omegaHat2SLS Y₁ X Z n ω a b - Ω_true n ω| ≤ majΩ n ω := by
        simp only [omegaHat2SLS, Ω_true, majΩ, Z2XeAvg, Z2X2Avg, Δ_norm,
          Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul]
        rw [← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)),
          ← Finset.sum_sub_distrib]
        have hstep1 : |∑ i ∈ Finset.range n,
            ((twoSLSResidual Y₁ X Z n i ω) ^ 2 * (Z i ω a * Z i ω b) -
              Z i ω a * Z i ω b * (structError Y₁ X β i ω) ^ 2)| ≤
            ∑ i ∈ Finset.range n,
              (2 * ‖twoSLSEstimator Y₁ X Z n ω - β‖ *
                  (‖Z i ω‖ ^ 2 * ‖X i ω‖ * |structError Y₁ X β i ω|) +
                ‖twoSLSEstimator Y₁ X Z n ω - β‖ ^ 2 * (‖Z i ω‖ ^ 2 * ‖X i ω‖ ^ 2)) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          have hZ_ab : |Z i ω a * Z i ω b| ≤ ‖Z i ω‖ ^ 2 := by
            rw [abs_mul, sq]
            exact mul_le_mul (PiLp.norm_apply_le (Z i ω) a) (PiLp.norm_apply_le (Z i ω) b)
              (abs_nonneg _) (norm_nonneg _)
          have hres : twoSLSResidual Y₁ X Z n i ω =
              structError Y₁ X β i ω - ⟪X i ω, twoSLSEstimator Y₁ X Z n ω - β⟫ := by
            simp only [twoSLSResidual, structError, inner_sub_right]; ring
          set ei := structError Y₁ X β i ω
          set d := ⟪X i ω, twoSLSEstimator Y₁ X Z n ω - β⟫
          have hcs : |d| ≤ ‖X i ω‖ * ‖twoSLSEstimator Y₁ X Z n ω - β‖ := abs_real_inner_le_norm _ _
          have hsq_d : d ^ 2 ≤ ‖twoSLSEstimator Y₁ X Z n ω - β‖ ^ 2 * ‖X i ω‖ ^ 2 := by
            have h1 : |d| ^ 2 ≤ (‖X i ω‖ * ‖twoSLSEstimator Y₁ X Z n ω - β‖) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg d) hcs 2
            rw [sq_abs] at h1
            linarith [show (‖X i ω‖ * ‖twoSLSEstimator Y₁ X Z n ω - β‖) ^ 2 =
              ‖twoSLSEstimator Y₁ X Z n ω - β‖ ^ 2 * ‖X i ω‖ ^ 2 by ring]
          have hfactor : (twoSLSResidual Y₁ X Z n i ω) ^ 2 * (Z i ω a * Z i ω b) -
              Z i ω a * Z i ω b * ei ^ 2 =
              (Z i ω a * Z i ω b) * (-2 * ei * d + d ^ 2) := by
            rw [hres]; ring
          rw [hfactor, abs_mul]
          have hed : |-2 * ei * d + d ^ 2| ≤
              2 * ‖twoSLSEstimator Y₁ X Z n ω - β‖ * (‖X i ω‖ * |ei|) +
                ‖twoSLSEstimator Y₁ X Z n ω - β‖ ^ 2 * ‖X i ω‖ ^ 2 := by
            have htri : |-2 * ei * d + d ^ 2| ≤ 2 * |ei| * |d| + d ^ 2 := by
              calc |-2 * ei * d + d ^ 2|
                  ≤ |-2 * ei * d| + |d ^ 2| := abs_add_le _ _
                _ = 2 * |ei| * |d| + d ^ 2 := by
                    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
                      abs_of_nonneg (sq_nonneg d)]
            have hm := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ 2 * |ei|)
            linarith [show 2 * |ei| * (‖X i ω‖ * ‖twoSLSEstimator Y₁ X Z n ω - β‖) =
              2 * ‖twoSLSEstimator Y₁ X Z n ω - β‖ * (‖X i ω‖ * |ei|) by ring]
          have hmul_le := mul_le_mul hZ_ab hed (abs_nonneg _) (sq_nonneg _)
          linarith [show ‖Z i ω‖ ^ 2 *
              (2 * ‖twoSLSEstimator Y₁ X Z n ω - β‖ * (‖X i ω‖ * |ei|) +
                ‖twoSLSEstimator Y₁ X Z n ω - β‖ ^ 2 * ‖X i ω‖ ^ 2) =
              2 * ‖twoSLSEstimator Y₁ X Z n ω - β‖ * (‖Z i ω‖ ^ 2 * ‖X i ω‖ * |ei|) +
                ‖twoSLSEstimator Y₁ X Z n ω - β‖ ^ 2 * (‖Z i ω‖ ^ 2 * ‖X i ω‖ ^ 2) by ring]
        have hstep2 : (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
            (2 * ‖twoSLSEstimator Y₁ X Z n ω - β‖ *
                (‖Z i ω‖ ^ 2 * ‖X i ω‖ * |structError Y₁ X β i ω|) +
              ‖twoSLSEstimator Y₁ X Z n ω - β‖ ^ 2 * (‖Z i ω‖ ^ 2 * ‖X i ω‖ ^ 2)) =
            2 * ‖twoSLSEstimator Y₁ X Z n ω - β‖ *
              ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
                ‖Z i ω‖ ^ 2 * ‖X i ω‖ * |structError Y₁ X β i ω|) +
            ‖twoSLSEstimator Y₁ X Z n ω - β‖ ^ 2 *
              ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ‖Z i ω‖ ^ 2 * ‖X i ω‖ ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          ring
        exact (mul_le_mul_of_nonneg_left hstep1 (inv_nonneg.mpr (Nat.cast_nonneg n))).trans
          (le_of_eq hstep2)
      have hmaj_nn : 0 ≤ majΩ n ω := (abs_nonneg _).trans hle
      simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs] at hω ⊢
      rw [abs_of_nonneg hmaj_nn]
      exact hω.trans hle
    have hsum := tendstoInMeasure_comp_continuousAt_const
      (h := fun p : ℝ × ℝ => p.1 + p.2) (continuous_fst.add continuous_snd).continuousAt
      (tendstoInMeasure_prodMk_const hΩ_wlln hrem_inm)
    rw [add_zero] at hsum
    exact hsum.congr (fun n => Eventually.of_forall fun ω => by dsimp; ring)
      (Eventually.of_forall fun _ => rfl)
  -- 3. Consistency of varHat2SLSHomo and varHat2SLS
  have hVhomo_inm : TendstoInMeasure P (varHat2SLSHomo Y₁ X Z) atTop
      (fun _ => asympVar2SLSHomo P (Y₁ 0) (X 0) (Z 0) β) := by
    let sm : ℝ × Matrix (Fin k) (Fin k) ℝ → Matrix (Fin k) (Fin k) ℝ := fun p => p.1 • p.2
    have hsm_cont : Continuous sm := continuous_pi fun i => continuous_pi fun j =>
      continuous_fst.mul ((continuous_apply j).comp ((continuous_apply i).comp continuous_snd))
    have hm := tendstoInMeasure_comp_continuousAt_const (h := sm) hsm_cont.continuousAt
      (tendstoInMeasure_prodMk_const hσ2_inm hbread_inv_inm)
    exact hm.congr (fun _ => Eventually.of_forall fun _ => rfl)
      (Eventually.of_forall fun _ => rfl)
  have hQZZ_inv_inm : TendstoInMeasure P (fun n ω => (sampleCrossMat Z Z n ω)⁻¹) atTop
      (fun _ => (popCrossMat P (Z 0) (Z 0))⁻¹) :=
    tendstoInMeasure_comp_continuousAt_const (h := Inv.inv)
      (Ch07.continuousAt_inv_of_posDef h.posDef_QZZ) hQZZ_inm
  have hmeat_inm := tendstoInMeasure_matMul_const
    (tendstoInMeasure_matMul_const
      (tendstoInMeasure_matMul_const
        (tendstoInMeasure_matMul_const hQXZ_inm hQZZ_inv_inm) hΩ_inm)
      hQZZ_inv_inm) hQZX_inm
  have hV_raw := tendstoInMeasure_matMul_const
    (tendstoInMeasure_matMul_const hbread_inv_inm hmeat_inm) hbread_inv_inm
  have hV_inm : TendstoInMeasure P (varHat2SLS Y₁ X Z) atTop
      (fun _ => asympVar2SLS P (Y₁ 0) (X 0) (Z 0) β) :=
    hV_raw.congr (fun _ => Eventually.of_forall fun _ => rfl)
      (Eventually.of_forall fun _ => rfl)
  exact ⟨hσ2_inm, hΩ_inm, hVhomo_inm, hV_inm⟩

/-! ### Result 12.18 (Invalidity of Second-Stage OLS Residuals and Standard Errors) -/

/-- ECON Result (12.18 invalidity of second-stage OLS residuals and standard errors in 2SLS).
Let `v̂_i = secondStageOLSResidual Y₁ X Z n i ω` be the naive second-stage OLS residual from
regressing `Y_{1,i}` on `X̂_i = Γ̂' Z_i` (`Γ̂ = Q̂_{ZZ}⁻¹ Q̂_{ZX}`), and let
`û_i = X_i - X̂_i` be the first-stage reduced-form residual. Then:
1. Sample algebraic discrepancy: for all `n, i, ω`,
   `v̂_i = twoSLSResidual Y₁ X Z n i ω + ⟪û_i, twoSLSEstimator Y₁ X Z n ω⟫`.
2. Asymptotic inconsistency under `Assumption12_1 P Y₁ X Z β`: letting
   `Γ_bar = (popCrossMat P (Z 0) (Z 0))⁻¹ * popCrossMat P (Z 0) (X 0)` and
   `u₀ ω = X 0 ω - WithLp.toLp 2 (Γ_barᵀ *ᵥ (Z 0 ω).ofLp)`, the naive second-stage variance
   estimator `sigmaHatSqSecondStage Y₁ X Z` converges in probability to
   `∫ ω, (structError Y₁ X β 0 ω + ⟪u₀ ω, β⟫) ^ 2 ∂P`, which equals
   `popStructErrorVar P (Y₁ 0) (X 0) β + 2 * (∫ ω, structError Y₁ X β 0 ω * ⟪u₀ ω, β⟫ ∂P) + ∫ ω, ⟪u₀ ω, β⟫ ^ 2 ∂P`. -/
theorem result_12_18_invalidity_second_stage_ols
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k ℓ : ℕ} {Y₁ : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)} {β : EuclideanSpace ℝ (Fin k)} :
    (∀ n i ω,
      let u_hat_i : EuclideanSpace ℝ (Fin k) := X i ω -
        WithLp.toLp 2 ((((sampleCrossMat Z Z n ω)⁻¹ * sampleCrossMat Z X n ω)ᵀ) *ᵥ (Z i ω).ofLp)
      secondStageOLSResidual Y₁ X Z n i ω =
        twoSLSResidual Y₁ X Z n i ω + ⟪u_hat_i, twoSLSEstimator Y₁ X Z n ω⟫) ∧
    (Assumption12_1 P Y₁ X Z β →
      let Γ_bar := (popCrossMat P (Z 0) (Z 0))⁻¹ * popCrossMat P (Z 0) (X 0)
      let u₀ : Ω → EuclideanSpace ℝ (Fin k) := fun ω =>
        X 0 ω - WithLp.toLp 2 (Γ_barᵀ *ᵥ (Z 0 ω).ofLp)
      let σ2_v : ℝ := ∫ ω, (structError Y₁ X β 0 ω + ⟪u₀ ω, β⟫) ^ 2 ∂P
      TendstoInMeasure P (sigmaHatSqSecondStage Y₁ X Z) atTop (fun _ => σ2_v) ∧
        σ2_v = popStructErrorVar P (Y₁ 0) (X 0) β +
          2 * (∫ ω, structError Y₁ X β 0 ω * ⟪u₀ ω, β⟫ ∂P) +
          ∫ ω, ⟪u₀ ω, β⟫ ^ 2 ∂P) := by
  refine ⟨fun n i ω => ?_, fun h => ?_⟩
  · dsimp only [secondStageOLSResidual, twoSLSResidual]
    rw [inner_sub_left]
    ring
  · intro Γ_bar u₀ σ2_v
    obtain ⟨_, hQZZ_inm, _, hQZX_inm, _, _, _, h2sls_inm, _⟩ := theorem_12_1 h
    -- Express v̂_i = u₁_i - ⟪Z_i, δ_n⟫ where u₁_i = Y₁_i - ⟪Z_i, Γ_bar *ᵥ β⟫ = e_i + ⟪u_i, β⟫
    -- and δ_n = Γ̂ *ᵥ β̂ - Γ_bar *ᵥ β →p 0
    set lam : EuclideanSpace ℝ (Fin ℓ) := WithLp.toLp 2 (Γ_bar *ᵥ β.ofLp)
    let u₁ : ℕ → Ω → ℝ := fun i ω => Y₁ i ω - ⟪Z i ω, lam⟫
    have hu₁_0_eq : ∀ ω, u₁ 0 ω = structError Y₁ X β 0 ω + ⟪u₀ ω, β⟫ := by
      intro ω
      dsimp only [u₁, structError, u₀, lam]
      rw [inner_sub_left]
      have hadj : ⟪WithLp.toLp 2 (Γ_barᵀ *ᵥ (Z 0 ω).ofLp), β⟫ =
          ⟪Z 0 ω, WithLp.toLp 2 (Γ_bar *ᵥ β.ofLp)⟫ := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct,
          Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [hadj]
      ring
    have he_L2 : MemLp (structError Y₁ X β 0) 2 P := memLp_structError h.memLp_Y₁ h.memLp_X
    have huβ_L2 : MemLp (fun ω => ⟪u₀ ω, β⟫) 2 P := by
      have heq : (fun ω => ⟪u₀ ω, β⟫) =
          fun ω => ⟪X 0 ω, β⟫ - ∑ c : Fin ℓ, (Γ_bar *ᵥ β.ofLp) c * Z 0 ω c := by
        ext ω
        dsimp only [u₀]
        rw [inner_sub_left]
        congr 1
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct,
          Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [heq]
      have hXβ : MemLp (fun ω => ⟪X 0 ω, β⟫) 2 P := by
        have hx : (fun ω => ⟪X 0 ω, β⟫) = fun ω => ∑ b : Fin k, β b * X 0 ω b := by
          ext ω; simp [PiLp.inner_apply]
        rw [hx]
        exact memLp_finsetSum Finset.univ fun b _ => (h.memLp_X.eval_piLp b).const_mul _
      exact hXβ.sub (memLp_finsetSum Finset.univ fun c _ => (h.memLp_Z.eval_piLp c).const_mul _)
    have hu₁_L2 : MemLp (u₁ 0) 2 P := memLp_structError h.memLp_Y₁ h.memLp_Z
    -- Expand σ2_v = E[e²] + 2 E[e ⟪u₀, β⟫] + E[⟪u₀, β⟫²]
    have hσ2v_expand : σ2_v = popStructErrorVar P (Y₁ 0) (X 0) β +
        2 * (∫ ω, structError Y₁ X β 0 ω * ⟪u₀ ω, β⟫ ∂P) + ∫ ω, ⟪u₀ ω, β⟫ ^ 2 ∂P := by
      dsimp only [σ2_v, popStructErrorVar]
      have h1 : Integrable (fun ω => (structError Y₁ X β 0 ω) ^ 2) P := he_L2.integrable_sq
      have h2 : Integrable (fun ω => 2 * (structError Y₁ X β 0 ω * ⟪u₀ ω, β⟫)) P :=
        (he_L2.integrable_mul huβ_L2).const_mul 2
      have h12 : Integrable (fun ω => (structError Y₁ X β 0 ω) ^ 2 +
          2 * (structError Y₁ X β 0 ω * ⟪u₀ ω, β⟫)) P := h1.add h2
      have h3 : Integrable (fun ω => ⟪u₀ ω, β⟫ ^ 2) P := huβ_L2.integrable_sq
      have hpt : ∀ ω, (structError Y₁ X β 0 ω + ⟪u₀ ω, β⟫) ^ 2 =
          ((structError Y₁ X β 0 ω) ^ 2 +
            2 * (structError Y₁ X β 0 ω * ⟪u₀ ω, β⟫)) + ⟪u₀ ω, β⟫ ^ 2 := fun ω => by ring
      simp_rw [hpt]
      rw [integral_add h12 h3, integral_add h1 h2, integral_const_mul]
      rfl
    -- Show lam_hat := Γ̂ *ᵥ β̂ →p lam
    have hQZZ_inv_inm : TendstoInMeasure P (fun n ω => (sampleCrossMat Z Z n ω)⁻¹) atTop
        (fun _ => (popCrossMat P (Z 0) (Z 0))⁻¹) :=
      tendstoInMeasure_comp_continuousAt_const (h := Inv.inv)
        (Ch07.continuousAt_inv_of_posDef h.posDef_QZZ) hQZZ_inm
    have hΓhat_inm : TendstoInMeasure P
        (fun n ω => (sampleCrossMat Z Z n ω)⁻¹ * sampleCrossMat Z X n ω) atTop
        (fun _ => Γ_bar) :=
      tendstoInMeasure_matMul_const hQZZ_inv_inm hQZX_inm
    let lam_hat : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ) := fun n ω =>
      WithLp.toLp 2 (((sampleCrossMat Z Z n ω)⁻¹ * sampleCrossMat Z X n ω) *ᵥ
        (twoSLSEstimator Y₁ X Z n ω).ofLp)
    have hlam_inm : TendstoInMeasure P lam_hat atTop (fun _ => lam) :=
      tendstoInMeasure_matVec_const hΓhat_inm h2sls_inm
    let δ_norm : ℕ → Ω → ℝ := fun n ω => ‖lam_hat n ω - lam‖
    have hδ_inm : TendstoInMeasure P δ_norm atTop (fun _ => 0) := by
      have hm := tendstoInMeasure_comp_continuousAt_const
        (h := fun v : EuclideanSpace ℝ (Fin ℓ) => ‖v - lam‖)
        (continuous_id.sub continuous_const).norm.continuousAt hlam_inm
      simpa [δ_norm] using hm
    -- WLLNs for u₁², ‖Z‖ |u₁|, and ‖Z‖² (under Assumption 12.1 second moments!)
    let u₁SqAvg : ℕ → Ω → ℝ := fun n ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (u₁ i ω) ^ 2
    have hu₁Sq_wlln : TendstoInMeasure P u₁SqAvg atTop (fun _ => σ2_v) := by
      have hm : Measurable (fun t : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin ℓ) =>
          (t.1 - ⟪t.2.2, lam⟫) ^ 2) :=
        ((continuous_fst.sub ((continuous_inner_const lam).comp (continuous_snd.comp continuous_snd))).pow 2).measurable
      have hint : Integrable (fun ω => (Y₁ 0 ω - ⟪Z 0 ω, lam⟫) ^ 2) P :=
        hu₁_L2.integrable_sq.congr (ae_of_all P fun _ => rfl)
      have hw := wlln_from_iid_triple h.indep h.ident hm hint
      have hmean : (∫ ω, (u₁ 0 ω) ^ 2 ∂P) = σ2_v := by
        dsimp only [σ2_v]
        exact integral_congr_ae (ae_of_all P fun ω => by dsimp only; rw [hu₁_0_eq ω])
      exact hw.congr (fun _ => Eventually.of_forall fun _ => rfl)
        (Eventually.of_forall fun _ => hmean)
    let Zu₁Avg : ℕ → Ω → ℝ := fun n ω =>
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ‖Z i ω‖ * |u₁ i ω|
    have hZu₁_wlln : TendstoInMeasure P Zu₁Avg atTop
        (fun _ => ∫ ω, ‖Z 0 ω‖ * |u₁ 0 ω| ∂P) := by
      have hm : Measurable (fun t : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin ℓ) =>
          ‖t.2.2‖ * |t.1 - ⟪t.2.2, lam⟫|) :=
        (((continuous_snd.comp continuous_snd).norm).mul
          ((continuous_fst.sub ((continuous_inner_const lam).comp (continuous_snd.comp continuous_snd))).abs)).measurable
      have hint : Integrable (fun ω => ‖Z 0 ω‖ * |Y₁ 0 ω - ⟪Z 0 ω, lam⟫|) P :=
        (h.memLp_Z.norm.integrable_mul hu₁_L2.abs).congr (ae_of_all P fun _ => rfl)
      have hw := wlln_from_iid_triple h.indep h.ident hm hint
      exact hw.congr (fun _ => Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)
    let Z2Avg : ℕ → Ω → ℝ := fun n ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ‖Z i ω‖ ^ 2
    have hZ2_wlln : TendstoInMeasure P Z2Avg atTop (fun _ => ∫ ω, ‖Z 0 ω‖ ^ 2 ∂P) := by
      have hm : Measurable (fun t : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin ℓ) =>
          ‖t.2.2‖ ^ 2) :=
        (((continuous_snd.comp continuous_snd).norm).pow 2).measurable
      have hint : Integrable (fun ω => ‖Z 0 ω‖ ^ 2) P :=
        h.memLp_Z.integrable_norm_pow'.congr (ae_of_all P fun _ => rfl)
      have hw := wlln_from_iid_triple h.indep h.ident hm hint
      exact hw.congr (fun _ => Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)
    let majV : ℕ → Ω → ℝ := fun n ω => 2 * δ_norm n ω * Zu₁Avg n ω + (δ_norm n ω) ^ 2 * Z2Avg n ω
    have hmajV_inm : TendstoInMeasure P majV atTop (fun _ => 0) := by
      let comb : ℝ × (ℝ × ℝ) → ℝ := fun p => 2 * p.1 * p.2.1 + p.1 ^ 2 * p.2.2
      have hcomb_cont : Continuous comb :=
        ((continuous_const.mul continuous_fst).mul (continuous_fst.comp continuous_snd)).add
          ((continuous_fst.pow 2).mul (continuous_snd.comp continuous_snd))
      have hm := tendstoInMeasure_comp_continuousAt_const (h := comb) hcomb_cont.continuousAt
        (tendstoInMeasure_prodMk_const hδ_inm (tendstoInMeasure_prodMk_const hZu₁_wlln hZ2_wlln))
      have h0 : comb (0, (∫ ω, ‖Z 0 ω‖ * |u₁ 0 ω| ∂P, ∫ ω, ‖Z 0 ω‖ ^ 2 ∂P)) = 0 := by simp [comb]
      rw [h0] at hm
      exact hm.congr (fun _ => Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)
    have hrem_inm : TendstoInMeasure P (fun n ω => sigmaHatSqSecondStage Y₁ X Z n ω - u₁SqAvg n ω)
        atTop (fun _ => 0) := by
      rw [tendstoInMeasure_iff_norm]
      intro ε hε
      have hb := (tendstoInMeasure_iff_norm.mp hmajV_inm) ε hε
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
        (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
      have hle : |sigmaHatSqSecondStage Y₁ X Z n ω - u₁SqAvg n ω| ≤ majV n ω := by
        dsimp only [sigmaHatSqSecondStage, u₁SqAvg, majV, Zu₁Avg, Z2Avg, δ_norm]
        rw [← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)),
          ← Finset.sum_sub_distrib]
        have hstep1 : |∑ i ∈ Finset.range n,
            ((secondStageOLSResidual Y₁ X Z n i ω) ^ 2 - (u₁ i ω) ^ 2)| ≤
            ∑ i ∈ Finset.range n,
              (2 * ‖lam_hat n ω - lam‖ * (‖Z i ω‖ * |u₁ i ω|) +
                ‖lam_hat n ω - lam‖ ^ 2 * ‖Z i ω‖ ^ 2) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          have hv_eq : secondStageOLSResidual Y₁ X Z n i ω =
              u₁ i ω - ⟪Z i ω, lam_hat n ω - lam⟫ := by
            dsimp only [secondStageOLSResidual, u₁, lam_hat]
            rw [inner_sub_right]
            have hadj : ⟪WithLp.toLp 2 ((((sampleCrossMat Z Z n ω)⁻¹ * sampleCrossMat Z X n ω)ᵀ) *ᵥ
                (Z i ω).ofLp), twoSLSEstimator Y₁ X Z n ω⟫ =
                ⟪Z i ω, WithLp.toLp 2 (((sampleCrossMat Z Z n ω)⁻¹ * sampleCrossMat Z X n ω) *ᵥ
                  (twoSLSEstimator Y₁ X Z n ω).ofLp)⟫ := by
              simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mulVec,
                dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
            rw [hadj]; ring
          rw [hv_eq]
          set ui := u₁ i ω
          set d := ⟪Z i ω, lam_hat n ω - lam⟫
          have hcs : |d| ≤ ‖Z i ω‖ * ‖lam_hat n ω - lam‖ := abs_real_inner_le_norm _ _
          have hsq_d : d ^ 2 ≤ ‖lam_hat n ω - lam‖ ^ 2 * ‖Z i ω‖ ^ 2 := by
            have h1 : |d| ^ 2 ≤ (‖Z i ω‖ * ‖lam_hat n ω - lam‖) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg d) hcs 2
            rw [sq_abs] at h1
            linarith [show (‖Z i ω‖ * ‖lam_hat n ω - lam‖) ^ 2 =
              ‖lam_hat n ω - lam‖ ^ 2 * ‖Z i ω‖ ^ 2 by ring]
          have hid_sq : (ui - d) ^ 2 - ui ^ 2 = -2 * ui * d + d ^ 2 := by ring
          rw [hid_sq]
          have htri : |-2 * ui * d + d ^ 2| ≤ 2 * |ui| * |d| + d ^ 2 := by
            calc |-2 * ui * d + d ^ 2|
                ≤ |-2 * ui * d| + |d ^ 2| := abs_add_le _ _
              _ = 2 * |ui| * |d| + d ^ 2 := by
                  rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
                    abs_of_nonneg (sq_nonneg d)]
          have hm := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ 2 * |ui|)
          linarith [show 2 * |ui| * (‖Z i ω‖ * ‖lam_hat n ω - lam‖) =
            2 * ‖lam_hat n ω - lam‖ * (‖Z i ω‖ * |ui|) by ring]
        have hstep2 : (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
            (2 * ‖lam_hat n ω - lam‖ * (‖Z i ω‖ * |u₁ i ω|) +
              ‖lam_hat n ω - lam‖ ^ 2 * ‖Z i ω‖ ^ 2) =
            2 * ‖lam_hat n ω - lam‖ * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ‖Z i ω‖ * |u₁ i ω|) +
              ‖lam_hat n ω - lam‖ ^ 2 * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ‖Z i ω‖ ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
        exact (mul_le_mul_of_nonneg_left hstep1 (inv_nonneg.mpr (Nat.cast_nonneg n))).trans
          (le_of_eq hstep2)
      have hmaj_nn : 0 ≤ majV n ω := (abs_nonneg _).trans hle
      simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs] at hω ⊢
      rw [abs_of_nonneg hmaj_nn]
      exact hω.trans hle
    have hsum := tendstoInMeasure_comp_continuousAt_const
      (h := fun p : ℝ × ℝ => p.1 + p.2) (continuous_fst.add continuous_snd).continuousAt
      (tendstoInMeasure_prodMk_const hu₁Sq_wlln hrem_inm)
    rw [add_zero] at hsum
    refine ⟨hsum.congr (fun n => Eventually.of_forall fun ω => by dsimp; ring)
      (Eventually.of_forall fun _ => rfl), hσ2v_expand⟩

/-! ### Result 12.19 (Asymptotic Equivalence of LIML and 2SLS) -/

private lemma isLittleOpF_one_iff_tendstoInMeasure_zero {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [NormedAddCommGroup E] {f : ℕ → Ω → E} :
    IsLittleOpF (fun _ : ℕ => P) f atTop 1 ↔
      TendstoInMeasure P f atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_norm]
  constructor
  · intro h ε hε
    have h2 := h (ε / 2) (half_pos hε)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
      (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
    simp only [Set.mem_ofPred_eq, Pi.one_apply, abs_one, mul_one, sub_zero] at hω ⊢
    linarith
  · intro h ε hε
    have h1 := h ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
      (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
    simp only [Set.mem_ofPred_eq, Pi.one_apply, abs_one, mul_one, sub_zero] at hω ⊢
    exact hω.le

private lemma boundedInProbability_of_tendstoInMeasure_const {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [NormedAddCommGroup E] {f : ℕ → Ω → E} {c : E}
    (hf : TendstoInMeasure P f atTop (fun _ => c)) :
    BoundedInProbability (fun _ : ℕ => P) f atTop 1 := by
  have hdiff : TendstoInMeasure P (fun n ω => f n ω - c) atTop (fun _ => 0) := by
    rw [tendstoInMeasure_iff_norm] at hf ⊢
    intro ε hε
    simpa [sub_zero] using hf ε hε
  have hop : IsLittleOpF (fun _ : ℕ => P) (fun n ω => f n ω - c) atTop 1 :=
    isLittleOpF_one_iff_tendstoInMeasure_zero.mpr hdiff
  have hc_op : BoundedInProbability (fun _ : ℕ => P) (fun (_ : ℕ) (_ : Ω) => c) atTop 1 := by
    intro ε _
    refine ⟨‖c‖, norm_nonneg c, ?_⟩
    have hempty : ∀ n : ℕ, {ω : Ω | ‖c‖ * |(1 : ℕ → ℝ) n| < ‖c‖} = ∅ := by
      intro n; ext ω; simp
    simp_rw [hempty, measure_empty]
    simp
  have hsum := hop.add_boundedInProbability hc_op
  intro ε hε
  obtain ⟨M, hM0, hM⟩ := hsum ε hε
  refine ⟨M, hM0, ?_⟩
  have heq : (fun n => P {ω | M * |(1 : ℕ → ℝ) n| < ‖(f n ω - c) + c‖}) =
      fun n => P {ω | M * |(1 : ℕ → ℝ) n| < ‖f n ω‖} := by
    ext n; congr 1; ext ω; simp
  rwa [← heq]

private lemma kClassEstimator_equiv_twoSLS {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {k ℓ : ℕ} {Y₁ : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)} {β : EuclideanSpace ℝ (Fin k)}
    (h : Assumption12_2 P Y₁ X Z β)
    {κ : ℕ → Ω → ℝ}
    (hκ : TendstoInMeasure P (fun (n : ℕ) ω => Real.sqrt (n : ℝ) * (κ n ω - 1)) atTop (fun _ => 0)) :
    TendstoInMeasure P
      (fun (n : ℕ) ω => Real.sqrt (n : ℝ) •
        (kClassEstimator κ Y₁ X Z n ω - twoSLSEstimator Y₁ X Z n ω))
      atTop (fun _ => 0) := by
  have h1 := h.toAssumption12_1
  obtain ⟨hM_pd, hQZZ_inm, hQXZ_inm, hQZX_inm, _, hQZe_inm, hbread_inv_inm, _, _⟩ :=
    theorem_12_1 h1
  set QZZ := popCrossMat P (Z 0) (Z 0)
  set QXZ := popCrossMat P (X 0) (Z 0)
  set QZX := popCrossMat P (Z 0) (X 0)
  set M := QXZ * QZZ⁻¹ * QZX
  let μ_seq : ℕ → Ω → ℝ := fun n ω => κ n ω - 1
  have hμ_inm : TendstoInMeasure P μ_seq atTop (fun _ => 0) := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have hb := (tendstoInMeasure_iff_norm.mp hκ) ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine measure_mono fun ω hω => ?_
    simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs, abs_mul] at hω ⊢
    have hge1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hn)
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact hω.trans (le_mul_of_one_le_left (abs_nonneg _) hge1)
  have hQXX_inm : TendstoInMeasure P (sampleCrossMat X X) atTop
      (fun _ => popCrossMat P (X 0) (X 0)) := by
    rw [Ch07.tendstoInMeasure_matrix_iff_entry]
    intro a b
    have hm : Measurable (fun t : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin ℓ) =>
        t.2.1 a * t.2.1 b) :=
      (by fun_prop : Continuous fun t : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin ℓ) =>
        t.2.1 a * t.2.1 b).measurable
    have hint : Integrable (fun ω => X 0 ω a * X 0 ω b) P :=
      (h1.memLp_X.eval_piLp a).integrable_mul (h1.memLp_X.eval_piLp b)
    exact (wlln_from_iid_triple h.indep h.ident hm hint).congr
      (fun n => Eventually.of_forall fun ω => by simp [sampleCrossMat, Matrix.sum_apply])
      (Eventually.of_forall fun _ => rfl)
  have he_L2 : MemLp (structError Y₁ X β 0) 2 P := memLp_structError h1.memLp_Y₁ h1.memLp_X
  have hQXe_inm : TendstoInMeasure P (Ch07.sampleCross X (structError Y₁ X β)) atTop
      (fun _ => Ch07.popCross P (X 0) (structError Y₁ X β 0)) := by
    rw [tendstoInMeasure_euclideanSpace_iff_coord]
    intro a
    have hm : Measurable (fun t : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin ℓ) =>
        t.2.1 a * (t.1 - ⟪t.2.1, β⟫)) :=
      (((PiLp.continuous_apply 2 _ a).comp (continuous_fst.comp continuous_snd)).mul
        (continuous_fst.sub ((continuous_inner_const β).comp (continuous_fst.comp continuous_snd)))).measurable
    have hint : Integrable (fun ω => X 0 ω a * (Y₁ 0 ω - ⟪X 0 ω, β⟫)) P :=
      ((h1.memLp_X.eval_piLp a).integrable_mul he_L2).congr (ae_of_all P fun _ => rfl)
    exact (wlln_from_iid_triple h.indep h.ident hm hint).congr
      (fun n => Eventually.of_forall fun ω => by
        have hsc := euclideanSpace_sum_apply (Finset.range n)
          (fun i => structError Y₁ X β i ω • X i ω) a
        dsimp only [Ch07.sampleCross]
        rw [PiLp.smul_apply, hsc]
        simp only [structError, PiLp.smul_apply, smul_eq_mul]
        congr 1; exact Finset.sum_congr rfl fun i _ => mul_comm _ _)
      (Eventually.of_forall fun _ => rfl)
  have hQZZ_inv_inm : TendstoInMeasure P (fun n ω => (sampleCrossMat Z Z n ω)⁻¹) atTop
      (fun _ => QZZ⁻¹) :=
    tendstoInMeasure_comp_continuousAt_const (h := Inv.inv)
      (Ch07.continuousAt_inv_of_posDef h.posDef_QZZ) hQZZ_inm
  let Mhat : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ := fun n ω =>
    sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹ * sampleCrossMat Z X n ω
  have hMhat_inm : TendstoInMeasure P Mhat atTop (fun _ => M) :=
    tendstoInMeasure_matMul_const (tendstoInMeasure_matMul_const hQXZ_inm hQZZ_inv_inm) hQZX_inm
  let Hhat : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ := fun n ω => sampleCrossMat X X n ω - Mhat n ω
  have hHhat_inm : TendstoInMeasure P Hhat atTop (fun _ => popCrossMat P (X 0) (X 0) - M) := by
    rw [Ch07.tendstoInMeasure_matrix_iff_entry]
    intro a b
    have h1_ab := (Ch07.tendstoInMeasure_matrix_iff_entry.mp hQXX_inm) a b
    have h2_ab := (Ch07.tendstoInMeasure_matrix_iff_entry.mp hMhat_inm) a b
    have hm := tendstoInMeasure_comp_continuousAt_const (h := fun p : ℝ × ℝ => p.1 - p.2)
      (continuous_fst.sub continuous_snd).continuousAt (tendstoInMeasure_prodMk_const h1_ab h2_ab)
    exact hm.congr (fun _ => Eventually.of_forall fun _ => rfl)
      (Eventually.of_forall fun _ => rfl)
  let Khat : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ := fun n ω => Mhat n ω - μ_seq n ω • Hhat n ω
  have hKhat_inm : TendstoInMeasure P Khat atTop (fun _ => M) := by
    rw [Ch07.tendstoInMeasure_matrix_iff_entry]
    intro a b
    have h1_ab := (Ch07.tendstoInMeasure_matrix_iff_entry.mp hMhat_inm) a b
    have h2_ab := (Ch07.tendstoInMeasure_matrix_iff_entry.mp hHhat_inm) a b
    let fn : ℝ × (ℝ × ℝ) → ℝ := fun p => p.1 - p.2.1 * p.2.2
    have hfn_cont : Continuous fn :=
      continuous_fst.sub ((continuous_fst.comp continuous_snd).mul (continuous_snd.comp continuous_snd))
    have hm := tendstoInMeasure_comp_continuousAt_const (h := fn) hfn_cont.continuousAt
      (tendstoInMeasure_prodMk_const h1_ab (tendstoInMeasure_prodMk_const hμ_inm h2_ab))
    have h0 : fn (M a b, (0, (popCrossMat P (X 0) (X 0) - M) a b)) = M a b := by simp [fn]
    rw [h0] at hm
    exact hm.congr (fun _ => Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)
  have hKinv_inm : TendstoInMeasure P (fun n ω => (Khat n ω)⁻¹) atTop (fun _ => M⁻¹) :=
    tendstoInMeasure_comp_continuousAt_const (h := Inv.inv)
      (Ch07.continuousAt_inv_of_posDef hM_pd) hKhat_inm
  -- Score term S_Ze = O_p(1) via Score CLT + tightness
  let P_sc : Measure (EuclideanSpace ℝ (Fin ℓ)) :=
    multivariateGaussian 0 (scoreCov2SLS P (Y₁ 0) (X 0) (Z 0) β)
  have hW_law : HasLaw (id : EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin ℓ)) P_sc P_sc :=
    ⟨aemeasurable_id, Measure.map_id⟩
  let S_Ze : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ) :=
    fun n ω => (Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, structError Y₁ X β i ω • Z i ω
  have hSZe_clt := score_clt_2sls h hW_law
  have hSZe_op : BoundedInProbability (fun _ : ℕ => P) S_Ze atTop 1 :=
    tendstoInDistribution_boundedInProbability hSZe_clt
  let T_score : ℕ → Ω → EuclideanSpace ℝ (Fin k) := fun n ω =>
    WithLp.toLp 2 (((sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹)) *ᵥ (S_Ze n ω).ofLp)
  -- Each coordinate of T_score is O_p(1)
  have hT_coord_op : ∀ b : Fin k,
      BoundedInProbability (fun _ : ℕ => P) (fun n ω => T_score n ω b) atTop 1 := by
    intro b
    have hmat_inm := tendstoInMeasure_matMul_const hQXZ_inm hQZZ_inv_inm
    have hsum_op : ∀ s : Finset (Fin ℓ),
        BoundedInProbability (fun _ : ℕ => P)
          (fun n ω => ∑ c ∈ s,
            (sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹) b c * S_Ze n ω c)
          atTop 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simpa using boundedInProbability_of_tendstoInMeasure_const
          (f := fun (_ : ℕ) (_ : Ω) => (0 : ℝ)) (c := 0)
          (by rw [tendstoInMeasure_iff_norm]; intro ε hε; simp [hε.not_ge])
      | @insert c s hc ih =>
        have h1_op := boundedInProbability_of_tendstoInMeasure_const
          ((Ch07.tendstoInMeasure_matrix_iff_entry.mp hmat_inm) b c)
        have h2_op : BoundedInProbability (fun _ : ℕ => P) (fun n ω => S_Ze n ω c) atTop 1 := by
          intro ε hε
          obtain ⟨B, hB0, hB⟩ := hSZe_op ε hε
          refine ⟨B, hB0, (limsup_le_limsup (Eventually.of_forall fun n =>
            measure_mono fun ω hω => ?_)).trans hB⟩
          simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at hω ⊢
          exact lt_of_lt_of_le hω (PiLp.norm_apply_le (S_Ze n ω) c)
        have hprod := (h1_op.mul h2_op).congr_rate (s := 1)
          (Eventually.of_forall fun _ => by simp)
        have hadd := hprod.add ih
        intro ε hε
        obtain ⟨B, hB0, hB⟩ := hadd ε hε
        refine ⟨B, hB0, ?_⟩
        have heq : (fun n => P {ω | B * |(1 : ℕ → ℝ) n| <
            ‖∑ x ∈ insert c s,
              (sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹) b x * S_Ze n ω x‖}) =
            fun n => P {ω | B * |(1 : ℕ → ℝ) n| <
              ‖(sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹) b c * S_Ze n ω c +
                ∑ x ∈ s, (sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹) b x *
                  S_Ze n ω x‖} := by
          ext n; congr 1; ext ω; simp only [Set.mem_ofPred_eq, Finset.sum_insert hc]
        rwa [heq]
    exact hsum_op Finset.univ
  -- Term 1: ((Khat n ω)⁻¹ - (Mhat n ω)⁻¹) *ᵥ T_score n ω →p 0
  let term1 : ℕ → Ω → EuclideanSpace ℝ (Fin k) := fun n ω =>
    WithLp.toLp 2 (((Khat n ω)⁻¹ - (Mhat n ω)⁻¹) *ᵥ (T_score n ω).ofLp)
  have hterm1_inm : TendstoInMeasure P term1 atTop (fun _ => 0) := by
    rw [tendstoInMeasure_euclideanSpace_iff_coord]
    intro a
    change TendstoInMeasure P (fun n ω => term1 n ω a) atTop (fun _ => (0 : ℝ))
    rw [← isLittleOpF_one_iff_tendstoInMeasure_zero]
    have hsum_lo : ∀ s : Finset (Fin k),
        IsLittleOpF (fun _ : ℕ => P)
          (fun n ω => ∑ b ∈ s, ((Khat n ω)⁻¹ a b - (Mhat n ω)⁻¹ a b) * T_score n ω b)
          atTop 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        rw [isLittleOpF_one_iff_tendstoInMeasure_zero, tendstoInMeasure_iff_norm]
        intro ε hε; simp [hε.not_ge]
      | @insert b s hb ih =>
        have hk_ab := (Ch07.tendstoInMeasure_matrix_iff_entry.mp hKinv_inm) a b
        have hm_ab := (Ch07.tendstoInMeasure_matrix_iff_entry.mp hbread_inv_inm) a b
        have hdiff_ab : TendstoInMeasure P (fun n ω => (Khat n ω)⁻¹ a b - (Mhat n ω)⁻¹ a b)
            atTop (fun _ => 0) := by
          have hm := tendstoInMeasure_comp_continuousAt_const (h := fun p : ℝ × ℝ => p.1 - p.2)
            (continuous_fst.sub continuous_snd).continuousAt
            (tendstoInMeasure_prodMk_const hk_ab hm_ab)
          rw [sub_self] at hm
          exact hm.congr (fun _ => Eventually.of_forall fun _ => rfl)
            (Eventually.of_forall fun _ => rfl)
        have hlo_ab := isLittleOpF_one_iff_tendstoInMeasure_zero.mpr hdiff_ab
        have hprod := (hlo_ab.mul_boundedInProbability (hT_coord_op b)).congr_rate (s := 1)
          (Eventually.of_forall fun _ => by simp)
        have hadd := hprod.add ih
        intro ε hε
        refine (hadd ε hε).congr fun n => ?_
        congr 1; ext ω; simp only [Set.mem_ofPred_eq, Finset.sum_insert hb]
    exact (hsum_lo Finset.univ).congr_rate (Eventually.of_forall fun _ => rfl)
  -- Term 2: (√n * μ_seq) • (Khat⁻¹ *ᵥ v_XMe) →p 0
  let v_XMe : ℕ → Ω → EuclideanSpace ℝ (Fin k) := fun n ω =>
    Ch07.sampleCross X (structError Y₁ X β) n ω -
      WithLp.toLp 2 (((sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹)) *ᵥ
        (Ch07.sampleCross Z (structError Y₁ X β) n ω).ofLp)
  have hv_XMe_inm : TendstoInMeasure P v_XMe atTop
      (fun _ => Ch07.popCross P (X 0) (structError Y₁ X β 0)) := by
    have h2_inm := tendstoInMeasure_matVec_const
      (tendstoInMeasure_matMul_const hQXZ_inm hQZZ_inv_inm) hQZe_inm
    have hz : WithLp.toLp 2 ((QXZ * QZZ⁻¹) *ᵥ (0 : EuclideanSpace ℝ (Fin ℓ)).ofLp) = 0 := by
      ext a; simp
    rw [hz] at h2_inm
    let subFn : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) :=
      fun p => p.1 - p.2
    have hm := tendstoInMeasure_comp_continuousAt_const (h := subFn)
      (continuous_fst.sub continuous_snd).continuousAt
      (tendstoInMeasure_prodMk_const hQXe_inm h2_inm)
    have h0 : subFn (Ch07.popCross P (X 0) (structError Y₁ X β 0), 0) =
        Ch07.popCross P (X 0) (structError Y₁ X β 0) := sub_zero _
    rw [h0] at hm
    exact hm.congr (fun _ => Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)
  let Kv_vec : ℕ → Ω → EuclideanSpace ℝ (Fin k) := fun n ω =>
    WithLp.toLp 2 ((Khat n ω)⁻¹ *ᵥ (v_XMe n ω).ofLp)
  have hKv_inm := tendstoInMeasure_matVec_const hKinv_inm hv_XMe_inm
  let term2 : ℕ → Ω → EuclideanSpace ℝ (Fin k) := fun n ω =>
    (Real.sqrt (n : ℝ) * μ_seq n ω) • Kv_vec n ω
  have hterm2_inm : TendstoInMeasure P term2 atTop (fun _ => 0) := by
    let smFn : ℝ × EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) := fun p => p.1 • p.2
    have hm := tendstoInMeasure_comp_continuousAt_const (h := smFn)
      (continuous_fst.smul continuous_snd).continuousAt
      (tendstoInMeasure_prodMk_const hκ hKv_inm)
    have h0 : smFn (0, WithLp.toLp 2 (M⁻¹ *ᵥ (Ch07.popCross P (X 0) (structError Y₁ X β 0)).ofLp)) = 0 :=
      zero_smul _ _
    rw [h0] at hm
    exact hm.congr (fun _ => Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)
  let approx_diff : ℕ → Ω → EuclideanSpace ℝ (Fin k) := fun n ω => term1 n ω - term2 n ω
  have happrox_inm : TendstoInMeasure P approx_diff atTop (fun _ => 0) := by
    have hm := tendstoInMeasure_comp_continuousAt_const
      (h := fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) => p.1 - p.2)
      (continuous_fst.sub continuous_snd).continuousAt
      (tendstoInMeasure_prodMk_const hterm1_inm hterm2_inm)
    rw [sub_self] at hm
    exact hm.congr (fun _ => Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)
  -- Show √n (kClassEstimator - twoSLSEstimator) = approx_diff on {n ≥ 1, det Q̂_ZZ > 0, det Mhat > 0, det Khat > 0}
  have hdet_ZZ := tendstoInMeasure_comp_continuousAt_const (h := Matrix.det)
    continuous_id.matrix_det.continuousAt hQZZ_inm
  have hdet_M := tendstoInMeasure_comp_continuousAt_const (h := Matrix.det)
    continuous_id.matrix_det.continuousAt hMhat_inm
  have hdet_K := tendstoInMeasure_comp_continuousAt_const (h := Matrix.det)
    continuous_id.matrix_det.continuousAt hKhat_inm
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hb1 := (tendstoInMeasure_iff_norm.mp hdet_ZZ) (QZZ.det / 2) (half_pos h.posDef_QZZ.det_pos)
  have hb2 := (tendstoInMeasure_iff_norm.mp hdet_M) (M.det / 2) (half_pos hM_pd.det_pos)
  have hb3 := (tendstoInMeasure_iff_norm.mp hdet_K) (M.det / 2) (half_pos hM_pd.det_pos)
  have hb4 := (tendstoInMeasure_iff_norm.mp happrox_inm) ε hε
  have hsum_t : Tendsto (fun n =>
      P {ω | QZZ.det / 2 ≤ ‖(sampleCrossMat Z Z n ω).det - QZZ.det‖} +
      P {ω | M.det / 2 ≤ ‖(Mhat n ω).det - M.det‖} +
      P {ω | M.det / 2 ≤ ‖(Khat n ω).det - M.det‖} +
      P {ω | ε ≤ ‖approx_diff n ω - 0‖}) atTop (𝓝 0) := by
    simpa using ((hb1.add hb2).add hb3).add hb4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_t
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : 0 < n := hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hsub : {ω | ε ≤ ‖Real.sqrt (n : ℝ) •
      (kClassEstimator κ Y₁ X Z n ω - twoSLSEstimator Y₁ X Z n ω) - 0‖} ⊆
      ((({ω | QZZ.det / 2 ≤ ‖(sampleCrossMat Z Z n ω).det - QZZ.det‖} ∪
        {ω | M.det / 2 ≤ ‖(Mhat n ω).det - M.det‖}) ∪
        {ω | M.det / 2 ≤ ‖(Khat n ω).det - M.det‖}) ∪
        {ω | ε ≤ ‖approx_diff n ω - 0‖}) := by
    intro ω hω
    by_contra hnot
    rw [Set.mem_union, Set.mem_union, Set.mem_union, not_or, not_or, not_or] at hnot
    rcases hnot with ⟨⟨⟨hzz_lt, hm_lt⟩, hk_lt⟩, hap_lt⟩
    have hzz_close : |(sampleCrossMat Z Z n ω).det - QZZ.det| < QZZ.det / 2 := by
      simpa [Real.norm_eq_abs] using not_le.mp hzz_lt
    have hm_close : |(Mhat n ω).det - M.det| < M.det / 2 := by
      simpa [Real.norm_eq_abs] using not_le.mp hm_lt
    have hk_close : |(Khat n ω).det - M.det| < M.det / 2 := by
      simpa [Real.norm_eq_abs] using not_le.mp hk_lt
    have hzz_u : IsUnit (sampleCrossMat Z Z n ω).det :=
      Ne.isUnit (by linarith [(abs_lt.mp hzz_close).1, h.posDef_QZZ.det_pos])
    have hm_u : IsUnit (Mhat n ω).det :=
      Ne.isUnit (by linarith [(abs_lt.mp hm_close).1, hM_pd.det_pos])
    have hk_u : IsUnit (Khat n ω).det :=
      Ne.isUnit (by linarith [(abs_lt.mp hk_close).1, hM_pd.det_pos])
    -- Exact sample matrix identities on {n ≥ 1, det Q̂_ZZ ≠ 0, det Mhat ≠ 0, det Khat ≠ 0}
    set X_n : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun i a => X i.1 ω a
    set Z_n : Matrix (Fin n) (Fin ℓ) ℝ := Matrix.of fun i b => Z i.1 ω b
    set Y_n : Fin n → ℝ := fun i => Y₁ i.1 ω
    set e_n : Fin n → ℝ := fun i => structError Y₁ X β i.1 ω
    have hYn_eq : Y_n = X_n *ᵥ β.ofLp + e_n := by
      ext i
      simp only [Y_n, X_n, e_n, structError, Pi.add_apply, Matrix.mulVec, dotProduct,
        Matrix.of_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      have hs : ∑ a : Fin k, X i.1 ω a * β a = ∑ a : Fin k, β a * X i.1 ω a :=
        Finset.sum_congr rfl fun a _ => mul_comm _ _
      rw [hs]; ring
    have hZnZn : Z_nᵀ * Z_n = (n : ℝ) • sampleCrossMat Z Z n ω := by
      ext a b
      simp only [Z_n, sampleCrossMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hn0, one_mul]
      exact (Fin.sum_univ_eq_sum_range (fun m => Z m ω a * Z m ω b) n)
    have hZnZn_inv : (Z_nᵀ * Z_n)⁻¹ = (n : ℝ)⁻¹ • (sampleCrossMat Z Z n ω)⁻¹ := by
      rw [hZnZn, Ch07.matrix_smul_inv hn0]
    have hXnZn : X_nᵀ * Z_n = (n : ℝ) • sampleCrossMat X Z n ω := by
      ext a b
      simp only [X_n, Z_n, sampleCrossMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hn0, one_mul]
      exact (Fin.sum_univ_eq_sum_range (fun m => X m ω a * Z m ω b) n)
    have hZnXn : Z_nᵀ * X_n = (n : ℝ) • sampleCrossMat Z X n ω := by
      ext a b
      simp only [X_n, Z_n, sampleCrossMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hn0, one_mul]
      exact (Fin.sum_univ_eq_sum_range (fun m => Z m ω a * X m ω b) n)
    have hXnXn : X_nᵀ * X_n = (n : ℝ) • sampleCrossMat X X n ω := by
      ext a b
      simp only [X_n, sampleCrossMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hn0, one_mul]
      exact (Fin.sum_univ_eq_sum_range (fun m => X m ω a * X m ω b) n)
    have hXPX : X_nᵀ * (Z_n * (Z_nᵀ * Z_n)⁻¹ * Z_nᵀ) * X_n = (n : ℝ) • Mhat n ω := by
      ext a b
      simp only [Mhat, hZnZn_inv, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
      have h1 : X_nᵀ * (Z_n * ((n : ℝ)⁻¹ • (sampleCrossMat Z Z n ω)⁻¹) * Z_nᵀ) * X_n =
          (X_nᵀ * Z_n) * ((n : ℝ)⁻¹ • (sampleCrossMat Z Z n ω)⁻¹) * (Z_nᵀ * X_n) := by
        simp only [Matrix.mul_assoc]
      have h2 := congrFun (congrFun h1 a) b
      rw [hXnZn, hZnXn] at h2
      simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at h2 ⊢
      rw [h2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hs : (∑ d : Fin ℓ, ((n : ℝ) * sampleCrossMat X Z n ω a d) *
          ((n : ℝ)⁻¹ * (sampleCrossMat Z Z n ω)⁻¹ d c)) =
          ∑ d : Fin ℓ, sampleCrossMat X Z n ω a d * (sampleCrossMat Z Z n ω)⁻¹ d c := by
        refine Finset.sum_congr rfl fun d _ => ?_
        field_simp [hn0]
      rw [hs]; ring
    have h1_kap_MZ : (1 : Matrix (Fin n) (Fin n) ℝ) - (κ n ω) • (1 - Z_n * (Z_nᵀ * Z_n)⁻¹ * Z_nᵀ) =
        (Z_n * (Z_nᵀ * Z_n)⁻¹ * Z_nᵀ) - (μ_seq n ω) • (1 - Z_n * (Z_nᵀ * Z_n)⁻¹ * Z_nᵀ) := by
      dsimp only [μ_seq]
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hK_mat_eq : X_nᵀ * (1 - (κ n ω) • (1 - Z_n * (Z_nᵀ * Z_n)⁻¹ * Z_nᵀ)) * X_n =
        (n : ℝ) • Khat n ω := by
      rw [h1_kap_MZ, Matrix.mul_sub, Matrix.sub_mul, hXPX, Matrix.mul_smul, Matrix.smul_mul]
      have hXMX : X_nᵀ * (1 - Z_n * (Z_nᵀ * Z_n)⁻¹ * Z_nᵀ) * X_n = (n : ℝ) • Hhat n ω := by
        rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hXnXn, hXPX, ← smul_sub]
      rw [hXMX, smul_comm (μ_seq n ω) (n : ℝ), ← smul_sub]
    have hK_mat_det : IsUnit (X_nᵀ * (1 - (κ n ω) • (1 - Z_n * (Z_nᵀ * Z_n)⁻¹ * Z_nᵀ)) * X_n).det := by
      rw [hK_mat_eq, Matrix.det_smul]
      exact IsUnit.mul (isUnit_iff_ne_zero.mpr (pow_ne_zero _ hn0)) hk_u
    have hZne_eq : Z_nᵀ *ᵥ e_n = (n : ℝ) • (Ch07.sampleCross Z (structError Y₁ X β) n ω).ofLp := by
      ext c
      have hsc := euclideanSpace_sum_apply (Finset.range n)
        (fun i => structError Y₁ X β i ω • Z i ω) c
      simp only [Z_n, e_n, Ch07.sampleCross, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Matrix.of_apply, Pi.smul_apply, PiLp.smul_apply, hsc, smul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ hn0, one_mul]
      exact (Fin.sum_univ_eq_sum_range (fun m => Z m ω c * structError Y₁ X β m ω) n).trans
        (Finset.sum_congr rfl fun m _ => mul_comm _ _)
    have hXne_eq : X_nᵀ *ᵥ e_n = (n : ℝ) • (Ch07.sampleCross X (structError Y₁ X β) n ω).ofLp := by
      ext a
      have hsc := euclideanSpace_sum_apply (Finset.range n)
        (fun i => structError Y₁ X β i ω • X i ω) a
      simp only [X_n, e_n, Ch07.sampleCross, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Matrix.of_apply, Pi.smul_apply, PiLp.smul_apply, hsc, smul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ hn0, one_mul]
      exact (Fin.sum_univ_eq_sum_range (fun m => X m ω a * structError Y₁ X β m ω) n).trans
        (Finset.sum_congr rfl fun m _ => mul_comm _ _)
    have hXPe_eq : (X_nᵀ * (Z_n * (Z_nᵀ * Z_n)⁻¹ * Z_nᵀ)) *ᵥ e_n =
        Real.sqrt (n : ℝ) • (T_score n ω).ofLp := by
      have ha : (X_nᵀ * (Z_n * (Z_nᵀ * Z_n)⁻¹ * Z_nᵀ)) *ᵥ e_n =
          ((X_nᵀ * Z_n) * (Z_nᵀ * Z_n)⁻¹) *ᵥ (Z_nᵀ *ᵥ e_n) := by
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      have hSZe_rel : (n : ℝ) • (Ch07.sampleCross Z (structError Y₁ X β) n ω).ofLp =
          Real.sqrt (n : ℝ) • (S_Ze n ω).ofLp := by
        ext c
        have hsc := euclideanSpace_sum_apply (Finset.range n)
          (fun i => structError Y₁ X β i ω • Z i ω) c
        simp only [Ch07.sampleCross, S_Ze, Pi.smul_apply, PiLp.smul_apply, hsc, smul_eq_mul]
        have hsqn : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
          Real.mul_self_sqrt (Nat.cast_nonneg n)
        have hpos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)
        rw [← mul_assoc, mul_inv_cancel₀ hn0, ← mul_assoc, mul_inv_cancel₀ hpos.ne']
      rw [ha, hXnZn, hZnZn_inv, hZne_eq, hSZe_rel, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, mul_inv_cancel₀ hn0, one_smul, Matrix.mulVec_smul]
    have hXMe_eq : (X_nᵀ * (1 - Z_n * (Z_nᵀ * Z_n)⁻¹ * Z_nᵀ)) *ᵥ e_n =
        (n : ℝ) • (v_XMe n ω).ofLp := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mulVec, hXne_eq]
      have ha : (X_nᵀ * (Z_n * (Z_nᵀ * Z_n)⁻¹ * Z_nᵀ)) *ᵥ e_n =
          ((X_nᵀ * Z_n) * (Z_nᵀ * Z_n)⁻¹) *ᵥ (Z_nᵀ *ᵥ e_n) := by
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [ha, hXnZn, hZnZn_inv, hZne_eq, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, mul_inv_cancel₀ hn0, one_smul, Matrix.mulVec_smul, ← smul_sub]
      rfl
    -- Formula for kClassEstimator - β
    have hk_diff : (kClassEstimator κ Y₁ X Z n ω - β).ofLp =
        (n : ℝ)⁻¹ • ((Khat n ω)⁻¹ *ᵥ
          (Real.sqrt (n : ℝ) • (T_score n ω).ofLp -
            (μ_seq n ω * (n : ℝ)) • (v_XMe n ω).ofLp)) := by
      dsimp only [kClassEstimator]
      change kClassMat (κ n ω) X_n Z_n Y_n - β.ofLp = _
      unfold kClassMat
      dsimp only
      rw [hYn_eq, Matrix.mulVec_add, Matrix.mulVec_mulVec,
        Matrix.mulVec_add, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ hK_mat_det, Matrix.one_mulVec, add_sub_cancel_left,
        hK_mat_eq, Ch07.matrix_smul_inv hn0, Matrix.smul_mulVec]
      congr 2
      rw [h1_kap_MZ, Matrix.mul_sub, Matrix.sub_mulVec, hXPe_eq, Matrix.mul_smul,
        Matrix.smul_mulVec, hXMe_eq, smul_smul]
    -- Formula for twoSLSEstimator - β
    have h2_diff : (twoSLSEstimator Y₁ X Z n ω - β).ofLp =
        (Real.sqrt (n : ℝ))⁻¹ • ((Mhat n ω)⁻¹ *ᵥ (T_score n ω).ofLp) := by
      have hZY_decomp : (Ch07.sampleCross Z Y₁ n ω).ofLp =
          sampleCrossMat Z X n ω *ᵥ β.ofLp +
            (Ch07.sampleCross Z (structError Y₁ X β) n ω).ofLp := by
        ext c
        have hsc1 := euclideanSpace_sum_apply (Finset.range n) (fun i => Y₁ i ω • Z i ω) c
        have hsc2 := euclideanSpace_sum_apply (Finset.range n)
          (fun i => structError Y₁ X β i ω • Z i ω) c
        dsimp only [Ch07.sampleCross, Pi.add_apply]
        rw [PiLp.smul_apply, PiLp.smul_apply, hsc1, hsc2]
        simp only [structError, sampleCrossMat, PiLp.smul_apply, Matrix.mulVec, dotProduct,
          Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul, Finset.mul_sum,
          Finset.sum_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
        rw [Finset.sum_comm, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h2 : ∑ b : Fin k, (n : ℝ)⁻¹ * (Z i ω c * X i ω b) * β b =
            (n : ℝ)⁻¹ * ((∑ b : Fin k, β b * X i ω b) * Z i ω c) := by
          rw [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ => by ring
        rw [h2]; ring
      change (((Mhat n ω)⁻¹ * sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹) *ᵥ
        (Ch07.sampleCross Z Y₁ n ω).ofLp) - β.ofLp = _
      have hG_ZX : ((Mhat n ω)⁻¹ * sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹) *
          sampleCrossMat Z X n ω = 1 := by
        have ha : (Mhat n ω)⁻¹ * sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹ *
            sampleCrossMat Z X n ω = (Mhat n ω)⁻¹ * Mhat n ω := by
          dsimp [Mhat]; simp only [Matrix.mul_assoc]
        rw [ha, Matrix.nonsing_inv_mul _ hm_u]
      rw [hZY_decomp, Matrix.mulVec_add, Matrix.mulVec_mulVec, hG_ZX, Matrix.one_mulVec,
        add_sub_cancel_left]
      have hZe_S : (Ch07.sampleCross Z (structError Y₁ X β) n ω).ofLp =
          (Real.sqrt (n : ℝ))⁻¹ • (S_Ze n ω).ofLp := by
        ext c
        have hsc := euclideanSpace_sum_apply (Finset.range n)
          (fun i => structError Y₁ X β i ω • Z i ω) c
        simp only [Ch07.sampleCross, S_Ze, Pi.smul_apply, PiLp.smul_apply, hsc, smul_eq_mul]
        have hsqn : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
          Real.mul_self_sqrt (Nat.cast_nonneg n)
        rw [← mul_assoc, ← mul_inv, hsqn]
      rw [hZe_S, Matrix.mulVec_smul]
      congr 1
      simp only [T_score, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    have heq_full : Real.sqrt (n : ℝ) •
        (kClassEstimator κ Y₁ X Z n ω - twoSLSEstimator Y₁ X Z n ω) = approx_diff n ω := by
      have hsub_β : kClassEstimator κ Y₁ X Z n ω - twoSLSEstimator Y₁ X Z n ω =
          (kClassEstimator κ Y₁ X Z n ω - β) - (twoSLSEstimator Y₁ X Z n ω - β) := by abel
      rw [hsub_β, smul_sub]
      apply WithLp.ofLp_injective 2
      change Real.sqrt (n : ℝ) • (kClassEstimator κ Y₁ X Z n ω - β).ofLp -
        Real.sqrt (n : ℝ) • (twoSLSEstimator Y₁ X Z n ω - β).ofLp = (approx_diff n ω).ofLp
      have hpos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)
      have hsqn : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
        Real.mul_self_sqrt (Nat.cast_nonneg n)
      rw [hk_diff, h2_diff, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
        smul_sub, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul,
        mul_inv_cancel₀ hpos.ne', one_smul]
      have hc1 : Real.sqrt (n : ℝ) * (n : ℝ)⁻¹ * Real.sqrt (n : ℝ) = 1 := by
        rw [mul_assoc, mul_comm ((n : ℝ)⁻¹), ← mul_assoc, hsqn, mul_inv_cancel₀ hn0]
      have hc2 : Real.sqrt (n : ℝ) * (n : ℝ)⁻¹ * (μ_seq n ω * (n : ℝ)) =
          Real.sqrt (n : ℝ) * μ_seq n ω := by
        field_simp [hn0]
      rw [hc1, hc2, one_smul]
      ext a
      dsimp only [approx_diff, term1, term2, Kv_vec]
      simp only [PiLp.sub_apply, PiLp.smul_apply, Matrix.sub_mulVec, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul]
      ring
    rw [Set.mem_ofPred_eq, heq_full] at hω
    exact hap_lt hω
  calc P {ω | ε ≤ ‖Real.sqrt (n : ℝ) •
        (kClassEstimator κ Y₁ X Z n ω - twoSLSEstimator Y₁ X Z n ω) - 0‖}
      ≤ P ((({ω | QZZ.det / 2 ≤ ‖(sampleCrossMat Z Z n ω).det - QZZ.det‖} ∪
          {ω | M.det / 2 ≤ ‖(Mhat n ω).det - M.det‖}) ∪
          {ω | M.det / 2 ≤ ‖(Khat n ω).det - M.det‖}) ∪
          {ω | ε ≤ ‖approx_diff n ω - 0‖}) := measure_mono hsub
    _ ≤ P (({ω | QZZ.det / 2 ≤ ‖(sampleCrossMat Z Z n ω).det - QZZ.det‖} ∪
          {ω | M.det / 2 ≤ ‖(Mhat n ω).det - M.det‖}) ∪
          {ω | M.det / 2 ≤ ‖(Khat n ω).det - M.det‖}) +
        P {ω | ε ≤ ‖approx_diff n ω - 0‖} := measure_union_le _ _
    _ ≤ P ({ω | QZZ.det / 2 ≤ ‖(sampleCrossMat Z Z n ω).det - QZZ.det‖} ∪
          {ω | M.det / 2 ≤ ‖(Mhat n ω).det - M.det‖}) +
        P {ω | M.det / 2 ≤ ‖(Khat n ω).det - M.det‖} +
        P {ω | ε ≤ ‖approx_diff n ω - 0‖} := add_le_add (measure_union_le _ _) le_rfl
    _ ≤ P {ω | QZZ.det / 2 ≤ ‖(sampleCrossMat Z Z n ω).det - QZZ.det‖} +
        P {ω | M.det / 2 ≤ ‖(Mhat n ω).det - M.det‖} +
        P {ω | M.det / 2 ≤ ‖(Khat n ω).det - M.det‖} +
        P {ω | ε ≤ ‖approx_diff n ω - 0‖} :=
          add_le_add (add_le_add (measure_union_le _ _) le_rfl) le_rfl

private lemma posDef_of_entry_dist_lt {m : ℕ} (hm : 1 ≤ m)
    {Q : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.PosDef) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ A : Matrix (Fin m) (Fin m) ℝ, A.IsSymm →
      (∀ a b : Fin m, |A a b - Q a b| < δ) → A.PosDef := by
  have hQ_symm : Q.IsSymm := by
    rw [Matrix.IsSymm, ← conjTranspose_eq_transpose_of_trivial]
    exact hQ.isHermitian
  obtain ⟨lam, V, _, _, _, _, _, hratio, _, ⟨hV_B, hV_A⟩, _, _, _, _, _, _⟩ :=
    AppA.result_A_15_generalized_extrema_quadratic_forms (by omega : 1 ≤ 1) hm hQ_symm
      (Matrix.PosDef.one : (1 : Matrix (Fin m) (Fin m) ℝ).PosDef)
  set lam_min := lam ⟨m - 1, by omega⟩
  set v_min : Fin m → ℝ := fun r => V r ⟨m - 1, by omega⟩
  have hv_ne : v_min ≠ 0 := by
    intro h0; rw [h0, Matrix.one_mulVec, dotProduct_zero] at hV_B; exact zero_ne_one hV_B
  have hlam_pos : 0 < lam_min := by
    rw [← hV_A]
    simpa [star_trivial] using hQ.dotProduct_mulVec_pos hv_ne
  refine ⟨lam_min / (2 * (m : ℝ)), div_pos hlam_pos (by positivity), fun A hAsym hdist => ?_⟩
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial], fun v hv => ?_⟩
  simp only [star_trivial]
  have hvv_pos : 0 < v ⬝ᵥ v := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
    exact Finset.sum_pos' (fun i _ => mul_self_nonneg _) ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
  have hQ_lb : lam_min * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Q *ᵥ v) := by
    have hr := (hratio v hv).1
    rw [Matrix.one_mulVec] at hr
    exact (le_div_iff₀ hvv_pos).mp hr
  have hpert : |v ⬝ᵥ ((A - Q) *ᵥ v)| ≤ (lam_min / 2) * (v ⬝ᵥ v) := by
    have hexp : v ⬝ᵥ ((A - Q) *ᵥ v) = ∑ a : Fin m, ∑ b : Fin m, (A a b - Q a b) * (v a * v b) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hexp]
    have h1 : |∑ a : Fin m, ∑ b : Fin m, (A a b - Q a b) * (v a * v b)| ≤
        ∑ a : Fin m, ∑ b : Fin m, (lam_min / (2 * (m : ℝ))) * ((v a ^ 2 + v b ^ 2) / 2) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
      rw [abs_mul]
      have hab : |v a * v b| ≤ (v a ^ 2 + v b ^ 2) / 2 := by
        rw [abs_mul]
        nlinarith [sq_nonneg (|v a| - |v b|), sq_abs (v a), sq_abs (v b)]
      exact mul_le_mul (hdist a b).le hab (abs_nonneg _) (by positivity)
    have h2 : (∑ a : Fin m, ∑ b : Fin m,
        (lam_min / (2 * (m : ℝ))) * ((v a ^ 2 + v b ^ 2) / 2)) =
        (lam_min / 2) * (v ⬝ᵥ v) := by
      simp only [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, dotProduct]
      have hsq_sum : (∑ x : Fin m, v x ^ 2) = ∑ x : Fin m, v x * v x :=
        Finset.sum_congr rfl fun x _ => sq (v x)
      rw [hsq_sum]
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hm_ne]
      ring
    exact h1.trans (le_of_eq h2)
  have hsub : v ⬝ᵥ (A *ᵥ v) - v ⬝ᵥ (Q *ᵥ v) = v ⬝ᵥ ((A - Q) *ᵥ v) := by
    rw [Matrix.sub_mulVec, dotProduct_sub]
  linarith [(abs_le.mp hpert).1, mul_pos (half_pos hlam_pos) hvv_pos]

/-- ECON Result (12.19 asymptotic equivalence of LIML and 2SLS).
In the partitioned structural model where `X_i = (Z_{1,i}, Y_{2,i})` (`dim = k₁ + k₂`) and
`Z_i = (Z_{1,i}, Z_{2,i})` (`dim = k₁ + ℓ₂`) satisfy `Assumption12_2 P Y₁ X Z β`:
1. General k-class equivalence: for any random sequence `κ : ℕ → Ω → ℝ` satisfying
   `√n (κ_n - 1) →p 0`, `√n (kClassEstimator κ Y₁ X Z n ω - twoSLSEstimator Y₁ X Z n ω) →p 0`.
2. LIML eigenvalue rate: letting `μ̂_n ω = limlMuMat ...` and `κ̂_n ω = limlKappaMat ...` on the
   first `n` observations, `n * μ̂_n = O_p(1)` (`BoundedInProbability ... 1`) and
   `√n (κ̂_n - 1) →p 0`.
3. LIML asymptotic equivalence and normality:
   `√n (kClassEstimator κ̂ Y₁ X Z n ω - twoSLSEstimator Y₁ X Z n ω) →p 0`, and consequently
   `√n (kClassEstimator κ̂ Y₁ X Z n ω - β) →d N(0, asympVar2SLS P (Y₁ 0) (X 0) (Z 0) β)`. -/
theorem result_12_19_asymptotic_equivalence_liml_2sls
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k₁ k₂ ℓ₂ : ℕ}
    {Y₁ : ℕ → Ω → ℝ}
    {Z₁ : ℕ → Ω → EuclideanSpace ℝ (Fin k₁)}
    {Y₂ : ℕ → Ω → EuclideanSpace ℝ (Fin k₂)}
    {Z₂ : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ₂)}
    {β : EuclideanSpace ℝ (Fin (k₁ + k₂))}
    (h : Assumption12_2 P Y₁
      (fun i ω => WithLp.toLp 2 fun q : Fin (k₁ + k₂) =>
        if hq : q.1 < k₁ then Z₁ i ω ⟨q.1, hq⟩ else Y₂ i ω ⟨q.1 - k₁, by omega⟩)
      (fun i ω => WithLp.toLp 2 fun q : Fin (k₁ + ℓ₂) =>
        if hq : q.1 < k₁ then Z₁ i ω ⟨q.1, hq⟩ else Z₂ i ω ⟨q.1 - k₁, by omega⟩)
      β) :
    let X : ℕ → Ω → EuclideanSpace ℝ (Fin (k₁ + k₂)) := fun i ω =>
      WithLp.toLp 2 fun q : Fin (k₁ + k₂) =>
        if hq : q.1 < k₁ then Z₁ i ω ⟨q.1, hq⟩ else Y₂ i ω ⟨q.1 - k₁, by omega⟩
    let Z : ℕ → Ω → EuclideanSpace ℝ (Fin (k₁ + ℓ₂)) := fun i ω =>
      WithLp.toLp 2 fun q : Fin (k₁ + ℓ₂) =>
        if hq : q.1 < k₁ then Z₁ i ω ⟨q.1, hq⟩ else Z₂ i ω ⟨q.1 - k₁, by omega⟩
    let μ_liml : ℕ → Ω → ℝ := fun n ω =>
      limlMuMat (fun i : Fin n => Y₁ i.1 ω)
        (Matrix.of fun (i : Fin n) (a : Fin k₁) => Z₁ i.1 ω a)
        (Matrix.of fun (i : Fin n) (j : Fin k₂) => Y₂ i.1 ω j)
        (Matrix.of fun (i : Fin n) (m : Fin ℓ₂) => Z₂ i.1 ω m)
    let κ_liml : ℕ → Ω → ℝ := fun n ω =>
      limlKappaMat (fun i : Fin n => Y₁ i.1 ω)
        (Matrix.of fun (i : Fin n) (a : Fin k₁) => Z₁ i.1 ω a)
        (Matrix.of fun (i : Fin n) (j : Fin k₂) => Y₂ i.1 ω j)
        (Matrix.of fun (i : Fin n) (m : Fin ℓ₂) => Z₂ i.1 ω m)
    (∀ κ : ℕ → Ω → ℝ,
      TendstoInMeasure P (fun (n : ℕ) ω => Real.sqrt (n : ℝ) * (κ n ω - 1)) atTop (fun _ => 0) →
      TendstoInMeasure P
        (fun (n : ℕ) ω => Real.sqrt (n : ℝ) •
          (kClassEstimator κ Y₁ X Z n ω - twoSLSEstimator Y₁ X Z n ω))
        atTop (fun _ => 0)) ∧
    BoundedInProbability (fun _ : ℕ => P) (fun (n : ℕ) ω => (n : ℝ) * μ_liml n ω) atTop 1 ∧
    TendstoInMeasure P (fun (n : ℕ) ω => Real.sqrt (n : ℝ) * (κ_liml n ω - 1)) atTop (fun _ => 0) ∧
    TendstoInMeasure P
      (fun (n : ℕ) ω => Real.sqrt (n : ℝ) •
        (kClassEstimator κ_liml Y₁ X Z n ω - twoSLSEstimator Y₁ X Z n ω))
      atTop (fun _ => 0) := by
  intro X Z μ_liml κ_liml
  have hkclass : ∀ κ : ℕ → Ω → ℝ,
      TendstoInMeasure P (fun (n : ℕ) ω => Real.sqrt (n : ℝ) * (κ n ω - 1)) atTop (fun _ => 0) →
      TendstoInMeasure P
        (fun (n : ℕ) ω => Real.sqrt (n : ℝ) •
          (kClassEstimator κ Y₁ X Z n ω - twoSLSEstimator Y₁ X Z n ω))
        atTop (fun _ => 0) :=
    fun κ hκ => kClassEstimator_equiv_twoSLS h hκ
  -- Show n * μ_liml = O_p(1) by splitting on ℓ₂ = 0 vs 0 < ℓ₂
  have hn_mu_op : BoundedInProbability (fun _ : ℕ => P) (fun n ω => (n : ℝ) * μ_liml n ω)
      atTop 1 := by
    rcases Nat.eq_zero_or_pos ℓ₂ with rfl | hℓ₂_pos
    · -- Degenerate ℓ₂ = 0 case: P₂ = 0, so W₂ = 0 and limlMuMat = 0 identically!
      have hμ0 : ∀ n ω, μ_liml n ω = 0 := by
        intro n ω
        dsimp only [μ_liml, limlMuMat]
        set Z₁_m := Matrix.of fun (i : Fin n) (a : Fin k₁) => Z₁ i.1 ω a
        set Z₂_m := Matrix.of fun (i : Fin n) (m : Fin 0) => Z₂ i.1 ω m
        set Yvec := endogMat (fun i : Fin n => Y₁ i.1 ω)
          (Matrix.of fun (i : Fin n) (j : Fin k₂) => Y₂ i.1 ω j)
        set WZ := Yvecᵀ * annihMat (stackCols Z₁_m Z₂_m) * Yvec
        have hP₂0 : projMat (annihMat Z₁_m * Z₂_m) = 0 := by
          ext i j
          simp [projMat, Matrix.mul_apply]
        have hW₂0 : Yvecᵀ * projMat (annihMat Z₁_m * Z₂_m) * Yvec = 0 := by
          rw [hP₂0, Matrix.mul_zero, Matrix.zero_mul]
        set S := {r : ℝ | ∃ γ : Fin (1 + k₂) → ℝ,
          0 < γ ⬝ᵥ (WZ *ᵥ γ) ∧
            r = (γ ⬝ᵥ ((Yvecᵀ * projMat (annihMat Z₁_m * Z₂_m) * Yvec) *ᵥ γ)) /
              (γ ⬝ᵥ (WZ *ᵥ γ))}
        change sInf S = 0
        by_cases hne : S.Nonempty
        · have hsub : S = {0} := by
            ext r
            simp only [S, hW₂0, Matrix.zero_mulVec, dotProduct_zero, zero_div, Set.mem_singleton_iff]
            exact ⟨fun ⟨_, _, hr⟩ => hr, fun hr => by
              obtain ⟨r₀, γ, hγ, _⟩ := hne
              exact ⟨γ, hγ, hr⟩⟩
          rw [hsub, csInf_singleton]
        · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]
      intro ε _
      refine ⟨0, le_rfl, ?_⟩
      have hempty : ∀ n : ℕ, {ω : Ω | 0 * |(1 : ℕ → ℝ) n| < ‖(n : ℝ) * μ_liml n ω‖} = ∅ := by
        intro n; ext ω; simp [hμ0 n ω]
      simp_rw [hempty, measure_empty]
      simp
    · -- Nondegenerate 0 < ℓ₂ case (hence 1 ≤ k₁ + ℓ₂)
      have hℓ_pos : 1 ≤ k₁ + ℓ₂ := by omega
      have h1 := h.toAssumption12_1
      obtain ⟨_, hQZZ_inm, _, _, _, hQZe_inm, _, _, _⟩ := theorem_12_1 h1
      obtain ⟨he4, _, _, _, _⟩ := moments_of_assumption12_2 h
      have he2 : MemLp (structError Y₁ X β 0) 2 P := he4.mono_exponent (by norm_num)
      -- 1. Show σ_e² := popStructErrorVar P (Y₁ 0) (X 0) β > 0 from h.posDef_Ω and 1 ≤ k₁ + ℓ₂
      set σe2 := popStructErrorVar P (Y₁ 0) (X 0) β
      have hσe2_pos : 0 < σe2 := by
        by_contra hle
        have hnn : 0 ≤ σe2 := integral_nonneg fun ω => sq_nonneg _
        have hσe2_zero : σe2 = 0 := le_antisymm (not_lt.mp hle) hnn
        have he_ae0 : (fun ω => (structError Y₁ X β 0 ω) ^ 2) =ᵐ[P] 0 :=
          (integral_eq_zero_iff_of_nonneg_ae (ae_of_all P fun ω => sq_nonneg _)
            he2.integrable_sq).mp hσe2_zero
        let u₀ : Fin (k₁ + ℓ₂) → ℝ := fun q => if q = ⟨0, by omega⟩ then 1 else 0
        have hu₀_ne : u₀ ≠ 0 := fun hc =>
          (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [u₀] using congrFun hc ⟨0, by omega⟩)
        have hΩ_pos : 0 < u₀ ⬝ᵥ (scoreCov2SLS P (Y₁ 0) (X 0) (Z 0) β *ᵥ u₀) := by
          simpa [star_trivial] using h.posDef_Ω.dotProduct_mulVec_pos hu₀_ne
        have hΩ_00 : u₀ ⬝ᵥ (scoreCov2SLS P (Y₁ 0) (X 0) (Z 0) β *ᵥ u₀) =
            scoreCov2SLS P (Y₁ 0) (X 0) (Z 0) β ⟨0, by omega⟩ ⟨0, by omega⟩ := by
          simp [u₀, dotProduct, Matrix.mulVec]
        have h00_zero : scoreCov2SLS P (Y₁ 0) (X 0) (Z 0) β ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 := by
          change (∫ ω, Z 0 ω ⟨0, by omega⟩ * Z 0 ω ⟨0, by omega⟩ *
            (structError Y₁ X β 0 ω) ^ 2 ∂P) = 0
          refine integral_eq_zero_of_ae ?_
          filter_upwards [he_ae0] with ω hω
          change Z 0 ω ⟨0, by omega⟩ * Z 0 ω ⟨0, by omega⟩ * (structError Y₁ X β 0 ω) ^ 2 = 0
          have hω' : (structError Y₁ X β 0 ω) ^ 2 = 0 := hω
          rw [hω', mul_zero]
        linarith
      -- 2. Den_n = n⁻¹ ∑ e_i² - Q̂_Ze' Q̂_ZZ⁻¹ Q̂_Ze →p σ_e² > 0
      let eSqAvg : ℕ → Ω → ℝ := fun n ω =>
        (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (structError Y₁ X β i ω) ^ 2
      have heSq_wlln : TendstoInMeasure P eSqAvg atTop (fun _ => σe2) := by
        have hm : Measurable (fun t : ℝ × EuclideanSpace ℝ (Fin (k₁ + k₂)) ×
            EuclideanSpace ℝ (Fin (k₁ + ℓ₂)) => (t.1 - ⟪t.2.1, β⟫) ^ 2) :=
          ((continuous_fst.sub ((continuous_inner_const β).comp (continuous_fst.comp continuous_snd))).pow 2).measurable
        have hint : Integrable (fun ω => (Y₁ 0 ω - ⟪X 0 ω, β⟫) ^ 2) P :=
          he2.integrable_sq.congr (ae_of_all P fun _ => rfl)
        have hw := wlln_from_iid_triple h.indep h.ident hm hint
        exact hw.congr (fun _ => Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)
      have hQZZ_inv_inm : TendstoInMeasure P (fun n ω => (sampleCrossMat Z Z n ω)⁻¹) atTop
          (fun _ => (popCrossMat P (Z 0) (Z 0))⁻¹) :=
        tendstoInMeasure_comp_continuousAt_const (h := Inv.inv)
          (Ch07.continuousAt_inv_of_posDef h.posDef_QZZ) hQZZ_inm
      let Den_seq : ℕ → Ω → ℝ := fun n ω =>
        eSqAvg n ω - (Ch07.sampleCross Z (structError Y₁ X β) n ω).ofLp ⬝ᵥ
          ((sampleCrossMat Z Z n ω)⁻¹ *ᵥ (Ch07.sampleCross Z (structError Y₁ X β) n ω).ofLp)
      have hDen_inm : TendstoInMeasure P Den_seq atTop (fun _ => σe2) := by
        have hmv := tendstoInMeasure_matVec_const hQZZ_inv_inm hQZe_inm
        have hz : WithLp.toLp 2 ((popCrossMat P (Z 0) (Z 0))⁻¹ *ᵥ
            (0 : EuclideanSpace ℝ (Fin (k₁ + ℓ₂))).ofLp) = 0 := by ext a; simp
        rw [hz] at hmv
        let qf : ℝ × (EuclideanSpace ℝ (Fin (k₁ + ℓ₂)) × EuclideanSpace ℝ (Fin (k₁ + ℓ₂))) → ℝ :=
          fun p => p.1 - p.2.1.ofLp ⬝ᵥ p.2.2.ofLp
        have hqf_cont : Continuous qf := by
          refine continuous_fst.sub (continuous_finsetSum Finset.univ fun c _ => ?_)
          exact ((PiLp.continuous_apply 2 _ c).comp (continuous_fst.comp continuous_snd)).mul
            ((PiLp.continuous_apply 2 _ c).comp (continuous_snd.comp continuous_snd))
        have hm := tendstoInMeasure_comp_continuousAt_const (h := qf) hqf_cont.continuousAt
          (tendstoInMeasure_prodMk_const heSq_wlln (tendstoInMeasure_prodMk_const hQZe_inm hmv))
        have h0 : qf (σe2, (0, 0)) = σe2 := by simp [qf]
        rw [h0] at hm
        exact hm.congr (fun _ => Eventually.of_forall fun _ => rfl)
          (Eventually.of_forall fun _ => rfl)
      -- 3. Upper bound Num_n using Cauchy-Schwarz: e_n' P₂ e_n ≤ e_n' P_Z e_n = S_Ze' Q̂_ZZ⁻¹ S_Ze!
      -- WAIT A SECOND!! Look at that:
      -- P_Z = P₁ + P₂ where P₁ is PSD (`u ⬝ᵥ P₁ *ᵥ u = ‖P₁ *ᵥ u‖² ≥ 0`)!
      -- So `e_n ⬝ᵥ (P₂ *ᵥ e_n) ≤ e_n ⬝ᵥ (P_Z *ᵥ e_n) = S_Ze ⬝ᵥ ((Q̂_ZZ)⁻¹ *ᵥ S_Ze)`!!
      -- WE DON'T EVEN NEED SCHUR INVERSE OF Z₂' M₁ Z₂ FOR THE UPPER BOUND!!
      let P_sc : Measure (EuclideanSpace ℝ (Fin (k₁ + ℓ₂))) :=
        multivariateGaussian 0 (scoreCov2SLS P (Y₁ 0) (X 0) (Z 0) β)
      have hW_law : HasLaw (id : EuclideanSpace ℝ (Fin (k₁ + ℓ₂)) →
          EuclideanSpace ℝ (Fin (k₁ + ℓ₂))) P_sc P_sc :=
        ⟨aemeasurable_id, Measure.map_id⟩
      let S_Ze : ℕ → Ω → EuclideanSpace ℝ (Fin (k₁ + ℓ₂)) :=
        fun n ω => (Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, structError Y₁ X β i ω • Z i ω
      have hSZe_clt := score_clt_2sls h hW_law
      have hSZe_op : BoundedInProbability (fun _ : ℕ => P) S_Ze atTop 1 :=
        tendstoInDistribution_boundedInProbability hSZe_clt
      let Num_seq : ℕ → Ω → ℝ := fun n ω =>
        (S_Ze n ω).ofLp ⬝ᵥ ((sampleCrossMat Z Z n ω)⁻¹ *ᵥ (S_Ze n ω).ofLp)
      have hNum_op : BoundedInProbability (fun _ : ℕ => P) Num_seq atTop 1 := by
        have hsum_op : ∀ s : Finset (Fin (k₁ + ℓ₂) × Fin (k₁ + ℓ₂)),
            BoundedInProbability (fun _ : ℕ => P)
              (fun n ω => ∑ p ∈ s,
                (sampleCrossMat Z Z n ω)⁻¹ p.1 p.2 * (S_Ze n ω p.1 * S_Ze n ω p.2))
              atTop 1 := by
          intro s
          induction s using Finset.induction_on with
          | empty =>
            simpa using boundedInProbability_of_tendstoInMeasure_const
              (f := fun (_ : ℕ) (_ : Ω) => (0 : ℝ)) (c := 0)
              (by rw [tendstoInMeasure_iff_norm]; intro ε hε; simp [hε.not_ge])
          | @insert p s hp ih =>
            have h1_op := boundedInProbability_of_tendstoInMeasure_const
              ((Ch07.tendstoInMeasure_matrix_iff_entry.mp hQZZ_inv_inm) p.1 p.2)
            have hc_op : ∀ c : Fin (k₁ + ℓ₂),
                BoundedInProbability (fun _ : ℕ => P) (fun n ω => S_Ze n ω c) atTop 1 := by
              intro c ε hε
              obtain ⟨B, hB0, hB⟩ := hSZe_op ε hε
              refine ⟨B, hB0, (limsup_le_limsup (Eventually.of_forall fun n =>
                measure_mono fun ω hω => ?_)).trans hB⟩
              simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at hω ⊢
              exact lt_of_lt_of_le hω (PiLp.norm_apply_le (S_Ze n ω) c)
            have h23_op := ((hc_op p.1).mul (hc_op p.2)).congr_rate (s := 1)
              (Eventually.of_forall fun _ => by simp)
            have hprod := (h1_op.mul h23_op).congr_rate (s := 1)
              (Eventually.of_forall fun _ => by simp)
            have hadd := hprod.add ih
            intro ε hε
            obtain ⟨B, hB0, hB⟩ := hadd ε hε
            refine ⟨B, hB0, ?_⟩
            have heq : (fun n => P {ω | B * |(1 : ℕ → ℝ) n| <
                ‖∑ q ∈ insert p s,
                  (sampleCrossMat Z Z n ω)⁻¹ q.1 q.2 * (S_Ze n ω q.1 * S_Ze n ω q.2)‖}) =
                fun n => P {ω | B * |(1 : ℕ → ℝ) n| <
                  ‖(sampleCrossMat Z Z n ω)⁻¹ p.1 p.2 * (S_Ze n ω p.1 * S_Ze n ω p.2) +
                    ∑ q ∈ s, (sampleCrossMat Z Z n ω)⁻¹ q.1 q.2 *
                      (S_Ze n ω q.1 * S_Ze n ω q.2)‖} := by
              ext n; congr 1; ext ω; simp only [Set.mem_ofPred_eq, Finset.sum_insert hp]
            rwa [heq]
        have htot := hsum_op Finset.univ
        intro ε hε
        obtain ⟨B, hB0, hB⟩ := htot ε hε
        refine ⟨B, hB0, ?_⟩
        have hnum_eq : ∀ n ω, Num_seq n ω =
            ∑ q ∈ (Finset.univ : Finset (Fin (k₁ + ℓ₂) × Fin (k₁ + ℓ₂))),
              (sampleCrossMat Z Z n ω)⁻¹ q.1 q.2 * (S_Ze n ω q.1 * S_Ze n ω q.2) := by
          intro n ω
          rw [Fintype.sum_prod_type]
          simp only [Num_seq, dotProduct, Matrix.mulVec, Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        have heq : (fun n => P {ω | B * |(1 : ℕ → ℝ) n| < ‖Num_seq n ω‖}) =
            fun n => P {ω | B * |(1 : ℕ → ℝ) n| <
              ‖∑ q ∈ (Finset.univ : Finset (Fin (k₁ + ℓ₂) × Fin (k₁ + ℓ₂))),
                (sampleCrossMat Z Z n ω)⁻¹ q.1 q.2 * (S_Ze n ω q.1 * S_Ze n ω q.2)‖} := by
          ext n; congr 1; ext ω; simp only [Set.mem_ofPred_eq, hnum_eq n ω]
        dsimp only at hB ⊢
        rwa [heq]
      -- 4. Event E_good(n): n ≥ 1, (sampleCrossMat Z Z n ω).PosDef, and σe2 / 2 < Den_seq n ω
      obtain ⟨δ_pd, hδ_pd_pos, hpd_ball⟩ := posDef_of_entry_dist_lt hℓ_pos h.posDef_QZZ
      -- Show P {¬ (sampleCrossMat Z Z n ω).PosDef} → 0
      have hnot_pd_zero : Tendsto (fun n => P {ω | ¬ (sampleCrossMat Z Z n ω).PosDef})
          atTop (𝓝 0) := by
        let errSum : ℕ → Ω → ℝ := fun n ω =>
          ∑ p : Fin (k₁ + ℓ₂) × Fin (k₁ + ℓ₂),
            |sampleCrossMat Z Z n ω p.1 p.2 - popCrossMat P (Z 0) (Z 0) p.1 p.2|
        have herr_inm : TendstoInMeasure P errSum atTop (fun _ => 0) := by
          have hs_inm : ∀ s : Finset (Fin (k₁ + ℓ₂) × Fin (k₁ + ℓ₂)),
              TendstoInMeasure P
                (fun n ω => ∑ p ∈ s,
                  |sampleCrossMat Z Z n ω p.1 p.2 - popCrossMat P (Z 0) (Z 0) p.1 p.2|)
                atTop (fun _ => 0) := by
            intro s
            induction s using Finset.induction_on with
            | empty =>
              rw [tendstoInMeasure_iff_norm]; intro ε hε; simp [hε.not_ge]
            | @insert p s hp ih =>
              have hp_inm := (Ch07.tendstoInMeasure_matrix_iff_entry.mp hQZZ_inm) p.1 p.2
              have habs_p : TendstoInMeasure P
                  (fun n ω => |sampleCrossMat Z Z n ω p.1 p.2 - popCrossMat P (Z 0) (Z 0) p.1 p.2|)
                  atTop (fun _ => 0) := by
                have hm := tendstoInMeasure_comp_continuousAt_const
                  (h := fun x : ℝ => |x - popCrossMat P (Z 0) (Z 0) p.1 p.2|)
                  (continuous_id.sub continuous_const).abs.continuousAt hp_inm
                rw [sub_self, abs_zero] at hm
                exact hm.congr (fun _ => Eventually.of_forall fun _ => rfl)
                  (Eventually.of_forall fun _ => rfl)
              have hadd := tendstoInMeasure_comp_continuousAt_const
                (h := fun q : ℝ × ℝ => q.1 + q.2) (continuous_fst.add continuous_snd).continuousAt
                (tendstoInMeasure_prodMk_const habs_p ih)
              rw [add_zero] at hadd
              exact hadd.congr
                (fun n => Eventually.of_forall fun ω => by
                  dsimp; rw [Finset.sum_insert hp])
                (Eventually.of_forall fun _ => rfl)
          exact hs_inm Finset.univ
        have hb := (tendstoInMeasure_iff_norm.mp herr_inm) (δ_pd / 2) (half_pos hδ_pd_pos)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
          (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
        by_contra hlt
        rw [Set.mem_ofPred_eq] at hlt
        have hsum_lt : errSum n ω < δ_pd / 2 := by
          have hnn : 0 ≤ errSum n ω := Finset.sum_nonneg fun _ _ => abs_nonneg _
          have h1 := not_le.mp hlt
          simpa [Real.norm_eq_abs, abs_of_nonneg hnn] using h1
        have hsym : (sampleCrossMat Z Z n ω).IsSymm := sampleCrossMat_transpose Z Z n ω
        have hpd := hpd_ball (sampleCrossMat Z Z n ω) hsym fun a b => by
          have hle : |sampleCrossMat Z Z n ω a b - popCrossMat P (Z 0) (Z 0) a b| ≤ errSum n ω :=
            Finset.single_le_sum (f := fun p : Fin (k₁ + ℓ₂) × Fin (k₁ + ℓ₂) =>
              |sampleCrossMat Z Z n ω p.1 p.2 - popCrossMat P (Z 0) (Z 0) p.1 p.2|)
              (fun _ _ => abs_nonneg _) (Finset.mem_univ (a, b))
          linarith
        exact hω hpd
      -- Combine: for any ε > 0, pick B from hNum_op at ε, then M := B / (σe2 / 2)
      intro ε hε
      obtain ⟨B, hB0, hB⟩ := hNum_op ε hε
      refine ⟨B / (σe2 / 2), div_nonneg hB0 (half_pos hσe2_pos).le, ?_⟩
      have hDen_bad := (tendstoInMeasure_iff_norm.mp hDen_inm) (σe2 / 2) (half_pos hσe2_pos)
      -- On {n ≥ 1, (sampleCrossMat Z Z n ω).PosDef, |Den_seq n ω - σe2| < σe2 / 2},
      -- 0 ≤ n * μ_liml n ω ≤ Num_seq n ω / (σe2 / 2)
      have hev_bound : ∀ᶠ n in atTop,
          P {ω | (B / (σe2 / 2)) * |(1 : ℕ → ℝ) n| < ‖(n : ℝ) * μ_liml n ω‖} ≤
            (P {ω | ¬ (sampleCrossMat Z Z n ω).PosDef} +
              P {ω | σe2 / 2 ≤ ‖Den_seq n ω - σe2‖}) +
              P {ω | B * |(1 : ℕ → ℝ) n| < ‖Num_seq n ω‖} := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_pos : 0 < n := hn
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
        have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have hsub : {ω | (B / (σe2 / 2)) * |(1 : ℕ → ℝ) n| < ‖(n : ℝ) * μ_liml n ω‖} ⊆
            ({ω | ¬ (sampleCrossMat Z Z n ω).PosDef} ∪
              {ω | σe2 / 2 ≤ ‖Den_seq n ω - σe2‖}) ∪
            {ω | B * |(1 : ℕ → ℝ) n| < ‖Num_seq n ω‖} := by
          intro ω hω
          by_contra hnot
          rw [Set.mem_union, Set.mem_union, not_or, not_or] at hnot
          rcases hnot with ⟨⟨hpd_ω, hden_lt⟩, hnum_le⟩
          rw [Set.mem_ofPred_eq, not_not] at hpd_ω
          have hden_close : |Den_seq n ω - σe2| < σe2 / 2 := by
            simpa [Real.norm_eq_abs] using not_le.mp hden_lt
          have hden_gt : σe2 / 2 < Den_seq n ω := by linarith [(abs_lt.mp hden_close).1]
          have hden_pos : 0 < Den_seq n ω := lt_trans (half_pos hσe2_pos) hden_gt
          -- Show 0 ≤ n * μ_liml n ω ≤ Num_seq n ω / Den_seq n ω
          set Z₁_m : Matrix (Fin n) (Fin k₁) ℝ := fun i a => Z₁ i.1 ω a
          set Y₂_m : Matrix (Fin n) (Fin k₂) ℝ := fun i j => Y₂ i.1 ω j
          set Z₂_m : Matrix (Fin n) (Fin ℓ₂) ℝ := fun i m => Z₂ i.1 ω m
          set Y₁_v : Fin n → ℝ := fun i => Y₁ i.1 ω
          set Z_m := stackCols Z₁_m Z₂_m
          set Yvec := endogMat Y₁_v Y₂_m
          set M₁ := annihMat Z₁_m
          set MZ := annihMat Z_m
          set P₂ := projMat (M₁ * Z₂_m)
          set W₂ := Yvecᵀ * P₂ * Yvec
          set WZ := Yvecᵀ * MZ * Yvec
          have hZm_row : ∀ (i : Fin n) (q : Fin (k₁ + ℓ₂)), Z_m i q = Z i.1 ω q := by
            intro i q
            by_cases hq : q.1 < k₁ <;> simp [Z_m, Z, stackCols, Z₁_m, Z₂_m, hq]
          have hZmZm : Z_mᵀ * Z_m = (n : ℝ) • sampleCrossMat Z Z n ω := by
            ext a b
            simp only [hZm_row, sampleCrossMat, Matrix.mul_apply, Matrix.transpose_apply,
              Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul,
              ← mul_assoc, mul_inv_cancel₀ hn0, one_mul]
            exact Fin.sum_univ_eq_sum_range (fun m => Z m ω a * Z m ω b) n
          have hZmZm_pd : (Z_mᵀ * Z_m).PosDef := by
            rw [hZmZm]
            exact hpd_ω.smul (Nat.cast_pos.mpr hn_pos)
          obtain ⟨hZ₁_pd, hZ₂t_pd, _, hPZ_eq, _⟩ := instrument_proj_decomp Z₁_m Z₂_m hZmZm_pd
          have hP₂_symm : P₂ᵀ = P₂ := by
            dsimp only [P₂, projMat]
            have hs : (((M₁ * Z₂_m)ᵀ * (M₁ * Z₂_m))⁻¹)ᵀ = ((M₁ * Z₂_m)ᵀ * (M₁ * Z₂_m))⁻¹ := by
              rw [← conjTranspose_eq_transpose_of_trivial]; exact hZ₂t_pd.inv.isHermitian
            rw [Matrix.transpose_mul ((M₁ * Z₂_m) * ((M₁ * Z₂_m)ᵀ * (M₁ * Z₂_m))⁻¹) (M₁ * Z₂_m)ᵀ,
              Matrix.transpose_transpose (M₁ * Z₂_m),
              Matrix.transpose_mul (M₁ * Z₂_m) ((M₁ * Z₂_m)ᵀ * (M₁ * Z₂_m))⁻¹, hs,
              ← Matrix.mul_assoc]
          have hP₂_idem : P₂ * P₂ = P₂ := by
            dsimp only [P₂, projMat]
            have hd : IsUnit ((M₁ * Z₂_m)ᵀ * (M₁ * Z₂_m)).det :=
              (Matrix.isUnit_iff_isUnit_det _).mp hZ₂t_pd.isUnit
            calc ((M₁ * Z₂_m) * ((M₁ * Z₂_m)ᵀ * (M₁ * Z₂_m))⁻¹ * (M₁ * Z₂_m)ᵀ) *
                    ((M₁ * Z₂_m) * ((M₁ * Z₂_m)ᵀ * (M₁ * Z₂_m))⁻¹ * (M₁ * Z₂_m)ᵀ)
                = (M₁ * Z₂_m) * (((M₁ * Z₂_m)ᵀ * (M₁ * Z₂_m))⁻¹ * ((M₁ * Z₂_m)ᵀ * (M₁ * Z₂_m))) *
                    ((M₁ * Z₂_m)ᵀ * (M₁ * Z₂_m))⁻¹ * (M₁ * Z₂_m)ᵀ := by simp only [Matrix.mul_assoc]
              _ = (M₁ * Z₂_m) * ((M₁ * Z₂_m)ᵀ * (M₁ * Z₂_m))⁻¹ * (M₁ * Z₂_m)ᵀ := by
                    rw [Matrix.nonsing_inv_mul _ hd, Matrix.mul_one]
          have hP₁_symm : (projMat Z₁_m)ᵀ = projMat Z₁_m := by
            dsimp only [projMat]
            have hs : ((Z₁_mᵀ * Z₁_m)⁻¹)ᵀ = (Z₁_mᵀ * Z₁_m)⁻¹ := by
              rw [← conjTranspose_eq_transpose_of_trivial]; exact hZ₁_pd.inv.isHermitian
            rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hs,
              Matrix.mul_assoc]
          have hP₁_idem : projMat Z₁_m * projMat Z₁_m = projMat Z₁_m := by
            dsimp only [projMat]
            have hd : IsUnit (Z₁_mᵀ * Z₁_m).det :=
              (Matrix.isUnit_iff_isUnit_det _).mp hZ₁_pd.isUnit
            calc (Z₁_m * (Z₁_mᵀ * Z₁_m)⁻¹ * Z₁_mᵀ) * (Z₁_m * (Z₁_mᵀ * Z₁_m)⁻¹ * Z₁_mᵀ)
                = Z₁_m * ((Z₁_mᵀ * Z₁_m)⁻¹ * (Z₁_mᵀ * Z₁_m)) * (Z₁_mᵀ * Z₁_m)⁻¹ * Z₁_mᵀ := by
                    simp only [Matrix.mul_assoc]
              _ = Z₁_m * (Z₁_mᵀ * Z₁_m)⁻¹ * Z₁_mᵀ := by
                    rw [Matrix.nonsing_inv_mul _ hd, Matrix.mul_one]
          have hW₂_nn : ∀ γ : Fin (1 + k₂) → ℝ, 0 ≤ γ ⬝ᵥ (W₂ *ᵥ γ) := by
            intro γ
            have h1 : γ ⬝ᵥ (W₂ *ᵥ γ) = (P₂ *ᵥ (Yvec *ᵥ γ)) ⬝ᵥ (P₂ *ᵥ (Yvec *ᵥ γ)) := by
              dsimp only [W₂]
              rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
                Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
              conv_lhs => rw [← hP₂_idem, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
                ← Matrix.mulVec_transpose, hP₂_symm]
            rw [h1]
            exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
          -- True structural vector γ₀ = (1, -β₂)
          let β₁ : Fin k₁ → ℝ := fun a => β (Fin.castAdd k₂ a)
          let β₂ : Fin k₂ → ℝ := fun j => β (Fin.natAdd k₁ j)
          let γ₀ : Fin (1 + k₂) → ℝ :=
            fun q => if hq : q.1 < 1 then 1 else -β₂ ⟨q.1 - 1, by omega⟩
          let e_v : Fin n → ℝ := fun i => structError Y₁ X β i.1 ω
          have hYvec_γ₀ : Yvec *ᵥ γ₀ = Z₁_m *ᵥ β₁ + e_v := by
            dsimp only [Yvec, endogMat]
            rw [stackCols_mulVec]
            have h1 : (fun j : Fin 1 => γ₀ (Fin.castAdd k₂ j)) = fun _ => 1 := by
              ext j; have hj0 : j = 0 := Subsingleton.elim j 0; subst hj0; dsimp [γ₀]
            have h2 : (fun j : Fin k₂ => γ₀ (Fin.natAdd 1 j)) = -β₂ := by
              ext j
              have hj : ¬ ((Fin.natAdd 1 j).1 < 1) := by simp
              simp only [γ₀, hj, ↓reduceDIte, Pi.neg_apply]
              congr 1; exact congrArg β₂ (by ext; simp)
            rw [h1, h2, Matrix.mulVec_neg]
            ext i
            simp only [Y₁_v, Z₁_m, Y₂_m, e_v, structError, X, Pi.add_apply, Pi.neg_apply,
              Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_one, mul_one,
              PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
            rw [Fin.sum_univ_add]
            have hs1 : (∑ a : Fin k₁, β (Fin.castAdd k₂ a) *
                (if hq : (Fin.castAdd k₂ a).1 < k₁ then Z₁ i.1 ω ⟨(Fin.castAdd k₂ a).1, hq⟩
                  else Y₂ i.1 ω ⟨(Fin.castAdd k₂ a).1 - k₁, by omega⟩)) =
                ∑ a : Fin k₁, Z₁ i.1 ω a * β₁ a := by
              refine Finset.sum_congr rfl fun a _ => ?_
              have ha : (Fin.castAdd k₂ a).1 < k₁ := a.isLt
              simp only [ha, ↓reduceDIte, β₁]; exact mul_comm _ _
            have hs2 : (∑ j : Fin k₂, β (Fin.natAdd k₁ j) *
                (if hq : (Fin.natAdd k₁ j).1 < k₁ then Z₁ i.1 ω ⟨(Fin.natAdd k₁ j).1, hq⟩
                  else Y₂ i.1 ω ⟨(Fin.natAdd k₁ j).1 - k₁, by omega⟩)) =
                ∑ j : Fin k₂, Y₂ i.1 ω j * β₂ j := by
              refine Finset.sum_congr rfl fun j _ => ?_
              have hj : ¬ ((Fin.natAdd k₁ j).1 < k₁) := by simp
              have hj' : (⟨(Fin.natAdd k₁ j).1 - k₁, by omega⟩ : Fin k₂) = j := by ext; simp
              simp only [hj, ↓reduceDIte, hj', β₂]; exact mul_comm _ _
            rw [hs1, hs2]; ring
          -- MZ * Z₁_m = 0 and P₂ * Z₁_m = 0
          have hP₁_Z₁ : projMat Z₁_m * Z₁_m = Z₁_m := by
            dsimp only [projMat]
            have hd : IsUnit (Z₁_mᵀ * Z₁_m).det :=
              (Matrix.isUnit_iff_isUnit_det _).mp hZ₁_pd.isUnit
            calc Z₁_m * (Z₁_mᵀ * Z₁_m)⁻¹ * Z₁_mᵀ * Z₁_m
                = Z₁_m * ((Z₁_mᵀ * Z₁_m)⁻¹ * (Z₁_mᵀ * Z₁_m)) := by simp only [Matrix.mul_assoc]
              _ = Z₁_m := by rw [Matrix.nonsing_inv_mul _ hd, Matrix.mul_one]
          have hM₁_Z₁ : M₁ * Z₁_m = 0 := by
            dsimp only [M₁, annihMat]; rw [Matrix.sub_mul, Matrix.one_mul, hP₁_Z₁, sub_self]
          have hM₁_symm : M₁ᵀ = M₁ := by
            dsimp only [M₁, annihMat]; rw [Matrix.transpose_sub, Matrix.transpose_one, hP₁_symm]
          have hP₂_Z₁ : P₂ * Z₁_m = 0 := by
            dsimp only [P₂, projMat]
            rw [Matrix.transpose_mul, hM₁_symm, Matrix.mul_assoc, Matrix.mul_assoc,
              Matrix.mul_assoc Z₂_mᵀ M₁ Z₁_m, hM₁_Z₁, Matrix.mul_zero, Matrix.mul_zero,
              Matrix.mul_zero]
          have hMZ_Z₁ : MZ * Z₁_m = 0 := by
            dsimp only [MZ, annihMat]
            rw [hPZ_eq, Matrix.sub_mul, Matrix.one_mul, Matrix.add_mul, hP₁_Z₁, hP₂_Z₁,
              add_zero, sub_self]
          -- Evaluate γ₀ ⬝ᵥ WZ *ᵥ γ₀ = n * Den_seq n ω and γ₀ ⬝ᵥ W₂ *ᵥ γ₀ ≤ Num_seq n ω
          have hZme_eq : Z_mᵀ *ᵥ e_v =
              (n : ℝ) • (Ch07.sampleCross Z (structError Y₁ X β) n ω).ofLp := by
            ext c
            have hsc := euclideanSpace_sum_apply (Finset.range n)
              (fun i => structError Y₁ X β i ω • Z i ω) c
            simp only [hZm_row, e_v, Ch07.sampleCross, Matrix.mulVec, dotProduct,
              Matrix.transpose_apply, Pi.smul_apply, PiLp.smul_apply, hsc, smul_eq_mul,
              ← mul_assoc, mul_inv_cancel₀ hn0, one_mul]
            exact (Fin.sum_univ_eq_sum_range (fun m => Z m ω c * structError Y₁ X β m ω) n).trans
              (Finset.sum_congr rfl fun m _ => mul_comm _ _)
          have hZmZm_inv : (Z_mᵀ * Z_m)⁻¹ = (n : ℝ)⁻¹ • (sampleCrossMat Z Z n ω)⁻¹ := by
            rw [hZmZm, Ch07.matrix_smul_inv hn0]
          have he_PZ_e : e_v ⬝ᵥ (projMat Z_m *ᵥ e_v) = Num_seq n ω := by
            dsimp only [projMat]
            rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
              Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
              hZme_eq, hZmZm_inv, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul,
              inv_mul_cancel₀ hn0, one_smul, smul_dotProduct, smul_eq_mul]
            have hSZe_rel : (n : ℝ) • (Ch07.sampleCross Z (structError Y₁ X β) n ω).ofLp =
                Real.sqrt (n : ℝ) • (S_Ze n ω).ofLp := by
              ext c
              have hsc := euclideanSpace_sum_apply (Finset.range n)
                (fun i => structError Y₁ X β i ω • Z i ω) c
              simp only [Ch07.sampleCross, S_Ze, Pi.smul_apply, PiLp.smul_apply, hsc, smul_eq_mul]
              have hsqn : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
                Real.mul_self_sqrt hn_nn
              have hpos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)
              rw [← mul_assoc, mul_inv_cancel₀ hn0, ← mul_assoc, mul_inv_cancel₀ hpos.ne']
            have hZe_S : (Ch07.sampleCross Z (structError Y₁ X β) n ω).ofLp =
                (Real.sqrt (n : ℝ))⁻¹ • (S_Ze n ω).ofLp := by
              ext c
              have hsc := euclideanSpace_sum_apply (Finset.range n)
                (fun i => structError Y₁ X β i ω • Z i ω) c
              simp only [Ch07.sampleCross, S_Ze, Pi.smul_apply, PiLp.smul_apply, hsc, smul_eq_mul]
              have hsqn : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
                Real.mul_self_sqrt hn_nn
              rw [← mul_assoc, ← mul_inv, hsqn]
            rw [hZe_S, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
              smul_eq_mul, smul_eq_mul]
            have hpos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)
            dsimp only [Num_seq]
            field_simp [hn0, hpos.ne']
            rw [Real.sq_sqrt hn_nn]
          have hWZ_γ₀ : γ₀ ⬝ᵥ (WZ *ᵥ γ₀) = (n : ℝ) * Den_seq n ω := by
            have hMZ_symm : MZᵀ = MZ := by
              dsimp only [MZ, annihMat, projMat]
              have hs : ((Z_mᵀ * Z_m)⁻¹)ᵀ = (Z_mᵀ * Z_m)⁻¹ := by
                rw [← conjTranspose_eq_transpose_of_trivial]; exact hZmZm_pd.inv.isHermitian
              rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
                Matrix.transpose_mul, Matrix.transpose_transpose, hs, Matrix.mul_assoc]
            dsimp only [WZ]
            rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
              Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
              hYvec_γ₀, Matrix.mulVec_add, Matrix.mulVec_mulVec β₁ MZ Z₁_m, hMZ_Z₁,
              Matrix.zero_mulVec, zero_add, add_dotProduct]
            have hz1 : (Z₁_m *ᵥ β₁) ⬝ᵥ (MZ *ᵥ e_v) = 0 := by
              rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hMZ_symm,
                Matrix.mulVec_mulVec, hMZ_Z₁, Matrix.zero_mulVec, zero_dotProduct]
            rw [hz1, zero_add]
            dsimp only [MZ, annihMat]
            rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
            have hee : e_v ⬝ᵥ e_v = (n : ℝ) * eSqAvg n ω := by
              simp only [e_v, eSqAvg, dotProduct, sq, ← mul_assoc, mul_inv_cancel₀ hn0, one_mul]
              exact Fin.sum_univ_eq_sum_range
                (fun m => structError Y₁ X β m ω * structError Y₁ X β m ω) n
            have hePZe_den : e_v ⬝ᵥ (projMat Z_m *ᵥ e_v) =
                (n : ℝ) * ((Ch07.sampleCross Z (structError Y₁ X β) n ω).ofLp ⬝ᵥ
                  ((sampleCrossMat Z Z n ω)⁻¹ *ᵥ
                    (Ch07.sampleCross Z (structError Y₁ X β) n ω).ofLp)) := by
              dsimp only [projMat]
              rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
                Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
                hZme_eq, hZmZm_inv, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul,
                inv_mul_cancel₀ hn0, one_smul, smul_dotProduct, smul_eq_mul]
            rw [hee, hePZe_den]
            dsimp only [Den_seq]
            ring
          have hW₂_γ₀_le : γ₀ ⬝ᵥ (W₂ *ᵥ γ₀) ≤ Num_seq n ω := by
            have h1 : γ₀ ⬝ᵥ (W₂ *ᵥ γ₀) = e_v ⬝ᵥ (P₂ *ᵥ e_v) := by
              dsimp only [W₂]
              rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
                Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
                hYvec_γ₀, Matrix.mulVec_add, Matrix.mulVec_mulVec β₁ P₂ Z₁_m, hP₂_Z₁,
                Matrix.zero_mulVec, zero_add, add_dotProduct]
              have hz1 : (Z₁_m *ᵥ β₁) ⬝ᵥ (P₂ *ᵥ e_v) = 0 := by
                rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hP₂_symm,
                  Matrix.mulVec_mulVec, hP₂_Z₁, Matrix.zero_mulVec, zero_dotProduct]
              rw [hz1, zero_add]
            have hP₁_nn : 0 ≤ e_v ⬝ᵥ (projMat Z₁_m *ᵥ e_v) := by
              conv_rhs => rw [← hP₁_idem, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
                ← Matrix.mulVec_transpose, hP₁_symm]
              exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
            have hsum_P : e_v ⬝ᵥ (projMat Z_m *ᵥ e_v) =
                e_v ⬝ᵥ (projMat Z₁_m *ᵥ e_v) + e_v ⬝ᵥ (P₂ *ᵥ e_v) := by
              rw [hPZ_eq, Matrix.add_mulVec, dotProduct_add]
            rw [h1, ← he_PZ_e, hsum_P]
            linarith
          -- Apply sInf bounds to μ_liml n ω
          set S_mu := {r : ℝ | ∃ γ : Fin (1 + k₂) → ℝ,
            0 < γ ⬝ᵥ (WZ *ᵥ γ) ∧ r = (γ ⬝ᵥ (W₂ *ᵥ γ)) / (γ ⬝ᵥ (WZ *ᵥ γ))}
          have hWZ_γ₀_pos : 0 < γ₀ ⬝ᵥ (WZ *ᵥ γ₀) := by
            rw [hWZ_γ₀]; exact mul_pos (Nat.cast_pos.mpr hn_pos) hden_pos
          have hmem₀ : (γ₀ ⬝ᵥ (W₂ *ᵥ γ₀)) / (γ₀ ⬝ᵥ (WZ *ᵥ γ₀)) ∈ S_mu :=
            ⟨γ₀, hWZ_γ₀_pos, rfl⟩
          have hbdd : BddBelow S_mu := by
            refine ⟨0, ?_⟩
            rintro r ⟨γ, hγ_pos, rfl⟩
            exact div_nonneg (hW₂_nn γ) hγ_pos.le
          have hμ_nn : 0 ≤ μ_liml n ω :=
            le_csInf ⟨_, hmem₀⟩ (by rintro r ⟨γ, hγ_pos, rfl⟩; exact div_nonneg (hW₂_nn γ) hγ_pos.le)
          have hμ_ub : μ_liml n ω ≤ (γ₀ ⬝ᵥ (W₂ *ᵥ γ₀)) / (γ₀ ⬝ᵥ (WZ *ᵥ γ₀)) :=
            csInf_le hbdd hmem₀
          have hn_μ_ub : (n : ℝ) * μ_liml n ω ≤ Num_seq n ω / (σe2 / 2) := by
            have h1 : (n : ℝ) * μ_liml n ω ≤ (n : ℝ) * ((γ₀ ⬝ᵥ (W₂ *ᵥ γ₀)) / (γ₀ ⬝ᵥ (WZ *ᵥ γ₀))) :=
              mul_le_mul_of_nonneg_left hμ_ub hn_nn
            rw [hWZ_γ₀, ← mul_div_assoc, mul_div_mul_left _ _ hn0] at h1
            have hnum_nn : 0 ≤ Num_seq n ω := (hW₂_nn γ₀).trans hW₂_γ₀_le
            have h2 : (γ₀ ⬝ᵥ (W₂ *ᵥ γ₀)) / Den_seq n ω ≤ Num_seq n ω / Den_seq n ω :=
              div_le_div_of_nonneg_right hW₂_γ₀_le hden_pos.le
            have h3 : Num_seq n ω / Den_seq n ω ≤ Num_seq n ω / (σe2 / 2) :=
              div_le_div_of_nonneg_left hnum_nn (half_pos hσe2_pos) hden_gt.le
            exact h1.trans (h2.trans h3)
          have hnum_le' : ‖Num_seq n ω‖ ≤ B * |(1 : ℕ → ℝ) n| := not_lt.mp hnum_le
          simp only [Pi.one_apply, abs_one, mul_one, Real.norm_eq_abs] at hnum_le'
          have hnum_le_B : Num_seq n ω ≤ B := (le_abs_self _).trans hnum_le'
          have hfinal : ‖(n : ℝ) * μ_liml n ω‖ ≤ (B / (σe2 / 2)) * |(1 : ℕ → ℝ) n| := by
            simp only [Pi.one_apply, abs_one, mul_one, Real.norm_eq_abs,
              abs_of_nonneg (mul_nonneg hn_nn hμ_nn)]
            exact hn_μ_ub.trans (div_le_div_of_nonneg_right hnum_le_B (half_pos hσe2_pos).le)
          exact not_le_of_gt hω hfinal
        exact (measure_mono hsub).trans ((measure_union_le _ _).trans
          (add_le_add (measure_union_le _ _) le_rfl))
      have hbad_zero : Tendsto (fun n => P {ω | ¬ (sampleCrossMat Z Z n ω).PosDef} +
          P {ω | σe2 / 2 ≤ ‖Den_seq n ω - σe2‖}) atTop (𝓝 0) := by
        simpa using hnot_pd_zero.add hDen_bad
      calc limsup (fun n => P {ω | (B / (σe2 / 2)) * |(1 : ℕ → ℝ) n| < ‖(n : ℝ) * μ_liml n ω‖}) atTop
          ≤ limsup (fun n => (P {ω | ¬ (sampleCrossMat Z Z n ω).PosDef} +
              P {ω | σe2 / 2 ≤ ‖Den_seq n ω - σe2‖}) +
              P {ω | B * |(1 : ℕ → ℝ) n| < ‖Num_seq n ω‖}) atTop := limsup_le_limsup hev_bound
        _ ≤ limsup (fun n => P {ω | ¬ (sampleCrossMat Z Z n ω).PosDef} +
              P {ω | σe2 / 2 ≤ ‖Den_seq n ω - σe2‖}) atTop +
            limsup (fun n => P {ω | B * |(1 : ℕ → ℝ) n| < ‖Num_seq n ω‖}) atTop :=
              ennreal_limsup_add_le _ _
        _ ≤ 0 + ENNReal.ofReal ε := by
              rw [hbad_zero.limsup_eq]
              exact add_le_add le_rfl hB
        _ = ENNReal.ofReal ε := zero_add _
  -- Deduce √n (κ_liml - 1) →p 0 from n * μ_liml = O_p(1)
  have hsqrt_kap : TendstoInMeasure P (fun (n : ℕ) ω => Real.sqrt (n : ℝ) * (κ_liml n ω - 1))
      atTop (fun _ => 0) := by
    rw [← isLittleOpF_one_iff_tendstoInMeasure_zero]
    have hrat : Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹ / (1 : ℝ)) atTop (𝓝 0) := by
      simp only [div_one]
      exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have hsmul_op : BoundedInProbability (fun _ : ℕ => P)
        (fun (n : ℕ) ω => Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ) * (κ_liml n ω - 1))) atTop 1 := by
      intro ε hε
      obtain ⟨M, hM0, hM⟩ := hn_mu_op ε hε
      refine ⟨M, hM0, ?_⟩
      have hev : (fun n => P {ω | M * |(1 : ℕ → ℝ) n| <
          ‖Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ) * (κ_liml n ω - 1))‖}) =ᶠ[atTop]
          fun n => P {ω | M * |(1 : ℕ → ℝ) n| < ‖(n : ℝ) * μ_liml n ω‖} := by
        filter_upwards [eventually_ge_atTop 1] with n _
        have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
          Real.mul_self_sqrt (Nat.cast_nonneg n)
        have hpt : ∀ ω, Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ) * (κ_liml n ω - 1)) =
            (n : ℝ) * μ_liml n ω := by
          intro ω
          have hkap : κ_liml n ω - 1 = μ_liml n ω := by dsimp [κ_liml, μ_liml, limlKappaMat]; ring
          rw [← mul_assoc, hsq, hkap]
        congr 1; ext ω; simp only [Set.mem_ofPred_eq, hpt ω]
      rwa [limsup_congr hev]
    have hpos_ev : ∀ᶠ n : ℕ in atTop, 0 < Real.sqrt (n : ℝ) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    have hinv_op : BoundedInProbability (fun _ : ℕ => P)
        (fun (n : ℕ) ω => Real.sqrt (n : ℝ) * (κ_liml n ω - 1)) atTop
        (fun n => (Real.sqrt (n : ℝ))⁻¹) :=
      BoundedInProbability.of_smul_inv hpos_ev hsmul_op
    exact hinv_op.isLittleOpF_of_tendsto_ratio (Eventually.of_forall fun _ => one_pos) hrat
  exact ⟨hkclass, hn_mu_op, hsqrt_kap, hkclass κ_liml hsqrt_kap⟩

/-- ECON Result (12.19 asymptotic equivalence of LIML and 2SLS).
Asymptotic normality of every `k`-class estimator with `√n (κ_n - 1) →p 0`: in the partitioned
model of `result_12_19_asymptotic_equivalence_liml_2sls`, under `Assumption12_2` and
(a.e.-)measurability of the scaled `k`-class error, `√n (β̂_κ - β) →d N(0, V_β)`, the same limit
as 2SLS (`theorem_12_2`). -/
theorem result_12_19_asymptotic_equivalence_liml_2sls_kclass_normal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k₁ k₂ ℓ₂ : ℕ}
    {Y₁ : ℕ → Ω → ℝ}
    {Z₁ : ℕ → Ω → EuclideanSpace ℝ (Fin k₁)}
    {Y₂ : ℕ → Ω → EuclideanSpace ℝ (Fin k₂)}
    {Z₂ : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ₂)}
    {β : EuclideanSpace ℝ (Fin (k₁ + k₂))}
    (h : Assumption12_2 P Y₁
      (fun i ω => WithLp.toLp 2 fun q : Fin (k₁ + k₂) =>
        if hq : q.1 < k₁ then Z₁ i ω ⟨q.1, hq⟩ else Y₂ i ω ⟨q.1 - k₁, by omega⟩)
      (fun i ω => WithLp.toLp 2 fun q : Fin (k₁ + ℓ₂) =>
        if hq : q.1 < k₁ then Z₁ i ω ⟨q.1, hq⟩ else Z₂ i ω ⟨q.1 - k₁, by omega⟩)
      β)
    (κ : ℕ → Ω → ℝ)
    (hκ : TendstoInMeasure P (fun (n : ℕ) ω => Real.sqrt (n : ℝ) * (κ n ω - 1)) atTop
      (fun _ => 0))
    (hmeas : ∀ n : ℕ, AEMeasurable (fun ω => Real.sqrt (n : ℝ) •
      (kClassEstimator κ Y₁
        (fun i ω => WithLp.toLp 2 fun q : Fin (k₁ + k₂) =>
          if hq : q.1 < k₁ then Z₁ i ω ⟨q.1, hq⟩ else Y₂ i ω ⟨q.1 - k₁, by omega⟩)
        (fun i ω => WithLp.toLp 2 fun q : Fin (k₁ + ℓ₂) =>
          if hq : q.1 < k₁ then Z₁ i ω ⟨q.1, hq⟩ else Z₂ i ω ⟨q.1 - k₁, by omega⟩)
        n ω - β)) P)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Ξ : Ω' → EuclideanSpace ℝ (Fin (k₁ + k₂))}
    (hΞ : HasLaw Ξ (multivariateGaussian 0 (asympVar2SLS P (Y₁ 0)
      ((fun i ω => WithLp.toLp 2 fun q : Fin (k₁ + k₂) =>
        if hq : q.1 < k₁ then Z₁ i ω ⟨q.1, hq⟩ else Y₂ i ω ⟨q.1 - k₁, by omega⟩) 0)
      ((fun i ω => WithLp.toLp 2 fun q : Fin (k₁ + ℓ₂) =>
        if hq : q.1 < k₁ then Z₁ i ω ⟨q.1, hq⟩ else Z₂ i ω ⟨q.1 - k₁, by omega⟩) 0) β)) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt (n : ℝ) •
        (kClassEstimator κ Y₁
          (fun i ω => WithLp.toLp 2 fun q : Fin (k₁ + k₂) =>
            if hq : q.1 < k₁ then Z₁ i ω ⟨q.1, hq⟩ else Y₂ i ω ⟨q.1 - k₁, by omega⟩)
          (fun i ω => WithLp.toLp 2 fun q : Fin (k₁ + ℓ₂) =>
            if hq : q.1 < k₁ then Z₁ i ω ⟨q.1, hq⟩ else Z₂ i ω ⟨q.1 - k₁, by omega⟩)
          n ω - β))
      atTop Ξ (fun _ => P) P' := by
  have H := result_12_19_asymptotic_equivalence_liml_2sls h
  dsimp only at H
  obtain ⟨hk, -, -, -⟩ := H
  obtain ⟨_, _, h3, h4, _⟩ := theorem_12_2 h
  -- pin the universe of the (unused) score-CLT conjunct
  have _ := @h3 Ω'
  have h2 := h4 hΞ
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ Ξ h2 ?_ hmeas
  refine (hk κ hκ).congr (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun _ => rfl)
  simp only [Pi.sub_apply]
  rw [← smul_sub, sub_sub_sub_cancel_right]

/-- ECON Result (12.19 asymptotic equivalence of LIML and 2SLS).
LIML asymptotic normality: under `Assumption12_2` in the partitioned model and (a.e.-)measurability
of the scaled LIML error, `√n (β̂_liml - β) →d N(0, V_β)`, where `β̂_liml` is the `k`-class
estimator at `κ̂ = limlKappaMat` (`result_12_13_k_class_representation_liml`). -/
theorem result_12_19_asymptotic_equivalence_liml_2sls_normal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k₁ k₂ ℓ₂ : ℕ}
    {Y₁ : ℕ → Ω → ℝ}
    {Z₁ : ℕ → Ω → EuclideanSpace ℝ (Fin k₁)}
    {Y₂ : ℕ → Ω → EuclideanSpace ℝ (Fin k₂)}
    {Z₂ : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ₂)}
    {β : EuclideanSpace ℝ (Fin (k₁ + k₂))}
    (h : Assumption12_2 P Y₁
      (fun i ω => WithLp.toLp 2 fun q : Fin (k₁ + k₂) =>
        if hq : q.1 < k₁ then Z₁ i ω ⟨q.1, hq⟩ else Y₂ i ω ⟨q.1 - k₁, by omega⟩)
      (fun i ω => WithLp.toLp 2 fun q : Fin (k₁ + ℓ₂) =>
        if hq : q.1 < k₁ then Z₁ i ω ⟨q.1, hq⟩ else Z₂ i ω ⟨q.1 - k₁, by omega⟩)
      β)
    (hmeas : ∀ n : ℕ, AEMeasurable (fun ω => Real.sqrt (n : ℝ) •
      (kClassEstimator
        (fun n ω => limlKappaMat (fun i : Fin n => Y₁ i.1 ω)
          (Matrix.of fun (i : Fin n) (a : Fin k₁) => Z₁ i.1 ω a)
          (Matrix.of fun (i : Fin n) (j : Fin k₂) => Y₂ i.1 ω j)
          (Matrix.of fun (i : Fin n) (m : Fin ℓ₂) => Z₂ i.1 ω m)) Y₁
        (fun i ω => WithLp.toLp 2 fun q : Fin (k₁ + k₂) =>
          if hq : q.1 < k₁ then Z₁ i ω ⟨q.1, hq⟩ else Y₂ i ω ⟨q.1 - k₁, by omega⟩)
        (fun i ω => WithLp.toLp 2 fun q : Fin (k₁ + ℓ₂) =>
          if hq : q.1 < k₁ then Z₁ i ω ⟨q.1, hq⟩ else Z₂ i ω ⟨q.1 - k₁, by omega⟩)
        n ω - β)) P)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Ξ : Ω' → EuclideanSpace ℝ (Fin (k₁ + k₂))}
    (hΞ : HasLaw Ξ (multivariateGaussian 0 (asympVar2SLS P (Y₁ 0)
      ((fun i ω => WithLp.toLp 2 fun q : Fin (k₁ + k₂) =>
        if hq : q.1 < k₁ then Z₁ i ω ⟨q.1, hq⟩ else Y₂ i ω ⟨q.1 - k₁, by omega⟩) 0)
      ((fun i ω => WithLp.toLp 2 fun q : Fin (k₁ + ℓ₂) =>
        if hq : q.1 < k₁ then Z₁ i ω ⟨q.1, hq⟩ else Z₂ i ω ⟨q.1 - k₁, by omega⟩) 0) β)) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt (n : ℝ) •
        (kClassEstimator
          (fun n ω => limlKappaMat (fun i : Fin n => Y₁ i.1 ω)
            (Matrix.of fun (i : Fin n) (a : Fin k₁) => Z₁ i.1 ω a)
            (Matrix.of fun (i : Fin n) (j : Fin k₂) => Y₂ i.1 ω j)
            (Matrix.of fun (i : Fin n) (m : Fin ℓ₂) => Z₂ i.1 ω m)) Y₁
          (fun i ω => WithLp.toLp 2 fun q : Fin (k₁ + k₂) =>
            if hq : q.1 < k₁ then Z₁ i ω ⟨q.1, hq⟩ else Y₂ i ω ⟨q.1 - k₁, by omega⟩)
          (fun i ω => WithLp.toLp 2 fun q : Fin (k₁ + ℓ₂) =>
            if hq : q.1 < k₁ then Z₁ i ω ⟨q.1, hq⟩ else Z₂ i ω ⟨q.1 - k₁, by omega⟩)
          n ω - β))
      atTop Ξ (fun _ => P) P' := by
  have H := result_12_19_asymptotic_equivalence_liml_2sls h
  dsimp only at H
  obtain ⟨-, -, hκ, -⟩ := H
  exact result_12_19_asymptotic_equivalence_liml_2sls_kclass_normal h _ hκ hmeas hΞ

/-! ### Theorems 12.4, 12.5, and 12.6 (Plug-In, Delta Method & Wald Test) -/

/-- ECON Theorem 12.4.
Consistency of Plug-In 2SLS Parameter Transformations: under `Assumption12_1 P Y₁ X Z β` and
continuity of `r : ℝ^k → ℝ^q` at `β` (implied in particular by `Ch07.Assumption7_3 r β`),
`r(twoSLSEstimator Y₁ X Z n ω) →p r(β)`. -/
theorem theorem_12_4 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k ℓ q : ℕ} {Y₁ : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)} {β : EuclideanSpace ℝ (Fin k)}
    (h : Assumption12_1 P Y₁ X Z β)
    {r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q)}
    (hr : ContinuousAt r β) :
    TendstoInMeasure P (fun n ω => r (twoSLSEstimator Y₁ X Z n ω)) atTop (fun _ => r β) :=
  tendstoInMeasure_comp_continuousAt_const (h := r) hr (theorem_12_1 h).2.2.2.2.2.2.2.1

private lemma aemeasurable_twoSLSEstimator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k ℓ : ℕ}
    {Y₁ : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)} {β : EuclideanSpace ℝ (Fin k)}
    (h : Assumption12_2 P Y₁ X Z β) (n : ℕ) :
    AEMeasurable (twoSLSEstimator Y₁ X Z n) P := by
  let P_lim : Measure (EuclideanSpace ℝ (Fin k)) :=
    multivariateGaussian 0 (asympVar2SLS P (Y₁ 0) (X 0) (Z 0) β)
  have hlaw : HasLaw (id : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)) P_lim P_lim :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hclt := clt_twoSLSEstimator h hlaw
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hconst : twoSLSEstimator Y₁ X Z 0 = fun _ => 0 := by
      ext ω a; simp [twoSLSEstimator, Ch07.sampleCross]
    rw [hconst]; exact aemeasurable_const
  · have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)).ne'
    have hscaled := hclt.forall_aemeasurable n
    have hrec : twoSLSEstimator Y₁ X Z n = fun ω =>
        (Real.sqrt (n : ℝ))⁻¹ • (Real.sqrt (n : ℝ) • (twoSLSEstimator Y₁ X Z n ω - β)) + β := by
      ext ω a; simp [smul_smul, inv_mul_cancel₀ hsn]
    rw [hrec]
    exact ((hscaled.const_smul (Real.sqrt (n : ℝ))⁻¹).add_const β)

private lemma delta_clt_2sls {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {k ℓ q : ℕ} {Y₁ : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)} {β : EuclideanSpace ℝ (Fin k)}
    (h : Assumption12_2 P Y₁ X Z β)
    {r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q)} (hr_meas : Measurable r)
    (hr : Ch07.Assumption7_3 r β)
    {Θ_lim : Ω' → EuclideanSpace ℝ (Fin q)}
    (hΘ : HasLaw Θ_lim (multivariateGaussian 0 (asympVarTheta2SLS P (Y₁ 0) (X 0) (Z 0) β r)) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (r (twoSLSEstimator Y₁ X Z n ω) - r β))
      atTop Θ_lim (fun _ => P) P' := by
  have hVβ_pd := posDef_asympVar2SLS h
  let P_β : Measure (EuclideanSpace ℝ (Fin k)) :=
    multivariateGaussian 0 (asympVar2SLS P (Y₁ 0) (X 0) (Z 0) β)
  have hξ_law : HasLaw (id : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)) P_β P_β :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hconv_β := clt_twoSLSEstimator h hξ_law
  have hV_eq : clmToMatrix (fderiv ℝ r β) * asympVar2SLS P (Y₁ 0) (X 0) (Z 0) β *
      (clmToMatrix (fderiv ℝ r β))ᵀ = asympVarTheta2SLS P (Y₁ 0) (X 0) (Z 0) β r := by
    simp [asympVarTheta2SLS, Ch07.gradTransposed]
  have hΘ' : HasLaw Θ_lim
      (multivariateGaussian 0
        (clmToMatrix (fderiv ℝ r β) * asympVar2SLS P (Y₁ 0) (X 0) (Z 0) β *
          (clmToMatrix (fderiv ℝ r β))ᵀ)) P' := by
    rwa [hV_eq]
  exact Hansen_PSE.Ch08.theorem_8_8_part2
    (aemeasurable_twoSLSEstimator h) hr_meas hr.differentiableAt.hasFDerivAt
    hVβ_pd.posSemidef hξ_law hΘ' hconv_β

/-- ECON Theorem 12.5.
Delta Method and Covariance Consistency for Nonlinear Functions of 2SLS Parameters: under
`Assumption12_2 P Y₁ X Z β`, Borel-measurable `r : ℝ^k → ℝ^q`, and `Ch07.Assumption7_3 r β`:
1. `(asympVarTheta2SLS P (Y₁ 0) (X 0) (Z 0) β r).PosDef`.
2. `√n (r(twoSLSEstimator Y₁ X Z n ω) - r(β)) →d N(0, asympVarTheta2SLS P (Y₁ 0) (X 0) (Z 0) β r)`.
3. `varHatTheta2SLS Y₁ X Z r →p asympVarTheta2SLS P (Y₁ 0) (X 0) (Z 0) β r`. -/
theorem theorem_12_5 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k ℓ q : ℕ} {Y₁ : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)} {β : EuclideanSpace ℝ (Fin k)}
    (h : Assumption12_2 P Y₁ X Z β)
    {r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q)} (hr_meas : Measurable r)
    (hr : Ch07.Assumption7_3 r β) :
    (asympVarTheta2SLS P (Y₁ 0) (X 0) (Z 0) β r).PosDef ∧
      (∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
        {Θ_lim : Ω' → EuclideanSpace ℝ (Fin q)},
        HasLaw Θ_lim (multivariateGaussian 0 (asympVarTheta2SLS P (Y₁ 0) (X 0) (Z 0) β r)) P' →
        TendstoInDistribution
          (fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (r (twoSLSEstimator Y₁ X Z n ω) - r β))
          atTop Θ_lim (fun _ => P) P') ∧
      TendstoInMeasure P (varHatTheta2SLS Y₁ X Z r) atTop
        (fun _ => asympVarTheta2SLS P (Y₁ 0) (X 0) (Z 0) β r) := by
  have hVβ_pd := posDef_asympVar2SLS h
  have hinjR : Function.Injective (Ch07.gradTransposed r β).mulVec :=
    (Ch07.matrix_rank_eq_iff_injective_mulVec _).mp hr.rank_eq
  have hVθ_pd : (asympVarTheta2SLS P (Y₁ 0) (X 0) (Z 0) β r).PosDef := by
    have hc := hVβ_pd.conjTranspose_mul_mul_same hinjR
    rwa [conjTranspose_eq_transpose_of_trivial] at hc
  -- Plug-in covariance consistency V̂_θ →p V_θ
  have hβ_inm := (theorem_12_1 h.toAssumption12_1).2.2.2.2.2.2.2.1
  have hR_inm : TendstoInMeasure P
      (fun n ω => Ch07.gradTransposed r (twoSLSEstimator Y₁ X Z n ω)) atTop
      (fun _ => Ch07.gradTransposed r β) := by
    rw [Ch07.tendstoInMeasure_matrix_iff_entry]
    intro a j
    have hcont : ContinuousAt (fun b => clmToMatrix (fderiv ℝ r b) j a) β :=
      (continuous_clmToMatrix_apply j a).continuousAt.comp hr.continuousAt_fderiv
    exact tendstoInMeasure_comp_continuousAt_const
      (h := fun b => clmToMatrix (fderiv ℝ r b) j a) hcont hβ_inm
  have hV_inm := (theorem_12_3 h).2.2.2
  have hRT_inm : TendstoInMeasure P
      (fun n ω => (Ch07.gradTransposed r (twoSLSEstimator Y₁ X Z n ω))ᵀ) atTop
      (fun _ => (Ch07.gradTransposed r β)ᵀ) := by
    rw [Ch07.tendstoInMeasure_matrix_iff_entry]
    intro i a
    exact (Ch07.tendstoInMeasure_matrix_iff_entry.mp hR_inm) a i
  have hVθ_raw := tendstoInMeasure_matMul_const
    (tendstoInMeasure_matMul_const hRT_inm hV_inm) hR_inm
  have hVθ_inm : TendstoInMeasure P (varHatTheta2SLS Y₁ X Z r) atTop
      (fun _ => asympVarTheta2SLS P (Y₁ 0) (X 0) (Z 0) β r) :=
    hVθ_raw.congr (fun _ => Eventually.of_forall fun _ => rfl)
      (Eventually.of_forall fun _ => rfl)
  exact ⟨hVθ_pd, fun hΘ => delta_clt_2sls h hr_meas hr hΘ, hVθ_inm⟩

private lemma aemeasurable_varHat2SLS_entry {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k ℓ : ℕ}
    {Y₁ : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)} {β : EuclideanSpace ℝ (Fin k)}
    (h : Assumption12_2 P Y₁ X Z β) (n : ℕ) (a b : Fin k) :
    AEMeasurable (fun ω => varHat2SLS Y₁ X Z n ω a b) P := by
  have hY_aem : ∀ i, AEMeasurable (Y₁ i) P :=
    fun i => ((h.ident i).comp measurable_fst).aemeasurable_fst
  have hX_aem : ∀ i, AEMeasurable (X i) P :=
    fun i => ((h.ident i).comp (measurable_fst.comp measurable_snd)).aemeasurable_fst
  have hZ_aem : ∀ i, AEMeasurable (Z i) P :=
    fun i => ((h.ident i).comp (measurable_snd.comp measurable_snd)).aemeasurable_fst
  have h2sls_aem := aemeasurable_twoSLSEstimator h n
  have hres_aem : ∀ i, AEMeasurable (twoSLSResidual Y₁ X Z n i) P := fun i =>
    (hY_aem i).sub <| Finset.aemeasurable_fun_sum Finset.univ fun c _ =>
      ((PiLp.continuous_apply 2 _ c).measurable.comp_aemeasurable h2sls_aem).mul
        ((PiLp.continuous_apply 2 _ c).measurable.comp_aemeasurable (hX_aem i))
  have hZZ_aem : ∀ r s, AEMeasurable (fun ω => sampleCrossMat Z Z n ω r s) P :=
    fun r s => aemeasurable_sampleCrossMat_entry hZ_aem hZ_aem n r s
  have hXZ_aem : ∀ r s, AEMeasurable (fun ω => sampleCrossMat X Z n ω r s) P :=
    fun r s => aemeasurable_sampleCrossMat_entry hX_aem hZ_aem n r s
  have hZX_aem : ∀ r s, AEMeasurable (fun ω => sampleCrossMat Z X n ω r s) P :=
    fun r s => aemeasurable_sampleCrossMat_entry hZ_aem hX_aem n r s
  have hZZinv_aem : ∀ r s, AEMeasurable (fun ω => (sampleCrossMat Z Z n ω)⁻¹ r s) P :=
    fun r s => aemeasurable_matrix_inv_entry hZZ_aem r s
  have hbread_aem : ∀ r s, AEMeasurable (fun ω =>
      (sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹ * sampleCrossMat Z X n ω) r s) P := by
    intro r s
    simp only [Matrix.mul_apply]
    exact Finset.aemeasurable_fun_sum Finset.univ fun c _ =>
      (Finset.aemeasurable_fun_sum Finset.univ fun d _ =>
        (hXZ_aem r d).mul (hZZinv_aem d c)).mul (hZX_aem c s)
  have hMinv_aem : ∀ r s, AEMeasurable (fun ω =>
      (sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹ * sampleCrossMat Z X n ω)⁻¹ r s) P :=
    fun r s => aemeasurable_matrix_inv_entry hbread_aem r s
  have hΩhat_aem : ∀ r s, AEMeasurable (fun ω => omegaHat2SLS Y₁ X Z n ω r s) P := by
    intro r s
    simp only [omegaHat2SLS, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul]
    exact (Finset.aemeasurable_fun_sum (Finset.range n) fun i _ =>
      ((hres_aem i).pow_const 2).mul
        (((PiLp.continuous_apply 2 _ r).measurable.comp_aemeasurable (hZ_aem i)).mul
          ((PiLp.continuous_apply 2 _ s).measurable.comp_aemeasurable (hZ_aem i)))).const_mul _
  have hmul_aem : ∀ {d₁ d₂ d₃ : ℕ} {A : Ω → Matrix (Fin d₁) (Fin d₂) ℝ}
      {B : Ω → Matrix (Fin d₂) (Fin d₃) ℝ},
      (∀ r s, AEMeasurable (fun ω => A ω r s) P) →
      (∀ r s, AEMeasurable (fun ω => B ω r s) P) →
      ∀ r s, AEMeasurable (fun ω => (A ω * B ω) r s) P := by
    intro d₁ d₂ d₃ A B hA hB r s
    simp only [Matrix.mul_apply]
    exact Finset.aemeasurable_fun_sum Finset.univ fun m _ => (hA r m).mul (hB m s)
  have hm1 := hmul_aem hXZ_aem hZZinv_aem
  have hm2 := hmul_aem hm1 hΩhat_aem
  have hm3 := hmul_aem hm2 hZZinv_aem
  have hm4 := hmul_aem hm3 hZX_aem
  exact hmul_aem (hmul_aem hMinv_aem hm4) hMinv_aem a b

private lemma wald_clt_2sls {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {k ℓ q : ℕ} (hq : 0 < q)
    {Y₁ : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)} {β : EuclideanSpace ℝ (Fin k)}
    (h : Assumption12_2 P Y₁ X Z β)
    {r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q)} (hr_meas : Measurable r)
    (hr : Ch07.Assumption7_3 r β)
    {θ₀ : EuclideanSpace ℝ (Fin q)} (hH₀ : r β = θ₀)
    {Q_lim : Ω' → ℝ} (hQ_lim : HasLaw Q_lim (StatLean.MultipleTesting.chiSquared q) P') :
    TendstoInDistribution (waldStatistic2SLS Y₁ X Z r θ₀) atTop Q_lim (fun _ => P) P' := by
  obtain ⟨hVθ_pd, _, hVθ_inm⟩ := (theorem_12_5.{_, 0} h hr_meas hr)
  set Vθ := asympVarTheta2SLS P (Y₁ 0) (X 0) (Z 0) β r
  let P_mv : Measure (EuclideanSpace ℝ (Fin q)) := multivariateGaussian 0 Vθ
  have hZ_law : HasLaw (id : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q)) P_mv P_mv :=
    ⟨aemeasurable_id, Measure.map_id⟩
  let Zn : ℕ → Ω → EuclideanSpace ℝ (Fin q) :=
    fun n ω => Real.sqrt (n : ℝ) • (r (twoSLSEstimator Y₁ X Z n ω) - θ₀)
  have hZn_clt : TendstoInDistribution Zn atTop id (fun _ => P) P_mv := by
    have hc := delta_clt_2sls h hr_meas hr hZ_law
    rwa [hH₀] at hc
  have hVθ_inv_inm : TendstoInMeasure P (fun n ω => (varHatTheta2SLS Y₁ X Z r n ω)⁻¹)
      atTop (fun _ => Vθ⁻¹) :=
    tendstoInMeasure_comp_continuousAt_const (h := Inv.inv)
      (Ch07.continuousAt_inv_of_posDef hVθ_pd) hVθ_inm
  let matToVec : Matrix (Fin q) (Fin q) ℝ → EuclideanSpace ℝ (Fin q × Fin q) :=
    fun M => WithLp.toLp 2 fun p => M p.1 p.2
  let vecToMat : EuclideanSpace ℝ (Fin q × Fin q) → Matrix (Fin q) (Fin q) ℝ :=
    fun v => Matrix.of fun i j => v (i, j)
  have hvm_cont : Continuous vecToMat :=
    continuous_pi fun i => continuous_pi fun j => PiLp.continuous_apply 2 _ (i, j)
  have hB_inm : TendstoInMeasure P (fun n ω => matToVec (varHatTheta2SLS Y₁ X Z r n ω)⁻¹)
      atTop (fun _ => matToVec Vθ⁻¹) := by
    rw [tendstoInMeasure_euclideanSpace_iff_coord]
    intro p
    exact (Ch07.tendstoInMeasure_matrix_iff_entry.mp hVθ_inv_inm) p.1 p.2
  have hVθ_entry_aem : ∀ n i j, AEMeasurable (fun ω => varHatTheta2SLS Y₁ X Z r n ω i j) P := by
    intro n i j
    have h2sls_aem := aemeasurable_twoSLSEstimator h n
    have hR_aem : ∀ (a : Fin k) (c : Fin q),
        AEMeasurable (fun ω => Ch07.gradTransposed r (twoSLSEstimator Y₁ X Z n ω) a c) P :=
      fun a c => (measurable_clmToMatrix_fderiv_apply r c a).comp_aemeasurable h2sls_aem
    simp only [varHatTheta2SLS, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.aemeasurable_fun_sum Finset.univ fun b _ =>
      (Finset.aemeasurable_fun_sum Finset.univ fun a _ =>
        (hR_aem a i).mul (aemeasurable_varHat2SLS_entry h n a b)).mul (hR_aem b j)
  have hB_aem : ∀ n, AEMeasurable (fun ω => matToVec (varHatTheta2SLS Y₁ X Z r n ω)⁻¹) P := by
    intro n
    have hVvec_aem : AEMeasurable (fun ω => matToVec (varHatTheta2SLS Y₁ X Z r n ω)) P :=
      (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable
        (AEMeasurable.of_eval fun p => hVθ_entry_aem n p.1 p.2)
    let invVec : EuclideanSpace ℝ (Fin q × Fin q) → EuclideanSpace ℝ (Fin q × Fin q) :=
      fun v => matToVec (vecToMat v)⁻¹
    have hinvVec_meas : Measurable invVec := by
      refine (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun p => ?_)
      have heq : (fun v : EuclideanSpace ℝ (Fin q × Fin q) => (vecToMat v)⁻¹ p.1 p.2) =
          fun v => ((vecToMat v).det)⁻¹ * (vecToMat v).adjugate p.1 p.2 := by
        ext v; simp [Matrix.inv_def, Ring.inverse_eq_inv]
      rw [heq]
      exact hvm_cont.matrix_det.measurable.inv.mul
        (((continuous_apply p.2).comp ((continuous_apply p.1).comp hvm_cont.matrix_adjugate)).measurable)
    have hcomp_eq : (fun ω => matToVec (varHatTheta2SLS Y₁ X Z r n ω)⁻¹) =
        fun ω => invVec (matToVec (varHatTheta2SLS Y₁ X Z r n ω)) := by
      ext ω p
      have hvm : vecToMat (matToVec (varHatTheta2SLS Y₁ X Z r n ω)) =
          varHatTheta2SLS Y₁ X Z r n ω := by ext i j; rfl
      dsimp [invVec]; rw [hvm]
    rw [hcomp_eq]
    exact hinvVec_meas.comp_aemeasurable hVvec_aem
  let qform : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q × Fin q) → ℝ :=
    fun p => p.1.ofLp ⬝ᵥ ((vecToMat p.2) *ᵥ p.1.ofLp)
  have hqf_cont : Continuous qform := by
    simp only [qform, vecToMat, dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
    refine continuous_finsetSum Finset.univ fun i _ =>
      continuous_finsetSum Finset.univ fun j _ => ?_
    exact ((PiLp.continuous_apply 2 _ i).comp continuous_fst).mul
      (((PiLp.continuous_apply 2 _ (i, j)).comp continuous_snd).mul
        ((PiLp.continuous_apply 2 _ j).comp continuous_fst))
  have hqf_clt := hZn_clt.continuous_comp_prodMk_of_tendstoInMeasure_const hqf_cont hB_inm hB_aem
  have hW_eq : (fun n ω => qform (Zn n ω, matToVec (varHatTheta2SLS Y₁ X Z r n ω)⁻¹)) =
      waldStatistic2SLS Y₁ X Z r θ₀ := by
    ext n ω
    simp only [qform, Zn, matToVec, vecToMat, waldStatistic2SLS, dotProduct, Matrix.mulVec,
      Matrix.of_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg n)
    calc (Real.sqrt (n : ℝ) * (r (twoSLSEstimator Y₁ X Z n ω) - θ₀) i) *
            ((varHatTheta2SLS Y₁ X Z r n ω)⁻¹ i j *
              (Real.sqrt (n : ℝ) * (r (twoSLSEstimator Y₁ X Z n ω) - θ₀) j))
        = (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) *
            ((r (twoSLSEstimator Y₁ X Z n ω) - θ₀) i *
              ((varHatTheta2SLS Y₁ X Z r n ω)⁻¹ i j *
                (r (twoSLSEstimator Y₁ X Z n ω) - θ₀) j)) := by ring
      _ = (n : ℝ) * ((r (twoSLSEstimator Y₁ X Z n ω) - θ₀) i *
            ((varHatTheta2SLS Y₁ X Z r n ω)⁻¹ i j *
              (r (twoSLSEstimator Y₁ X Z n ω) - θ₀) j)) := by rw [hsq]
  rw [hW_eq] at hqf_clt
  dsimp only [id] at hqf_clt
  have hlim_fn : (fun z : EuclideanSpace ℝ (Fin q) => qform (z, matToVec Vθ⁻¹)) =
      fun z => ⟪z, Matrix.toEuclideanCLM (𝕜 := ℝ) Vθ⁻¹ z⟫ := by
    ext z
    rw [Matrix.inner_toEuclideanCLM]
    dsimp only [qform, matToVec, vecToMat]; rfl
  rw [hlim_fn] at hqf_clt
  have hchi_law := Hansen_PSE.Ch05.theorem_5_19_hasLaw hq hVθ_pd hZ_law
  dsimp only [id] at hchi_law
  have hmap_eq : P_mv.map (fun z => ⟪z, Matrix.toEuclideanCLM (𝕜 := ℝ) Vθ⁻¹ z⟫) =
      P'.map Q_lim := by
    have hdef : Hansen_PSE.Common.chiSquared q = StatLean.MultipleTesting.chiSquared q := rfl
    change P_mv.map (fun z =>
        ⟪z, Matrix.toEuclideanCLM (𝕜 := ℝ)
          (asympVarTheta2SLS P (Y₁ 0) (X 0) (Z 0) β r)⁻¹ z⟫) = P'.map Q_lim
    rw [hchi_law.map_eq, hdef, hQ_lim.map_eq]
  have : IsProbabilityMeasure
      (P_mv.map (fun z => ⟪z, Matrix.toEuclideanCLM (𝕜 := ℝ) Vθ⁻¹ z⟫)) :=
    isProbabilityMeasure_map_of_aemeasurable hqf_clt.aemeasurable_limit
  have : IsProbabilityMeasure (P'.map Q_lim) :=
    isProbabilityMeasure_map_of_aemeasurable hQ_lim.aemeasurable
  refine ⟨hqf_clt.forall_aemeasurable, hQ_lim.aemeasurable, ?_⟩
  have hpt : (⟨P_mv.map (fun z => ⟪z, Matrix.toEuclideanCLM (𝕜 := ℝ) Vθ⁻¹ z⟫),
      inferInstance⟩ : ProbabilityMeasure ℝ) = ⟨P'.map Q_lim, inferInstance⟩ :=
    Subtype.ext hmap_eq
  rw [← hpt]
  exact hqf_clt.tendsto

/-- ECON Theorem 12.6.
Asymptotic Chi-Square Null Distribution and Asymptotic Size of the 2SLS Wald Test: under `0 < q`,
`Assumption12_2 P Y₁ X Z β`, Borel-measurable `r : ℝ^k → ℝ^q`, `Ch07.Assumption7_3 r β`, and the
null hypothesis `H₀ : r β = θ₀`:
1. `waldStatistic2SLS Y₁ X Z r θ₀ →d χ²_q` (`StatLean.MultipleTesting.chiSquared q`).
2. For any `c, α : ℝ` satisfying `α = 1 - cdf (StatLean.MultipleTesting.chiSquared q) c`,
   `P.real {ω | c < waldStatistic2SLS Y₁ X Z r θ₀ n ω} → α`. -/
theorem theorem_12_6 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k ℓ q : ℕ} (hq : 0 < q)
    {Y₁ : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)} {β : EuclideanSpace ℝ (Fin k)}
    (h : Assumption12_2 P Y₁ X Z β)
    {r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q)} (hr_meas : Measurable r)
    (hr : Ch07.Assumption7_3 r β)
    {θ₀ : EuclideanSpace ℝ (Fin q)} (hH₀ : r β = θ₀) :
    (∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
      {Q_lim : Ω' → ℝ},
      HasLaw Q_lim (StatLean.MultipleTesting.chiSquared q) P' →
      TendstoInDistribution (waldStatistic2SLS Y₁ X Z r θ₀) atTop Q_lim (fun _ => P) P') ∧
    (∀ {c α : ℝ}, α = 1 - ProbabilityTheory.cdf (StatLean.MultipleTesting.chiSquared q) c →
      Tendsto (fun n => P.real {ω | c < waldStatistic2SLS Y₁ X Z r θ₀ n ω}) atTop (𝓝 α)) := by
  refine ⟨fun hQ_lim => wald_clt_2sls hq h hr_meas hr hH₀ hQ_lim, fun {c α} hα => ?_⟩
  have : NeZero q := ⟨hq.ne'⟩
  set χ : Measure ℝ := StatLean.MultipleTesting.chiSquared q
  have hQ_law : HasLaw (id : ℝ → ℝ) χ χ := ⟨aemeasurable_id, Measure.map_id⟩
  have hW_clt := wald_clt_2sls hq h hr_meas hr hH₀ hQ_law
  have hnull_c : (χ.map (id : ℝ → ℝ)) {c} = 0 := by
    rw [Measure.map_id]
    change (ProbabilityTheory.gammaMeasure ((q : ℝ) / 2) (1 / 2)) {c} = 0
    rw [ProbabilityTheory.gammaMeasure, withDensity_apply _ (measurableSet_singleton c),
      Measure.restrict_eq_zero.mpr (measure_singleton c)]
    simp
  have ht_le := tendsto_probReal_Iic_of_tendstoInDistribution hW_clt hnull_c
  rw [Measure.map_id, ← ProbabilityTheory.cdf_eq_real χ c] at ht_le
  have ht_gt : Tendsto (fun n => 1 - P.real {ω | waldStatistic2SLS Y₁ X Z r θ₀ n ω ≤ c})
      atTop (𝓝 (1 - ProbabilityTheory.cdf χ c)) :=
    tendsto_const_nhds.sub ht_le
  rw [← hα] at ht_gt
  refine ht_gt.congr fun n => ?_
  have hW_aem : AEMeasurable (waldStatistic2SLS Y₁ X Z r θ₀ n) P := hW_clt.forall_aemeasurable n
  have hnm : NullMeasurableSet {ω | waldStatistic2SLS Y₁ X Z r θ₀ n ω ≤ c} P :=
    hW_aem.nullMeasurable measurableSet_Iic
  have hcompl : {ω | c < waldStatistic2SLS Y₁ X Z r θ₀ n ω} =
      {ω | waldStatistic2SLS Y₁ X Z r θ₀ n ω ≤ c}ᶜ := by
    ext ω; simp [not_le]
  rw [hcompl, probReal_compl_eq_one_sub₀ hnm]


section Kinal2SLS
set_option autoImplicit true
set_option relaxedAutoImplicit true
open Real
open scoped Nat

/-! ### Theorem 12.7 (Kinal 1980) and Result 12.24 -/

private lemma rank_eq_iff_posDef_and_isUnit {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) :
    X.rank = k ↔ (Xᵀ * X).PosDef ∧ IsUnit (Xᵀ * X).det := by
  constructor
  · intro hrank
    have hker0 : LinearMap.ker X.mulVecLin = ⊥ := by
      have hrr := LinearMap.finrank_range_add_finrank_ker X.mulVecLin
      change X.rank + Module.finrank ℝ (LinearMap.ker X.mulVecLin) =
        Module.finrank ℝ (Fin k → ℝ) at hrr
      rw [hrank, Module.finrank_fin_fun] at hrr
      exact Submodule.finrank_eq_zero.mp (by omega)
    have hpd : (Xᵀ * X).PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨?_, fun v hv => ?_⟩
      · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
          Matrix.transpose_mul, Matrix.transpose_transpose]
      · simp only [star_trivial]
        have hdot : v ⬝ᵥ ((Xᵀ * X) *ᵥ v) = ∑ i : Fin n, ((X *ᵥ v) i) ^ 2 := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
          simp [dotProduct, sq]
        rw [hdot]
        have hXv_ne : X *ᵥ v ≠ 0 := by
          intro h0
          have hmem : v ∈ LinearMap.ker X.mulVecLin := h0
          rw [hker0] at hmem
          exact hv hmem
        obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hXv_ne
        exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
    exact ⟨hpd, isUnit_iff_ne_zero.mpr hpd.det_pos.ne'⟩
  · rintro ⟨_, hdet⟩
    have hunit_mat : IsUnit (Xᵀ * X) := (Matrix.isUnit_iff_isUnit_det (Xᵀ * X)).mpr hdet
    have hrg : (Xᵀ * X).rank = k := by simpa using Matrix.rank_of_isUnit (Xᵀ * X) hunit_mat
    rwa [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.rank_conjTranspose_mul_self] at hrg

/-- FWL representation of the endogenous subvector of 2SLS: when `Z = stackCols Z₁ Z₂` has
`(Zᵀ * Z).PosDef` and `W := projMat (annihMat Z₁ * Z₂) * Y₂` has `(Wᵀ * W).PosDef`, the
endogenous 2SLS subvector equals `(Wᵀ * W)⁻¹ *ᵥ (Wᵀ *ᵥ Y₁)` (equation (12.32)). -/
private lemma twoSLSMat_endog_eq_fwl {n k₁ k₂ ℓ₂ : ℕ}
    (Y₁ : Fin n → ℝ) (Z₁ : Matrix (Fin n) (Fin k₁) ℝ)
    (Y₂ : Matrix (Fin n) (Fin k₂) ℝ) (Z₂ : Matrix (Fin n) (Fin ℓ₂) ℝ)
    (hZZ : ((stackCols Z₁ Z₂)ᵀ * stackCols Z₁ Z₂).PosDef)
    (hWW : ((projMat (annihMat Z₁ * Z₂) * Y₂)ᵀ * (projMat (annihMat Z₁ * Z₂) * Y₂)).PosDef) :
    let Z := stackCols Z₁ Z₂
    let X := stackCols Z₁ Y₂
    let W := projMat (annihMat Z₁ * Z₂) * Y₂
    ∀ j : Fin k₂,
      twoSLSMat X Z Y₁ (Fin.natAdd k₁ j) = ((Wᵀ * W)⁻¹ *ᵥ (Wᵀ *ᵥ Y₁)) j := by
  intro Z X W
  obtain ⟨hZ₁_pd, hZ₂t_pd, _, hPZ_eq, _⟩ := instrument_proj_decomp Z₁ Z₂ hZZ
  set Z₂_tilde := annihMat Z₁ * Z₂
  set P₂ := projMat Z₂_tilde
  have hZ₁_det : IsUnit (Z₁ᵀ * Z₁).det := (Matrix.isUnit_iff_isUnit_det _).mp hZ₁_pd.isUnit
  have hZ₂t_det : IsUnit (Z₂_tildeᵀ * Z₂_tilde).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hZ₂t_pd.isUnit
  have hP₁_symm : (projMat Z₁)ᵀ = projMat Z₁ := by
    unfold projMat
    have hs : ((Z₁ᵀ * Z₁)⁻¹)ᵀ = (Z₁ᵀ * Z₁)⁻¹ := by
      rw [← conjTranspose_eq_transpose_of_trivial]; exact hZ₁_pd.inv.isHermitian
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hs, Matrix.mul_assoc]
  have hP₁_idem : projMat Z₁ * projMat Z₁ = projMat Z₁ := by
    unfold projMat
    calc (Z₁ * (Z₁ᵀ * Z₁)⁻¹ * Z₁ᵀ) * (Z₁ * (Z₁ᵀ * Z₁)⁻¹ * Z₁ᵀ)
        = Z₁ * ((Z₁ᵀ * Z₁)⁻¹ * (Z₁ᵀ * Z₁)) * (Z₁ᵀ * Z₁)⁻¹ * Z₁ᵀ := by simp only [Matrix.mul_assoc]
      _ = Z₁ * (Z₁ᵀ * Z₁)⁻¹ * Z₁ᵀ := by rw [Matrix.nonsing_inv_mul _ hZ₁_det, Matrix.mul_one]
  have hP₁_Z₁ : projMat Z₁ * Z₁ = Z₁ := by
    unfold projMat
    calc Z₁ * (Z₁ᵀ * Z₁)⁻¹ * Z₁ᵀ * Z₁
        = Z₁ * ((Z₁ᵀ * Z₁)⁻¹ * (Z₁ᵀ * Z₁)) := by simp only [Matrix.mul_assoc]
      _ = Z₁ := by rw [Matrix.nonsing_inv_mul _ hZ₁_det, Matrix.mul_one]
  have hM₁_symm : (annihMat Z₁)ᵀ = annihMat Z₁ := by
    unfold annihMat; rw [Matrix.transpose_sub, Matrix.transpose_one, hP₁_symm]
  have hM₁_Z₁ : annihMat Z₁ * Z₁ = 0 := by
    unfold annihMat; rw [Matrix.sub_mul, Matrix.one_mul, hP₁_Z₁, sub_self]
  have hP₂_symm : P₂ᵀ = P₂ := by
    dsimp [P₂, projMat]
    have hs : ((Z₂_tildeᵀ * Z₂_tilde)⁻¹)ᵀ = (Z₂_tildeᵀ * Z₂_tilde)⁻¹ := by
      rw [← conjTranspose_eq_transpose_of_trivial]; exact hZ₂t_pd.inv.isHermitian
    rw [Matrix.transpose_mul (Z₂_tilde * (Z₂_tildeᵀ * Z₂_tilde)⁻¹) Z₂_tildeᵀ,
      Matrix.transpose_transpose Z₂_tilde,
      Matrix.transpose_mul Z₂_tilde (Z₂_tildeᵀ * Z₂_tilde)⁻¹, hs, ← Matrix.mul_assoc]
  have hP₂_idem : P₂ * P₂ = P₂ := by
    dsimp [P₂, projMat]
    calc (Z₂_tilde * (Z₂_tildeᵀ * Z₂_tilde)⁻¹ * Z₂_tildeᵀ) *
            (Z₂_tilde * (Z₂_tildeᵀ * Z₂_tilde)⁻¹ * Z₂_tildeᵀ)
        = Z₂_tilde * ((Z₂_tildeᵀ * Z₂_tilde)⁻¹ * (Z₂_tildeᵀ * Z₂_tilde)) *
            (Z₂_tildeᵀ * Z₂_tilde)⁻¹ * Z₂_tildeᵀ := by simp only [Matrix.mul_assoc]
      _ = Z₂_tilde * (Z₂_tildeᵀ * Z₂_tilde)⁻¹ * Z₂_tildeᵀ := by
            rw [Matrix.nonsing_inv_mul _ hZ₂t_det, Matrix.mul_one]
  have hP₂_Z₁ : P₂ * Z₁ = 0 := by
    dsimp [P₂, projMat, Z₂_tilde]
    rw [Matrix.transpose_mul, hM₁_symm, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.mul_assoc Z₂ᵀ (annihMat Z₁) Z₁, hM₁_Z₁,
      Matrix.mul_zero, Matrix.mul_zero, Matrix.mul_zero]
  have hPZ_symm : (projMat Z)ᵀ = projMat Z := by
    rw [hPZ_eq, Matrix.transpose_add, hP₁_symm, hP₂_symm]
  have hPZ_Z₁ : projMat Z * Z₁ = Z₁ := by
    rw [hPZ_eq, Matrix.add_mul, hP₁_Z₁, hP₂_Z₁, add_zero]
  set K_mat := Xᵀ * projMat Z * X
  have hK_pd : K_mat.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun c hc => ?_⟩
    · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
      dsimp [K_mat]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hPZ_symm,
        Matrix.mul_assoc]
    · simp only [star_trivial]
      let c₁ : Fin k₁ → ℝ := fun a => c (Fin.castAdd k₂ a)
      let c₂ : Fin k₂ → ℝ := fun b => c (Fin.natAdd k₁ b)
      have hXc : X *ᵥ c = Z₁ *ᵥ c₁ + Y₂ *ᵥ c₂ := stackCols_mulVec Z₁ Y₂ c
      set u₁ : Fin n → ℝ := Z₁ *ᵥ c₁ + projMat Z₁ *ᵥ (Y₂ *ᵥ c₂)
      set u₂ : Fin n → ℝ := W *ᵥ c₂
      have hquad : c ⬝ᵥ (K_mat *ᵥ c) = u₁ ⬝ᵥ u₁ + u₂ ⬝ᵥ u₂ := by
        have h1 : c ⬝ᵥ (K_mat *ᵥ c) = (X *ᵥ c) ⬝ᵥ (projMat Z *ᵥ (X *ᵥ c)) := by
          dsimp [K_mat]
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
        rw [h1, hXc, hPZ_eq, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_add,
          Matrix.mulVec_mulVec c₁ (projMat Z₁) Z₁, hP₁_Z₁,
          Matrix.mulVec_mulVec c₁ P₂ Z₁, hP₂_Z₁, Matrix.zero_mulVec, zero_add]
        have hu₂_dot : u₂ ⬝ᵥ u₂ = (Y₂ *ᵥ c₂) ⬝ᵥ (P₂ *ᵥ (Y₂ *ᵥ c₂)) := by
          dsimp [u₂, W]
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
            hP₂_symm, Matrix.mulVec_mulVec, hP₂_idem, dotProduct_comm]
        have hcross1 : (Z₁ *ᵥ c₁) ⬝ᵥ (P₂ *ᵥ (Y₂ *ᵥ c₂)) = 0 := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hP₂_symm,
            Matrix.mulVec_mulVec, hP₂_Z₁, Matrix.zero_mulVec, zero_dotProduct]
        have hcross2 : (Z₁ *ᵥ c₁) ⬝ᵥ (projMat Z₁ *ᵥ (Y₂ *ᵥ c₂)) = (Z₁ *ᵥ c₁) ⬝ᵥ (Y₂ *ᵥ c₂) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hP₁_symm,
            Matrix.mulVec_mulVec, hP₁_Z₁]
        have hP₁_quad : (projMat Z₁ *ᵥ (Y₂ *ᵥ c₂)) ⬝ᵥ (projMat Z₁ *ᵥ (Y₂ *ᵥ c₂)) =
            (Y₂ *ᵥ c₂) ⬝ᵥ (projMat Z₁ *ᵥ (Y₂ *ᵥ c₂)) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hP₁_symm,
            Matrix.mulVec_mulVec, hP₁_idem, dotProduct_comm]
        dsimp [u₁]
        simp only [add_dotProduct, dotProduct_add, hcross1, hcross2, hP₁_quad, hu₂_dot]
        have hc1 : (Y₂ *ᵥ c₂) ⬝ᵥ (Z₁ *ᵥ c₁) = (Z₁ *ᵥ c₁) ⬝ᵥ (Y₂ *ᵥ c₂) := dotProduct_comm _ _
        have hc2 : (projMat Z₁ *ᵥ (Y₂ *ᵥ c₂)) ⬝ᵥ (Z₁ *ᵥ c₁) = (Z₁ *ᵥ c₁) ⬝ᵥ (Y₂ *ᵥ c₂) := by
          rw [dotProduct_comm, hcross2]
        linarith
      rw [hquad]
      by_cases hc₂0 : c₂ = 0
      · have hu₂0 : u₂ ⬝ᵥ u₂ = 0 := by dsimp [u₂]; rw [hc₂0, Matrix.mulVec_zero, dotProduct_zero]
        have hc₁_ne : c₁ ≠ 0 := by
          intro hc₁0
          apply hc; ext q; change c q = 0
          by_cases hq : q.1 < k₁
          · exact congrFun hc₁0 ⟨q.1, hq⟩
          · have hj := congrFun hc₂0 ⟨q.1 - k₁, by omega⟩
            have hq_eq : Fin.natAdd k₁ ⟨q.1 - k₁, by omega⟩ = q := by ext; simp; omega
            change c (Fin.natAdd k₁ ⟨q.1 - k₁, by omega⟩) = 0 at hj
            rwa [hq_eq] at hj
        have hu₁_eq : u₁ = Z₁ *ᵥ c₁ := by
          dsimp [u₁]; rw [hc₂0, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]
        have hp : 0 < u₁ ⬝ᵥ u₁ := by
          rw [hu₁_eq]
          have h1 : (Z₁ *ᵥ c₁) ⬝ᵥ (Z₁ *ᵥ c₁) = c₁ ⬝ᵥ ((Z₁ᵀ * Z₁) *ᵥ c₁) := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
              dotProduct_comm]
          rw [h1]
          simpa [star_trivial] using hZ₁_pd.dotProduct_mulVec_pos hc₁_ne
        linarith
      · have hp1 : 0 ≤ u₁ ⬝ᵥ u₁ := Finset.sum_nonneg fun i _ => mul_self_nonneg _
        have hp2 : 0 < u₂ ⬝ᵥ u₂ := by
          have h1 : u₂ ⬝ᵥ u₂ = c₂ ⬝ᵥ ((Wᵀ * W) *ᵥ c₂) := by
            dsimp only [u₂]
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
              dotProduct_comm]
          rw [h1]
          dsimp only [W]
          simpa [star_trivial] using hWW.dotProduct_mulVec_pos hc₂0
        linarith
  have hWW_det : IsUnit (Wᵀ * W).det := (Matrix.isUnit_iff_isUnit_det _).mp hWW.isUnit
  set β₂_hat : Fin k₂ → ℝ := (Wᵀ * W)⁻¹ *ᵥ (Wᵀ *ᵥ Y₁)
  set β₁_hat : Fin k₁ → ℝ := (Z₁ᵀ * Z₁)⁻¹ *ᵥ (Z₁ᵀ *ᵥ (Y₁ - Y₂ *ᵥ β₂_hat))
  let β_stack : Fin (k₁ + k₂) → ℝ :=
    fun q => if h : q.1 < k₁ then β₁_hat ⟨q.1, h⟩ else β₂_hat ⟨q.1 - k₁, by omega⟩
  have hX_β : X *ᵥ β_stack = Z₁ *ᵥ β₁_hat + Y₂ *ᵥ β₂_hat := by
    dsimp [X]; rw [stackCols_mulVec]; congr 1
    · congr 1; ext a; simp [β_stack, a.isLt]
    · congr 1; ext b
      have hb : ¬ ((Fin.natAdd k₁ b).1 < k₁) := by simp
      simp only [β_stack, hb, ↓reduceDIte]
      exact congrArg β₂_hat (by ext; simp)
  have hZ₁_β₁ : Z₁ *ᵥ β₁_hat = projMat Z₁ *ᵥ (Y₁ - Y₂ *ᵥ β₂_hat) := by
    dsimp [β₁_hat, projMat]; simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hres_eq : Y₁ - X *ᵥ β_stack = annihMat Z₁ *ᵥ (Y₁ - Y₂ *ᵥ β₂_hat) := by
    rw [hX_β, hZ₁_β₁]; unfold annihMat; rw [Matrix.sub_mulVec, Matrix.one_mulVec]; abel
  have hnormal : K_mat *ᵥ β_stack = (Xᵀ * projMat Z) *ᵥ Y₁ := by
    suffices h0 : (Xᵀ * projMat Z) *ᵥ (Y₁ - X *ᵥ β_stack) = 0 by
      rw [Matrix.mulVec_sub, sub_eq_zero] at h0
      dsimp [K_mat]; rw [← Matrix.mulVec_mulVec, h0]
    rw [hres_eq]
    ext q
    rw [← Matrix.mulVec_mulVec]
    dsimp [X]; rw [transpose_stackCols_mulVec]
    by_cases hq : q.1 < k₁
    · simp only [hq, ↓reduceDIte]
      have h1 : Z₁ᵀ * projMat Z = Z₁ᵀ := by
        have htr := congrArg Matrix.transpose hPZ_Z₁
        rwa [Matrix.transpose_mul, hPZ_symm] at htr
      have h2 : Z₁ᵀ * annihMat Z₁ = 0 := by
        have htr := congrArg Matrix.transpose hM₁_Z₁
        rwa [Matrix.transpose_mul, hM₁_symm, Matrix.transpose_zero] at htr
      have h0v : Z₁ᵀ *ᵥ (projMat Z *ᵥ (annihMat Z₁ *ᵥ (Y₁ - Y₂ *ᵥ β₂_hat))) = 0 := by
        rw [Matrix.mulVec_mulVec, h1, Matrix.mulVec_mulVec, h2, Matrix.zero_mulVec]
      exact congrFun h0v ⟨q.1, hq⟩
    · simp only [hq, ↓reduceDIte]
      have hPZ_M₁ : projMat Z * annihMat Z₁ = P₂ := by
        have hP₁_M₁ : projMat Z₁ * annihMat Z₁ = 0 := by
          unfold annihMat; rw [Matrix.mul_sub, Matrix.mul_one, hP₁_idem, sub_self]
        have hP₂_P₁ : P₂ * projMat Z₁ = 0 := by
          unfold projMat; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hP₂_Z₁,
            Matrix.zero_mul, Matrix.zero_mul]
        have hP₂_M₁ : P₂ * annihMat Z₁ = P₂ := by
          unfold annihMat; rw [Matrix.mul_sub, Matrix.mul_one, hP₂_P₁, sub_zero]
        rw [hPZ_eq, Matrix.add_mul, hP₁_M₁, hP₂_M₁, zero_add]
      have hWTW_eq : Wᵀ * W = Y₂ᵀ * P₂ * Y₂ := by
        dsimp [W]
        rw [Matrix.transpose_mul, hP₂_symm]
        calc Y₂ᵀ * P₂ * (P₂ * Y₂) = Y₂ᵀ * (P₂ * P₂) * Y₂ := by simp only [Matrix.mul_assoc]
          _ = Y₂ᵀ * P₂ * Y₂ := by rw [hP₂_idem]
      have hWT_eq : Wᵀ = Y₂ᵀ * P₂ := by dsimp [W]; rw [Matrix.transpose_mul, hP₂_symm]
      have h0v : Y₂ᵀ *ᵥ (projMat Z *ᵥ (annihMat Z₁ *ᵥ (Y₁ - Y₂ *ᵥ β₂_hat))) = 0 := by
        rw [Matrix.mulVec_mulVec (Y₁ - Y₂ *ᵥ β₂_hat) (projMat Z) (annihMat Z₁), hPZ_M₁,
          Matrix.mulVec_mulVec, ← hWT_eq, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
          hWT_eq, ← hWTW_eq]
        dsimp [β₂_hat]
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hWW_det, Matrix.one_mulVec,
          ← hWT_eq, sub_self]
      exact congrFun h0v ⟨q.1 - k₁, by omega⟩
  have hK_det : IsUnit K_mat.det := (Matrix.isUnit_iff_isUnit_det _).mp hK_pd.isUnit
  have h2sls_eq : twoSLSMat X Z Y₁ = β_stack := by
    unfold twoSLSMat
    have hK_eq : Xᵀ * Z * (Zᵀ * Z)⁻¹ * Zᵀ * X = K_mat := by
      dsimp [K_mat, projMat]; simp only [Matrix.mul_assoc]
    have hP_eq : Xᵀ * Z * (Zᵀ * Z)⁻¹ * Zᵀ = Xᵀ * projMat Z := by
      dsimp [projMat]; simp only [Matrix.mul_assoc]
    rw [hK_eq, hP_eq, ← hnormal, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hK_det,
      Matrix.one_mulVec]
  intro j
  rw [h2sls_eq]
  have hj : ¬ ((Fin.natAdd k₁ j).1 < k₁) := by simp
  simp only [β_stack, hj, ↓reduceDIte]
  exact congrArg β₂_hat (by ext; simp)

/-- Subspace residual projector `Q = P₂ - projMat (P₂ * Y_sub)` is symmetric, idempotent, has
trace `ℓ₂ - m`, and satisfies `annihMat (P₂ * Y_sub) *ᵥ (P₂ *ᵥ y) = Q *ᵥ y`. -/
private lemma subspace_res_proj_props {n k₁ ℓ₂ m : ℕ} (hmℓ : m ≤ ℓ₂)
    (Z₁ : Matrix (Fin n) (Fin k₁) ℝ) (Z₂ : Matrix (Fin n) (Fin ℓ₂) ℝ)
    (Y_sub : Matrix (Fin n) (Fin m) ℝ)
    (hZZ : ((stackCols Z₁ Z₂)ᵀ * stackCols Z₁ Z₂).PosDef)
    (hW_rank : (projMat (annihMat Z₁ * Z₂) * Y_sub).rank = m) :
    let P₂ := projMat (annihMat Z₁ * Z₂)
    let W_sub := P₂ * Y_sub
    let Q := P₂ - projMat W_sub
    Qᵀ = Q ∧
      Q * Q = Q ∧
      Q.trace = ((ℓ₂ - m : ℕ) : ℝ) ∧
      ∀ y : Fin n → ℝ, annihMat W_sub *ᵥ (P₂ *ᵥ y) = Q *ᵥ y := by
  intro P₂ W_sub Q
  obtain ⟨_, hZ₂t_pd, _, _, _⟩ := instrument_proj_decomp Z₁ Z₂ hZZ
  obtain ⟨hW_pd, hW_det⟩ := (rank_eq_iff_posDef_and_isUnit W_sub).mp hW_rank
  set Z₂_tilde := annihMat Z₁ * Z₂
  have hZ₂t_det : IsUnit (Z₂_tildeᵀ * Z₂_tilde).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hZ₂t_pd.isUnit
  have hP₂_symm : P₂ᵀ = P₂ := by
    dsimp [P₂, projMat]
    have hs : ((Z₂_tildeᵀ * Z₂_tilde)⁻¹)ᵀ = (Z₂_tildeᵀ * Z₂_tilde)⁻¹ := by
      rw [← conjTranspose_eq_transpose_of_trivial]; exact hZ₂t_pd.inv.isHermitian
    rw [Matrix.transpose_mul (Z₂_tilde * (Z₂_tildeᵀ * Z₂_tilde)⁻¹) Z₂_tildeᵀ,
      Matrix.transpose_transpose Z₂_tilde,
      Matrix.transpose_mul Z₂_tilde (Z₂_tildeᵀ * Z₂_tilde)⁻¹, hs, ← Matrix.mul_assoc]
  have hP₂_idem : P₂ * P₂ = P₂ := by
    dsimp [P₂, projMat]
    calc (Z₂_tilde * (Z₂_tildeᵀ * Z₂_tilde)⁻¹ * Z₂_tildeᵀ) *
            (Z₂_tilde * (Z₂_tildeᵀ * Z₂_tilde)⁻¹ * Z₂_tildeᵀ)
        = Z₂_tilde * ((Z₂_tildeᵀ * Z₂_tilde)⁻¹ * (Z₂_tildeᵀ * Z₂_tilde)) *
            (Z₂_tildeᵀ * Z₂_tilde)⁻¹ * Z₂_tildeᵀ := by simp only [Matrix.mul_assoc]
      _ = Z₂_tilde * (Z₂_tildeᵀ * Z₂_tilde)⁻¹ * Z₂_tildeᵀ := by
            rw [Matrix.nonsing_inv_mul _ hZ₂t_det, Matrix.mul_one]
  have hPW_symm : (projMat W_sub)ᵀ = projMat W_sub := by
    dsimp only [projMat]
    have hs : ((W_subᵀ * W_sub)⁻¹)ᵀ = (W_subᵀ * W_sub)⁻¹ := by
      rw [← conjTranspose_eq_transpose_of_trivial]; exact hW_pd.inv.isHermitian
    rw [Matrix.transpose_mul (W_sub * (W_subᵀ * W_sub)⁻¹) W_subᵀ,
      Matrix.transpose_transpose W_sub,
      Matrix.transpose_mul W_sub (W_subᵀ * W_sub)⁻¹, hs, ← Matrix.mul_assoc]
  have hPW_idem : projMat W_sub * projMat W_sub = projMat W_sub := by
    unfold projMat
    calc (W_sub * (W_subᵀ * W_sub)⁻¹ * W_subᵀ) * (W_sub * (W_subᵀ * W_sub)⁻¹ * W_subᵀ)
        = W_sub * ((W_subᵀ * W_sub)⁻¹ * (W_subᵀ * W_sub)) * (W_subᵀ * W_sub)⁻¹ * W_subᵀ := by
            simp only [Matrix.mul_assoc]
      _ = W_sub * (W_subᵀ * W_sub)⁻¹ * W_subᵀ := by
            rw [Matrix.nonsing_inv_mul _ hW_det, Matrix.mul_one]
  have hP₂_W : P₂ * W_sub = W_sub := by
    dsimp [W_sub]; rw [← Matrix.mul_assoc, hP₂_idem]
  have hP₂_PW : P₂ * projMat W_sub = projMat W_sub := by
    unfold projMat
    calc P₂ * (W_sub * (W_subᵀ * W_sub)⁻¹ * W_subᵀ)
        = (P₂ * W_sub) * (W_subᵀ * W_sub)⁻¹ * W_subᵀ := by simp only [Matrix.mul_assoc]
      _ = W_sub * (W_subᵀ * W_sub)⁻¹ * W_subᵀ := by rw [hP₂_W]
  have hPW_P₂ : projMat W_sub * P₂ = projMat W_sub := by
    have htr := congrArg Matrix.transpose hP₂_PW
    rwa [Matrix.transpose_mul, hP₂_symm, hPW_symm] at htr
  have hQ_symm : Qᵀ = Q := by
    dsimp [Q]; rw [Matrix.transpose_sub, hP₂_symm, hPW_symm]
  have hQ_idem : Q * Q = Q := by
    dsimp [Q]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hP₂_idem, hP₂_PW, hPW_P₂, hPW_idem]
    abel
  have hP₂_tr : P₂.trace = (ℓ₂ : ℝ) := by
    dsimp [P₂, projMat]
    rw [Matrix.trace_mul_comm (Z₂_tilde * (Z₂_tildeᵀ * Z₂_tilde)⁻¹) Z₂_tildeᵀ,
      ← Matrix.mul_assoc Z₂_tildeᵀ Z₂_tilde (Z₂_tildeᵀ * Z₂_tilde)⁻¹,
      Matrix.mul_nonsing_inv _ hZ₂t_det, Matrix.trace_one, Fintype.card_fin]
  have hPW_tr : (projMat W_sub).trace = (m : ℝ) := by
    unfold projMat
    rw [Matrix.trace_mul_comm (W_sub * (W_subᵀ * W_sub)⁻¹) W_subᵀ,
      ← Matrix.mul_assoc W_subᵀ W_sub (W_subᵀ * W_sub)⁻¹,
      Matrix.mul_nonsing_inv _ hW_det, Matrix.trace_one, Fintype.card_fin]
  have hQ_tr : Q.trace = ((ℓ₂ - m : ℕ) : ℝ) := by
    dsimp [Q]; rw [Matrix.trace_sub, hP₂_tr, hPW_tr, Nat.cast_sub hmℓ]
  refine ⟨hQ_symm, hQ_idem, hQ_tr, fun y => ?_⟩
  dsimp [annihMat, Q]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec, hPW_P₂, Matrix.sub_mulVec]

/-! ### Inverse Chi-Square & Noncentral Chi-Square Moment Helpers -/

private lemma lintegral_rpow_neg_div_two_chiSquared_lt_top {ν : ℕ} (hν : 0 < ν)
    {r : ℝ} (hr : r < (ν : ℝ)) :
    (∫⁻ q : ℝ, ENNReal.ofReal (q ^ (-r / 2)) ∂(chiSquared ν)) < ⊤ := by
  have hν2 : 0 < (ν : ℝ) / 2 := by positivity
  have hf_meas : Measurable (fun q : ℝ => ENNReal.ofReal (q ^ (-r / 2))) :=
    (measurable_id.pow_const (-r / 2)).ennreal_ofReal
  have hg_meas : Measurable (gammaPDF ((ν : ℝ) / 2) (1 / 2)) :=
    (measurable_gammaPDFReal ((ν : ℝ) / 2) (1 / 2)).ennreal_ofReal
  rw [chiSquared, chiSqReal, gammaMeasure,
    lintegral_withDensity_eq_lintegral_mul volume hg_meas hf_meas]
  simp only [Pi.mul_apply]
  rw [← lintegral_add_compl _ (measurableSet_Ici (a := (0 : ℝ))), compl_Ici]
  have hneg : (∫⁻ q in Iio (0 : ℝ),
      gammaPDF ((ν : ℝ) / 2) (1 / 2) q * ENNReal.ofReal (q ^ (-r / 2))) = 0 := by
    rw [setLIntegral_congr_fun measurableSet_Iio (g := fun _ => 0)]
    · simp
    · intro q hq; dsimp only; rw [gammaPDF_of_neg hq, zero_mul]
  rw [hneg, add_zero, setLIntegral_congr (Ioi_ae_eq_Ici (a := (0 : ℝ))).symm]
  set C : ℝ := (1 / 2 : ℝ) ^ ((ν : ℝ) / 2) / Real.Gamma ((ν : ℝ) / 2)
  have hC_pos : 0 < C := div_pos (by positivity) (Real.Gamma_pos_of_pos hν2)
  have hcongr : (∫⁻ q in Ioi (0 : ℝ),
      gammaPDF ((ν : ℝ) / 2) (1 / 2) q * ENNReal.ofReal (q ^ (-r / 2))) =
      ∫⁻ q in Ioi (0 : ℝ),
        ENNReal.ofReal (C * (q ^ (((ν : ℝ) - r) / 2 - 1) * Real.exp (-(1 / 2 : ℝ) * q))) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun q hq => ?_
    rw [Set.mem_Ioi] at hq
    have hg_nn : 0 ≤ (1 / 2 : ℝ) ^ ((ν : ℝ) / 2) / Real.Gamma ((ν : ℝ) / 2) *
        q ^ ((ν : ℝ) / 2 - 1) * Real.exp (-(1 / 2 * q)) := by
      have : 0 < Real.Gamma ((ν : ℝ) / 2) := Real.Gamma_pos_of_pos hν2
      positivity
    rw [gammaPDF, gammaPDFReal, ite_eq_left hq.le, ← ENNReal.ofReal_mul hg_nn]
    congr 1
    have hpow : q ^ ((ν : ℝ) / 2 - 1) * q ^ (-r / 2) = q ^ (((ν : ℝ) - r) / 2 - 1) := by
      rw [← Real.rpow_add hq]; congr 1; ring
    dsimp [C]
    calc
      (1 / 2 : ℝ) ^ ((ν : ℝ) / 2) / Real.Gamma ((ν : ℝ) / 2) * q ^ ((ν : ℝ) / 2 - 1) *
          Real.exp (-(1 / 2 * q)) * q ^ (-r / 2)
        = (1 / 2 : ℝ) ^ ((ν : ℝ) / 2) / Real.Gamma ((ν : ℝ) / 2) *
            ((q ^ ((ν : ℝ) / 2 - 1) * q ^ (-r / 2)) * Real.exp (-(1 / 2 : ℝ) * q)) := by
          rw [neg_mul]; ring
      _ = _ := by rw [hpow]
  rw [hcongr]
  have hint : IntegrableOn
      (fun q : ℝ => C * (q ^ (((ν : ℝ) - r) / 2 - 1) * Real.exp (-(1 / 2 : ℝ) * q)))
      (Ioi 0) volume := by
    have hbase := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1)
      (s := ((ν : ℝ) - r) / 2 - 1) (b := 1 / 2) (by linarith) (by norm_num) (by norm_num)
    refine IntegrableOn.congr_fun (hbase.const_mul C) (fun q _ => ?_) measurableSet_Ioi
    change C * (q ^ (((ν : ℝ) - r) / 2 - 1) * Real.exp (-(1 / 2 : ℝ) * q ^ (1 : ℝ))) = _
    rw [Real.rpow_one]
  have hnn : ∀ᵐ q ∂volume.restrict (Ioi (0 : ℝ)),
      0 ≤ C * (q ^ (((ν : ℝ) - r) / 2 - 1) * Real.exp (-(1 / 2 : ℝ) * q)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
    rw [Set.mem_Ioi] at hq; positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  exact ENNReal.ofReal_lt_top

private lemma lintegral_rpow_neg_div_two_chiSquared_eq_top {ν : ℕ} (hν : 0 < ν)
    {r : ℝ} (hr : (ν : ℝ) ≤ r) :
    (∫⁻ q : ℝ, ENNReal.ofReal (q ^ (-r / 2)) ∂(chiSquared ν)) = ⊤ := by
  have hν2 : 0 < (ν : ℝ) / 2 := by positivity
  have hΓ : 0 < Real.Gamma ((ν : ℝ) / 2) := Real.Gamma_pos_of_pos hν2
  have hf_meas : Measurable (fun q : ℝ => ENNReal.ofReal (q ^ (-r / 2))) :=
    (measurable_id.pow_const (-r / 2)).ennreal_ofReal
  have hg_meas : Measurable (gammaPDF ((ν : ℝ) / 2) (1 / 2)) :=
    (measurable_gammaPDFReal ((ν : ℝ) / 2) (1 / 2)).ennreal_ofReal
  rw [chiSquared, chiSqReal, gammaMeasure,
    lintegral_withDensity_eq_lintegral_mul volume hg_meas hf_meas]
  set c₀ : ℝ := ((1 / 2 : ℝ) ^ ((ν : ℝ) / 2) / Real.Gamma ((ν : ℝ) / 2)) * Real.exp (-(1 / 2 : ℝ))
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  by_contra hne_top
  have hlt_top : (∫⁻ a, (gammaPDF ((ν : ℝ) / 2) (1 / 2) *
      fun q => ENNReal.ofReal (q ^ (-r / 2))) a) < ⊤ := lt_top_iff_ne_top.mpr hne_top
  let dyad : ℕ → Set ℝ := fun m => Ioc ((2 : ℝ) ^ (-(m + 1 : ℤ))) ((2 : ℝ) ^ (-(m : ℤ)))
  have hdyad_meas : ∀ m, MeasurableSet (dyad m) := fun _ => measurableSet_Ioc
  have hdyad_disj : Pairwise (Disjoint on dyad) := by
    intro m₁ m₂ hne
    wlog hlt : m₁ < m₂ generalizing m₁ m₂
    · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
    refine Set.disjoint_left.mpr fun q hq1 hq2 => ?_
    rw [Set.mem_Ioc] at hq1 hq2
    have hle_exp : (-(m₂ : ℤ)) ≤ -(m₁ + 1 : ℤ) := by omega
    have hpow_le : (2 : ℝ) ^ (-(m₂ : ℤ)) ≤ (2 : ℝ) ^ (-(m₁ + 1 : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hle_exp
    linarith
  have hdyad_lb : ∀ m : ℕ, ENNReal.ofReal (c₀ / 2) ≤
      ∫⁻ q in dyad m, (gammaPDF ((ν : ℝ) / 2) (1 / 2) q * ENNReal.ofReal (q ^ (-r / 2))) := by
    intro m
    have hpt : ∀ q ∈ dyad m, ENNReal.ofReal (c₀ * (2 : ℝ) ^ m) ≤
        gammaPDF ((ν : ℝ) / 2) (1 / 2) q * ENNReal.ofReal (q ^ (-r / 2)) := by
      intro q hq
      rw [Set.mem_Ioc] at hq
      have hq_pos : 0 < q := lt_trans (zpow_pos two_pos _) hq.1
      have hq_le1 : q ≤ 1 := hq.2.trans (by
        have : (-(m : ℤ)) ≤ 0 := by omega
        exact (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) this).trans_eq (by norm_num))
      rw [gammaPDF, gammaPDFReal, ite_eq_left hq_pos.le, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hpow : q ^ ((ν : ℝ) / 2 - 1) * q ^ (-r / 2) = q ^ (((ν : ℝ) - r) / 2 - 1) := by
        rw [← Real.rpow_add hq_pos]; congr 1; ring
      have hexp_ge : Real.exp (-(1 / 2 : ℝ)) ≤ Real.exp (-(1 / 2 * q)) :=
        Real.exp_le_exp.mpr (by linarith)
      have hrpow_ge : (2 : ℝ) ^ m ≤ q ^ (((ν : ℝ) - r) / 2 - 1) := by
        have h1 : q ^ (-1 : ℝ) ≤ q ^ (((ν : ℝ) - r) / 2 - 1) :=
          Real.rpow_le_rpow_of_exponent_ge hq_pos hq_le1 (by linarith)
        rw [Real.rpow_neg_one] at h1
        have h2 : (2 : ℝ) ^ m ≤ q⁻¹ := by
          rw [le_inv_comm₀ (by positivity) hq_pos]
          convert hq.2 using 1
          rw [_root_.zpow_neg, zpow_natCast]
        exact h2.trans h1
      calc
        c₀ * (2 : ℝ) ^ m
          = ((1 / 2 : ℝ) ^ ((ν : ℝ) / 2) / Real.Gamma ((ν : ℝ) / 2)) *
              (Real.exp (-(1 / 2 : ℝ)) * (2 : ℝ) ^ m) := by dsimp [c₀]; ring
        _ ≤ ((1 / 2 : ℝ) ^ ((ν : ℝ) / 2) / Real.Gamma ((ν : ℝ) / 2)) *
              (Real.exp (-(1 / 2 * q)) * q ^ (((ν : ℝ) - r) / 2 - 1)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul hexp_ge hrpow_ge (by positivity) (by positivity)
        _ = (1 / 2 : ℝ) ^ ((ν : ℝ) / 2) / Real.Gamma ((ν : ℝ) / 2) * q ^ ((ν : ℝ) / 2 - 1) *
              Real.exp (-(1 / 2 * q)) * q ^ (-r / 2) := by
            rw [← hpow]; ring
    have hvol : volume (dyad m) = ENNReal.ofReal ((2 : ℝ) ^ (-(m + 1 : ℤ))) := by
      dsimp [dyad]; rw [Real.volume_Ioc]; congr 1
      have h1 : (2 : ℝ) ^ (-(m : ℤ)) = 2 * (2 : ℝ) ^ (-(m + 1 : ℤ)) := by
        rw [show (-(m : ℤ)) = 1 + (-(m + 1 : ℤ)) by omega, zpow_add₀ two_ne_zero, zpow_one]
      linarith
    calc
      ENNReal.ofReal (c₀ / 2)
        = ENNReal.ofReal (c₀ * (2 : ℝ) ^ m) * ENNReal.ofReal ((2 : ℝ) ^ (-(m + 1 : ℤ))) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
            have hcancel : (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m + 1 : ℤ)) = 1 / 2 := by
              rw [← zpow_natCast (2 : ℝ) m, ← zpow_add₀ two_ne_zero,
                show (m : ℤ) + -(m + 1 : ℤ) = -1 by omega]
              norm_num
            calc c₀ / 2 = c₀ * (1 / 2) := by ring
              _ = c₀ * ((2 : ℝ) ^ m * (2 : ℝ) ^ (-(m + 1 : ℤ))) := by rw [hcancel]
              _ = c₀ * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m + 1 : ℤ)) := by ring
      _ = ∫⁻ _q in dyad m, ENNReal.ofReal (c₀ * (2 : ℝ) ^ m) := by simp [hvol]
      _ ≤ ∫⁻ q in dyad m, (gammaPDF ((ν : ℝ) / 2) (1 / 2) q * ENNReal.ofReal (q ^ (-r / 2))) :=
          setLIntegral_mono' (hdyad_meas m) hpt
  have hall_M : ∀ M : ℕ, (M : ℝ) * (c₀ / 2) ≤
      (∫⁻ a, (gammaPDF ((ν : ℝ) / 2) (1 / 2) *
        fun q => ENNReal.ofReal (q ^ (-r / 2))) a).toReal := by
    intro M
    have hsum_le : ∑ m ∈ Finset.range M, ENNReal.ofReal (c₀ / 2) ≤
        ∫⁻ a, (gammaPDF ((ν : ℝ) / 2) (1 / 2) *
          fun q => ENNReal.ofReal (q ^ (-r / 2))) a := by
      calc
        ∑ m ∈ Finset.range M, ENNReal.ofReal (c₀ / 2)
          ≤ ∑ m ∈ Finset.range M, ∫⁻ q in dyad m,
              (gammaPDF ((ν : ℝ) / 2) (1 / 2) q * ENNReal.ofReal (q ^ (-r / 2))) :=
            Finset.sum_le_sum fun m _ => hdyad_lb m
        _ = ∫⁻ q in ⋃ m ∈ Finset.range M, dyad m,
              (gammaPDF ((ν : ℝ) / 2) (1 / 2) q * ENNReal.ofReal (q ^ (-r / 2))) :=
            (lintegral_biUnion_finset (hdyad_disj.set_pairwise _) (fun m _ => hdyad_meas m) _).symm
        _ ≤ ∫⁻ a, (gammaPDF ((ν : ℝ) / 2) (1 / 2) *
              fun q => ENNReal.ofReal (q ^ (-r / 2))) a := setLIntegral_le_lintegral _ _
    rw [Finset.sum_const, Finset.card_range, ← ENNReal.ofReal_nsmul, nsmul_eq_mul] at hsum_le
    exact (ENNReal.ofReal_le_iff_le_toReal hlt_top.ne).mp hsum_le
  obtain ⟨M, hM⟩ := exists_nat_gt
    ((∫⁻ a, (gammaPDF ((ν : ℝ) / 2) (1 / 2) *
      fun q => ENNReal.ofReal (q ^ (-r / 2))) a).toReal / (c₀ / 2))
  have hgt : (∫⁻ a, (gammaPDF ((ν : ℝ) / 2) (1 / 2) *
      fun q => ENNReal.ofReal (q ^ (-r / 2))) a).toReal < (M : ℝ) * (c₀ / 2) :=
    (div_lt_iff₀ (half_pos hc₀_pos)).mp hM
  linarith [hall_M M]

private lemma lintegral_rpow_neg_div_two_noncentralChiSquared_le {ν : ℕ} (hν : 0 < ν)
    (l : ℝ≥0) {r : ℝ} (hr0 : 0 ≤ r) :
    (∫⁻ q : ℝ, ENNReal.ofReal (q ^ (-r / 2)) ∂(StatLean.HypothesisTesting.noncentralChiSquared ν l)) ≤
      ∫⁻ q : ℝ, ENNReal.ofReal (q ^ (-r / 2)) ∂(chiSquared ν) := by
  have hf_meas : Measurable (fun q : ℝ => ENNReal.ofReal (q ^ (-r / 2))) :=
    (measurable_id.pow_const (-r / 2)).ennreal_ofReal
  have hstep : ∀ m : ℕ,
      (∫⁻ q : ℝ, ENNReal.ofReal (q ^ (-r / 2)) ∂(chiSquared (ν + 2 * m))) ≤
        ∫⁻ q : ℝ, ENNReal.ofReal (q ^ (-r / 2)) ∂(chiSquared ν) := by
    intro m
    let P_m := Measure.pi (fun _ : Fin (ν + 2 * m) => gaussianReal 0 1)
    let Z : Fin (ν + 2 * m) → (Fin (ν + 2 * m) → ℝ) → ℝ := fun i ω => ω i
    have hZ_indep : iIndepFun Z P_m := iIndepFun_pi fun _ => measurable_id.aemeasurable
    have hZ_law : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P_m :=
      fun i => ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
    let S_all : (Fin (ν + 2 * m) → ℝ) → ℝ := fun ω => ∑ i : Fin (ν + 2 * m), (ω i) ^ 2
    have hS_all_law : HasLaw S_all (chiSquared (ν + 2 * m)) P_m :=
      Hansen_PSE.Ch05.theorem_5_18 (by omega) hZ_indep hZ_law
    let emb : Fin ν ↪o Fin (ν + 2 * m) := Fin.castLEOrderEmb (by omega)
    let S_sub : (Fin (ν + 2 * m) → ℝ) → ℝ := fun ω => ∑ j : Fin ν, (ω (emb j)) ^ 2
    have hS_sub_law : HasLaw S_sub (chiSquared ν) P_m :=
      Hansen_PSE.Ch05.theorem_5_18 hν (hZ_indep.precomp emb.injective) (fun j => hZ_law (emb j))
    rw [← hS_all_law.map_eq, ← hS_sub_law.map_eq,
      lintegral_map' hf_meas.aemeasurable hS_all_law.aemeasurable,
      lintegral_map' hf_meas.aemeasurable hS_sub_law.aemeasurable]
    have hpos_ae : ∀ᵐ ω ∂P_m, 0 < S_sub ω := by
      have h0 : P_m {ω | S_sub ω ≤ 0} = 0 := by
        have hS_meas : Measurable S_sub :=
          Finset.measurable_sum Finset.univ fun j _ => (measurable_pi_apply (emb j)).pow_const 2
        change P_m (S_sub ⁻¹' Iic 0) = 0
        rw [← Measure.map_apply hS_meas measurableSet_Iic, hS_sub_law.map_eq]
        exact chiSqReal_Iic_zero (Nat.cast_pos.mpr hν)
      rw [ae_iff]
      have hset : {ω | ¬ 0 < S_sub ω} = {ω | S_sub ω ≤ 0} := by ext ω; simp
      rw [hset]; exact h0
    refine lintegral_mono_ae ?_
    filter_upwards [hpos_ae] with ω hω_pos
    refine ENNReal.ofReal_le_ofReal ?_
    have hle_sum : S_sub ω ≤ S_all ω := by
      dsimp [S_sub, S_all]
      have himg : (∑ j : Fin ν, (ω (emb j)) ^ 2) =
          ∑ i ∈ Finset.univ.image emb, (ω i) ^ 2 :=
        (Finset.sum_image (f := fun i => (ω i) ^ 2) (s := Finset.univ)
          fun _ _ _ _ h => emb.injective h).symm
      rw [himg]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
    exact Real.rpow_le_rpow_of_nonpos hω_pos hle_sum (by linarith)
  rw [noncentralChiSquared_eq_poisson_bind_chiSquared hν l,
    Measure.lintegral_bind Measurable.of_discrete.aemeasurable hf_meas.aemeasurable]
  calc
    (∫⁻ m : ℕ, ∫⁻ q, ENNReal.ofReal (q ^ (-r / 2)) ∂(chiSquared (ν + 2 * m)) ∂(poissonMeasure (l / 2)))
      ≤ ∫⁻ _m : ℕ, (∫⁻ q, ENNReal.ofReal (q ^ (-r / 2)) ∂(chiSquared ν)) ∂(poissonMeasure (l / 2)) :=
        lintegral_mono hstep
    _ = ∫⁻ q, ENNReal.ofReal (q ^ (-r / 2)) ∂(chiSquared ν) := by simp [measure_univ]

private lemma lintegral_rpow_neg_div_two_noncentralChiSquared_eq_top {ν : ℕ} (hν : 0 < ν)
    (l : ℝ≥0) {r : ℝ} (hr : (ν : ℝ) ≤ r) :
    (∫⁻ q : ℝ, ENNReal.ofReal (q ^ (-r / 2)) ∂(StatLean.HypothesisTesting.noncentralChiSquared ν l)) = ⊤ := by
  have heq_nc : StatLean.HypothesisTesting.noncentralChiSquared ν l = ncChiSqReal (ν : ℝ) l := by
    rw [noncentralChiSquared_eq_poisson_bind_chiSquared hν l, ncChiSqReal]
    congr 1; funext i; change chiSqReal _ = chiSqReal _; congr 1; push_cast; rfl
  rw [heq_nc, ncChiSqReal_eq_sum, lintegral_sum_measure, ENNReal.tsum_eq_top_of_eq_top]
  refine ⟨0, ?_⟩
  rw [lintegral_smul_measure, smul_eq_mul]
  simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
  change ENNReal.ofReal (Real.exp (-(l : ℝ) / 2)) *
      (∫⁻ q, ENNReal.ofReal (q ^ (-r / 2)) ∂(chiSqReal ((ν : ℝ) + 2 * (0 : ℕ)))) = ⊤
  simp only [Nat.cast_zero, mul_zero, add_zero]
  change ENNReal.ofReal (Real.exp (-(l : ℝ) / 2)) *
      (∫⁻ q, ENNReal.ofReal (q ^ (-r / 2)) ∂(chiSquared ν)) = ⊤
  rw [lintegral_rpow_neg_div_two_chiSquared_eq_top hν hr,
    ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne']

private lemma hasLaw_norm_sq_symm_idempotent_noncentral
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n ν : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ_symm : Qᵀ = Q) (hQ_idem : Q * Q = Q) (hQ_tr : Q.trace = (ν : ℝ))
    (μ : EuclideanSpace ℝ (Fin n)) {z : Ω → EuclideanSpace ℝ (Fin n)}
    (hz : HasLaw z (multivariateGaussian μ 1) P) :
    ∃ l : ℝ≥0,
      HasLaw (fun ω => ∑ i : Fin n, ((Q *ᵥ (z ω).ofLp) i) ^ 2)
        (StatLean.HypothesisTesting.noncentralChiSquared ν l) P := by
  classical
  have hQ_herm : Q.IsHermitian := by
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hidem_elem : IsIdempotentElem Q := hQ_idem
  have hspec : spectrum ℝ Q ⊆ ({0, 1} : Set ℝ) := IsIdempotentElem.spectrum_subset ℝ hidem_elem
  set ev := hQ_herm.eigenvalues
  have hev01 : ∀ i : Fin n, ev i = 0 ∨ ev i = 1 := fun i => by
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using
      hspec (hQ_herm.eigenvalues_mem_spectrum_real i)
  set S₁ := Finset.univ.filter (fun i : Fin n => ev i = 1)
  set S₀ := Finset.univ.filter (fun i : Fin n => ev i = 0)
  have hdisj : Disjoint S₁ S₀ := by
    rw [Finset.disjoint_filter]; intro i _ h1 h0; linarith
  have hunion : S₁ ∪ S₀ = Finset.univ := by
    ext i; simp only [S₁, S₀, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact (hev01 i).symm
  have hcard1 : Fintype.card {i : Fin n // ev i = 1} = ν := by
    have htr := hQ_herm.trace_eq_sum_eigenvalues
    change Q.trace = ∑ i : Fin n, ev i at htr
    rw [hQ_tr, ← hunion, Finset.sum_union hdisj] at htr
    have hsum1 : ∑ i ∈ S₁, ev i = (S₁.card : ℝ) := by
      calc ∑ i ∈ S₁, ev i = ∑ _i ∈ S₁, (1 : ℝ) :=
            Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2
        _ = (S₁.card : ℝ) := by simp
    have hsum0 : ∑ i ∈ S₀, ev i = 0 :=
      Finset.sum_eq_zero fun i hi => (Finset.mem_filter.mp hi).2
    rw [hsum1, hsum0, add_zero] at htr
    have hS1_eq : S₁.card = ν := Nat.cast_injective htr.symm
    exact (Fintype.card_subtype _).trans hS1_eq
  let e_sub : Fin ν ≃ {i : Fin n // ev i = 1} := (Fintype.equivFinOfCardEq hcard1).symm
  set U : Matrix (Fin n) (Fin n) ℝ := (hQ_herm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hUtU : star U * U = 1 := hQ_herm.eigenvectorUnitary.prop.1
  have hUt_eq : star U = Uᵀ := Matrix.conjTranspose_eq_transpose_of_trivial U
  let B : Matrix (Fin ν) (Fin n) ℝ := Matrix.of fun r c => Uᵀ (e_sub r).1 c
  have hBBt : B * Bᵀ = 1 := by
    ext r₁ r₂
    have h1 : (B * Bᵀ) r₁ r₂ = (Uᵀ * U) (e_sub r₁).1 (e_sub r₂).1 := by
      simp [B, Matrix.mul_apply, Matrix.transpose_apply]
    rw [h1, ← hUt_eq, hUtU, Matrix.one_apply, Matrix.one_apply]
    by_cases h : r₁ = r₂
    · subst h; simp
    · have hne : (e_sub r₁).1 ≠ (e_sub r₂).1 := fun hc => h (e_sub.injective (Subtype.ext hc))
      simp [hne, h]
  have hnorm_eq : ∀ v : Fin n → ℝ,
      (∑ i : Fin n, ((Q *ᵥ v) i) ^ 2) = ‖WithLp.toLp 2 (B *ᵥ v)‖ ^ 2 := by
    intro v
    have hspec_eq : Q = U * Matrix.diagonal ev * Uᵀ := by
      have hs := hQ_herm.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at hs
      simpa [U, ev, hUt_eq] using hs
    have hQv : (∑ i : Fin n, ((Q *ᵥ v) i) ^ 2) = v ⬝ᵥ (Q *ᵥ v) := by
      have hsq_dot : (∑ i : Fin n, ((Q *ᵥ v) i) ^ 2) = (Q *ᵥ v) ⬝ᵥ (Q *ᵥ v) := by
        simp [dotProduct, sq]
      rw [hsq_dot]
      calc (Q *ᵥ v) ⬝ᵥ (Q *ᵥ v)
          = ((Q *ᵥ v) ᵥ* Qᵀ) ⬝ᵥ v := by rw [Matrix.dotProduct_mulVec, hQ_symm]
        _ = (Q *ᵥ (Q *ᵥ v)) ⬝ᵥ v := by rw [Matrix.vecMul_transpose]
        _ = (Q *ᵥ v) ⬝ᵥ v := by rw [Matrix.mulVec_mulVec, hQ_idem]
        _ = v ⬝ᵥ (Q *ᵥ v) := dotProduct_comm _ _
    rw [hQv, hspec_eq]
    have hdiag : v ⬝ᵥ ((U * Matrix.diagonal ev * Uᵀ) *ᵥ v) =
        ∑ i : Fin n, ev i * ((Uᵀ *ᵥ v) i) ^ 2 := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have hswap : v ⬝ᵥ (U *ᵥ (Matrix.diagonal ev *ᵥ (Uᵀ *ᵥ v))) =
          (Uᵀ *ᵥ v) ⬝ᵥ (Matrix.diagonal ev *ᵥ (Uᵀ *ᵥ v)) := by
        rw [Matrix.dotProduct_mulVec]
        congr 1; rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose]
      rw [hswap]
      simp only [dotProduct, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hdiag, ← hunion, Finset.sum_union hdisj]
    have h0 : ∑ i ∈ S₀, ev i * ((Uᵀ *ᵥ v) i) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [(Finset.mem_filter.mp hi).2, zero_mul]
    have h1 : ∑ i ∈ S₁, ev i * ((Uᵀ *ᵥ v) i) ^ 2 = ∑ i ∈ S₁, ((Uᵀ *ᵥ v) i) ^ 2 :=
      Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2, one_mul]
    rw [h0, add_zero, h1, EuclideanSpace.real_norm_sq_eq]
    have hsub_sum : (∑ i ∈ S₁, ((Uᵀ *ᵥ v) i) ^ 2) =
        ∑ s : {i : Fin n // ev i = 1}, ((Uᵀ *ᵥ v) s.1) ^ 2 :=
      Finset.sum_subtype S₁ (fun i => by simp [S₁]) (fun i => ((Uᵀ *ᵥ v) i) ^ 2)
    rw [hsub_sum, ← Equiv.sum_comp e_sub (fun s => ((Uᵀ *ᵥ v) s.1) ^ 2)]
    refine Finset.sum_congr rfl fun r _ => by simp [B, mulVec, dotProduct]
  set μ_B : EuclideanSpace ℝ (Fin ν) := ProbabilityTheory.matrixToEuclideanCLMRect B μ
  refine ⟨‖μ_B‖₊ ^ 2, ?_⟩
  have hBz : HasLaw (fun ω => ProbabilityTheory.matrixToEuclideanCLMRect B (z ω))
      (multivariateGaussian μ_B 1) P := by
    have h := Ch05.theorem_5_2 0 B Matrix.PosSemidef.one hz
    simpa [zero_add, Matrix.mul_one, hBBt, μ_B] using h
  have hnc := HasLaw.comp
    ⟨(continuous_norm.pow 2).measurable.aemeasurable,
      Hansen_PSE.Ch05.theorem_5_22_part_a ν μ_B⟩ hBz
  refine hnc.congr ?_
  filter_upwards with ω
  dsimp only [Function.comp_apply]
  rw [hnorm_eq (z ω).ofLp]
  rfl

/-! ### FWL Single-Coordinate & Measurability Helpers -/

private def skipIdx {k : ℕ} (j : Fin k) (m : Fin (k - 1)) : Fin k :=
  ⟨if m.1 < j.1 then m.1 else m.1 + 1, by
    have := j.isLt; have := m.isLt; split_ifs <;> omega⟩

private lemma skipIdx_injective {k : ℕ} (j : Fin k) : Function.Injective (skipIdx j) := by
  intro m₁ m₂ h; apply Fin.ext
  have hv := congrArg Fin.val h; dsimp [skipIdx] at hv; split_ifs at hv <;> omega

private lemma skipIdx_ne {k : ℕ} (j : Fin k) (m : Fin (k - 1)) : skipIdx j m ≠ j := by
  intro h; have hv := congrArg Fin.val h; dsimp [skipIdx] at hv; split_ifs at hv <;> omega

private lemma exists_skipIdx_eq {k : ℕ} {j q : Fin k} (hq : q ≠ j) :
    ∃ m : Fin (k - 1), skipIdx j m = q := by
  have hqv : q.1 ≠ j.1 := fun he => hq (Fin.ext he)
  by_cases hlt : q.1 < j.1
  · refine ⟨⟨q.1, by have := j.isLt; omega⟩, ?_⟩; ext; simp [skipIdx, hlt]
  · refine ⟨⟨q.1 - 1, by have := q.isLt; omega⟩, ?_⟩
    ext; dsimp [skipIdx]
    have hnot : ¬ (q.1 - 1 < j.1) := by omega
    rw [ite_eq_right hnot]; omega

private lemma skipIdx_last {d : ℕ} (m : Fin (d + 1 - 1)) :
    skipIdx (Fin.last d) m = ⟨m.1, by omega⟩ := by
  ext; dsimp [skipIdx, Fin.last]
  have hlt : m.1 < d := by omega
  rw [ite_eq_left hlt]

private lemma measurable_nonsing_inv {p : ℕ} :
    Measurable (fun B : Matrix (Fin p) (Fin p) ℝ => B⁻¹) := by
  have hentryB : ∀ (i j : Fin p), Measurable (fun B : Matrix (Fin p) (Fin p) ℝ => B i j) :=
    fun i j => (measurable_pi_apply j).comp (measurable_pi_apply i)
  refine measurable_pi_iff.mpr fun r => measurable_pi_iff.mpr fun c => ?_
  have hfn : (fun B : Matrix (Fin p) (Fin p) ℝ => B⁻¹ r c) =
      fun B => (B.det)⁻¹ * (B.updateRow c (Pi.single r (1 : ℝ))).det := by
    ext B
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, Matrix.adjugate_apply, smul_eq_mul]
  rw [hfn]
  have hdet : Continuous (fun B : Matrix (Fin p) (Fin p) ℝ => B.det) := by fun_prop
  have hupd : Measurable (fun B : Matrix (Fin p) (Fin p) ℝ =>
      B.updateRow c (Pi.single r (1 : ℝ))) := by
    refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
    by_cases h : i = c
    · subst h; simp only [Matrix.updateRow_self]; exact measurable_const
    · simp only [Matrix.updateRow_ne h]; exact hentryB i j
  exact hdet.measurable.inv.mul (hdet.measurable.comp hupd)

private lemma measurable_gram {n m : ℕ} :
    Measurable (fun A : Matrix (Fin n) (Fin m) ℝ => Aᵀ * A) := by
  have hentry : ∀ (i : Fin n) (q : Fin m),
      Measurable (fun A : Matrix (Fin n) (Fin m) ℝ => A i q) :=
    fun i q => (measurable_pi_apply q).comp (measurable_pi_apply i)
  refine measurable_pi_iff.mpr fun r => measurable_pi_iff.mpr fun c => ?_
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.measurable_sum Finset.univ fun i _ => (hentry i r).mul (hentry i c)

private lemma measurable_matEntry {n m : ℕ} (i : Fin n) (q : Fin m) :
    Measurable (fun A : Matrix (Fin n) (Fin m) ℝ => A i q) :=
  (measurable_pi_apply q).comp (measurable_pi_apply i)

private lemma measurable_projMat {n m : ℕ} :
    Measurable (@projMat n m) := by
  have hinv : Measurable (fun A : Matrix (Fin n) (Fin m) ℝ => (Aᵀ * A)⁻¹) :=
    measurable_nonsing_inv.comp measurable_gram
  have hentryA : ∀ (i : Fin n) (q : Fin m),
      Measurable (fun A : Matrix (Fin n) (Fin m) ℝ => A i q) :=
    fun i q => (measurable_pi_apply q).comp (measurable_pi_apply i)
  have hentryInv : ∀ (q₁ q₂ : Fin m),
      Measurable (fun A : Matrix (Fin n) (Fin m) ℝ => (Aᵀ * A)⁻¹ q₁ q₂) :=
    fun q₁ q₂ => (measurable_pi_apply q₂).comp ((measurable_pi_apply q₁).comp hinv)
  refine measurable_pi_iff.mpr fun r => measurable_pi_iff.mpr fun c => ?_
  have hexp : (fun A : Matrix (Fin n) (Fin m) ℝ => projMat A r c) =
      fun A => ∑ q₁ : Fin m, (∑ q₂ : Fin m, A r q₂ * (Aᵀ * A)⁻¹ q₂ q₁) * A c q₁ := by
    ext A; simp only [projMat, Matrix.mul_apply, Matrix.transpose_apply]
  rw [hexp]
  refine Finset.measurable_sum Finset.univ fun q₁ _ => ?_
  exact (Finset.measurable_sum Finset.univ fun q₂ _ =>
    (hentryA r q₂).mul (hentryInv q₂ q₁)).mul (hentryA c q₁)

private lemma measurable_annihMat {n m : ℕ} :
    Measurable (@annihMat n m) := by
  refine measurable_pi_iff.mpr fun r => measurable_pi_iff.mpr fun c => ?_
  have hexp : (fun A : Matrix (Fin n) (Fin m) ℝ => annihMat A r c) =
      fun A => (1 : Matrix (Fin n) (Fin n) ℝ) r c - projMat A r c := rfl
  rw [hexp]
  exact measurable_const.sub
    ((measurable_pi_apply c).comp ((measurable_pi_apply r).comp measurable_projMat))

private lemma measurable_matMul {p q r : ℕ} :
    Measurable (fun pq : Matrix (Fin p) (Fin q) ℝ × Matrix (Fin q) (Fin r) ℝ => pq.1 * pq.2) := by
  refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
  simp only [Matrix.mul_apply]
  refine Finset.measurable_sum Finset.univ fun m _ => Measurable.mul ?_ ?_
  · exact (measurable_pi_apply m).comp ((measurable_pi_apply i).comp measurable_fst)
  · exact (measurable_pi_apply j).comp ((measurable_pi_apply m).comp measurable_snd)

private def fwlRem {n k : ℕ} (j : Fin k) (M : Matrix (Fin n) (Fin k) ℝ) :
    Matrix (Fin n) (Fin (k - 1)) ℝ :=
  Matrix.of fun i (m : Fin (k - 1)) => M i (skipIdx j m)

private def fwlRes {n k : ℕ} (j : Fin k) (M : Matrix (Fin n) (Fin k) ℝ) : Fin n → ℝ :=
  annihMat (fwlRem j M) *ᵥ (fun i => M i j)

private lemma measurable_fwlRes {n k : ℕ} (j : Fin k) :
    Measurable (fwlRes (n := n) j) := by
  have hM_rem_meas : Measurable (@annihMat n (k - 1)) := measurable_annihMat
  have hX_rem_cont : Continuous (fwlRem (n := n) j) :=
    continuous_pi fun i => continuous_pi fun m =>
      (continuous_apply (skipIdx j m)).comp (continuous_apply i)
  have hentry : ∀ (i : Fin n) (q : Fin k),
      Measurable (fun M : Matrix (Fin n) (Fin k) ℝ => M i q) :=
    fun i q => (measurable_pi_apply q).comp (measurable_pi_apply i)
  refine measurable_pi_iff.mpr fun i => ?_
  simp only [fwlRes, mulVec, dotProduct]
  refine Finset.measurable_sum Finset.univ fun c _ => ?_
  exact (((measurable_pi_apply c).comp ((measurable_pi_apply i).comp
    (hM_rem_meas.comp hX_rem_cont.measurable)))).mul (hentry c j)

private lemma fwl_coord_identity {n k : ℕ} {X : Matrix (Fin n) (Fin k) ℝ}
    (hrank : X.rank = k) (j : Fin k) :
    let X_rem := fwlRem j X
    let u_j := fwlRes j X
    X_rem.rank = k - 1 ∧
      0 < u_j ⬝ᵥ u_j ∧
      ∀ w : Fin n → ℝ, ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ w)) j = (u_j ⬝ᵥ w) / (u_j ⬝ᵥ u_j) := by
  intro X_rem u_j
  set M_rem := annihMat X_rem
  obtain ⟨hpd_X, hdet_X⟩ := (rank_eq_iff_posDef_and_isUnit X).mp hrank
  let emb : Fin (k - 1) → Fin k := skipIdx j
  have hemb_inj : Function.Injective emb := skipIdx_injective j
  have hemb_ne : ∀ m, emb m ≠ j := skipIdx_ne j
  have hrank_rem : X_rem.rank = k - 1 := by
    rw [rank_eq_iff_posDef_and_isUnit]
    have hpd_rem : (X_remᵀ * X_rem).PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨?_, fun c hc => ?_⟩
      · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
          Matrix.transpose_mul, Matrix.transpose_transpose]
      · simp only [star_trivial]
        let c_ext : Fin k → ℝ := fun q => ∑ m : Fin (k - 1), if emb m = q then c m else 0
        have hc_ext_ne : c_ext ≠ 0 := by
          obtain ⟨m₀, hm₀⟩ := Function.ne_iff.mp hc
          intro h0
          have hm := congrFun h0 (emb m₀)
          simp only [c_ext, Pi.zero_apply] at hm
          rw [Finset.sum_eq_single m₀
            (fun m _ hne => ite_eq_right (fun he => hne (hemb_inj he)))
            (fun h => False.elim (h (Finset.mem_univ m₀))), ite_eq_left rfl] at hm
          exact hm₀ hm
        have hmul_eq : X_rem *ᵥ c = X *ᵥ c_ext := by
          ext i
          simp only [X_rem, fwlRem, c_ext, mulVec, dotProduct, of_apply, Finset.mul_sum,
            mul_ite, mul_zero]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_eq_single (emb m)
            (fun q _ hne => ite_eq_right hne.symm)
            (fun h => False.elim (h (Finset.mem_univ _))), ite_eq_left rfl]
        have hdot_eq : c ⬝ᵥ ((X_remᵀ * X_rem) *ᵥ c) = c_ext ⬝ᵥ ((Xᵀ * X) *ᵥ c_ext) := by
          have h1 : ∀ {p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) (v : Fin p → ℝ),
              v ⬝ᵥ ((Aᵀ * A) *ᵥ v) = (A *ᵥ v) ⬝ᵥ (A *ᵥ v) := fun A v => by
            rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
              Matrix.transpose_transpose]
          rw [h1, h1, hmul_eq]
        rw [hdot_eq]
        exact hpd_X.dotProduct_mulVec_pos hc_ext_ne
    exact ⟨hpd_rem, isUnit_iff_ne_zero.mpr hpd_rem.det_pos.ne'⟩
  obtain ⟨hpd_rem, hdet_rem⟩ := (rank_eq_iff_posDef_and_isUnit X_rem).mp hrank_rem
  have hM_symm : M_remᵀ = M_rem := by
    dsimp [M_rem, annihMat, projMat]
    have hinv_sym : ((X_remᵀ * X_rem)⁻¹)ᵀ = (X_remᵀ * X_rem)⁻¹ := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hpd_rem.inv.isHermitian
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hinv_sym, Matrix.mul_assoc]
  have hM_ann : M_rem * X_rem = 0 := by
    dsimp [M_rem, annihMat, projMat]
    have hcancel : X_rem * (X_remᵀ * X_rem)⁻¹ * X_remᵀ * X_rem = X_rem := by
      calc X_rem * (X_remᵀ * X_rem)⁻¹ * X_remᵀ * X_rem
          = X_rem * ((X_remᵀ * X_rem)⁻¹ * (X_remᵀ * X_rem)) := by simp only [Matrix.mul_assoc]
        _ = X_rem := by rw [Matrix.nonsing_inv_mul _ hdet_rem, Matrix.mul_one]
    rw [Matrix.sub_mul, Matrix.one_mul, hcancel, sub_self]
  have hXt_rem_u : X_remᵀ *ᵥ u_j = 0 := by
    change X_remᵀ *ᵥ (M_rem *ᵥ fun i => X i j) = 0
    rw [Matrix.mulVec_mulVec, ← hM_symm, ← Matrix.transpose_mul, hM_ann,
      Matrix.transpose_zero, Matrix.zero_mulVec]
  have hu_ne : u_j ≠ 0 := by
    intro hu0
    set γ : Fin (k - 1) → ℝ := (X_remᵀ * X_rem)⁻¹ *ᵥ (X_remᵀ *ᵥ fun i => X i j)
    have hxj_eq : (fun i => X i j) = X_rem *ᵥ γ := by
      have h1 : u_j = (fun i => X i j) - X_rem *ᵥ γ := by
        dsimp [u_j, fwlRes, M_rem, annihMat, projMat, γ]
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
          Matrix.mul_assoc]
      exact sub_eq_zero.mp (h1.symm.trans hu0)
    let c_bad : Fin k → ℝ := fun q =>
      if q = j then 1 else -(∑ m : Fin (k - 1), if emb m = q then γ m else 0)
    have hc_bad_ne : c_bad ≠ 0 :=
      fun h0 => (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [c_bad] using congrFun h0 j)
    have hXc0 : X *ᵥ c_bad = 0 := by
      ext i
      have hrem_i : (X_rem *ᵥ γ) i =
          ∑ q ∈ Finset.univ.erase j, X i q * (∑ m : Fin (k - 1), if emb m = q then γ m else 0) := by
        simp only [X_rem, fwlRem, mulVec, dotProduct, of_apply, Finset.mul_sum, mul_ite, mul_zero]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_eq_single (emb m)
          (fun q _ hne => ite_eq_right hne.symm)
          (fun h => False.elim (h (Finset.mem_erase.mpr ⟨hemb_ne m, Finset.mem_univ _⟩))),
          ite_eq_left rfl]
      have hsum_split := (Finset.add_sum_erase Finset.univ (fun q => X i q * c_bad q)
        (Finset.mem_univ j)).symm
      change (X *ᵥ c_bad) i = 0
      simp only [mulVec, dotProduct]
      rw [hsum_split]
      have hj_term : X i j * c_bad j = X i j := by simp [c_bad]
      have herase_term : ∑ q ∈ Finset.univ.erase j, X i q * c_bad q = -(X_rem *ᵥ γ) i := by
        rw [hrem_i, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hqj : q ≠ j := (Finset.mem_erase.mp hq).1
        simp [c_bad, hqj]
      rw [hj_term, herase_term, congrFun hxj_eq i, add_neg_cancel]
    have h0g : (Xᵀ * X) *ᵥ c_bad = 0 := by rw [← Matrix.mulVec_mulVec, hXc0, Matrix.mulVec_zero]
    have hc0 : c_bad = 0 := by
      have := congrArg ((Xᵀ * X)⁻¹ *ᵥ ·) h0g
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet_X, Matrix.one_mulVec,
        Matrix.mulVec_zero] at this
    exact hc_bad_ne hc0
  have hu_pos : 0 < u_j ⬝ᵥ u_j := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu_ne
    exact Finset.sum_pos' (fun i _ => mul_self_nonneg _)
      ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
  have hu_in_col : ∃ d : Fin k → ℝ, u_j = X *ᵥ d := by
    set γ : Fin (k - 1) → ℝ := (X_remᵀ * X_rem)⁻¹ *ᵥ (X_remᵀ *ᵥ fun i => X i j)
    let d : Fin k → ℝ := fun q =>
      if q = j then 1 else -(∑ m : Fin (k - 1), if emb m = q then γ m else 0)
    refine ⟨d, ?_⟩
    ext i
    have h1 : u_j i = X i j - (X_rem *ᵥ γ) i := by
      have hu_eq : u_j = (fun r => X r j) - X_rem *ᵥ γ := by
        dsimp [u_j, fwlRes, M_rem, annihMat, projMat, γ]
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
          Matrix.mul_assoc]
      exact congrFun hu_eq i
    have hrem_i : (X_rem *ᵥ γ) i =
        ∑ q ∈ Finset.univ.erase j, X i q * (∑ m : Fin (k - 1), if emb m = q then γ m else 0) := by
      simp only [X_rem, fwlRem, mulVec, dotProduct, of_apply, Finset.mul_sum, mul_ite, mul_zero]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_eq_single (emb m)
        (fun q _ hne => ite_eq_right hne.symm)
        (fun h => False.elim (h (Finset.mem_erase.mpr ⟨hemb_ne m, Finset.mem_univ _⟩))),
        ite_eq_left rfl]
    change u_j i = ∑ q : Fin k, X i q * d q
    rw [← Finset.add_sum_erase Finset.univ (fun q => X i q * d q) (Finset.mem_univ j), h1, hrem_i]
    have hj_d : X i j * d j = X i j := by simp [d]
    have her_d : ∑ q ∈ Finset.univ.erase j, X i q * d q =
        -(∑ q ∈ Finset.univ.erase j, X i q * (∑ m : Fin (k - 1), if emb m = q then γ m else 0)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun q hq => by
        have hqj : q ≠ j := (Finset.mem_erase.mp hq).1
        simp [d, hqj]
    rw [hj_d, her_d, sub_eq_add_neg]
  have hXtu : Xᵀ *ᵥ u_j = Pi.single j (u_j ⬝ᵥ u_j) := by
    ext q
    rcases eq_or_ne q j with rfl | hqj
    · simp only [Pi.single_eq_same, mulVec, transpose_apply]
      have hM_idem : M_rem * M_rem = M_rem := by
        have hP_idem : projMat X_rem * projMat X_rem = projMat X_rem := by
          unfold projMat
          calc (X_rem * (X_remᵀ * X_rem)⁻¹ * X_remᵀ) * (X_rem * (X_remᵀ * X_rem)⁻¹ * X_remᵀ)
              = X_rem * ((X_remᵀ * X_rem)⁻¹ * (X_remᵀ * X_rem)) * (X_remᵀ * X_rem)⁻¹ * X_remᵀ := by
                  simp only [Matrix.mul_assoc]
            _ = X_rem * (X_remᵀ * X_rem)⁻¹ * X_remᵀ := by
                  rw [Matrix.nonsing_inv_mul _ hdet_rem, Matrix.mul_one]
        dsimp [M_rem, annihMat]
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hP_idem,
          sub_self, sub_zero]
      let xq : Fin n → ℝ := fun i => X i q
      change xq ⬝ᵥ (M_rem *ᵥ xq) = (M_rem *ᵥ xq) ⬝ᵥ (M_rem *ᵥ xq)
      symm
      calc (M_rem *ᵥ xq) ⬝ᵥ (M_rem *ᵥ xq)
          = ((M_rem *ᵥ xq) ᵥ* M_remᵀ) ⬝ᵥ xq := by rw [Matrix.dotProduct_mulVec, hM_symm]
        _ = (M_rem *ᵥ (M_rem *ᵥ xq)) ⬝ᵥ xq := by rw [Matrix.vecMul_transpose]
        _ = (M_rem *ᵥ xq) ⬝ᵥ xq := by rw [Matrix.mulVec_mulVec, hM_idem]
        _ = xq ⬝ᵥ (M_rem *ᵥ xq) := dotProduct_comm _ _
    · rw [Pi.single_eq_of_ne hqj]
      obtain ⟨m, hem⟩ := exists_skipIdx_eq hqj
      have h0 := congrFun hXt_rem_u m
      simp only [X_rem, fwlRem, mulVec, dotProduct, transpose_apply, of_apply, Pi.zero_apply] at h0 ⊢
      simpa [hem] using h0
  refine ⟨hrank_rem, hu_pos, fun w => ?_⟩
  obtain ⟨d, hd⟩ := hu_in_col
  have hPX_u : X *ᵥ ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ u_j)) = u_j := by
    have hcanc : (X * (Xᵀ * X)⁻¹) * Xᵀ * X = X := by
      calc (X * (Xᵀ * X)⁻¹) * Xᵀ * X
          = X * ((Xᵀ * X)⁻¹ * (Xᵀ * X)) := by simp only [Matrix.mul_assoc]
        _ = X := by rw [Matrix.nonsing_inv_mul _ hdet_X, Matrix.mul_one]
    rw [hd, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hcanc]
  have hkey : ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ w)) j * (u_j ⬝ᵥ u_j) = u_j ⬝ᵥ w := by
    have h1 : Pi.single j (u_j ⬝ᵥ u_j) ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ w)) =
        (u_j ⬝ᵥ u_j) * ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ w)) j := by simp
    have h2 : (Xᵀ *ᵥ u_j) ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ w)) = u_j ⬝ᵥ w := by
      have hinv_sym : ((Xᵀ * X)⁻¹)ᵀ = (Xᵀ * X)⁻¹ := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hpd_X.inv.isHermitian
      calc
        (Xᵀ *ᵥ u_j) ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ w))
          = ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ u_j)) ⬝ᵥ (Xᵀ *ᵥ w) := by
              rw [Matrix.dotProduct_mulVec, ← hinv_sym, Matrix.vecMul_transpose, hinv_sym]
        _ = (X *ᵥ ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ u_j))) ⬝ᵥ w := by
              rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        _ = u_j ⬝ᵥ w := by rw [hPX_u]
    rw [← hXtu] at h1; linarith
  exact eq_div_of_mul_eq hu_pos.ne' hkey

private lemma add_rpow_le_two_rpow_mul {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) :
    (a + b) ^ r ≤ (2 : ℝ) ^ r * (a ^ r + b ^ r) := by
  have hm : a + b ≤ 2 * max a b := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have hmax_nn : 0 ≤ max a b := le_max_of_le_left ha
  calc
    (a + b) ^ r ≤ (2 * max a b) ^ r := Real.rpow_le_rpow (by positivity) hm hr
    _ = (2 : ℝ) ^ r * (max a b) ^ r := Real.mul_rpow zero_le_two hmax_nn
    _ ≤ (2 : ℝ) ^ r * (a ^ r + b ^ r) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rcases le_total a b with h | h
        · rw [max_eq_right h]; linarith [Real.rpow_nonneg ha r]
        · rw [max_eq_left h]; linarith [Real.rpow_nonneg hb r]

/-! ### Gaussian Conditioning & Rank Induction Helpers -/

private lemma indepFun_and_hasLaw_stacked_gaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n d : ℕ} {u : Fin n → Ω → ℝ} {w : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    {τ : ℝ} (_hτ : 0 ≤ τ)
    (h_pair_gauss : ∀ i : Fin n, HasGaussianLaw (fun ω => (u i ω, w i ω)) P)
    (h_iindep : iIndepFun (fun i ω => (u i ω, w i ω)) P)
    (h_indep_each : ∀ i : Fin n, IndepFun (u i) (w i) P)
    (h_law_each : ∀ i : Fin n, HasLaw (u i) (gaussianReal 0 ⟨τ ^ 2, sq_nonneg τ⟩) P) :
    let u_vec : Ω → EuclideanSpace ℝ (Fin n) := fun ω => WithLp.toLp 2 (fun i => u i ω)
    let w_mat : Ω → Matrix (Fin n) (Fin d) ℝ := fun ω i j => w i ω j
    IndepFun u_vec w_mat P ∧
      HasLaw u_vec (multivariateGaussian 0 (τ ^ 2 • 1)) P := by
  intro u_vec w_mat
  have hu_iindep : iIndepFun u P :=
    h_iindep.comp (fun _ => Prod.fst) (fun _ => measurable_fst)
  have hu_pi_map : P.map (fun ω i => u i ω) =
      Measure.pi (fun _ : Fin n => gaussianReal 0 ⟨τ ^ 2, sq_nonneg τ⟩) := by
    have h1 := (iIndepFun_iff_map_fun_eq_pi_map fun i => (h_law_each i).aemeasurable).mp hu_iindep
    rw [h1]; congr 1; funext i; exact (h_law_each i).map_eq
  have hpi_scale : (Measure.pi fun _ : Fin n => gaussianReal 0 ⟨τ ^ 2, sq_nonneg τ⟩).map
      (WithLp.toLp 2) = multivariateGaussian 0 (τ ^ 2 • 1) := by
    have hscale1 : gaussianReal 0 ⟨τ ^ 2, sq_nonneg τ⟩ =
        (gaussianReal 0 1).map (fun x : ℝ => τ * x) := by
      have hm := gaussianReal_map_const_mul (μ := 0) (v := (1 : ℝ≥0)) τ
      rw [mul_zero, mul_one] at hm; exact hm.symm
    have : ∀ i : Fin n,
        IsProbabilityMeasure ((fun _ : Fin n => gaussianReal 0 ⟨τ ^ 2, sq_nonneg τ⟩) i) :=
      fun _ => ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 ⟨τ ^ 2, sq_nonneg τ⟩
    have hpi_eq : Measure.pi (fun _ : Fin n => gaussianReal 0 ⟨τ ^ 2, sq_nonneg τ⟩) =
        (Measure.pi fun _ : Fin n => gaussianReal 0 1).map (fun z i => τ * z i) := by
      have hmp : MeasurePreserving (fun (z : Fin n → ℝ) (i : Fin n) => τ * z i)
          (Measure.pi fun _ : Fin n => gaussianReal 0 1)
          (Measure.pi fun _ : Fin n => gaussianReal 0 ⟨τ ^ 2, sq_nonneg τ⟩) :=
        measurePreserving_pi _ _ fun _ => ⟨measurable_const_mul τ, hscale1.symm⟩
      exact hmp.map_eq.symm
    have hstd : (Measure.pi fun _ : Fin n => gaussianReal 0 1).map (WithLp.toLp 2) =
        multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      rw [map_pi_eq_stdGaussian, multivariateGaussian]; simp [CFC.sqrt_one]
    have hmv := Hansen_PSE.Ch05.theorem_5_15 (0 : EuclideanSpace ℝ (Fin n))
      (τ • (1 : Matrix (Fin n) (Fin n) ℝ)) 0 Matrix.PosSemidef.one
    have hmat : (τ • (1 : Matrix (Fin n) (Fin n) ℝ)) * 1 *
        (τ • (1 : Matrix (Fin n) (Fin n) ℝ))ᵀ = τ ^ 2 • 1 := by
      ext i j; simp [Matrix.mul_apply, Matrix.one_apply, sq]
    rw [map_zero, add_zero, hmat] at hmv
    rw [hpi_eq, Measure.map_map (by fun_prop) (by fun_prop)]
    have hcomp_eq : ((WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) ∘
        fun (z : Fin n → ℝ) i => τ * z i) =
        (fun x => 0 + ProbabilityTheory.matrixToEuclideanCLMRect (τ • 1) x) ∘
          (WithLp.toLp 2) := by
      ext z i
      simp [ProbabilityTheory.ofLp_matrixToEuclideanCLMRect, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [hcomp_eq, ← Measure.map_map (by fun_prop) (by fun_prop), hstd, hmv]
  have hu_aem : AEMeasurable (fun ω i => u i ω) P :=
    aemeasurable_pi_iff.mpr fun i => (h_law_each i).aemeasurable
  have hu_vec_law : HasLaw u_vec (multivariateGaussian 0 (τ ^ 2 • 1)) P := by
    refine ⟨(PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable hu_aem, ?_⟩
    change P.map ((WithLp.toLp 2) ∘ fun ω i => u i ω) = _
    rw [← AEMeasurable.map_map_of_aemeasurable (PiLp.continuous_toLp 2 _).measurable.aemeasurable
      hu_aem, hu_pi_map, hpi_scale]
  have hall_gauss : HasGaussianLaw (fun ω (i : Fin n) => (u i ω, w i ω)) P :=
    ProbabilityTheory.iIndepFun.hasGaussianLaw h_pair_gauss h_iindep
  let flatL : (Fin n → ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ]
      ((Fin n → ℝ) × (Fin n × Fin d → ℝ)) :=
    ContinuousLinearMap.prod
      (ContinuousLinearMap.pi fun i =>
        (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))).comp
          (ContinuousLinearMap.proj i))
      (ContinuousLinearMap.pi fun p : Fin n × Fin d =>
        (EuclideanSpace.proj (𝕜 := ℝ) p.2).comp
          ((ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d))).comp
            (ContinuousLinearMap.proj p.1)))
  have hflat_gauss : HasGaussianLaw
      (fun ω => (fun i : Fin n => u i ω, fun p : Fin n × Fin d => w p.1 ω p.2)) P :=
    hall_gauss.map_fun flatL
  have hcov0 : ∀ (i : Fin n) (p : Fin n × Fin d),
      cov[u i, fun ω => w p.1 ω p.2; P] = 0 := by
    intro i p
    have hui_L2 : MemLp (u i) 2 P := ((h_pair_gauss i).fst).memLp (p := 2) (by simp)
    have hwp_L2 : MemLp (fun ω => w p.1 ω p.2) 2 P :=
      (((h_pair_gauss p.1).snd).memLp (p := 2) (by simp)).eval_piLp p.2
    let ev_p : EuclideanSpace ℝ (Fin d) → ℝ := fun x => x p.2
    have hev_m : Measurable ev_p := (EuclideanSpace.proj (𝕜 := ℝ) p.2).continuous.measurable
    by_cases hip : p.1 = i
    · rw [hip] at hwp_L2 ⊢
      have hind_c : IndepFun (u i) (ev_p ∘ w i) P :=
        (h_indep_each i).comp measurable_id hev_m
      exact hind_c.covariance_eq_zero hui_L2 hwp_L2
    · have hind_pair : IndepFun (fun ω => (u i ω, w i ω)) (fun ω => (u p.1 ω, w p.1 ω)) P :=
        h_iindep.indepFun (Ne.symm hip)
      have hind_c : IndepFun (Prod.fst ∘ fun ω => (u i ω, w i ω))
          ((ev_p ∘ Prod.snd) ∘ fun ω => (u p.1 ω, w p.1 ω)) P :=
        hind_pair.comp measurable_fst (hev_m.comp measurable_snd)
      exact hind_c.covariance_eq_zero hui_L2 hwp_L2
  have hind_flat := Hansen_PSE.Ch05.theorem_5_13 hflat_gauss hcov0
  let rebuildW : (Fin n × Fin d → ℝ) → Matrix (Fin n) (Fin d) ℝ := fun f i j => f (i, j)
  have hrebuild_meas : Measurable rebuildW :=
    measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => measurable_pi_apply (i, j)
  have hind_uw : IndepFun u_vec w_mat P :=
    hind_flat.comp (PiLp.continuous_toLp 2 _).measurable hrebuild_meas
  exact ⟨hind_uw, hu_vec_law⟩

private lemma gaussian_column_conditional_decomposition
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n d : ℕ} {W : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    {μW : EuclideanSpace ℝ (Fin d)} {S_WW : Matrix (Fin d) (Fin d) ℝ}
    (hSW : S_WW.PosDef)
    (h_iindep : iIndepFun W P)
    (h_law : ∀ i : Fin n, HasLaw (W i) (multivariateGaussian μW S_WW) P)
    (j : Fin d) :
    let W_rem : Ω → Matrix (Fin n) (Fin (d - 1)) ℝ :=
      fun ω i m => W i ω (skipIdx j m)
    ∃ (α : ℝ) (γ : Fin (d - 1) → ℝ)
      (v : Ω → EuclideanSpace ℝ (Fin n)) (τ : ℝ),
      0 < τ ∧
      (∀ ω i, W i ω j = α + (W_rem ω *ᵥ γ) i + v ω i) ∧
      IndepFun v W_rem P ∧
      HasLaw v (multivariateGaussian 0 (τ ^ 2 • 1)) P := by
  intro W_rem
  let emb : Fin (d - 1) → Fin d := skipIdx j
  have hemb_inj : Function.Injective emb := skipIdx_injective j
  let idx : Fin 1 ⊕ Fin (d - 1) → Fin d := Sum.elim (fun _ => j) emb
  have hidx_inj : Function.Injective idx := by
    intro a b hab
    cases a with
    | inl u₁ =>
      cases b with
      | inl u₂ => exact congrArg Sum.inl (Subsingleton.elim u₁ u₂)
      | inr m₂ => exact False.elim (skipIdx_ne j m₂ hab.symm)
    | inr m₁ =>
      cases b with
      | inl u₂ => exact False.elim (skipIdx_ne j m₁ hab)
      | inr m₂ => exact congrArg Sum.inr (hemb_inj hab)
  let S_perm : Matrix (Fin 1 ⊕ Fin (d - 1)) (Fin 1 ⊕ Fin (d - 1)) ℝ := S_WW.submatrix idx idx
  have hS_perm_pd : S_perm.PosDef := hSW.submatrix hidx_inj
  set S_11 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun a b => S_perm (Sum.inl a) (Sum.inl b)
  set S_12 : Matrix (Fin 1) (Fin (d - 1)) ℝ := Matrix.of fun a b => S_perm (Sum.inl a) (Sum.inr b)
  set S_21 : Matrix (Fin (d - 1)) (Fin 1) ℝ := Matrix.of fun a b => S_perm (Sum.inr a) (Sum.inl b)
  set S_22 : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ := Matrix.of fun a b => S_perm (Sum.inr a) (Sum.inr b)
  have hfb_eq : S_perm = Matrix.fromBlocks S_11 S_12 S_21 S_22 := by
    ext a b; cases a <;> cases b <;> rfl
  have hS22_pd : S_22.PosDef := hSW.submatrix hemb_inj
  set s_schur : ℝ := (S_11 - S_12 * S_22⁻¹ * S_21) 0 0
  have hs_pos : 0 < s_schur := by
    let c2 : Fin (d - 1) → ℝ := -(S_22⁻¹ *ᵥ fun m => S_21 m 0)
    let w : Fin 1 ⊕ Fin (d - 1) → ℝ := Sum.elim (fun _ => 1) c2
    have hw_ne : w ≠ 0 :=
      fun h0 => (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [w] using congrFun h0 (Sum.inl (0 : Fin 1)))
    have hpos := hS_perm_pd.dotProduct_mulVec_pos hw_ne
    have h22_det : IsUnit S_22.det := isUnit_iff_ne_zero.mpr hS22_pd.det_pos.ne'
    have h22_mul : S_22 * S_22⁻¹ = 1 := Matrix.mul_nonsing_inv _ h22_det
    have hval : star w ⬝ᵥ (S_perm *ᵥ w) = s_schur := by
      rw [star_trivial, hfb_eq]
      have hmv : Matrix.fromBlocks S_11 S_12 S_21 S_22 *ᵥ w =
          Sum.elim (fun _ : Fin 1 => s_schur) 0 := by
        dsimp [w]
        rw [Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
        congr 1
        · ext u
          have hu0 : u = 0 := Subsingleton.elim u 0; subst hu0
          simp only [c2, Matrix.mulVec_neg, Pi.add_apply, Pi.neg_apply, s_schur, Matrix.sub_apply]
          have h1 : (S_12 *ᵥ (S_22⁻¹ *ᵥ fun m => S_21 m 0)) 0 = (S_12 * S_22⁻¹ * S_21) 0 0 := by
            rw [Matrix.mulVec_mulVec]; simp [mulVec, dotProduct, Matrix.mul_apply]
          have h11 : (S_11 *ᵥ fun _ : Fin 1 => (1 : ℝ)) 0 = S_11 0 0 := by simp [mulVec, dotProduct]
          rw [h11, h1]; ring
        · ext m
          simp only [c2, Matrix.mulVec_neg, Matrix.mulVec_mulVec, h22_mul, Matrix.one_mulVec,
            Pi.add_apply, Pi.neg_apply, Pi.zero_apply]
          have h21_1 : (S_21 *ᵥ fun _ : Fin 1 => (1 : ℝ)) m = S_21 m 0 := by simp [mulVec, dotProduct]
          rw [h21_1, add_neg_cancel]
      rw [hmv]; simp [w, dotProduct, Fintype.sum_sum_type]
    rwa [hval] at hpos
  let B_perm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin 1 ⊕ Fin (d - 1)) :=
    (Hansen_PSE.Ch05.blockVecCLE (Fin 1) (Fin (d - 1))).toContinuousLinearMap.comp
      (ContinuousLinearMap.prod
        ((WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi fun _ => EuclideanSpace.proj (𝕜 := ℝ) j))
        ((WithLp.linearEquiv 2 ℝ (Fin (d - 1) → ℝ)).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi fun m => EuclideanSpace.proj (𝕜 := ℝ) (emb m))))
  have hB_pt : ∀ x : EuclideanSpace ℝ (Fin d),
      B_perm x = Hansen_PSE.Ch05.blockVec
        (WithLp.toLp 2 fun _ : Fin 1 => x j)
        (WithLp.toLp 2 fun m : Fin (d - 1) => x (emb m)) := fun _ => rfl
  have hB_map : (multivariateGaussian μW S_WW).map B_perm =
      multivariateGaussian
        (Hansen_PSE.Ch05.blockVec
          (WithLp.toLp 2 fun _ : Fin 1 => μW j)
          (WithLp.toLp 2 fun m : Fin (d - 1) => μW (emb m)))
        (Matrix.fromBlocks S_11 S_12 S_21 S_22) := by
    apply IsGaussian.ext
    · simp only [id_eq, integral_id_multivariateGaussian]
      rw [B_perm.integral_id_map IsGaussian.integrable_id, integral_id_multivariateGaussian]
      exact hB_pt μW
    · rw [← ContinuousLinearMap.toBilinForm_inj]
      refine LinearMap.BilinForm.ext_basis
        (EuclideanSpace.basisFun (Fin 1 ⊕ Fin (d - 1)) ℝ).toBasis fun r₁ r₂ => ?_
      rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
        covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
        covariance_map (by fun_prop) (by fun_prop) B_perm.continuous.measurable.aemeasurable]
      have hcomp : ∀ r : Fin 1 ⊕ Fin (d - 1),
          (fun u => ⟪(EuclideanSpace.basisFun (Fin 1 ⊕ Fin (d - 1)) ℝ).toBasis r, u⟫) ∘ ⇑B_perm =
            fun x => x (idx r) := by
        intro r; ext x
        cases r <;> simp [B_perm, idx, Hansen_PSE.Ch05.blockVecCLE, Hansen_PSE.Ch05.blockVec,
          PiLp.inner_apply]
      rw [hcomp r₁, hcomp r₂, covariance_eval_multivariateGaussian hSW.posSemidef,
        covarianceBilin_multivariateGaussian (hfb_eq ▸ hS_perm_pd.posSemidef), ← hfb_eq]
      simp [S_perm]
  have hJoint_each : ∀ i : Fin n,
      HasLaw (fun ω => Hansen_PSE.Ch05.blockVec
        (WithLp.toLp 2 fun _ : Fin 1 => W i ω j)
        (WithLp.toLp 2 fun m : Fin (d - 1) => W i ω (emb m)))
      (multivariateGaussian
        (Hansen_PSE.Ch05.blockVec
          (WithLp.toLp 2 fun _ : Fin 1 => μW j)
          (WithLp.toLp 2 fun m : Fin (d - 1) => μW (emb m)))
        (Matrix.fromBlocks S_11 S_12 S_21 S_22)) P := by
    intro i
    have hcomp_eq : (fun ω => Hansen_PSE.Ch05.blockVec
        (WithLp.toLp 2 fun _ : Fin 1 => W i ω j)
        (WithLp.toLp 2 fun m : Fin (d - 1) => W i ω (emb m))) = B_perm ∘ W i := rfl
    refine ⟨B_perm.continuous.measurable.comp_aemeasurable (h_law i).aemeasurable, ?_⟩
    rw [hcomp_eq, ← AEMeasurable.map_map_of_aemeasurable
      B_perm.continuous.measurable.aemeasurable (h_law i).aemeasurable,
      (h_law i).map_eq, hB_map]
  set γ : EuclideanSpace ℝ (Fin (d - 1)) := WithLp.toLp 2 (S_22⁻¹ *ᵥ fun m => S_21 m 0)
  set α : ℝ := μW j - ⟪WithLp.toLp 2 fun m => μW (emb m), γ⟫
  let u_row : Fin n → Ω → ℝ := fun i ω =>
    W i ω j - α - ⟪WithLp.toLp 2 fun m => W i ω (emb m), γ⟫
  let w_row : Fin n → Ω → EuclideanSpace ℝ (Fin (d - 1)) :=
    fun i ω => WithLp.toLp 2 fun m => W i ω (emb m)
  have hres_each := fun i : Fin n =>
    Ch05.result_5_4_joint_normality_implies_normal
      (hfb_eq ▸ hS_perm_pd.posSemidef) hS22_pd (hJoint_each i)
  set τ : ℝ := Real.sqrt s_schur
  have hτ_pos : 0 < τ := Real.sqrt_pos.mpr hs_pos
  have hτ_sq : (⟨τ ^ 2, sq_nonneg τ⟩ : ℝ≥0) = s_schur.toNNReal := by
    ext; simp [τ, Real.sq_sqrt hs_pos.le, max_eq_left hs_pos.le]
  have hu_law : ∀ i : Fin n, HasLaw (u_row i) (gaussianReal 0 ⟨τ ^ 2, sq_nonneg τ⟩) P := by
    intro i; rw [hτ_sq]; exact (hres_each i).2.2
  have hu_ind : ∀ i : Fin n, IndepFun (u_row i) (w_row i) P := fun i => (hres_each i).2.1
  let inner_γ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ := fun u => ∑ m : Fin (d - 1), γ m * u m
  have hinner_cont : Continuous inner_γ :=
    continuous_finsetSum Finset.univ fun m _ =>
      continuous_const.mul (PiLp.continuous_apply 2 _ m)
  let rowMap : EuclideanSpace ℝ (Fin d) → ℝ × EuclideanSpace ℝ (Fin (d - 1)) :=
    fun x => (x j - α - ⟪WithLp.toLp 2 fun m => x (emb m), γ⟫,
              WithLp.toLp 2 fun m => x (emb m))
  have hrow_cont : Continuous rowMap := by
    have heq_rm : rowMap = fun x =>
        (x j - α - inner_γ (WithLp.toLp 2 fun m => x (emb m)),
          WithLp.toLp 2 fun m => x (emb m)) := by
      ext x
      · simp [rowMap, inner_γ, PiLp.inner_apply]
      · rfl
    rw [heq_rm]
    have hw_c : Continuous (fun x : EuclideanSpace ℝ (Fin d) =>
        WithLp.toLp 2 fun m => x (emb m)) :=
      (PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun m => (EuclideanSpace.proj (𝕜 := ℝ) (emb m)).continuous)
    exact Continuous.prodMk
      (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.sub continuous_const).sub
        (hinner_cont.comp hw_c))
      hw_c
  have hw_gauss : ∀ i : Fin n, HasGaussianLaw (w_row i) P := by
    intro i
    let Lw : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (d - 1)) :=
      (WithLp.linearEquiv 2 ℝ (Fin (d - 1) → ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun m => EuclideanSpace.proj (𝕜 := ℝ) (emb m))
    exact ((h_law i).hasGaussianLaw).map_fun Lw
  have hpair_gauss : ∀ i : Fin n, HasGaussianLaw (fun ω => (u_row i ω, w_row i ω)) P :=
    fun i => IndepFun.hasGaussianLaw
      ⟨(hu_law i).aemeasurable, by rw [(hu_law i).map_eq]; exact isGaussian_gaussianReal _ _⟩
      (hw_gauss i) (hu_ind i)
  have hpair_iindep : iIndepFun (fun i ω => (u_row i ω, w_row i ω)) P :=
    h_iindep.comp (fun _ => rowMap) (fun _ => hrow_cont.measurable)
  obtain ⟨hind_vec, hlaw_vec⟩ :=
    indepFun_and_hasLaw_stacked_gaussian hτ_pos.le hpair_gauss hpair_iindep hu_ind hu_law
  refine ⟨α, γ.ofLp, fun ω => WithLp.toLp 2 (fun i => u_row i ω), τ, hτ_pos, ?_, hind_vec, hlaw_vec⟩
  intro ω i
  dsimp [u_row, W_rem]
  simp only [mulVec, dotProduct, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  have hcomm : ∑ m : Fin (d - 1), W i ω (emb m) * γ m = ∑ m : Fin (d - 1), γ m * W i ω (emb m) :=
    Finset.sum_congr rfl fun m _ => mul_comm _ _
  linarith

private lemma ae_rank_succ_of_indep_gaussian_col
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n m : ℕ} (hmn : m + 1 ≤ n)
    {A : Ω → Matrix (Fin n) (Fin m) ℝ} (hA_meas : Measurable A)
    (hA_rank : ∀ᵐ ω ∂P, (A ω).rank = m)
    {m_fn : Matrix (Fin n) (Fin m) ℝ → (Fin n → ℝ)} (hm_meas : Measurable m_fn)
    {v : Ω → EuclideanSpace ℝ (Fin n)} {τ : ℝ} (hτ : 0 < τ)
    (hv_ind : IndepFun v A P)
    (hv_law : HasLaw v (multivariateGaussian 0 (τ ^ 2 • 1)) P) :
    ∀ᵐ ω ∂P,
      (Matrix.of fun i (q : Fin (m + 1)) =>
        if h : q.1 < m then A ω i ⟨q.1, h⟩ else m_fn (A ω) i + v ω i).rank = m + 1 := by
  set ν : ℕ := n - m
  have hν_pos : 0 < ν := by omega
  let F_rank : Set (Matrix (Fin n) (Fin m) ℝ) := {M | M.rank = m}
  have hF_eq : F_rank = {M : Matrix (Fin n) (Fin m) ℝ | (Mᵀ * M).det ≠ 0} := by
    ext M
    change M.rank = m ↔ (Mᵀ * M).det ≠ 0
    refine ⟨fun hrk => isUnit_iff_ne_zero.mp ((rank_eq_iff_posDef_and_isUnit M).mp hrk).2,
      fun hne => ?_⟩
    have hunit_mat : IsUnit (Mᵀ * M) :=
      (Matrix.isUnit_iff_isUnit_det (Mᵀ * M)).mpr (isUnit_iff_ne_zero.mpr hne)
    have hrank_gram : (Mᵀ * M).rank = m := by simpa using Matrix.rank_of_isUnit (Mᵀ * M) hunit_mat
    rwa [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.rank_conjTranspose_mul_self] at hrank_gram
  have hF_meas : MeasurableSet F_rank := by
    rw [hF_eq]
    have hcont : Continuous (fun M : Matrix (Fin n) (Fin m) ℝ => (Mᵀ * M).det) := by fun_prop
    exact (hcont.isOpen_preimage {x : ℝ | x ≠ 0} isOpen_ne).measurableSet
  let S_bad : Set (Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (Fin n)) :=
    {p | p.1 ∈ F_rank} ∩ {p | annihMat p.1 *ᵥ (m_fn p.1 + p.2.ofLp) = 0}
  have hM_meas : Measurable (@annihMat n m) := measurable_annihMat
  have hS_bad_meas : MeasurableSet S_bad := by
    refine (measurable_fst hF_meas).inter ?_
    have hf : Measurable (fun p : Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (Fin n) =>
        annihMat p.1 *ᵥ (m_fn p.1 + p.2.ofLp)) := by
      refine measurable_pi_iff.mpr fun i => ?_
      simp only [mulVec, dotProduct, Pi.add_apply]
      refine Finset.measurable_sum Finset.univ fun r _ => ?_
      exact (((measurable_pi_apply r).comp ((measurable_pi_apply i).comp
        (hM_meas.comp measurable_fst)))).mul
        (((measurable_pi_apply r).comp (hm_meas.comp measurable_fst)).add
          ((EuclideanSpace.proj (𝕜 := ℝ) r).continuous.measurable.comp measurable_snd))
    exact hf (measurableSet_singleton 0)
  have hprod_eq : P.map (fun ω => (A ω, v ω)) = (P.map A).prod (P.map v) :=
    (indepFun_iff_map_prod_eq_prod_map_map hA_meas.aemeasurable hv_law.aemeasurable).mp hv_ind.symm
  have hslice_zero : ∀ M : Matrix (Fin n) (Fin m) ℝ,
      (P.map v) (Prod.mk M ⁻¹' S_bad) = 0 := by
    intro M
    by_cases hMrank : M.rank = m
    · obtain ⟨hpd_M, hdet_M⟩ := (rank_eq_iff_posDef_and_isUnit M).mp hMrank
      have hM_symm : (annihMat M)ᵀ = annihMat M := by
        unfold annihMat projMat
        have hinv_s : ((Mᵀ * M)⁻¹)ᵀ = (Mᵀ * M)⁻¹ := by
          rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hpd_M.inv.isHermitian
        rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_mul,
          Matrix.transpose_transpose, hinv_s, Matrix.mul_assoc]
      have hM_idem : annihMat M * annihMat M = annihMat M := by
        have hP_idem : projMat M * projMat M = projMat M := by
          unfold projMat
          calc (M * (Mᵀ * M)⁻¹ * Mᵀ) * (M * (Mᵀ * M)⁻¹ * Mᵀ)
              = M * ((Mᵀ * M)⁻¹ * (Mᵀ * M)) * (Mᵀ * M)⁻¹ * Mᵀ := by simp only [Matrix.mul_assoc]
            _ = M * (Mᵀ * M)⁻¹ * Mᵀ := by rw [Matrix.nonsing_inv_mul _ hdet_M, Matrix.mul_one]
        unfold annihMat
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hP_idem,
          sub_self, sub_zero]
      have hM_tr : (annihMat M).trace = (ν : ℝ) := by
        have htr_P : (projMat M).trace = (m : ℝ) := by
          unfold projMat
          rw [Matrix.trace_mul_comm (M * (Mᵀ * M)⁻¹) Mᵀ, ← Matrix.mul_assoc Mᵀ M (Mᵀ * M)⁻¹,
            Matrix.mul_nonsing_inv _ hdet_M, Matrix.trace_one, Fintype.card_fin]
        dsimp [annihMat, ν]
        rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, htr_P,
          Nat.cast_sub (by omega : m ≤ n)]
      set μ_v := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (τ ^ 2 • 1)
      rw [hv_law.map_eq]
      set μ_M : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (τ⁻¹ • m_fn M)
      let z_map : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
        fun u => μ_M + ProbabilityTheory.matrixToEuclideanCLMRect
          (τ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) u
      have hz_law : HasLaw z_map (multivariateGaussian μ_M 1) μ_v := by
        have hid : HasLaw (id : EuclideanSpace ℝ (Fin n) → _) μ_v μ_v :=
          ⟨measurable_id.aemeasurable, Measure.map_id⟩
        have hm := Ch05.theorem_5_2 μ_M (τ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ))
          (Matrix.PosSemidef.one.smul (sq_nonneg τ)) hid
        have hcov1 : (τ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) * (τ ^ 2 • 1) *
            (τ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ))ᵀ = 1 := by
          rw [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.one_mul, Matrix.mul_one]
          ext i₁ i₂
          simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
          by_cases h12 : i₁ = i₂
          · subst h12; simp only [ite_true]; field_simp [hτ.ne']
          · simp [h12]
        rw [map_zero, add_zero, hcov1] at hm; exact hm
      obtain ⟨l, hq_law⟩ := hasLaw_norm_sq_symm_idempotent_noncentral hM_symm hM_idem hM_tr μ_M hz_law
      have hsub : Prod.mk M ⁻¹' S_bad ⊆
          (fun u => ∑ i : Fin n, ((annihMat M *ᵥ (z_map u).ofLp) i) ^ 2) ⁻¹' Iic 0 := by
        intro u hu
        have hu0 : annihMat M *ᵥ (m_fn M + u.ofLp) = 0 := hu.2
        have hscale_z : (z_map u).ofLp = τ⁻¹ • (m_fn M + u.ofLp) := by
          ext i; simp [z_map, μ_M, ProbabilityTheory.ofLp_matrixToEuclideanCLMRect,
            Matrix.smul_mulVec, Matrix.one_mulVec, mul_add]
        rw [Set.mem_preimage, Set.mem_Iic, hscale_z, Matrix.mulVec_smul, hu0]; simp
      refine measure_mono_null hsub ?_
      have hfn_meas : Measurable (fun u : EuclideanSpace ℝ (Fin n) =>
          ∑ i : Fin n, ((annihMat M *ᵥ (z_map u).ofLp) i) ^ 2) := by
        dsimp [z_map]; fun_prop
      rw [← Measure.map_apply hfn_meas measurableSet_Iic, hq_law.map_eq,
        noncentralChiSquared_eq_poisson_bind_chiSquared hν_pos l,
        Measure.bind_apply measurableSet_Iic Measurable.of_discrete.aemeasurable]
      have h0_all : ∀ k : ℕ, StatLean.MultipleTesting.chiSquared (ν + 2 * k) (Iic 0) = 0 :=
        fun k => chiSqReal_Iic_zero (by positivity)
      rw [lintegral_congr fun k => h0_all k, lintegral_zero]
    · have hemp : Prod.mk M ⁻¹' S_bad = ∅ := by ext u; simp [S_bad, F_rank, hMrank]
      simp [hemp]
  have hbad_zero : P ((fun ω => (A ω, v ω)) ⁻¹' S_bad) = 0 := by
    have : IsProbabilityMeasure (P.map v) := by rw [hv_law.map_eq]; infer_instance
    have : IsProbabilityMeasure (P.map A) := isProbabilityMeasure_map_of_aemeasurable hA_meas.aemeasurable
    rw [← Measure.map_apply_of_aemeasurable (hA_meas.aemeasurable.prodMk hv_law.aemeasurable) hS_bad_meas,
      hprod_eq, Measure.prod_apply hS_bad_meas]
    simp [hslice_zero]
  have hae_not_bad : ∀ᵐ ω ∂P, (A ω, v ω) ∉ S_bad := by
    rw [ae_iff]
    have hset : {ω | ¬ (A ω, v ω) ∉ S_bad} = (fun ω => (A ω, v ω)) ⁻¹' S_bad := by ext ω; simp
    rw [hset]; exact hbad_zero
  filter_upwards [hA_rank, hae_not_bad] with ω hrk hnb
  have hM_ne : annihMat (A ω) *ᵥ (m_fn (A ω) + (v ω).ofLp) ≠ 0 := fun h0 => hnb ⟨hrk, h0⟩
  obtain ⟨_, hdet_A⟩ := (rank_eq_iff_posDef_and_isUnit (A ω)).mp hrk
  let X_next : Matrix (Fin n) (Fin (m + 1)) ℝ :=
    Matrix.of fun i (q : Fin (m + 1)) =>
      if h : q.1 < m then A ω i ⟨q.1, h⟩ else m_fn (A ω) i + v ω i
  rw [rank_eq_iff_posDef_and_isUnit]
  have hpd_next : (X_nextᵀ * X_next).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun c hc => ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_mul, Matrix.transpose_transpose]
    · simp only [star_trivial]
      have hdot : c ⬝ᵥ ((X_nextᵀ * X_next) *ᵥ c) = ∑ i : Fin n, ((X_next *ᵥ c) i) ^ 2 := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        simp [dotProduct, sq]
      rw [hdot]
      have hXc_ne : X_next *ᵥ c ≠ 0 := by
        intro h0
        let c_first : Fin m → ℝ := fun r => c ⟨r.1, Nat.lt_succ_of_lt r.2⟩
        set c_last : ℝ := c ⟨m, Nat.lt_succ_self m⟩
        have hsplit : X_next *ᵥ c = A ω *ᵥ c_first + c_last • (m_fn (A ω) + (v ω).ofLp) := by
          ext i
          simp only [X_next, mulVec, dotProduct, of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [Fin.sum_univ_castSucc]; congr 1
          · refine Finset.sum_congr rfl fun r _ => ?_
            have hr_lt : (r.castSucc).1 < m := r.isLt
            rw [dite_eq_left hr_lt]; rfl
          · have hm_nlt : ¬ ((Fin.last m).1 < m) := by simp
            rw [dite_eq_right hm_nlt]
            change (m_fn (A ω) i + (v ω).ofLp i) * c ⟨m, Nat.lt_succ_self m⟩ =
              c_last * (m_fn (A ω) i + (v ω).ofLp i)
            dsimp [c_last]; ring
        rw [hsplit] at h0
        have hM_ann : annihMat (A ω) * A ω = 0 := by
          have hcancel : A ω * ((A ω)ᵀ * A ω)⁻¹ * (A ω)ᵀ * A ω = A ω := by
            calc A ω * ((A ω)ᵀ * A ω)⁻¹ * (A ω)ᵀ * A ω
                = A ω * (((A ω)ᵀ * A ω)⁻¹ * ((A ω)ᵀ * A ω)) := by simp only [Matrix.mul_assoc]
              _ = A ω := by rw [Matrix.nonsing_inv_mul _ hdet_A, Matrix.mul_one]
          unfold annihMat projMat; rw [Matrix.sub_mul, Matrix.one_mul, hcancel, sub_self]
        have hproj0 := congrArg (annihMat (A ω) *ᵥ ·) h0
        rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hM_ann, Matrix.zero_mulVec,
          zero_add, Matrix.mulVec_smul, Matrix.mulVec_zero] at hproj0
        have hcl0 : c_last = 0 := (smul_eq_zero.mp hproj0).resolve_right hM_ne
        rw [hcl0, zero_smul, add_zero] at h0
        have h0g : ((A ω)ᵀ * A ω) *ᵥ c_first = 0 := by
          rw [← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
        have hcf0 : c_first = 0 := by
          have := congrArg (((A ω)ᵀ * A ω)⁻¹ *ᵥ ·) h0g
          rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet_A, Matrix.one_mulVec,
            Matrix.mulVec_zero] at this
        apply hc; ext q
        by_cases hqm : q.1 < m
        · exact congrFun hcf0 ⟨q.1, hqm⟩
        · have hqe : q = ⟨m, Nat.lt_succ_self m⟩ := by apply Fin.ext; show q.1 = m; omega
          rw [hqe]; exact hcl0
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hXc_ne
      exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
  exact ⟨hpd_next, isUnit_iff_ne_zero.mpr hpd_next.det_pos.ne'⟩

private lemma ae_rank_append_gaussian_cols
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n m₀ d : ℕ} (hmd : m₀ + d ≤ n)
    (A₀ : Matrix (Fin n) (Fin m₀) ℝ) (hA₀_rank : A₀.rank = m₀) :
    ∀ {W : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
      {μW : EuclideanSpace ℝ (Fin d)} {S_WW : Matrix (Fin d) (Fin d) ℝ},
      S_WW.PosDef →
      (∀ i : Fin n, Measurable (W i)) →
      iIndepFun W P →
      (∀ i : Fin n, HasLaw (W i) (multivariateGaussian μW S_WW) P) →
      ∀ᵐ ω ∂P,
        (Matrix.of fun i (q : Fin (m₀ + d)) =>
          if h : q.1 < m₀ then A₀ i ⟨q.1, h⟩
          else W i ω ⟨q.1 - m₀, by omega⟩).rank = m₀ + d := by
  induction d with
  | zero =>
    intro W _ _ _ _ _ _
    refine ae_of_all _ fun ω => ?_
    have heq : (Matrix.of fun i (q : Fin (m₀ + 0)) =>
        if h : q.1 < m₀ then A₀ i ⟨q.1, h⟩ else W i ω ⟨q.1 - m₀, by omega⟩) = A₀ := by
      ext i q
      change (if h : q.1 < m₀ then A₀ i ⟨q.1, h⟩ else W i ω ⟨q.1 - m₀, by omega⟩) = A₀ i q
      have hq : q.1 < m₀ := q.isLt; rw [dite_eq_left hq]; rfl
    rw [heq]; exact hA₀_rank
  | succ d ih =>
    intro W μW S_WW hSW hW_meas hW_iindep hW_law
    let emb_d : Fin d → Fin (d + 1) := Fin.castSucc
    have hemb_inj : Function.Injective emb_d := Fin.castSucc_injective d
    let P_proj : Matrix (Fin d) (Fin (d + 1)) ℝ :=
      Matrix.of fun r c => if emb_d r = c then 1 else 0
    let W_prev : Fin n → Ω → EuclideanSpace ℝ (Fin d) :=
      fun i ω => ProbabilityTheory.matrixToEuclideanCLMRect P_proj (W i ω)
    have hP_cov : P_proj * S_WW * P_projᵀ = S_WW.submatrix emb_d emb_d := by
      ext r₁ r₂; simp [P_proj, Matrix.mul_apply]
    have hSW_prev : (S_WW.submatrix emb_d emb_d).PosDef := hSW.submatrix hemb_inj
    have hW_prev_meas : ∀ i, Measurable (W_prev i) :=
      fun i => (ProbabilityTheory.matrixToEuclideanCLMRect P_proj).continuous.measurable.comp (hW_meas i)
    have hW_prev_iindep : iIndepFun W_prev P :=
      hW_iindep.comp (fun _ => ProbabilityTheory.matrixToEuclideanCLMRect P_proj)
        (fun _ => (ProbabilityTheory.matrixToEuclideanCLMRect P_proj).continuous.measurable)
    have hW_prev_law : ∀ i, HasLaw (W_prev i)
        (multivariateGaussian (ProbabilityTheory.matrixToEuclideanCLMRect P_proj μW)
          (S_WW.submatrix emb_d emb_d)) P := by
      intro i
      have hm := Ch05.theorem_5_2 0 P_proj hSW.posSemidef (hW_law i)
      rw [zero_add, hP_cov] at hm
      exact hm.congr (ae_of_all _ fun ω => (zero_add _).symm)
    have hprev_rank := ih (by omega) hSW_prev hW_prev_meas hW_prev_iindep hW_prev_law
    let j_last : Fin (d + 1) := Fin.last d
    obtain ⟨α, γ, v, τ, hτ_pos, hW_last_eq, hv_ind_rem, hv_law⟩ :=
      gaussian_column_conditional_decomposition hSW hW_iindep hW_law j_last
    let m_fn : Matrix (Fin n) (Fin (d + 1 - 1)) ℝ → (Fin n → ℝ) :=
      fun A i => α + (A *ᵥ γ) i
    have hm_cont : Continuous m_fn := by
      have hentry_c : ∀ (i : Fin n) (m : Fin (d + 1 - 1)),
          Continuous (fun A : Matrix (Fin n) (Fin (d + 1 - 1)) ℝ => A i m) :=
        fun i m => (continuous_apply m).comp (continuous_apply i)
      refine continuous_pi fun i => continuous_const.add ?_
      simp only [mulVec, dotProduct]
      exact continuous_finsetSum Finset.univ fun m _ => (hentry_c i m).mul continuous_const
    let W_rem : Ω → Matrix (Fin n) (Fin (d + 1 - 1)) ℝ :=
      fun ω i m => W i ω (skipIdx j_last m)
    have hW_prev_pt : ∀ ω i (m : Fin d), W_prev i ω m = W i ω m.castSucc := by
      intro ω i m
      simp [W_prev, P_proj, emb_d, ProbabilityTheory.ofLp_matrixToEuclideanCLMRect, mulVec, dotProduct]
    let A_comb : Ω → Matrix (Fin n) (Fin (m₀ + d)) ℝ :=
      fun ω => Matrix.of fun i (q : Fin (m₀ + d)) =>
        if h : q.1 < m₀ then A₀ i ⟨q.1, h⟩ else W_prev i ω ⟨q.1 - m₀, by omega⟩
    have hA_comb_meas : Measurable A_comb := by
      refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun q => ?_
      by_cases hq : q.1 < m₀
      · simp only [A_comb, of_apply, dite_eq_left hq]; exact measurable_const
      · simp only [A_comb, of_apply, dite_eq_right hq]
        exact (EuclideanSpace.proj (𝕜 := ℝ) ⟨q.1 - m₀, by omega⟩).continuous.measurable.comp (hW_prev_meas i)
    let buildComb : Matrix (Fin n) (Fin (d + 1 - 1)) ℝ → Matrix (Fin n) (Fin (m₀ + d)) ℝ :=
      fun wr => Matrix.of fun i (q : Fin (m₀ + d)) =>
        if h : q.1 < m₀ then A₀ i ⟨q.1, h⟩ else wr i ⟨q.1 - m₀, by omega⟩
    have hbuild_meas : Measurable buildComb := by
      refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun q => ?_
      by_cases hq : q.1 < m₀
      · simp only [buildComb, of_apply, dite_eq_left hq]; exact measurable_const
      · simp only [buildComb, of_apply, dite_eq_right hq]
        exact (measurable_pi_apply (⟨q.1 - m₀, by omega⟩ : Fin (d + 1 - 1))).comp (measurable_pi_apply i)
    have hbuild_eq : buildComb ∘ W_rem = A_comb := by
      ext ω i q
      by_cases hq : q.1 < m₀
      · simp only [Function.comp_apply, buildComb, A_comb, of_apply, dite_eq_left hq]
      · simp only [Function.comp_apply, buildComb, A_comb, of_apply, dite_eq_right hq]
        rw [hW_prev_pt]; dsimp [W_rem, j_last]; rw [skipIdx_last]
    have hv_ind_comb : IndepFun v A_comb P := by
      rw [← hbuild_eq]; exact hv_ind_rem.comp measurable_id hbuild_meas
    let extractRem : Matrix (Fin n) (Fin (m₀ + d)) ℝ → Matrix (Fin n) (Fin (d + 1 - 1)) ℝ :=
      fun M i m => M i ⟨m₀ + m.1, by omega⟩
    have hextract_cont : Continuous extractRem :=
      continuous_pi fun i => continuous_pi fun m =>
        (continuous_apply (⟨m₀ + m.1, by omega⟩ : Fin (m₀ + d))).comp (continuous_apply i)
    let m_comb : Matrix (Fin n) (Fin (m₀ + d)) ℝ → (Fin n → ℝ) := m_fn ∘ extractRem
    have hm_comb_meas : Measurable m_comb := (hm_cont.comp hextract_cont).measurable
    have hsucc_rank := ae_rank_succ_of_indep_gaussian_col (by omega : (m₀ + d) + 1 ≤ n)
      hA_comb_meas hprev_rank hm_comb_meas hτ_pos hv_ind_comb hv_law
    filter_upwards [hsucc_rank] with ω hrk_succ
    let e_cast : Fin (m₀ + (d + 1)) ≃ Fin ((m₀ + d) + 1) :=
      (Fin.castOrderIso (by omega : m₀ + (d + 1) = (m₀ + d) + 1)).toEquiv
    have hmat_eq : (Matrix.of fun i (q : Fin (m₀ + (d + 1))) =>
        if h : q.1 < m₀ then A₀ i ⟨q.1, h⟩
        else W i ω ⟨q.1 - m₀, by omega⟩) =
        (Matrix.of fun i (q : Fin ((m₀ + d) + 1)) =>
          if h : q.1 < m₀ + d then A_comb ω i ⟨q.1, h⟩
          else m_comb (A_comb ω) i + v ω i).submatrix (Equiv.refl _) e_cast := by
      ext i q
      have hcast_val : (e_cast q).1 = q.1 := rfl
      dsimp only [of_apply, submatrix_apply, Equiv.refl_apply]
      by_cases h1 : q.1 < m₀
      · have h2 : (e_cast q).1 < m₀ + d := by rw [hcast_val]; omega
        rw [dite_eq_left h1, dite_eq_left h2]
        dsimp only [A_comb, of_apply]
        have h1' : (⟨(e_cast q).1, h2⟩ : Fin (m₀ + d)).1 < m₀ := h1
        rw [dite_eq_left h1']; rfl
      · by_cases h2 : q.1 < m₀ + d
        · have h2' : (e_cast q).1 < m₀ + d := h2
          rw [dite_eq_right h1, dite_eq_left h2']
          dsimp only [A_comb, of_apply]
          have h1' : ¬ ((⟨(e_cast q).1, h2'⟩ : Fin (m₀ + d)).1 < m₀) := h1
          rw [dite_eq_right h1', hW_prev_pt]; rfl
        · have h2' : ¬ ((e_cast q).1 < m₀ + d) := h2
          rw [dite_eq_right h1, dite_eq_right h2']
          have hq_top : q.1 - m₀ = d := by omega
          have hj_eq : (⟨q.1 - m₀, by omega⟩ : Fin (d + 1)) = j_last := Fin.ext hq_top
          rw [hj_eq]
          have hex_eq : extractRem (A_comb ω) = W_rem ω := by
            ext r m
            have hm_not : ¬ (m₀ + m.1 < m₀) := by omega
            have hm_sub : m₀ + m.1 - m₀ = m.1 := by omega
            simp only [extractRem, A_comb, of_apply, dite_eq_right hm_not, hW_prev_pt, W_rem, j_last]
            rw [skipIdx_last]
            exact congrArg (W r ω).ofLp (Fin.ext hm_sub)
          change W i ω j_last = m_fn (extractRem (A_comb ω)) i + v ω i
          rw [hex_eq]; exact hW_last_eq ω i
    rw [hmat_eq, Matrix.rank_submatrix]; omega

/-- Almost-sure step `m → m + 1` for the projected endogenous matrix `P₂(Z_full) * Y₂`:
if `m + 1 ≤ ℓ₂`, `(Z_full ω).rank = k₁ + ℓ₂` a.s., `(P₂(Z_full ω) * Y_prev ω).rank = m` a.s.,
and the next column `y_next = m_fn(Y_prev, Z_full) + v` has `v ~ N(0, τ² I_n)` (`τ > 0`)
independent of `(Y_prev, Z_full)`, then appending `P₂(Z_full) *ᵥ y_next` has rank `m + 1` a.s. -/
private lemma ae_rank_proj_succ_of_indep_gaussian_col
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n k₁ ℓ₂ m : ℕ} (hmℓ : m + 1 ≤ ℓ₂)
    {Z₁ : Ω → Matrix (Fin n) (Fin k₁) ℝ} (hZ₁_meas : Measurable Z₁)
    {Z₂ : Ω → Matrix (Fin n) (Fin ℓ₂) ℝ} (hZ₂_meas : Measurable Z₂)
    (hZ_pd : ∀ᵐ ω ∂P, ((stackCols (Z₁ ω) (Z₂ ω))ᵀ * stackCols (Z₁ ω) (Z₂ ω)).PosDef)
    {Y_prev : Ω → Matrix (Fin n) (Fin m) ℝ} (hY_meas : Measurable Y_prev)
    (hW_rank : ∀ᵐ ω ∂P, (projMat (annihMat (Z₁ ω) * Z₂ ω) * Y_prev ω).rank = m)
    {m_fn : Matrix (Fin n) (Fin m) ℝ × Matrix (Fin n) (Fin (k₁ + ℓ₂)) ℝ → (Fin n → ℝ)}
    (hm_meas : Measurable m_fn)
    {v : Ω → EuclideanSpace ℝ (Fin n)} {τ : ℝ} (hτ : 0 < τ)
    (hv_ind : IndepFun v (fun ω => (Y_prev ω, stackCols (Z₁ ω) (Z₂ ω))) P)
    (hv_law : HasLaw v (multivariateGaussian 0 (τ ^ 2 • 1)) P) :
    ∀ᵐ ω ∂P,
      (projMat (annihMat (Z₁ ω) * Z₂ ω) *
        Matrix.of fun i (q : Fin (m + 1)) =>
          if h : q.1 < m then Y_prev ω i ⟨q.1, h⟩
          else m_fn (Y_prev ω, stackCols (Z₁ ω) (Z₂ ω)) i + v ω i).rank = m + 1 := by
  set ν : ℕ := ℓ₂ - m
  have hν_pos : 0 < ν := by omega
  let Z_full : Ω → Matrix (Fin n) (Fin (k₁ + ℓ₂)) ℝ := fun ω => stackCols (Z₁ ω) (Z₂ ω)
  have hZf_meas : Measurable Z_full := by
    refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun q => ?_
    by_cases hq : q.1 < k₁
    · simp only [Z_full, stackCols, of_apply, hq, ↓reduceDIte]
      exact (measurable_pi_apply ⟨q.1, hq⟩).comp ((measurable_pi_apply i).comp hZ₁_meas)
    · simp only [Z_full, stackCols, of_apply, hq, ↓reduceDIte]
      exact (measurable_pi_apply ⟨q.1 - k₁, by omega⟩).comp ((measurable_pi_apply i).comp hZ₂_meas)
  let splitZ₁ : Matrix (Fin n) (Fin (k₁ + ℓ₂)) ℝ → Matrix (Fin n) (Fin k₁) ℝ :=
    fun Z i a => Z i (Fin.castAdd ℓ₂ a)
  let splitZ₂ : Matrix (Fin n) (Fin (k₁ + ℓ₂)) ℝ → Matrix (Fin n) (Fin ℓ₂) ℝ :=
    fun Z i b => Z i (Fin.natAdd k₁ b)
  have hsplitZ₁_cont : Continuous splitZ₁ :=
    continuous_pi fun i => continuous_pi fun a =>
      (continuous_apply (Fin.castAdd ℓ₂ a)).comp (continuous_apply i)
  have hsplitZ₂_cont : Continuous splitZ₂ :=
    continuous_pi fun i => continuous_pi fun b =>
      (continuous_apply (Fin.natAdd k₁ b)).comp (continuous_apply i)
  have hsplit_stack : ∀ Z, stackCols (splitZ₁ Z) (splitZ₂ Z) = Z := by
    intro Z; ext i q
    by_cases hq : q.1 < k₁
    · simp only [stackCols, splitZ₁, of_apply, hq, ↓reduceDIte]
      exact congrArg (Z i) (by ext; simp)
    · simp only [stackCols, splitZ₂, of_apply, hq, ↓reduceDIte]
      exact congrArg (Z i) (by ext; simp; omega)
  have hZ₁_rec : ∀ ω, splitZ₁ (Z_full ω) = Z₁ ω := by
    intro ω; ext i a; simp [splitZ₁, Z_full, stackCols, a.isLt]
  have hZ₂_rec : ∀ ω, splitZ₂ (Z_full ω) = Z₂ ω := by
    intro ω; ext i b
    have hb : ¬ ((Fin.natAdd k₁ b).1 < k₁) := by simp
    simp only [splitZ₂, Z_full, stackCols, of_apply, hb, ↓reduceDIte]
    exact congrArg (Z₂ ω i) (by ext; simp)
  let P₂_of : Matrix (Fin n) (Fin (k₁ + ℓ₂)) ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun Z => projMat (annihMat (splitZ₁ Z) * splitZ₂ Z)
  have hP₂_meas : Measurable P₂_of :=
    measurable_projMat.comp
      (measurable_matMul.comp
        ((measurable_annihMat.comp hsplitZ₁_cont.measurable).prodMk hsplitZ₂_cont.measurable))
  let W_of : Matrix (Fin n) (Fin m) ℝ × Matrix (Fin n) (Fin (k₁ + ℓ₂)) ℝ → Matrix (Fin n) (Fin m) ℝ :=
    fun yz => P₂_of yz.2 * yz.1
  have hW_meas : Measurable W_of :=
    measurable_matMul.comp ((hP₂_meas.comp measurable_snd).prodMk measurable_fst)
  let Q_of : Matrix (Fin n) (Fin m) ℝ × Matrix (Fin n) (Fin (k₁ + ℓ₂)) ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun yz => P₂_of yz.2 - projMat (W_of yz)
  have hQ_meas : Measurable Q_of := by
    refine measurable_pi_iff.mpr fun r => measurable_pi_iff.mpr fun c => ?_
    exact (((measurable_pi_apply c).comp ((measurable_pi_apply r).comp
      (hP₂_meas.comp measurable_snd)))).sub
      (((measurable_pi_apply c).comp ((measurable_pi_apply r).comp
        (measurable_projMat.comp hW_meas))))
  let G_good : Set (Matrix (Fin n) (Fin m) ℝ × Matrix (Fin n) (Fin (k₁ + ℓ₂)) ℝ) :=
    {yz | (yz.2ᵀ * yz.2).det ≠ 0 ∧ ((W_of yz)ᵀ * W_of yz).det ≠ 0}
  have hG_meas : MeasurableSet G_good := by
    have hc1 : Continuous (fun Z : Matrix (Fin n) (Fin (k₁ + ℓ₂)) ℝ => (Zᵀ * Z).det) := by fun_prop
    have hc2 : Continuous (fun W : Matrix (Fin n) (Fin m) ℝ => (Wᵀ * W).det) := by fun_prop
    exact ((hc1.measurable.comp measurable_snd) isOpen_ne.measurableSet).inter
      ((hc2.measurable.comp hW_meas) isOpen_ne.measurableSet)
  let S_bad : Set ((Matrix (Fin n) (Fin m) ℝ × Matrix (Fin n) (Fin (k₁ + ℓ₂)) ℝ) ×
      EuclideanSpace ℝ (Fin n)) :=
    {p | p.1 ∈ G_good} ∩ {p | Q_of p.1 *ᵥ (m_fn p.1 + p.2.ofLp) = 0}
  have hS_bad_meas : MeasurableSet S_bad := by
    refine (measurable_fst hG_meas).inter ?_
    have hf : Measurable (fun p : (Matrix (Fin n) (Fin m) ℝ × Matrix (Fin n) (Fin (k₁ + ℓ₂)) ℝ) ×
        EuclideanSpace ℝ (Fin n) => Q_of p.1 *ᵥ (m_fn p.1 + p.2.ofLp)) := by
      refine measurable_pi_iff.mpr fun i => ?_
      simp only [mulVec, dotProduct, Pi.add_apply]
      refine Finset.measurable_sum Finset.univ fun c _ => ?_
      exact (((measurable_pi_apply c).comp ((measurable_pi_apply i).comp
        (hQ_meas.comp measurable_fst)))).mul
        (((measurable_pi_apply c).comp (hm_meas.comp measurable_fst)).add
          ((EuclideanSpace.proj (𝕜 := ℝ) c).continuous.measurable.comp measurable_snd))
    exact hf (measurableSet_singleton 0)
  let YZ : Ω → Matrix (Fin n) (Fin m) ℝ × Matrix (Fin n) (Fin (k₁ + ℓ₂)) ℝ :=
    fun ω => (Y_prev ω, Z_full ω)
  have hYZ_meas : Measurable YZ := hY_meas.prodMk hZf_meas
  have hprod_eq : P.map (fun ω => (YZ ω, v ω)) = (P.map YZ).prod (P.map v) :=
    (indepFun_iff_map_prod_eq_prod_map_map hYZ_meas.aemeasurable hv_law.aemeasurable).mp hv_ind.symm
  have hslice_zero : ∀ yz : Matrix (Fin n) (Fin m) ℝ × Matrix (Fin n) (Fin (k₁ + ℓ₂)) ℝ,
      (P.map v) (Prod.mk yz ⁻¹' S_bad) = 0 := by
    intro yz
    by_cases hyz : yz ∈ G_good
    · have hZ_rk : yz.2.rank = k₁ + ℓ₂ :=
        (rank_eq_iff_posDef_and_isUnit yz.2).mpr
          ⟨by
            have hu : IsUnit (yz.2ᵀ * yz.2) :=
              (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hyz.1)
            have hrk : (yz.2ᵀ * yz.2).rank = k₁ + ℓ₂ := by simpa using Matrix.rank_of_isUnit _ hu
            rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
              Matrix.rank_conjTranspose_mul_self] at hrk
            exact ((rank_eq_iff_posDef_and_isUnit yz.2).mp hrk).1,
            isUnit_iff_ne_zero.mpr hyz.1⟩
      have hZZ_pd : ((stackCols (splitZ₁ yz.2) (splitZ₂ yz.2))ᵀ *
          stackCols (splitZ₁ yz.2) (splitZ₂ yz.2)).PosDef := by
        rw [hsplit_stack]; exact ((rank_eq_iff_posDef_and_isUnit yz.2).mp hZ_rk).1
      have hW_rk : (W_of yz).rank = m := by
        have hu : IsUnit ((W_of yz)ᵀ * W_of yz) :=
          (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hyz.2)
        have hrk : ((W_of yz)ᵀ * W_of yz).rank = m := by simpa using Matrix.rank_of_isUnit _ hu
        rwa [← Matrix.conjTranspose_eq_transpose_of_trivial,
          Matrix.rank_conjTranspose_mul_self] at hrk
      obtain ⟨hQ_symm, hQ_idem, hQ_tr, _⟩ :=
        subspace_res_proj_props (by omega : m ≤ ℓ₂) (splitZ₁ yz.2) (splitZ₂ yz.2) yz.1 hZZ_pd hW_rk
      set μ_v := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (τ ^ 2 • 1)
      rw [hv_law.map_eq]
      set μ_yz : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (τ⁻¹ • m_fn yz)
      let z_map : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
        fun u => μ_yz + ProbabilityTheory.matrixToEuclideanCLMRect
          (τ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) u
      have hz_law : HasLaw z_map (multivariateGaussian μ_yz 1) μ_v := by
        have hid : HasLaw (id : EuclideanSpace ℝ (Fin n) → _) μ_v μ_v :=
          ⟨measurable_id.aemeasurable, Measure.map_id⟩
        have hm := Ch05.theorem_5_2 μ_yz (τ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ))
          (Matrix.PosSemidef.one.smul (sq_nonneg τ)) hid
        have hcov1 : (τ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) * (τ ^ 2 • 1) *
            (τ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ))ᵀ = 1 := by
          rw [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.one_mul, Matrix.mul_one]
          ext i₁ i₂
          simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
          by_cases h12 : i₁ = i₂
          · subst h12; simp only [ite_true]; field_simp [hτ.ne']
          · simp [h12]
        rw [map_zero, add_zero, hcov1] at hm; exact hm
      obtain ⟨l, hq_law⟩ :=
        hasLaw_norm_sq_symm_idempotent_noncentral hQ_symm hQ_idem hQ_tr μ_yz hz_law
      have hsub : Prod.mk yz ⁻¹' S_bad ⊆
          (fun u => ∑ i : Fin n, ((Q_of yz *ᵥ (z_map u).ofLp) i) ^ 2) ⁻¹' Iic 0 := by
        intro u hu
        have hu0 : Q_of yz *ᵥ (m_fn yz + u.ofLp) = 0 := hu.2
        have hscale_z : (z_map u).ofLp = τ⁻¹ • (m_fn yz + u.ofLp) := by
          ext i; simp [z_map, μ_yz, ProbabilityTheory.ofLp_matrixToEuclideanCLMRect,
            Matrix.smul_mulVec, Matrix.one_mulVec, mul_add]
        rw [Set.mem_preimage, Set.mem_Iic, hscale_z, Matrix.mulVec_smul, hu0]; simp
      refine measure_mono_null hsub ?_
      have hfn_meas : Measurable (fun u : EuclideanSpace ℝ (Fin n) =>
          ∑ i : Fin n, ((Q_of yz *ᵥ (z_map u).ofLp) i) ^ 2) := by
        dsimp [z_map]; fun_prop
      rw [← Measure.map_apply hfn_meas measurableSet_Iic, hq_law.map_eq,
        noncentralChiSquared_eq_poisson_bind_chiSquared hν_pos l,
        Measure.bind_apply measurableSet_Iic Measurable.of_discrete.aemeasurable]
      have h0_all : ∀ k : ℕ, StatLean.MultipleTesting.chiSquared (ν + 2 * k) (Iic 0) = 0 :=
        fun k => chiSqReal_Iic_zero (by positivity)
      rw [lintegral_congr fun k => h0_all k, lintegral_zero]
    · have hemp : Prod.mk yz ⁻¹' S_bad = ∅ := by ext u; simp [S_bad, hyz]
      simp [hemp]
  have hbad_zero : P ((fun ω => (YZ ω, v ω)) ⁻¹' S_bad) = 0 := by
    have : IsProbabilityMeasure (P.map v) := by rw [hv_law.map_eq]; infer_instance
    have : IsProbabilityMeasure (P.map YZ) :=
      isProbabilityMeasure_map_of_aemeasurable hYZ_meas.aemeasurable
    rw [← Measure.map_apply_of_aemeasurable (hYZ_meas.aemeasurable.prodMk hv_law.aemeasurable)
      hS_bad_meas, hprod_eq, Measure.prod_apply hS_bad_meas]
    simp [hslice_zero]
  have hae_not_bad : ∀ᵐ ω ∂P, (YZ ω, v ω) ∉ S_bad := by
    rw [ae_iff]
    have hset : {ω | ¬ (YZ ω, v ω) ∉ S_bad} = (fun ω => (YZ ω, v ω)) ⁻¹' S_bad := by ext ω; simp
    rw [hset]; exact hbad_zero
  filter_upwards [hZ_pd, hW_rank, hae_not_bad] with ω hZω hWω hnb
  obtain ⟨_, hW_det⟩ := (rank_eq_iff_posDef_and_isUnit
    (projMat (annihMat (Z₁ ω) * Z₂ ω) * Y_prev ω)).mp hWω
  have hW_of_eq : W_of (YZ ω) = projMat (annihMat (Z₁ ω) * Z₂ ω) * Y_prev ω := by
    dsimp [W_of, P₂_of, YZ]; rw [hZ₁_rec ω, hZ₂_rec ω]
  have hyz_good : YZ ω ∈ G_good :=
    ⟨hZω.det_pos.ne', by rw [hW_of_eq]; exact isUnit_iff_ne_zero.mp hW_det⟩
  have hQ_ne : Q_of (YZ ω) *ᵥ (m_fn (YZ ω) + (v ω).ofLp) ≠ 0 := fun h0 => hnb ⟨hyz_good, h0⟩
  obtain ⟨_, _, _, hann_eq⟩ :=
    subspace_res_proj_props (by omega : m ≤ ℓ₂) (Z₁ ω) (Z₂ ω) (Y_prev ω) hZω hWω
  have hQ_of_eq : Q_of (YZ ω) = projMat (annihMat (Z₁ ω) * Z₂ ω) -
      projMat (projMat (annihMat (Z₁ ω) * Z₂ ω) * Y_prev ω) := by
    dsimp [Q_of, P₂_of, YZ]; rw [hW_of_eq, hZ₁_rec ω, hZ₂_rec ω]
  set P₂_ω := projMat (annihMat (Z₁ ω) * Z₂ ω)
  set W_prev := P₂_ω * Y_prev ω
  set y_next := m_fn (YZ ω) + (v ω).ofLp
  have hann_ne : annihMat W_prev *ᵥ (P₂_ω *ᵥ y_next) ≠ 0 := by
    rw [hann_eq y_next, ← hQ_of_eq]; exact hQ_ne
  let W_next : Matrix (Fin n) (Fin (m + 1)) ℝ :=
    P₂_ω * Matrix.of fun i (q : Fin (m + 1)) =>
      if h : q.1 < m then Y_prev ω i ⟨q.1, h⟩ else y_next i
  have hW_next_col : W_next = Matrix.of fun i (q : Fin (m + 1)) =>
      if h : q.1 < m then W_prev i ⟨q.1, h⟩ else (P₂_ω *ᵥ y_next) i := by
    ext i q
    by_cases hq : q.1 < m
    · simp only [W_next, W_prev, Matrix.mul_apply, of_apply, hq, ↓reduceDIte]
    · simp only [W_next, y_next, Matrix.mul_apply, mulVec, dotProduct, of_apply, hq, ↓reduceDIte]
  rw [show (projMat (annihMat (Z₁ ω) * Z₂ ω) *
      Matrix.of fun i (q : Fin (m + 1)) =>
        if h : q.1 < m then Y_prev ω i ⟨q.1, h⟩
        else m_fn (Y_prev ω, stackCols (Z₁ ω) (Z₂ ω)) i + v ω i) = W_next from rfl,
    hW_next_col, rank_eq_iff_posDef_and_isUnit]
  have hpd_next : ((Matrix.of fun i (q : Fin (m + 1)) =>
      if h : q.1 < m then W_prev i ⟨q.1, h⟩ else (P₂_ω *ᵥ y_next) i)ᵀ *
      Matrix.of fun i (q : Fin (m + 1)) =>
        if h : q.1 < m then W_prev i ⟨q.1, h⟩ else (P₂_ω *ᵥ y_next) i).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun c hc => ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_mul, Matrix.transpose_transpose]
    · simp only [star_trivial]
      let Wn := Matrix.of fun i (q : Fin (m + 1)) =>
        if h : q.1 < m then W_prev i ⟨q.1, h⟩ else (P₂_ω *ᵥ y_next) i
      have hdot : c ⬝ᵥ ((Wnᵀ * Wn) *ᵥ c) = ∑ i : Fin n, ((Wn *ᵥ c) i) ^ 2 := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        simp [dotProduct, sq]
      rw [hdot]
      have hWc_ne : Wn *ᵥ c ≠ 0 := by
        intro h0
        let c_first : Fin m → ℝ := fun r => c ⟨r.1, Nat.lt_succ_of_lt r.2⟩
        set c_last : ℝ := c ⟨m, Nat.lt_succ_self m⟩
        have hsplit : Wn *ᵥ c = W_prev *ᵥ c_first + c_last • (P₂_ω *ᵥ y_next) := by
          ext i
          simp only [Wn, mulVec, dotProduct, of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [Fin.sum_univ_castSucc]; congr 1
          · refine Finset.sum_congr rfl fun r _ => ?_
            have hr_lt : (r.castSucc).1 < m := r.isLt
            rw [dite_eq_left hr_lt]; rfl
          · have hm_nlt : ¬ ((Fin.last m).1 < m) := by simp
            rw [dite_eq_right hm_nlt]
            change (P₂_ω *ᵥ y_next) i * c ⟨m, Nat.lt_succ_self m⟩ = c_last * (P₂_ω *ᵥ y_next) i
            dsimp [c_last]; ring
        rw [hsplit] at h0
        have hM_ann : annihMat W_prev * W_prev = 0 := by
          have hcancel : W_prev * (W_prevᵀ * W_prev)⁻¹ * W_prevᵀ * W_prev = W_prev := by
            calc W_prev * (W_prevᵀ * W_prev)⁻¹ * W_prevᵀ * W_prev
                = W_prev * ((W_prevᵀ * W_prev)⁻¹ * (W_prevᵀ * W_prev)) := by simp only [Matrix.mul_assoc]
              _ = W_prev := by rw [Matrix.nonsing_inv_mul _ hW_det, Matrix.mul_one]
          unfold annihMat projMat; rw [Matrix.sub_mul, Matrix.one_mul, hcancel, sub_self]
        have hproj0 := congrArg (annihMat W_prev *ᵥ ·) h0
        rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hM_ann, Matrix.zero_mulVec,
          zero_add, Matrix.mulVec_smul, Matrix.mulVec_zero] at hproj0
        have hcl0 : c_last = 0 := (smul_eq_zero.mp hproj0).resolve_right hann_ne
        rw [hcl0, zero_smul, add_zero] at h0
        have h0g : (W_prevᵀ * W_prev) *ᵥ c_first = 0 := by
          rw [← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
        have hcf0 : c_first = 0 := by
          have := congrArg ((W_prevᵀ * W_prev)⁻¹ *ᵥ ·) h0g
          rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hW_det, Matrix.one_mulVec,
            Matrix.mulVec_zero] at this
        apply hc; ext q
        by_cases hqm : q.1 < m
        · exact congrFun hcf0 ⟨q.1, hqm⟩
        · have hqe : q = ⟨m, Nat.lt_succ_self m⟩ := by apply Fin.ext; show q.1 = m; omega
          rw [hqe]; exact hcl0
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hWc_ne
      exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
  exact ⟨hpd_next, isUnit_iff_ne_zero.mpr hpd_next.det_pos.ne'⟩

/-- Weighted & unweighted FWL residual inverse-moment characterization for `W = P₂(Z_full) * Y₂`:
conditioned on `(fwlRem j Y₂, Z_full)`, `fwlRes j W ⬝ᵥ fwlRes j W` has law
`τ_j² * noncentralChiSquared (ℓ₂ - k₂ + 1) l`, giving both the uniform `Z`-weighted upper bound for
`r < ℓ₂ - k₂ + 1` and exact divergence `= ⊤` for `r ≥ ℓ₂ - k₂ + 1`. -/
private lemma lintegral_fwlRes_proj_rpow_iff
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n k₁ k₂ ℓ₂ : ℕ} (hk₂_pos : 1 ≤ k₂) (hkℓ : k₂ ≤ ℓ₂) (j : Fin k₂)
    {r : ℝ} (hr0 : 0 < r)
    {Z₁ : Ω → Matrix (Fin n) (Fin k₁) ℝ} (hZ₁_meas : Measurable Z₁)
    {Z₂ : Ω → Matrix (Fin n) (Fin ℓ₂) ℝ} (hZ₂_meas : Measurable Z₂)
    (hZ_pd : ∀ᵐ ω ∂P, ((stackCols (Z₁ ω) (Z₂ ω))ᵀ * stackCols (Z₁ ω) (Z₂ ω)).PosDef)
    {Y₂ : Ω → Matrix (Fin n) (Fin k₂) ℝ} (hY₂_meas : Measurable Y₂)
    (hW_rank : ∀ᵐ ω ∂P, (projMat (annihMat (Z₁ ω) * Z₂ ω) * Y₂ ω).rank = k₂)
    {m_j : Matrix (Fin n) (Fin (k₂ - 1)) ℝ × Matrix (Fin n) (Fin (k₁ + ℓ₂)) ℝ → (Fin n → ℝ)}
    (hm_meas : Measurable m_j)
    {v_j : Ω → EuclideanSpace ℝ (Fin n)} (hv_meas : Measurable v_j) {τ_j : ℝ} (hτ_j : 0 < τ_j)
    (hy_j : ∀ ω i, Y₂ ω i j = m_j (fwlRem j (Y₂ ω), stackCols (Z₁ ω) (Z₂ ω)) i + v_j ω i)
    (hv_ind : IndepFun v_j (fun ω => (fwlRem j (Y₂ ω), stackCols (Z₁ ω) (Z₂ ω))) P)
    (hv_law : HasLaw v_j (multivariateGaussian 0 (τ_j ^ 2 • 1)) P) :
    let W : Ω → Matrix (Fin n) (Fin k₂) ℝ :=
      fun ω => projMat (annihMat (Z₁ ω) * Z₂ ω) * Y₂ ω
    (r < ((ℓ₂ - k₂ + 1 : ℕ) : ℝ) →
      (∫⁻ ω, ENNReal.ofReal ((fwlRes j (W ω) ⬝ᵥ fwlRes j (W ω)) ^ (-r / 2)) ∂P) < ⊤ ∧
      ∀ {g : Matrix (Fin n) (Fin (k₁ + ℓ₂)) ℝ → ℝ≥0∞}, Measurable g →
        (∫⁻ ω, g (stackCols (Z₁ ω) (Z₂ ω)) ∂P) < ⊤ →
        (∫⁻ ω, g (stackCols (Z₁ ω) (Z₂ ω)) *
          ENNReal.ofReal ((fwlRes j (W ω) ⬝ᵥ fwlRes j (W ω)) ^ (-r / 2)) ∂P) < ⊤) ∧
    (((ℓ₂ - k₂ + 1 : ℕ) : ℝ) ≤ r →
      (∫⁻ ω, ENNReal.ofReal ((fwlRes j (W ω) ⬝ᵥ fwlRes j (W ω)) ^ (-r / 2)) ∂P) = ⊤) := by
  intro W
  set ν : ℕ := ℓ₂ - k₂ + 1
  have hν_pos : 0 < ν := by omega
  have hν_eq : ℓ₂ - (k₂ - 1) = ν := by omega
  let Z_full : Ω → Matrix (Fin n) (Fin (k₁ + ℓ₂)) ℝ := fun ω => stackCols (Z₁ ω) (Z₂ ω)
  have hZf_meas : Measurable Z_full := by
    refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun q => ?_
    by_cases hq : q.1 < k₁
    · simp only [Z_full, stackCols, of_apply, hq, ↓reduceDIte]
      exact (measurable_pi_apply ⟨q.1, hq⟩).comp ((measurable_pi_apply i).comp hZ₁_meas)
    · simp only [Z_full, stackCols, of_apply, hq, ↓reduceDIte]
      exact (measurable_pi_apply ⟨q.1 - k₁, by omega⟩).comp ((measurable_pi_apply i).comp hZ₂_meas)
  let splitZ₁ : Matrix (Fin n) (Fin (k₁ + ℓ₂)) ℝ → Matrix (Fin n) (Fin k₁) ℝ :=
    fun Z i a => Z i (Fin.castAdd ℓ₂ a)
  let splitZ₂ : Matrix (Fin n) (Fin (k₁ + ℓ₂)) ℝ → Matrix (Fin n) (Fin ℓ₂) ℝ :=
    fun Z i b => Z i (Fin.natAdd k₁ b)
  have hsplitZ₁_cont : Continuous splitZ₁ :=
    continuous_pi fun i => continuous_pi fun a =>
      (continuous_apply (Fin.castAdd ℓ₂ a)).comp (continuous_apply i)
  have hsplitZ₂_cont : Continuous splitZ₂ :=
    continuous_pi fun i => continuous_pi fun b =>
      (continuous_apply (Fin.natAdd k₁ b)).comp (continuous_apply i)
  have hsplit_stack : ∀ Z, stackCols (splitZ₁ Z) (splitZ₂ Z) = Z := by
    intro Z; ext i q
    by_cases hq : q.1 < k₁
    · simp only [stackCols, splitZ₁, of_apply, hq, ↓reduceDIte]
      exact congrArg (Z i) (by ext; simp)
    · simp only [stackCols, splitZ₂, of_apply, hq, ↓reduceDIte]
      exact congrArg (Z i) (by ext; simp; omega)
  have hZ₁_rec : ∀ ω, splitZ₁ (Z_full ω) = Z₁ ω := by
    intro ω; ext i a; simp [splitZ₁, Z_full, stackCols, a.isLt]
  have hZ₂_rec : ∀ ω, splitZ₂ (Z_full ω) = Z₂ ω := by
    intro ω; ext i b
    have hb : ¬ ((Fin.natAdd k₁ b).1 < k₁) := by simp
    simp only [splitZ₂, Z_full, stackCols, of_apply, hb, ↓reduceDIte]
    exact congrArg (Z₂ ω i) (by ext; simp)
  let P₂_of : Matrix (Fin n) (Fin (k₁ + ℓ₂)) ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun Z => projMat (annihMat (splitZ₁ Z) * splitZ₂ Z)
  have hP₂_meas : Measurable P₂_of :=
    measurable_projMat.comp
      (measurable_matMul.comp
        ((measurable_annihMat.comp hsplitZ₁_cont.measurable).prodMk hsplitZ₂_cont.measurable))
  let Wrem_of : Matrix (Fin n) (Fin (k₂ - 1)) ℝ × Matrix (Fin n) (Fin (k₁ + ℓ₂)) ℝ →
      Matrix (Fin n) (Fin (k₂ - 1)) ℝ :=
    fun yz => P₂_of yz.2 * yz.1
  have hWrem_meas : Measurable Wrem_of :=
    measurable_matMul.comp ((hP₂_meas.comp measurable_snd).prodMk measurable_fst)
  let YZ_rem : Ω → Matrix (Fin n) (Fin (k₂ - 1)) ℝ × Matrix (Fin n) (Fin (k₁ + ℓ₂)) ℝ :=
    fun ω => (fwlRem j (Y₂ ω), Z_full ω)
  have hYrem_cont : Continuous (fwlRem (n := n) j) :=
    continuous_pi fun i => continuous_pi fun m =>
      (continuous_apply (skipIdx j m)).comp (continuous_apply i)
  have hYZ_meas : Measurable YZ_rem := (hYrem_cont.measurable.comp hY₂_meas).prodMk hZf_meas
  have hfwlRem_W : ∀ ω, fwlRem j (W ω) = Wrem_of (YZ_rem ω) := by
    intro ω; ext i m
    simp only [fwlRem, W, Wrem_of, P₂_of, YZ_rem, Matrix.mul_apply, of_apply, hZ₁_rec ω, hZ₂_rec ω]
  have hWrem_rank_ae : ∀ᵐ ω ∂P, (Wrem_of (YZ_rem ω)).rank = k₂ - 1 := by
    filter_upwards [hW_rank] with ω hrk
    rw [← hfwlRem_W ω]
    exact (fwl_coord_identity hrk j).1
  let q_fun : (Matrix (Fin n) (Fin (k₂ - 1)) ℝ × Matrix (Fin n) (Fin (k₁ + ℓ₂)) ℝ) ×
      EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    fun p => ENNReal.ofReal
      (((annihMat (Wrem_of p.1) *ᵥ (P₂_of p.1.2 *ᵥ (m_j p.1 + p.2.ofLp))) ⬝ᵥ
        (annihMat (Wrem_of p.1) *ᵥ (P₂_of p.1.2 *ᵥ (m_j p.1 + p.2.ofLp)))) ^ (-r / 2))
  have hq_meas : Measurable q_fun := by
    refine Measurable.ennreal_ofReal (Measurable.pow_const ?_ (-r / 2))
    have hp2v : Measurable (fun p : (Matrix (Fin n) (Fin (k₂ - 1)) ℝ ×
        Matrix (Fin n) (Fin (k₁ + ℓ₂)) ℝ) × EuclideanSpace ℝ (Fin n) =>
        P₂_of p.1.2 *ᵥ (m_j p.1 + p.2.ofLp)) := by
      refine measurable_pi_iff.mpr fun i => ?_
      simp only [mulVec, dotProduct, Pi.add_apply]
      refine Finset.measurable_sum Finset.univ fun c _ => ?_
      exact (((measurable_pi_apply c).comp ((measurable_pi_apply i).comp
        (hP₂_meas.comp (measurable_snd.comp measurable_fst))))).mul
        (((measurable_pi_apply c).comp (hm_meas.comp measurable_fst)).add
          ((EuclideanSpace.proj (𝕜 := ℝ) c).continuous.measurable.comp measurable_snd))
    have hvec : Measurable (fun p : (Matrix (Fin n) (Fin (k₂ - 1)) ℝ ×
        Matrix (Fin n) (Fin (k₁ + ℓ₂)) ℝ) × EuclideanSpace ℝ (Fin n) =>
        annihMat (Wrem_of p.1) *ᵥ (P₂_of p.1.2 *ᵥ (m_j p.1 + p.2.ofLp))) := by
      refine measurable_pi_iff.mpr fun i => ?_
      simp only [mulVec, dotProduct]
      refine Finset.measurable_sum Finset.univ fun c _ => ?_
      exact (((measurable_pi_apply c).comp ((measurable_pi_apply i).comp
        (measurable_annihMat.comp (hWrem_meas.comp measurable_fst))))).mul
        ((measurable_pi_apply c).comp hp2v)
    simp only [dotProduct]
    exact Finset.measurable_sum Finset.univ fun i _ =>
      ((measurable_pi_apply i).comp hvec).mul ((measurable_pi_apply i).comp hvec)
  have hu_eq_q : ∀ ω, ENNReal.ofReal ((fwlRes j (W ω) ⬝ᵥ fwlRes j (W ω)) ^ (-r / 2)) =
      q_fun (YZ_rem ω, v_j ω) := by
    intro ω
    have hwcol : (fun i => W ω i j) = P₂_of (YZ_rem ω).2 *ᵥ (m_j (YZ_rem ω) + (v_j ω).ofLp) := by
      ext i
      dsimp [W, P₂_of, YZ_rem]
      rw [hZ₁_rec ω, hZ₂_rec ω]
      simp only [Matrix.mul_apply, mulVec, dotProduct, Pi.add_apply]
      exact Finset.sum_congr rfl fun c _ => by rw [hy_j ω c]
    dsimp [q_fun, fwlRes]
    rw [hfwlRem_W ω, hwcol]
  have hslice_q : ∀ yz : Matrix (Fin n) (Fin (k₂ - 1)) ℝ × Matrix (Fin n) (Fin (k₁ + ℓ₂)) ℝ,
      (yz.2ᵀ * yz.2).PosDef → (Wrem_of yz).rank = k₂ - 1 →
      ∃ l : ℝ≥0,
        (∫⁻ v, q_fun (yz, v) ∂(P.map v_j)) =
          ENNReal.ofReal (τ_j ^ (-r)) *
            ∫⁻ q : ℝ, ENNReal.ofReal (q ^ (-r / 2))
              ∂(StatLean.HypothesisTesting.noncentralChiSquared ν l) := by
    intro yz hZZ_yz hWrk_yz
    have hZZ_stack : ((stackCols (splitZ₁ yz.2) (splitZ₂ yz.2))ᵀ *
        stackCols (splitZ₁ yz.2) (splitZ₂ yz.2)).PosDef := by
      rwa [hsplit_stack]
    obtain ⟨hQ_symm, hQ_idem, hQ_tr, hann_Q⟩ :=
      subspace_res_proj_props (by omega : k₂ - 1 ≤ ℓ₂) (splitZ₁ yz.2) (splitZ₂ yz.2) yz.1
        hZZ_stack hWrk_yz
    rw [hν_eq] at hQ_tr
    set Q_yz := P₂_of yz.2 - projMat (Wrem_of yz)
    set μ_v := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (τ_j ^ 2 • 1)
    rw [hv_law.map_eq]
    set μ_yz : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (τ_j⁻¹ • m_j yz)
    let z_map : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun u => μ_yz + ProbabilityTheory.matrixToEuclideanCLMRect
        (τ_j⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) u
    have hz_law : HasLaw z_map (multivariateGaussian μ_yz 1) μ_v := by
      have hid : HasLaw (id : EuclideanSpace ℝ (Fin n) → _) μ_v μ_v :=
        ⟨measurable_id.aemeasurable, Measure.map_id⟩
      have hm := Ch05.theorem_5_2 μ_yz (τ_j⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ))
        (Matrix.PosSemidef.one.smul (sq_nonneg τ_j)) hid
      have hcov1 : (τ_j⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) * (τ_j ^ 2 • 1) *
          (τ_j⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ))ᵀ = 1 := by
        rw [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, Matrix.mul_one]
        ext i₁ i₂
        simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        by_cases h12 : i₁ = i₂
        · subst h12; simp only [ite_true]; field_simp [hτ_j.ne']
        · simp [h12]
      rw [map_zero, add_zero, hcov1] at hm; exact hm
    obtain ⟨l, hq_law⟩ :=
      hasLaw_norm_sq_symm_idempotent_noncentral hQ_symm hQ_idem hQ_tr μ_yz hz_law
    refine ⟨l, ?_⟩
    let S_fn : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun u => ∑ i : Fin n, ((Q_yz *ᵥ (z_map u).ofLp) i) ^ 2
    have hpt : ∀ u : EuclideanSpace ℝ (Fin n),
        q_fun (yz, u) = ENNReal.ofReal (τ_j ^ (-r)) * ENNReal.ofReal (S_fn u ^ (-r / 2)) := by
      intro u
      have hscale : annihMat (Wrem_of yz) *ᵥ (P₂_of yz.2 *ᵥ (m_j yz + u.ofLp)) =
          τ_j • (Q_yz *ᵥ (z_map u).ofLp) := by
        rw [hann_Q (m_j yz + u.ofLp)]
        have hz_eq : (z_map u).ofLp = τ_j⁻¹ • (m_j yz + u.ofLp) := by
          ext i; simp [z_map, μ_yz, ProbabilityTheory.ofLp_matrixToEuclideanCLMRect,
            Matrix.smul_mulVec, Matrix.one_mulVec, mul_add]
        rw [hz_eq, Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hτ_j.ne', one_smul]
      have hS_nn : 0 ≤ S_fn u := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hdot_eq : (annihMat (Wrem_of yz) *ᵥ (P₂_of yz.2 *ᵥ (m_j yz + u.ofLp))) ⬝ᵥ
          (annihMat (Wrem_of yz) *ᵥ (P₂_of yz.2 *ᵥ (m_j yz + u.ofLp))) = τ_j ^ 2 * S_fn u := by
        rw [hscale]
        simp only [dotProduct, Pi.smul_apply, smul_eq_mul, S_fn, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      dsimp [q_fun]
      rw [hdot_eq, Real.mul_rpow (sq_nonneg τ_j) hS_nn, ← Real.rpow_natCast τ_j 2,
        ← Real.rpow_mul hτ_j.le, show (2 : ℕ) * (-r / 2) = -r by push_cast; ring,
        ENNReal.ofReal_mul (Real.rpow_nonneg hτ_j.le _)]
    simp_rw [hpt]
    have hf_m : Measurable (fun q : ℝ => ENNReal.ofReal (q ^ (-r / 2))) :=
      (measurable_id.pow_const (-r / 2)).ennreal_ofReal
    have hS_meas : Measurable S_fn := by dsimp [S_fn, z_map]; fun_prop
    have hg_meas : Measurable (fun u => ENNReal.ofReal (S_fn u ^ (-r / 2))) :=
      (hS_meas.pow_const (-r / 2)).ennreal_ofReal
    rw [lintegral_const_mul _ hg_meas, ← lintegral_map hf_m hS_meas, hq_law.map_eq]
  have hprod_vj : P.map (fun ω => (YZ_rem ω, v_j ω)) = (P.map YZ_rem).prod (P.map v_j) :=
    (indepFun_iff_map_prod_eq_prod_map_map hYZ_meas.aemeasurable hv_meas.aemeasurable).mp
      hv_ind.symm
  have : IsProbabilityMeasure (P.map v_j) := by rw [hv_law.map_eq]; infer_instance
  have : IsProbabilityMeasure (P.map YZ_rem) :=
    isProbabilityMeasure_map_of_aemeasurable hYZ_meas.aemeasurable
  have hae_yz : ∀ᵐ yz ∂(P.map YZ_rem), (yz.2ᵀ * yz.2).PosDef ∧ (Wrem_of yz).rank = k₂ - 1 := by
    let F_good : Set (Matrix (Fin n) (Fin (k₂ - 1)) ℝ × Matrix (Fin n) (Fin (k₁ + ℓ₂)) ℝ) :=
      {yz | (yz.2ᵀ * yz.2).det ≠ 0 ∧ ((Wrem_of yz)ᵀ * Wrem_of yz).det ≠ 0}
    have hF_meas : MeasurableSet F_good := by
      have hc1 : Continuous (fun Z : Matrix (Fin n) (Fin (k₁ + ℓ₂)) ℝ => (Zᵀ * Z).det) := by fun_prop
      have hc2 : Continuous (fun A : Matrix (Fin n) (Fin (k₂ - 1)) ℝ => (Aᵀ * A).det) := by fun_prop
      exact ((hc1.measurable.comp measurable_snd) isOpen_ne.measurableSet).inter
        ((hc2.measurable.comp hWrem_meas) isOpen_ne.measurableSet)
    have hae_ω : ∀ᵐ ω ∂P, YZ_rem ω ∈ F_good := by
      filter_upwards [hZ_pd, hWrem_rank_ae] with ω hZω hWω
      exact ⟨hZω.det_pos.ne', isUnit_iff_ne_zero.mp ((rank_eq_iff_posDef_and_isUnit _).mp hWω).2⟩
    have hae_map : ∀ᵐ yz ∂(P.map YZ_rem), yz ∈ F_good := by
      have hc : {yz | ¬ yz ∈ F_good} = F_goodᶜ := rfl
      rw [ae_iff, hc, Measure.map_apply hYZ_meas hF_meas.compl]
      exact mem_ae_iff.mp hae_ω
    filter_upwards [hae_map] with yz hyz
    have hZ_rk : yz.2.rank = k₁ + ℓ₂ := by
      have hu : IsUnit (yz.2ᵀ * yz.2) :=
        (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hyz.1)
      have hrk : (yz.2ᵀ * yz.2).rank = k₁ + ℓ₂ := by simpa using Matrix.rank_of_isUnit _ hu
      rwa [← Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.rank_conjTranspose_mul_self] at hrk
    have hW_rk : (Wrem_of yz).rank = k₂ - 1 := by
      have hu : IsUnit ((Wrem_of yz)ᵀ * Wrem_of yz) :=
        (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hyz.2)
      have hrk : ((Wrem_of yz)ᵀ * Wrem_of yz).rank = k₂ - 1 := by
        simpa using Matrix.rank_of_isUnit _ hu
      rwa [← Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.rank_conjTranspose_mul_self] at hrk
    exact ⟨((rank_eq_iff_posDef_and_isUnit yz.2).mp hZ_rk).1, hW_rk⟩
  constructor
  · intro hr_lt
    set K_r : ℝ≥0∞ :=
      ENNReal.ofReal (τ_j ^ (-r)) * ∫⁻ q : ℝ, ENNReal.ofReal (q ^ (-r / 2)) ∂(chiSquared ν)
    have hKr_fin : K_r < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (lintegral_rpow_neg_div_two_chiSquared_lt_top hν_pos hr_lt)
    have hle_slice : ∀ᵐ yz ∂(P.map YZ_rem), (∫⁻ v, q_fun (yz, v) ∂(P.map v_j)) ≤ K_r := by
      filter_upwards [hae_yz] with yz ⟨hZ_yz, hW_yz⟩
      obtain ⟨l, hl⟩ := hslice_q yz hZ_yz hW_yz
      rw [hl]
      exact mul_le_mul_of_nonneg_left
        (lintegral_rpow_neg_div_two_noncentralChiSquared_le hν_pos l hr0.le) zero_le
    have hw_gen : ∀ {g : Matrix (Fin n) (Fin (k₁ + ℓ₂)) ℝ → ℝ≥0∞}, Measurable g →
        (∫⁻ ω, g (Z_full ω) ∂P) < ⊤ →
        (∫⁻ ω, g (Z_full ω) *
          ENNReal.ofReal ((fwlRes j (W ω) ⬝ᵥ fwlRes j (W ω)) ^ (-r / 2)) ∂P) < ⊤ := by
      intro g hg_meas hg_fin
      let G_prod : (Matrix (Fin n) (Fin (k₂ - 1)) ℝ × Matrix (Fin n) (Fin (k₁ + ℓ₂)) ℝ) ×
          EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
        fun p => g p.1.2 * q_fun p
      have hG_meas : Measurable G_prod :=
        (hg_meas.comp (measurable_snd.comp measurable_fst)).mul hq_meas
      have h1 : (∫⁻ ω, g (Z_full ω) *
          ENNReal.ofReal ((fwlRes j (W ω) ⬝ᵥ fwlRes j (W ω)) ^ (-r / 2)) ∂P) =
          ∫⁻ yz, (∫⁻ v, G_prod (yz, v) ∂(P.map v_j)) ∂(P.map YZ_rem) := by
        simp_rw [hu_eq_q]
        change (∫⁻ ω, G_prod (YZ_rem ω, v_j ω) ∂P) = _
        rw [← lintegral_map hG_meas (hYZ_meas.prodMk hv_meas), hprod_vj,
          lintegral_prod G_prod hG_meas.aemeasurable]
      rw [h1]
      have hinner_le : ∀ᵐ yz ∂(P.map YZ_rem),
          (∫⁻ v, G_prod (yz, v) ∂(P.map v_j)) ≤ g yz.2 * K_r := by
        filter_upwards [hle_slice] with yz hyz
        dsimp [G_prod]
        have hq_yz_m : Measurable (fun v => q_fun (yz, v)) :=
          hq_meas.comp (measurable_const.prodMk measurable_id)
        rw [lintegral_const_mul _ hq_yz_m]
        gcongr
      have hg_yz : (∫⁻ yz, g yz.2 ∂(P.map YZ_rem)) = ∫⁻ ω, g (Z_full ω) ∂P := by
        change (∫⁻ yz, (g ∘ Prod.snd) yz ∂(P.map YZ_rem)) = _
        rw [lintegral_map (hg_meas.comp measurable_snd) hYZ_meas]; rfl
      calc
        (∫⁻ yz, (∫⁻ v, G_prod (yz, v) ∂(P.map v_j)) ∂(P.map YZ_rem))
          ≤ ∫⁻ yz, g yz.2 * K_r ∂(P.map YZ_rem) := lintegral_mono_ae hinner_le
        _ = (∫⁻ yz, g yz.2 ∂(P.map YZ_rem)) * K_r :=
            lintegral_mul_const _ (hg_meas.comp measurable_snd)
        _ = (∫⁻ ω, g (Z_full ω) ∂P) * K_r := by rw [hg_yz]
        _ < ⊤ := ENNReal.mul_lt_top hg_fin hKr_fin
    refine ⟨?_, fun hg_m hg_f => hw_gen hg_m hg_f⟩
    simpa [one_mul] using hw_gen (g := fun _ => 1) measurable_const (by simp [measure_univ])
  · intro hr_ge
    have hswap : (∫⁻ ω, ENNReal.ofReal ((fwlRes j (W ω) ⬝ᵥ fwlRes j (W ω)) ^ (-r / 2)) ∂P) =
        ∫⁻ yz, (∫⁻ v, q_fun (yz, v) ∂(P.map v_j)) ∂(P.map YZ_rem) := by
      simp_rw [hu_eq_q]
      rw [← lintegral_map hq_meas (hYZ_meas.prodMk hv_meas), hprod_vj,
        lintegral_prod q_fun hq_meas.aemeasurable]
    rw [hswap]
    have heq_top_ae : ∀ᵐ yz ∂(P.map YZ_rem), (∫⁻ v, q_fun (yz, v) ∂(P.map v_j)) = ⊤ := by
      filter_upwards [hae_yz] with yz ⟨hZ_yz, hW_yz⟩
      obtain ⟨l, hl⟩ := hslice_q yz hZ_yz hW_yz
      rw [hl, lintegral_rpow_neg_div_two_noncentralChiSquared_eq_top hν_pos l hr_ge,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hτ_j _)).ne']
    rw [lintegral_congr_ae heq_top_ae]
    simp [measure_univ]

private lemma lintegral_fwl_err_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n k : ℕ} (j : Fin k)
    {r : ℝ} (hr0 : 0 < r)
    {X : Ω → Matrix (Fin n) (Fin k) ℝ} (hX_meas : Measurable X)
    (hu_pos_ae : ∀ᵐ ω ∂P, 0 < fwlRes j (X ω) ⬝ᵥ fwlRes j (X ω))
    {σ : ℝ} (hσ : 0 < σ)
    {e : Ω → EuclideanSpace ℝ (Fin n)} (he_meas : Measurable e)
    (he_ind : IndepFun e X P)
    (he_law : HasLaw e (multivariateGaussian 0 (σ ^ 2 • 1)) P) :
    ∃ c_Z : ℝ, 0 < c_Z ∧
      (∫⁻ ω, ENNReal.ofReal
        (|((fwlRes j (X ω) ⬝ᵥ (e ω).ofLp) / (fwlRes j (X ω) ⬝ᵥ fwlRes j (X ω)))| ^ r) ∂P) =
        ENNReal.ofReal c_Z *
          ∫⁻ ω, ENNReal.ofReal ((fwlRes j (X ω) ⬝ᵥ fwlRes j (X ω)) ^ (-r / 2)) ∂P := by
  have hu_meas : Measurable (fwlRes (n := n) j) := measurable_fwlRes j
  set c_Z : ℝ := σ ^ r * ((2 : ℝ) ^ (r / 2) / Real.sqrt Real.pi * Real.Gamma ((r + 1) / 2))
  have hc_Z_pos : 0 < c_Z := by
    dsimp [c_Z]
    have : 0 < Real.Gamma ((r + 1) / 2) := Real.Gamma_pos_of_pos (by linarith)
    positivity
  refine ⟨c_Z, hc_Z_pos, ?_⟩
  let e_term : Matrix (Fin n) (Fin k) ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    fun p => ENNReal.ofReal (|((fwlRes j p.1 ⬝ᵥ p.2.ofLp) / (fwlRes j p.1 ⬝ᵥ fwlRes j p.1))| ^ r)
  have he_term_meas : Measurable e_term := by
    refine Measurable.ennreal_ofReal ((Measurable.abs ?_).pow_const r)
    have hnum : Measurable (fun p : Matrix (Fin n) (Fin k) ℝ × EuclideanSpace ℝ (Fin n) =>
        fwlRes j p.1 ⬝ᵥ p.2.ofLp) := by
      simp only [dotProduct]
      exact Finset.measurable_sum Finset.univ fun i _ =>
        ((measurable_pi_apply i).comp (hu_meas.comp measurable_fst)).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp measurable_snd)
    have hden : Measurable (fun p : Matrix (Fin n) (Fin k) ℝ × EuclideanSpace ℝ (Fin n) =>
        fwlRes j p.1 ⬝ᵥ fwlRes j p.1) := by
      simp only [dotProduct]
      exact Finset.measurable_sum Finset.univ fun i _ =>
        ((measurable_pi_apply i).comp (hu_meas.comp measurable_fst)).mul
          ((measurable_pi_apply i).comp (hu_meas.comp measurable_fst))
    exact hnum.div hden
  have hprod_eX : P.map (fun ω => (X ω, e ω)) = (P.map X).prod (P.map e) :=
    (indepFun_iff_map_prod_eq_prod_map_map hX_meas.aemeasurable he_meas.aemeasurable).mp he_ind.symm
  have he_slice : ∀ M : Matrix (Fin n) (Fin k) ℝ, 0 < fwlRes j M ⬝ᵥ fwlRes j M →
      (∫⁻ u, e_term (M, u) ∂(P.map e)) =
        ENNReal.ofReal c_Z * ENNReal.ofReal ((fwlRes j M ⬝ᵥ fwlRes j M) ^ (-r / 2)) := by
    intro M huM_pos
    set norm_u : ℝ := Real.sqrt (fwlRes j M ⬝ᵥ fwlRes j M)
    have hnorm_pos : 0 < norm_u := Real.sqrt_pos.mpr huM_pos
    let w_row : Matrix (Fin 1) (Fin n) ℝ := Matrix.of fun _ i => fwlRes j M i / (norm_u * σ)
    have hw_unit : w_row * (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) * w_rowᵀ = 1 := by
      ext a b
      have ha : a = 0 := Subsingleton.elim a 0
      have hb : b = 0 := Subsingleton.elim b 0
      subst ha hb
      simp only [w_row, of_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.transpose_apply,
        Matrix.one_apply, smul_eq_mul]
      have h1 : (∑ x : Fin n,
          (∑ x_1 : Fin n, fwlRes j M x_1 / (norm_u * σ) * (σ ^ 2 * if x_1 = x then 1 else 0)) *
            (fwlRes j M x / (norm_u * σ))) =
          ∑ x : Fin n, (fwlRes j M x / (norm_u * σ)) * (σ ^ 2 * (fwlRes j M x / (norm_u * σ))) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        ring
      rw [h1]
      have hsum_sq : ∑ x : Fin n, (fwlRes j M x / (norm_u * σ)) *
          (σ ^ 2 * (fwlRes j M x / (norm_u * σ))) =
          (fwlRes j M ⬝ᵥ fwlRes j M) / norm_u ^ 2 := by
        simp only [dotProduct, Finset.sum_div]
        exact Finset.sum_congr rfl fun x _ => by field_simp [hnorm_pos.ne', hσ.ne']
      rw [hsum_sq, Real.sq_sqrt huM_pos.le, div_self huM_pos.ne']; rfl
    rw [he_law.map_eq]
    set μ_e := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (σ ^ 2 • 1)
    have hZ_vec : HasLaw (ProbabilityTheory.matrixToEuclideanCLMRect w_row)
        (multivariateGaussian 0 1) μ_e := by
      have hid : HasLaw (id : EuclideanSpace ℝ (Fin n) → _) μ_e μ_e :=
        ⟨measurable_id.aemeasurable, Measure.map_id⟩
      have hm := Ch05.theorem_5_2 0 w_row (Matrix.PosSemidef.one.smul (sq_nonneg σ)) hid
      rw [map_zero, zero_add, hw_unit] at hm
      exact hm.congr (ae_of_all _ fun u => (zero_add _).symm)
    have hmp0 := measurePreserving_eval_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ (Fin 1))) Matrix.PosSemidef.one (i := 0)
    have hZ_real : HasLaw (fun u : EuclideanSpace ℝ (Fin n) =>
        (ProbabilityTheory.matrixToEuclideanCLMRect w_row u) 0) (gaussianReal 0 1) μ_e := by
      have heval : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) 1).map
          (EuclideanSpace.proj (𝕜 := ℝ) 0) = gaussianReal 0 1 := by
        have h := hmp0.map_eq
        simp only [WithLp.ofLp_zero, Pi.zero_apply, Matrix.one_apply, ite_true,
          Real.toNNReal_one] at h
        exact h
      refine ⟨((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp
        (ProbabilityTheory.matrixToEuclideanCLMRect w_row).continuous).measurable.aemeasurable, ?_⟩
      change μ_e.map ((EuclideanSpace.proj (𝕜 := ℝ) 0) ∘
        ProbabilityTheory.matrixToEuclideanCLMRect w_row) = gaussianReal 0 1
      rw [← AEMeasurable.map_map_of_aemeasurable
        (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.measurable.aemeasurable hZ_vec.aemeasurable,
        hZ_vec.map_eq, heval]
    obtain ⟨hint_Z, hval_Z⟩ := (Ch05.theorem_5_1 hZ_real).2.2.2 r hr0
    let Z_fn : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun u => (ProbabilityTheory.matrixToEuclideanCLMRect w_row u) 0
    have hpt_e : ∀ u : EuclideanSpace ℝ (Fin n),
        e_term (M, u) =
          ENNReal.ofReal ((fwlRes j M ⬝ᵥ fwlRes j M) ^ (-r / 2) * σ ^ r) *
            ENNReal.ofReal (|Z_fn u| ^ r) := by
      intro u
      have hw_val : Z_fn u = (fwlRes j M ⬝ᵥ u.ofLp) / (norm_u * σ) := by
        change (ProbabilityTheory.matrixToEuclideanCLMRect w_row u).ofLp 0 = _
        rw [ProbabilityTheory.ofLp_matrixToEuclideanCLMRect]
        simp only [w_row, of_apply, mulVec, dotProduct, Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by ring
      have hquot : (fwlRes j M ⬝ᵥ u.ofLp) / (fwlRes j M ⬝ᵥ fwlRes j M) =
          ((norm_u)⁻¹ * σ) * Z_fn u := by
        rw [hw_val]
        have hsq_n : norm_u ^ 2 = fwlRes j M ⬝ᵥ fwlRes j M := Real.sq_sqrt huM_pos.le
        field_simp [hnorm_pos.ne', huM_pos.ne', hσ.ne']; rw [hsq_n]
      have hscale_pow : |((norm_u)⁻¹ * σ)| ^ r = (fwlRes j M ⬝ᵥ fwlRes j M) ^ (-r / 2) * σ ^ r := by
        rw [abs_of_pos (by positivity), Real.mul_rpow (by positivity) hσ.le]; congr 1
        dsimp [norm_u]
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg huM_pos.le, ← Real.rpow_mul huM_pos.le]
        congr 1; ring
      dsimp [e_term]
      rw [hquot, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), hscale_pow,
        ENNReal.ofReal_mul (by positivity)]
    simp_rw [hpt_e]
    have hZr_meas : Measurable (fun u : EuclideanSpace ℝ (Fin n) => |Z_fn u| ^ r) :=
      (((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp
        (ProbabilityTheory.matrixToEuclideanCLMRect w_row).continuous).measurable.abs).pow_const r
    rw [lintegral_const_mul _ hZr_meas.ennreal_ofReal,
      ← ofReal_integral_eq_lintegral_ofReal hint_Z (ae_of_all _ fun _ => by positivity),
      hval_Z, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hc_Z_pos.le]
    congr 1; dsimp [c_Z]; ring
  have : IsProbabilityMeasure (P.map e) := by rw [he_law.map_eq]; infer_instance
  have : IsProbabilityMeasure (P.map X) :=
    isProbabilityMeasure_map_of_aemeasurable hX_meas.aemeasurable
  have h1 : (∫⁻ ω, e_term (X ω, e ω) ∂P) =
      ∫⁻ M, (∫⁻ u, e_term (M, u) ∂(P.map e)) ∂(P.map X) := by
    rw [← lintegral_map he_term_meas (hX_meas.prodMk he_meas), hprod_eX,
      lintegral_prod e_term he_term_meas.aemeasurable]
  have hae_pos_X : ∀ᵐ M ∂(P.map X), 0 < fwlRes j M ⬝ᵥ fwlRes j M := by
    have hopen_pos : MeasurableSet {M : Matrix (Fin n) (Fin k) ℝ | 0 < fwlRes j M ⬝ᵥ fwlRes j M} := by
      have hd_m : Measurable (fun M : Matrix (Fin n) (Fin k) ℝ => fwlRes j M ⬝ᵥ fwlRes j M) := by
        simp only [dotProduct]
        exact Finset.measurable_sum Finset.univ fun i _ =>
          ((measurable_pi_apply i).comp hu_meas).mul ((measurable_pi_apply i).comp hu_meas)
      exact hd_m measurableSet_Ioi
    have hc : {M : Matrix (Fin n) (Fin k) ℝ | ¬ 0 < fwlRes j M ⬝ᵥ fwlRes j M} =
        {M : Matrix (Fin n) (Fin k) ℝ | 0 < fwlRes j M ⬝ᵥ fwlRes j M}ᶜ := rfl
    rw [ae_iff, hc, Measure.map_apply hX_meas hopen_pos.compl]
    exact mem_ae_iff.mp hu_pos_ae
  have hcongr_M : (fun M => ∫⁻ u, e_term (M, u) ∂(P.map e)) =ᵐ[P.map X]
      fun M => ENNReal.ofReal c_Z * ENNReal.ofReal ((fwlRes j M ⬝ᵥ fwlRes j M) ^ (-r / 2)) := by
    filter_upwards [hae_pos_X] with M hM; exact he_slice M hM
  have hden_m : Measurable (fun M : Matrix (Fin n) (Fin k) ℝ =>
      ENNReal.ofReal ((fwlRes j M ⬝ᵥ fwlRes j M) ^ (-r / 2))) := by
    refine Measurable.ennreal_ofReal (Measurable.pow_const ?_ (-r / 2))
    simp only [dotProduct]
    exact Finset.measurable_sum Finset.univ fun i _ =>
      ((measurable_pi_apply i).comp hu_meas).mul ((measurable_pi_apply i).comp hu_meas)
  change (∫⁻ ω, e_term (X ω, e ω) ∂P) = _
  rw [h1, lintegral_congr_ae hcongr_M, lintegral_const_mul _ hden_m, lintegral_map hden_m hX_meas]

private def twoSLSEndogCoordFn {n k₁ k₂ ℓ₂ : ℕ}
    (d_fn : Matrix (Fin n) (Fin (k₁ + ℓ₂)) ℝ → (Fin n → ℝ))
    (ψ₂ : Fin k₂ → ℝ) (j : Fin k₂)
    (p : (Matrix (Fin n) (Fin k₂) ℝ × Matrix (Fin n) (Fin (k₁ + ℓ₂)) ℝ) ×
      EuclideanSpace ℝ (Fin n)) : ℝ :=
  let Z₁_m : Matrix (Fin n) (Fin k₁) ℝ := Matrix.of fun i a => p.1.2 i (Fin.castAdd ℓ₂ a)
  twoSLSMat (stackCols Z₁_m p.1.1) p.1.2 (d_fn p.1.2 + p.1.1 *ᵥ ψ₂ + p.2.ofLp) (Fin.natAdd k₁ j)

private lemma measurable_twoSLSMat_coord {A : Type*} [MeasurableSpace A]
    {n k ℓ : ℕ} (q₀ : Fin k)
    {fX : A → Matrix (Fin n) (Fin k) ℝ} (hfX : Measurable fX)
    {fZ : A → Matrix (Fin n) (Fin ℓ) ℝ} (hfZ : Measurable fZ)
    {fY : A → Fin n → ℝ} (hfY : Measurable fY) :
    Measurable (fun a => twoSLSMat (fX a) (fZ a) (fY a) q₀) := by
  have hPZ : Measurable (fun a => projMat (fZ a)) := measurable_projMat.comp hfZ
  have hXtr : Measurable (fun a => (fX a)ᵀ) :=
    measurable_pi_iff.mpr fun q => measurable_pi_iff.mpr fun i =>
      (measurable_pi_apply q).comp ((measurable_pi_apply i).comp hfX)
  have hXPZ : Measurable (fun a => (fX a)ᵀ * projMat (fZ a)) :=
    measurable_matMul.comp (hXtr.prodMk hPZ)
  have hKinv : Measurable (fun a => ((fX a)ᵀ * projMat (fZ a) * fX a)⁻¹) :=
    measurable_nonsing_inv.comp (measurable_matMul.comp (hXPZ.prodMk hfX))
  have hrhs : Measurable (fun a => ((fX a)ᵀ * projMat (fZ a)) *ᵥ fY a) := by
    refine measurable_pi_iff.mpr fun q => ?_
    simp only [mulVec, dotProduct]
    refine Finset.measurable_sum Finset.univ fun i _ => Measurable.mul ?_ ?_
    · exact (measurable_pi_apply i).comp ((measurable_pi_apply q).comp hXPZ)
    · exact (measurable_pi_apply i).comp hfY
  have h2_eq : (fun a => twoSLSMat (fX a) (fZ a) (fY a) q₀) =
      fun a => ∑ q, ((fX a)ᵀ * projMat (fZ a) * fX a)⁻¹ q₀ q *
        (((fX a)ᵀ * projMat (fZ a)) *ᵥ fY a) q := by
    ext a
    unfold twoSLSMat projMat
    have h1 : (fX a)ᵀ * fZ a * ((fZ a)ᵀ * fZ a)⁻¹ * (fZ a)ᵀ * fX a =
        (fX a)ᵀ * (fZ a * ((fZ a)ᵀ * fZ a)⁻¹ * (fZ a)ᵀ) * fX a := by
      simp only [Matrix.mul_assoc]
    have h2 : (fX a)ᵀ * fZ a * ((fZ a)ᵀ * fZ a)⁻¹ * (fZ a)ᵀ =
        (fX a)ᵀ * (fZ a * ((fZ a)ᵀ * fZ a)⁻¹ * (fZ a)ᵀ) := by
      simp only [Matrix.mul_assoc]
    rw [h1, h2]
    rfl
  rw [h2_eq]
  refine Finset.measurable_sum Finset.univ fun q _ => Measurable.mul ?_ ?_
  · exact (measurable_pi_apply q).comp ((measurable_pi_apply q₀).comp hKinv)
  · exact (measurable_pi_apply q).comp hrhs

/-- Coordinatewise Kinal moment equivalence for endogenous 2SLS coordinate `j : Fin k₂`:
`Integrable |β̂_{2sls,2,j}|^r ↔ r < ℓ₂ - k₂ + 1` for `0 < r`. -/
private lemma integrable_twoSLS_endog_coord_iff
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n k₁ k₂ ℓ₂ : ℕ} (hk₂_pos : 1 ≤ k₂) (hkℓ : k₂ ≤ ℓ₂) (j : Fin k₂)
    {r : ℝ} (hr0 : 0 < r)
    {Z₁ : Ω → Matrix (Fin n) (Fin k₁) ℝ} (hZ₁_meas : Measurable Z₁)
    {Z₂ : Ω → Matrix (Fin n) (Fin ℓ₂) ℝ} (hZ₂_meas : Measurable Z₂)
    (hZ_pd : ∀ᵐ ω ∂P, ((stackCols (Z₁ ω) (Z₂ ω))ᵀ * stackCols (Z₁ ω) (Z₂ ω)).PosDef)
    {Y₂ : Ω → Matrix (Fin n) (Fin k₂) ℝ} (hY₂_meas : Measurable Y₂)
    (hW_rank : ∀ᵐ ω ∂P, (projMat (annihMat (Z₁ ω) * Z₂ ω) * Y₂ ω).rank = k₂)
    {d_fn : Matrix (Fin n) (Fin (k₁ + ℓ₂)) ℝ → (Fin n → ℝ)} (hd_meas : Measurable d_fn)
    (hd_int : Integrable
      (fun ω => (∑ i : Fin n, (d_fn (stackCols (Z₁ ω) (Z₂ ω)) i) ^ 2) ^ (r / 2)) P)
    (ψ₂ : Fin k₂ → ℝ) {σ : ℝ} (hσ : 0 < σ)
    {ε : Ω → EuclideanSpace ℝ (Fin n)} (hε_meas : Measurable ε)
    (hε_ind : IndepFun ε (fun ω => (Y₂ ω, stackCols (Z₁ ω) (Z₂ ω))) P)
    (hε_law : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    {Y₁ : Ω → Fin n → ℝ} (hY₁_meas : Measurable Y₁)
    (hY₁ : ∀ ω, Y₁ ω = d_fn (stackCols (Z₁ ω) (Z₂ ω)) + Y₂ ω *ᵥ ψ₂ + (ε ω).ofLp)
    {m_j : Matrix (Fin n) (Fin (k₂ - 1)) ℝ × Matrix (Fin n) (Fin (k₁ + ℓ₂)) ℝ → (Fin n → ℝ)}
    (hm_meas : Measurable m_j)
    {v_j : Ω → EuclideanSpace ℝ (Fin n)} (hv_meas : Measurable v_j) {τ_j : ℝ} (hτ_j : 0 < τ_j)
    (hy_j : ∀ ω i, Y₂ ω i j = m_j (fwlRem j (Y₂ ω), stackCols (Z₁ ω) (Z₂ ω)) i + v_j ω i)
    (hv_ind : IndepFun v_j (fun ω => (fwlRem j (Y₂ ω), stackCols (Z₁ ω) (Z₂ ω))) P)
    (hv_law : HasLaw v_j (multivariateGaussian 0 (τ_j ^ 2 • 1)) P) :
    let β₂_hat : Ω → Fin k₂ → ℝ := fun ω b =>
      twoSLSMat (stackCols (Z₁ ω) (Y₂ ω)) (stackCols (Z₁ ω) (Z₂ ω)) (Y₁ ω) (Fin.natAdd k₁ b)
    (r < (ℓ₂ : ℝ) - (k₂ : ℝ) + 1 → Integrable (fun ω => |β₂_hat ω j| ^ r) P) ∧
      (Integrable (fun ω => |β₂_hat ω j| ^ r) P → r < (ℓ₂ : ℝ) - (k₂ : ℝ) + 1) := by
  intro β₂_hat
  set ν : ℕ := ℓ₂ - k₂ + 1
  have hν_cast : (ν : ℝ) = (ℓ₂ : ℝ) - (k₂ : ℝ) + 1 := by
    have : ν = ℓ₂ + 1 - k₂ := by omega
    rw [this, Nat.cast_sub (by omega : k₂ ≤ ℓ₂ + 1), Nat.cast_add, Nat.cast_one]; ring
  let Z_full : Ω → Matrix (Fin n) (Fin (k₁ + ℓ₂)) ℝ := fun ω => stackCols (Z₁ ω) (Z₂ ω)
  have hZf_meas : Measurable Z_full := by
    refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun q => ?_
    by_cases hq : q.1 < k₁
    · simp only [Z_full, stackCols, of_apply, hq, ↓reduceDIte]
      exact (measurable_pi_apply ⟨q.1, hq⟩).comp ((measurable_pi_apply i).comp hZ₁_meas)
    · simp only [Z_full, stackCols, of_apply, hq, ↓reduceDIte]
      exact (measurable_pi_apply ⟨q.1 - k₁, by omega⟩).comp ((measurable_pi_apply i).comp hZ₂_meas)
  let W : Ω → Matrix (Fin n) (Fin k₂) ℝ :=
    fun ω => projMat (annihMat (Z₁ ω) * Z₂ ω) * Y₂ ω
  let splitZ₁ : Matrix (Fin n) (Fin (k₁ + ℓ₂)) ℝ → Matrix (Fin n) (Fin k₁) ℝ :=
    fun Z i a => Z i (Fin.castAdd ℓ₂ a)
  let splitZ₂ : Matrix (Fin n) (Fin (k₁ + ℓ₂)) ℝ → Matrix (Fin n) (Fin ℓ₂) ℝ :=
    fun Z i b => Z i (Fin.natAdd k₁ b)
  have hsplitZ₁_cont : Continuous splitZ₁ :=
    continuous_pi fun i => continuous_pi fun a =>
      (continuous_apply (Fin.castAdd ℓ₂ a)).comp (continuous_apply i)
  have hsplitZ₂_cont : Continuous splitZ₂ :=
    continuous_pi fun i => continuous_pi fun b =>
      (continuous_apply (Fin.natAdd k₁ b)).comp (continuous_apply i)
  have hZ₁_rec : ∀ ω, splitZ₁ (Z_full ω) = Z₁ ω := by
    intro ω; ext i a; simp [splitZ₁, Z_full, stackCols, a.isLt]
  have hZ₂_rec : ∀ ω, splitZ₂ (Z_full ω) = Z₂ ω := by
    intro ω; ext i b
    have hb : ¬ ((Fin.natAdd k₁ b).1 < k₁) := by simp
    simp only [splitZ₂, Z_full, stackCols, of_apply, hb, ↓reduceDIte]
    exact congrArg (Z₂ ω i) (by ext; simp)
  let W_from_YZ : Matrix (Fin n) (Fin k₂) ℝ × Matrix (Fin n) (Fin (k₁ + ℓ₂)) ℝ →
      Matrix (Fin n) (Fin k₂) ℝ :=
    fun yz => projMat (annihMat (splitZ₁ yz.2) * splitZ₂ yz.2) * yz.1
  have hW_from_meas : Measurable W_from_YZ :=
    measurable_matMul.comp
      ((measurable_projMat.comp
        (measurable_matMul.comp
          ((measurable_annihMat.comp hsplitZ₁_cont.measurable).prodMk
            hsplitZ₂_cont.measurable))).comp measurable_snd |>.prodMk measurable_fst)
  have hW_eq_comp : W = W_from_YZ ∘ fun ω => (Y₂ ω, Z_full ω) := by
    ext ω i b; dsimp [W, W_from_YZ]; rw [hZ₁_rec ω, hZ₂_rec ω]
  have hW_meas : Measurable W := by
    rw [hW_eq_comp]; exact hW_from_meas.comp (hY₂_meas.prodMk hZf_meas)
  have hε_ind_W : IndepFun ε W P := by
    rw [hW_eq_comp]; exact hε_ind.comp measurable_id hW_from_meas
  have hu_meas : Measurable (fwlRes (n := n) j) := measurable_fwlRes j
  have hu_pos_ae : ∀ᵐ ω ∂P, 0 < fwlRes j (W ω) ⬝ᵥ fwlRes j (W ω) := by
    filter_upwards [hW_rank] with ω hrk
    exact (fwl_coord_identity hrk j).2.1
  have h_u_lintegral := lintegral_fwlRes_proj_rpow_iff hk₂_pos hkℓ j hr0 hZ₁_meas hZ₂_meas hZ_pd
    hY₂_meas hW_rank hm_meas hv_meas hτ_j hy_j hv_ind hv_law
  obtain ⟨c_Z, hc_Z_pos, he_lintegral_eq⟩ :=
    lintegral_fwl_err_eq j hr0 hW_meas hu_pos_ae hσ hε_meas hε_ind_W hε_law
  -- Measurability of twoSLSMat and β₂_hat
  have hX_meas : Measurable (fun ω => stackCols (Z₁ ω) (Y₂ ω)) := by
    refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun q => ?_
    by_cases hq : q.1 < k₁
    · simp only [stackCols, of_apply, hq, ↓reduceDIte]
      exact (measurable_pi_apply ⟨q.1, hq⟩).comp ((measurable_pi_apply i).comp hZ₁_meas)
    · simp only [stackCols, of_apply, hq, ↓reduceDIte]
      exact (measurable_pi_apply ⟨q.1 - k₁, by omega⟩).comp ((measurable_pi_apply i).comp hY₂_meas)
  have hβ_meas : Measurable (fun ω => β₂_hat ω j) :=
    measurable_twoSLSMat_coord (Fin.natAdd k₁ j) hX_meas hZf_meas hY₁_meas
  -- Pointwise a.s. FWL decomposition of β₂_hat ω j - ψ₂ j
  have hfwl_gen : ∀ (ω : Ω) (u : Fin n → ℝ),
      ((Z_full ω)ᵀ * Z_full ω).PosDef → (W ω).rank = k₂ →
      twoSLSMat (stackCols (Z₁ ω) (Y₂ ω)) (Z_full ω) (d_fn (Z_full ω) + Y₂ ω *ᵥ ψ₂ + u)
          (Fin.natAdd k₁ j) =
        ψ₂ j +
          (fwlRes j (W ω) ⬝ᵥ d_fn (Z_full ω)) / (fwlRes j (W ω) ⬝ᵥ fwlRes j (W ω)) +
          (fwlRes j (W ω) ⬝ᵥ u) / (fwlRes j (W ω) ⬝ᵥ fwlRes j (W ω)) := by
    intro ω u hZω hWω
    obtain ⟨hWW_pd, hWW_det⟩ := (rank_eq_iff_posDef_and_isUnit (W ω)).mp hWω
    have h2fwl := twoSLSMat_endog_eq_fwl
      (d_fn (Z_full ω) + Y₂ ω *ᵥ ψ₂ + u) (Z₁ ω) (Y₂ ω) (Z₂ ω) hZω hWW_pd j
    dsimp only [Z_full, W] at h2fwl ⊢
    rw [h2fwl]
    obtain ⟨_, hZ₂t_pd, _, _, _⟩ := instrument_proj_decomp (Z₁ ω) (Z₂ ω) hZω
    set Z₂t := annihMat (Z₁ ω) * Z₂ ω
    set P₂_ω := projMat Z₂t
    have hZ₂t_det : IsUnit (Z₂tᵀ * Z₂t).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hZ₂t_pd.isUnit
    have hP₂_symm : P₂_ωᵀ = P₂_ω := by
      dsimp only [P₂_ω, projMat]
      have hs : ((Z₂tᵀ * Z₂t)⁻¹)ᵀ = (Z₂tᵀ * Z₂t)⁻¹ := by
        rw [← conjTranspose_eq_transpose_of_trivial]; exact hZ₂t_pd.inv.isHermitian
      rw [Matrix.transpose_mul (Z₂t * (Z₂tᵀ * Z₂t)⁻¹) Z₂tᵀ,
        Matrix.transpose_transpose Z₂t,
        Matrix.transpose_mul Z₂t (Z₂tᵀ * Z₂t)⁻¹, hs, ← Matrix.mul_assoc]
    have hP₂_idem : P₂_ω * P₂_ω = P₂_ω := by
      dsimp only [P₂_ω, projMat]
      calc (Z₂t * (Z₂tᵀ * Z₂t)⁻¹ * Z₂tᵀ) * (Z₂t * (Z₂tᵀ * Z₂t)⁻¹ * Z₂tᵀ)
          = Z₂t * ((Z₂tᵀ * Z₂t)⁻¹ * (Z₂tᵀ * Z₂t)) * (Z₂tᵀ * Z₂t)⁻¹ * Z₂tᵀ := by
              simp only [Matrix.mul_assoc]
        _ = Z₂t * (Z₂tᵀ * Z₂t)⁻¹ * Z₂tᵀ := by
              rw [Matrix.nonsing_inv_mul _ hZ₂t_det, Matrix.mul_one]
    have hWT_ψ : (P₂_ω * Y₂ ω)ᵀ *ᵥ (Y₂ ω *ᵥ ψ₂) =
        ((P₂_ω * Y₂ ω)ᵀ * (P₂_ω * Y₂ ω)) *ᵥ ψ₂ := by
      rw [Matrix.transpose_mul, hP₂_symm]
      calc ((Y₂ ω)ᵀ * P₂_ω) *ᵥ (Y₂ ω *ᵥ ψ₂)
          = ((Y₂ ω)ᵀ * (P₂_ω * P₂_ω) * Y₂ ω) *ᵥ ψ₂ := by
              rw [hP₂_idem]; simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = ((Y₂ ω)ᵀ * P₂_ω * (P₂_ω * Y₂ ω)) *ᵥ ψ₂ := by simp only [Matrix.mul_assoc]
    have hWW_det' : IsUnit ((P₂_ω * Y₂ ω)ᵀ * (P₂_ω * Y₂ ω)).det := hWW_det
    have hlin : ((P₂_ω * Y₂ ω)ᵀ * (P₂_ω * Y₂ ω))⁻¹ *ᵥ
        ((P₂_ω * Y₂ ω)ᵀ *ᵥ (d_fn (stackCols (Z₁ ω) (Z₂ ω)) + Y₂ ω *ᵥ ψ₂ + u)) =
        ψ₂ + ((P₂_ω * Y₂ ω)ᵀ * (P₂_ω * Y₂ ω))⁻¹ *ᵥ
          ((P₂_ω * Y₂ ω)ᵀ *ᵥ (d_fn (stackCols (Z₁ ω) (Z₂ ω)) + u)) := by
      rw [add_right_comm, Matrix.mulVec_add, hWT_ψ, Matrix.mulVec_add,
        Matrix.mulVec_mulVec ψ₂, Matrix.nonsing_inv_mul _ hWW_det', Matrix.one_mulVec, add_comm]
    have hj_lin := congrFun hlin j
    simp only [Pi.add_apply] at hj_lin
    have hfwl_c := (fwl_coord_identity hWω j).2.2 (d_fn (stackCols (Z₁ ω) (Z₂ ω)) + u)
    dsimp only [W] at hfwl_c
    rw [hj_lin, hfwl_c, dotProduct_add, add_div, add_assoc]
  have hfwl_ae : ∀ᵐ ω ∂P,
      β₂_hat ω j - ψ₂ j =
        (fwlRes j (W ω) ⬝ᵥ d_fn (Z_full ω)) / (fwlRes j (W ω) ⬝ᵥ fwlRes j (W ω)) +
          (fwlRes j (W ω) ⬝ᵥ (ε ω).ofLp) / (fwlRes j (W ω) ⬝ᵥ fwlRes j (W ω)) := by
    filter_upwards [hZ_pd, hW_rank] with ω hZω hWω
    dsimp only [β₂_hat]
    rw [hY₁ ω]
    have h := hfwl_gen ω (ε ω).ofLp hZω hWω
    dsimp only [Z_full] at h ⊢
    linarith
  have huW_meas : Measurable (fun ω => fwlRes j (W ω)) := hu_meas.comp hW_meas
  have hden_ω : Measurable (fun ω => fwlRes j (W ω) ⬝ᵥ fwlRes j (W ω)) := by
    simp only [dotProduct]
    exact Finset.measurable_sum Finset.univ fun i _ =>
      ((measurable_pi_apply i).comp huW_meas).mul ((measurable_pi_apply i).comp huW_meas)
  have herr_meas : Measurable (fun ω =>
      |((fwlRes j (W ω) ⬝ᵥ (ε ω).ofLp) / (fwlRes j (W ω) ⬝ᵥ fwlRes j (W ω)))| ^ r) := by
    refine ((Measurable.div ?_ hden_ω).abs).pow_const r
    simp only [dotProduct]
    exact Finset.measurable_sum Finset.univ fun i _ =>
      ((measurable_pi_apply i).comp huW_meas).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp hε_meas)
  rw [← hν_cast]
  constructor
  · intro hr_lt
    obtain ⟨hu_fin, hw_fin⟩ := h_u_lintegral.1 hr_lt
    have he_fin : (∫⁻ ω, ENNReal.ofReal
        (|((fwlRes j (W ω) ⬝ᵥ (ε ω).ofLp) / (fwlRes j (W ω) ⬝ᵥ fwlRes j (W ω)))| ^ r) ∂P) < ⊤ := by
      rw [he_lintegral_eq]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu_fin
    have hint_err : Integrable
        (fun ω => |((fwlRes j (W ω) ⬝ᵥ (ε ω).ofLp) / (fwlRes j (W ω) ⬝ᵥ fwlRes j (W ω)))| ^ r) P := by
      refine ⟨herr_meas.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      exact (lintegral_congr fun ω => Real.enorm_eq_ofReal (by positivity)).trans_lt he_fin
    -- Drift bound via Cauchy-Schwarz + weighted Fubini bound hw_fin!
    let g_Z : Matrix (Fin n) (Fin (k₁ + ℓ₂)) ℝ → ℝ≥0∞ :=
      fun Z => ENNReal.ofReal ((∑ i : Fin n, (d_fn Z i) ^ 2) ^ (r / 2))
    have hg_meas : Measurable g_Z := by
      refine Measurable.ennreal_ofReal (Measurable.pow_const ?_ (r / 2))
      exact Finset.measurable_sum Finset.univ fun i _ =>
        ((measurable_pi_apply i).comp hd_meas).pow_const 2
    have hg_fin : (∫⁻ ω, g_Z (Z_full ω) ∂P) < ⊤ := by
      have hfin := hd_int.hasFiniteIntegral
      rw [HasFiniteIntegral] at hfin
      refine (lintegral_congr fun ω => ?_).trans_lt hfin
      have hnn : 0 ≤ ∑ i : Fin n, (d_fn (Z_full ω) i) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      exact (Real.enorm_eq_ofReal (Real.rpow_nonneg hnn _)).symm
    have hprod_fin := hw_fin hg_meas hg_fin
    have hmaj_meas : Measurable (fun ω =>
        (∑ i : Fin n, (d_fn (Z_full ω) i) ^ 2) ^ (r / 2) *
          (fwlRes j (W ω) ⬝ᵥ fwlRes j (W ω)) ^ (-r / 2)) := by
      refine Measurable.mul ?_ (hden_ω.pow_const (-r / 2))
      exact (Finset.measurable_sum Finset.univ fun i _ =>
        ((measurable_pi_apply i).comp (hd_meas.comp hZf_meas)).pow_const 2).pow_const (r / 2)
    have hmaj_int : Integrable (fun ω =>
        (∑ i : Fin n, (d_fn (Z_full ω) i) ^ 2) ^ (r / 2) *
          (fwlRes j (W ω) ⬝ᵥ fwlRes j (W ω)) ^ (-r / 2)) P := by
      refine ⟨hmaj_meas.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      refine (lintegral_congr fun ω => ?_).trans_lt hprod_fin
      have hnn1 : 0 ≤ ∑ i : Fin n, (d_fn (Z_full ω) i) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hnn2 : 0 ≤ fwlRes j (W ω) ⬝ᵥ fwlRes j (W ω) :=
        Finset.sum_nonneg fun _ _ => mul_self_nonneg _
      rw [Real.enorm_eq_ofReal (mul_nonneg (Real.rpow_nonneg hnn1 _) (Real.rpow_nonneg hnn2 _)),
        ENNReal.ofReal_mul (Real.rpow_nonneg hnn1 _)]
    have hdrift_meas : Measurable (fun ω =>
        |((fwlRes j (W ω) ⬝ᵥ d_fn (Z_full ω)) / (fwlRes j (W ω) ⬝ᵥ fwlRes j (W ω)))| ^ r) := by
      refine ((Measurable.div ?_ hden_ω).abs).pow_const r
      simp only [dotProduct]
      exact Finset.measurable_sum Finset.univ fun i _ =>
        ((measurable_pi_apply i).comp huW_meas).mul
          ((measurable_pi_apply i).comp (hd_meas.comp hZf_meas))
    have hint_drift : Integrable (fun ω =>
        |((fwlRes j (W ω) ⬝ᵥ d_fn (Z_full ω)) / (fwlRes j (W ω) ⬝ᵥ fwlRes j (W ω)))| ^ r) P := by
      refine Integrable.mono' hmaj_int hdrift_meas.aestronglyMeasurable ?_
      filter_upwards [hu_pos_ae] with ω hu_pos
      rw [Real.norm_of_nonneg (by positivity)]
      set D_sq : ℝ := ∑ i : Fin n, (d_fn (Z_full ω) i) ^ 2
      set U_sq : ℝ := fwlRes j (W ω) ⬝ᵥ fwlRes j (W ω)
      have hD_nn : 0 ≤ D_sq := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hcs_sq : (fwlRes j (W ω) ⬝ᵥ d_fn (Z_full ω)) ^ 2 ≤ U_sq * D_sq := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
          (fwlRes j (W ω)) (d_fn (Z_full ω))
        simpa [U_sq, D_sq, dotProduct, sq] using h
      have hquot_sq : ((fwlRes j (W ω) ⬝ᵥ d_fn (Z_full ω)) / U_sq) ^ 2 ≤ D_sq * U_sq⁻¹ := by
        rw [div_pow]
        calc (fwlRes j (W ω) ⬝ᵥ d_fn (Z_full ω)) ^ 2 / U_sq ^ 2
            ≤ (U_sq * D_sq) / U_sq ^ 2 := div_le_div_of_nonneg_right hcs_sq (sq_nonneg U_sq)
          _ = D_sq * U_sq⁻¹ := by field_simp [hu_pos.ne']
      calc
        |((fwlRes j (W ω) ⬝ᵥ d_fn (Z_full ω)) / U_sq)| ^ r
          = (((fwlRes j (W ω) ⬝ᵥ d_fn (Z_full ω)) / U_sq) ^ 2) ^ (r / 2) := by
              rw [← sq_abs, ← Real.rpow_natCast |((fwlRes j (W ω) ⬝ᵥ d_fn (Z_full ω)) / U_sq)| 2,
                ← Real.rpow_mul (abs_nonneg _)]
              congr 1; push_cast; ring
        _ ≤ (D_sq * U_sq⁻¹) ^ (r / 2) :=
              Real.rpow_le_rpow (sq_nonneg _) hquot_sq (by linarith)
        _ = D_sq ^ (r / 2) * U_sq ^ (-r / 2) := by
              rw [Real.mul_rpow hD_nn (inv_nonneg.mpr hu_pos.le),
                Real.inv_rpow hu_pos.le, ← Real.rpow_neg hu_pos.le, neg_div]
    have hint_diff : Integrable (fun ω => |β₂_hat ω j - ψ₂ j| ^ r) P := by
      refine Integrable.mono' ((hint_drift.add hint_err).const_mul ((2 : ℝ) ^ r))
        (((hβ_meas.sub measurable_const).abs).pow_const r).aestronglyMeasurable ?_
      filter_upwards [hfwl_ae] with ω hfwl
      rw [Real.norm_of_nonneg (by positivity), hfwl]
      have htri := abs_add_le
        ((fwlRes j (W ω) ⬝ᵥ d_fn (Z_full ω)) / (fwlRes j (W ω) ⬝ᵥ fwlRes j (W ω)))
        ((fwlRes j (W ω) ⬝ᵥ (ε ω).ofLp) / (fwlRes j (W ω) ⬝ᵥ fwlRes j (W ω)))
      exact (Real.rpow_le_rpow (by positivity) htri hr0.le).trans
        (add_rpow_le_two_rpow_mul (abs_nonneg _) (abs_nonneg _) hr0.le)
    refine Integrable.mono' ((hint_diff.add (integrable_const (|ψ₂ j| ^ r))).const_mul ((2 : ℝ) ^ r))
      ((hβ_meas.abs).pow_const r).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have htri : |β₂_hat ω j| ≤ |β₂_hat ω j - ψ₂ j| + |ψ₂ j| := by
      simpa using abs_add_le (β₂_hat ω j - ψ₂ j) (ψ₂ j)
    exact (Real.rpow_le_rpow (by positivity) htri hr0.le).trans
      (add_rpow_le_two_rpow_mul (abs_nonneg _) (abs_nonneg _) hr0.le)
  · intro hint_raw
    let YZ_full : Ω → Matrix (Fin n) (Fin k₂) ℝ × Matrix (Fin n) (Fin (k₁ + ℓ₂)) ℝ :=
      fun ω => (Y₂ ω, Z_full ω)
    have hYZf_meas : Measurable YZ_full := hY₂_meas.prodMk hZf_meas
    have hfn_meas : Measurable (twoSLSEndogCoordFn d_fn ψ₂ j) := by
      unfold twoSLSEndogCoordFn; dsimp only
      refine measurable_twoSLSMat_coord (Fin.natAdd k₁ j) ?_ (measurable_snd.comp measurable_fst) ?_
      · refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun q => ?_
        by_cases hq : q.1 < k₁
        · simp only [stackCols, of_apply, hq, ↓reduceDIte]
          exact (measurable_matEntry i (Fin.castAdd ℓ₂ ⟨q.1, hq⟩)).comp
            (measurable_snd.comp measurable_fst)
        · simp only [stackCols, of_apply, hq, ↓reduceDIte]
          exact (measurable_matEntry i ⟨q.1 - k₁, by omega⟩).comp
            (measurable_fst.comp measurable_fst)
      · refine measurable_pi_iff.mpr fun i => ?_
        simp only [Pi.add_apply, mulVec, dotProduct]
        refine (Measurable.add
          ((measurable_pi_apply i).comp (hd_meas.comp (measurable_snd.comp measurable_fst))) ?_).add
          ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp measurable_snd)
        exact Finset.measurable_sum Finset.univ fun c _ =>
          ((measurable_matEntry i c).comp (measurable_fst.comp measurable_fst)).mul_const (ψ₂ c)
    have hpos_eq : ∀ ω, β₂_hat ω j = twoSLSEndogCoordFn d_fn ψ₂ j (YZ_full ω, ε ω) := by
      intro ω
      dsimp only [β₂_hat, twoSLSEndogCoordFn, YZ_full]
      rw [hY₁ ω]
      have hz1 : (Matrix.of fun i a => Z_full ω i (Fin.castAdd ℓ₂ a)) = Z₁ ω := hZ₁_rec ω
      rw [hz1]
    have hprod_eYZ : P.map (fun ω => (YZ_full ω, ε ω)) = (P.map YZ_full).prod (P.map ε) :=
      (indepFun_iff_map_prod_eq_prod_map_map hYZf_meas.aemeasurable hε_meas.aemeasurable).mp
        hε_ind.symm
    have hε_neg_map : P.map (fun ω => -ε ω) = P.map ε := by
      change P.map ((fun u : EuclideanSpace ℝ (Fin n) => -u) ∘ ε) = P.map ε
      rw [← Measure.map_map (by fun_prop) hε_meas, hε_law.map_eq]
      have hneg_mv := Hansen_PSE.Ch05.theorem_5_15 (0 : EuclideanSpace ℝ (Fin n))
        (-(1 : Matrix (Fin n) (Fin n) ℝ)) 0 (Matrix.PosSemidef.one.smul (sq_nonneg σ))
      have hcov_neg : (-(1 : Matrix (Fin n) (Fin n) ℝ)) * (σ ^ 2 • 1) *
          (-(1 : Matrix (Fin n) (Fin n) ℝ))ᵀ = σ ^ 2 • 1 := by simp
      rw [map_zero, add_zero, hcov_neg] at hneg_mv
      have hfn_neg : (fun x : EuclideanSpace ℝ (Fin n) =>
          0 + ProbabilityTheory.matrixToEuclideanCLMRect (-1) x) = fun x => -x := by
        ext x i; simp [ProbabilityTheory.ofLp_matrixToEuclideanCLMRect,
          Matrix.neg_mulVec, Matrix.one_mulVec]
      rwa [hfn_neg] at hneg_mv
    have hpair_neg_map : P.map (fun ω => (YZ_full ω, -ε ω)) = P.map (fun ω => (YZ_full ω, ε ω)) := by
      have hind_neg : IndepFun YZ_full (fun ω => -ε ω) P :=
        hε_ind.symm.comp measurable_id measurable_neg
      have hm_neg : AEMeasurable (fun ω => -ε ω) P := measurable_neg.comp hε_meas |>.aemeasurable
      rw [(indepFun_iff_map_prod_eq_prod_map_map hYZf_meas.aemeasurable hm_neg).mp
        hind_neg, hε_neg_map, ← hprod_eYZ]
    have hint_map : Integrable (fun p => |twoSLSEndogCoordFn d_fn ψ₂ j p| ^ r)
        (P.map (fun ω => (YZ_full ω, ε ω))) := by
      refine (integrable_map_measure
        (((hfn_meas.abs).pow_const r).aestronglyMeasurable)
        (hYZf_meas.prodMk hε_meas).aemeasurable).mpr ?_
      exact hint_raw.congr (ae_of_all _ fun ω => by simp [hpos_eq ω])
    have hint_neg : Integrable (fun ω => |twoSLSEndogCoordFn d_fn ψ₂ j (YZ_full ω, -ε ω)| ^ r) P := by
      rw [← hpair_neg_map] at hint_map
      exact (integrable_map_measure
        (((hfn_meas.abs).pow_const r).aestronglyMeasurable)
        (hYZf_meas.aemeasurable.prodMk hε_meas.neg.aemeasurable)).mp hint_map
    have hdiff_ae : ∀ᵐ ω ∂P,
        twoSLSEndogCoordFn d_fn ψ₂ j (YZ_full ω, ε ω) -
          twoSLSEndogCoordFn d_fn ψ₂ j (YZ_full ω, -ε ω) =
          2 * ((fwlRes j (W ω) ⬝ᵥ (ε ω).ofLp) / (fwlRes j (W ω) ⬝ᵥ fwlRes j (W ω))) := by
      filter_upwards [hZ_pd, hW_rank] with ω hZω hWω
      have hz1 : (Matrix.of fun i a => Z_full ω i (Fin.castAdd ℓ₂ a)) = Z₁ ω := hZ₁_rec ω
      have hp : twoSLSEndogCoordFn d_fn ψ₂ j (YZ_full ω, ε ω) =
          ψ₂ j + (fwlRes j (W ω) ⬝ᵥ d_fn (Z_full ω)) / (fwlRes j (W ω) ⬝ᵥ fwlRes j (W ω)) +
            (fwlRes j (W ω) ⬝ᵥ (ε ω).ofLp) / (fwlRes j (W ω) ⬝ᵥ fwlRes j (W ω)) := by
        dsimp only [twoSLSEndogCoordFn, YZ_full]; rw [hz1]
        exact hfwl_gen ω (ε ω).ofLp hZω hWω
      have hn : twoSLSEndogCoordFn d_fn ψ₂ j (YZ_full ω, -ε ω) =
          ψ₂ j + (fwlRes j (W ω) ⬝ᵥ d_fn (Z_full ω)) / (fwlRes j (W ω) ⬝ᵥ fwlRes j (W ω)) -
            (fwlRes j (W ω) ⬝ᵥ (ε ω).ofLp) / (fwlRes j (W ω) ⬝ᵥ fwlRes j (W ω)) := by
        dsimp only [twoSLSEndogCoordFn, YZ_full]; rw [hz1]
        have h := hfwl_gen ω (-ε ω).ofLp hZω hWω
        have hdot_neg : fwlRes j (W ω) ⬝ᵥ (-ε ω).ofLp = -(fwlRes j (W ω) ⬝ᵥ (ε ω).ofLp) := by
          simp [dotProduct]
        rw [h, hdot_neg, neg_div, sub_eq_add_neg]
      linarith
    have hint_err : Integrable
        (fun ω => |((fwlRes j (W ω) ⬝ᵥ (ε ω).ofLp) / (fwlRes j (W ω) ⬝ᵥ fwlRes j (W ω)))| ^ r) P := by
      refine Integrable.mono' (hint_raw.add hint_neg) herr_meas.aestronglyMeasurable ?_
      filter_upwards [hdiff_ae] with ω hdiff
      rw [Real.norm_of_nonneg (by positivity)]
      set E_val : ℝ := (fwlRes j (W ω) ⬝ᵥ (ε ω).ofLp) / (fwlRes j (W ω) ⬝ᵥ fwlRes j (W ω))
      have h2le : 2 * |E_val| ≤
          |β₂_hat ω j| + |twoSLSEndogCoordFn d_fn ψ₂ j (YZ_full ω, -ε ω)| := by
        have h1 : |2 * E_val| ≤ |twoSLSEndogCoordFn d_fn ψ₂ j (YZ_full ω, ε ω)| +
            |twoSLSEndogCoordFn d_fn ψ₂ j (YZ_full ω, -ε ω)| := by
          rw [← hdiff]; exact abs_sub _ _
        rwa [abs_mul, abs_of_pos two_pos, ← hpos_eq ω] at h1
      have hmax : |E_val| ≤ max |β₂_hat ω j| |twoSLSEndogCoordFn d_fn ψ₂ j (YZ_full ω, -ε ω)| := by
        rcases le_total |β₂_hat ω j| |twoSLSEndogCoordFn d_fn ψ₂ j (YZ_full ω, -ε ω)| with h | h
        · rw [max_eq_right h]; linarith
        · rw [max_eq_left h]; linarith
      calc
        |E_val| ^ r ≤ (max |β₂_hat ω j| |twoSLSEndogCoordFn d_fn ψ₂ j (YZ_full ω, -ε ω)|) ^ r :=
          Real.rpow_le_rpow (abs_nonneg _) hmax hr0.le
        _ ≤ |β₂_hat ω j| ^ r + |twoSLSEndogCoordFn d_fn ψ₂ j (YZ_full ω, -ε ω)| ^ r := by
          rcases le_total |β₂_hat ω j| |twoSLSEndogCoordFn d_fn ψ₂ j (YZ_full ω, -ε ω)| with h | h
          · rw [max_eq_right h]; linarith [Real.rpow_nonneg (abs_nonneg (β₂_hat ω j)) r]
          · rw [max_eq_left h]
            linarith [Real.rpow_nonneg (abs_nonneg (twoSLSEndogCoordFn d_fn ψ₂ j (YZ_full ω, -ε ω))) r]
    have he_lt_top : (∫⁻ ω, ENNReal.ofReal
        (|((fwlRes j (W ω) ⬝ᵥ (ε ω).ofLp) / (fwlRes j (W ω) ⬝ᵥ fwlRes j (W ω)))| ^ r) ∂P) < ⊤ := by
      have hfin := hint_err.hasFiniteIntegral
      rw [HasFiniteIntegral] at hfin
      exact (lintegral_congr fun ω => (Real.enorm_eq_ofReal (by positivity)).symm).trans_lt hfin
    rw [he_lintegral_eq] at he_lt_top
    by_contra hnot_lt
    have hr_ge : (ν : ℝ) ≤ r := not_lt.mp hnot_lt
    rw [h_u_lintegral.2 hr_ge, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc_Z_pos).ne'] at he_lt_top
    exact lt_irrefl ⊤ he_lt_top

/-- Gaussian univariate absolute `r`-th moment integrability for any `HasLaw U (gaussianReal μ v) P`
and `0 < r` (including `v = 0` or `μ ≠ 0`). -/
private lemma integrable_abs_rpow_of_gaussianReal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → ℝ} {μ : ℝ} {v : ℝ≥0} (hU : HasLaw U (gaussianReal μ v) P)
    {r : ℝ} (hr0 : 0 < r) :
    Integrable (fun ω => |U ω| ^ r) P := by
  have hm_abs : Measurable (fun x : ℝ => |x| ^ r) := (measurable_id.abs).pow_const r
  suffices hint : Integrable (fun x : ℝ => |x| ^ r) (gaussianReal μ v) by
    have hmap : Integrable (fun x : ℝ => |x| ^ r) (P.map U) := by rwa [hU.map_eq]
    exact (integrable_map_measure hmap.aestronglyMeasurable hU.aemeasurable).mp hmap
  by_cases hv : v = 0
  · subst hv
    rw [gaussianReal_zero_var]
    exact integrable_dirac (by simp)
  · have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
    set s : ℝ := Real.sqrt (v : ℝ)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hv_pos
    have hid_law : HasLaw (id : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1) :=
      ⟨measurable_id.aemeasurable, Measure.map_id⟩
    have haff : gaussianReal μ v = (gaussianReal 0 1).map (fun z : ℝ => μ + s * z) := by
      have h1 := gaussianReal_const_add (gaussianReal_const_mul hid_law s) μ
      have hm_eq : s * 0 + μ = μ := by ring
      have hv_eq : NNReal.mk (s ^ 2) (sq_nonneg s) * 1 = v := by
        ext; simp [s, sq, Real.mul_self_sqrt hv_pos.le]
      rw [hm_eq, hv_eq] at h1
      have hfn : (fun ω : ℝ => μ + s * id ω) = fun z : ℝ => μ + s * z := rfl
      exact (h1.map_eq.symm.trans (by rw [hfn]))
    rw [haff]
    refine (integrable_map_measure hm_abs.aestronglyMeasurable
      ((measurable_const_add μ).comp (measurable_const_mul s)).aemeasurable).mpr ?_
    obtain ⟨hint_std, _⟩ := (Ch05.theorem_5_1 hid_law).2.2.2 r hr0
    refine Integrable.mono'
      (((integrable_const (|μ| ^ r)).add (hint_std.const_mul (s ^ r))).const_mul ((2 : ℝ) ^ r))
      (hm_abs.comp ((measurable_const_add μ).comp (measurable_const_mul s))).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    dsimp only [Function.comp_apply, id_eq]
    rw [Real.norm_of_nonneg (by positivity)]
    have htri : |μ + s * z| ≤ |μ| + s * |z| := by
      refine (abs_add_le μ (s * z)).trans ?_
      rw [abs_mul, abs_of_pos hs_pos]
    calc
      |μ + s * z| ^ r ≤ (|μ| + s * |z|) ^ r :=
        Real.rpow_le_rpow (abs_nonneg _) htri hr0.le
      _ ≤ (2 : ℝ) ^ r * (|μ| ^ r + (s * |z|) ^ r) :=
        add_rpow_le_two_rpow_mul (abs_nonneg _) (by positivity) hr0.le
      _ = (2 : ℝ) ^ r * (|μ| ^ r + s ^ r * |z| ^ r) := by
        rw [Real.mul_rpow hs_pos.le (abs_nonneg _)]

private lemma integrable_finset_sum_rpow
    {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {r : ℝ} (hr_pos : 0 < r) (s : Finset ι) (f : ι → Ω → ℝ)
    (hfm : ∀ a ∈ s, Measurable (f a))
    (hfnn : ∀ a ∈ s, ∀ ω, 0 ≤ f a ω)
    (hfint : ∀ a ∈ s, Integrable (fun ω => (f a ω) ^ r) P) :
    Integrable (fun ω => (∑ a ∈ s, f a ω) ^ r) P := by
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hr_pos.ne']
  | @insert a s ha ih =>
    have hint_a := hfint a (Finset.mem_insert_self a s)
    have hint_s := ih (fun b hb => hfm b (Finset.mem_insert_of_mem hb))
      (fun b hb => hfnn b (Finset.mem_insert_of_mem hb))
      (fun b hb => hfint b (Finset.mem_insert_of_mem hb))
    refine Integrable.mono' (((hint_a.add hint_s).const_mul ((2 : ℝ) ^ r)))
      ((Finset.measurable_sum (insert a s) fun b hb => hfm b hb).pow_const r).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    have hnn_a : 0 ≤ f a ω := hfnn a (Finset.mem_insert_self a s) ω
    have hnn_s : 0 ≤ ∑ b ∈ s, f b ω :=
      Finset.sum_nonneg fun b hb => hfnn b (Finset.mem_insert_of_mem hb) ω
    have hnn_tot : 0 ≤ (∑ b ∈ insert a s, f b ω) ^ r := by
      rw [Finset.sum_insert ha]; exact Real.rpow_nonneg (add_nonneg hnn_a hnn_s) r
    rw [Real.norm_of_nonneg hnn_tot, Finset.sum_insert ha]
    exact add_rpow_le_two_rpow_mul hnn_a hnn_s hr_pos.le

/-- Unified Kinal reduction from `n` i.i.d. `N(μ, S)` (`S.PosDef`) rows `(Y₁, Y₂, Z_rand)` where
`Z₁` consists of `m₀` deterministic leading columns `A₀` of rank `m₀` (`m₀ ∈ {0, 1}`) followed by
`d₁` Gaussian columns (`m₀ + d₁ = k₁`). -/
private lemma kinal_2sls_from_iid_gaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n k₁ m₀ d₁ k₂ ℓ₂ : ℕ} (hm_eq : m₀ + d₁ = k₁)
    (hk₂ : 1 ≤ k₂) (hkℓ : k₂ ≤ ℓ₂) (hn : k₁ + ℓ₂ ≤ n)
    {r : ℝ} (hr_pos : 0 < r)
    (A₀ : Matrix (Fin n) (Fin m₀) ℝ) (hA₀_rank : A₀.rank = m₀)
    {Y₁ : Ω → Fin n → ℝ} (hY₁_meas : Measurable Y₁)
    {Z₁ : Ω → Matrix (Fin n) (Fin k₁) ℝ} (hZ₁_meas : Measurable Z₁)
    {Y₂ : Ω → Matrix (Fin n) (Fin k₂) ℝ} (hY₂_meas : Measurable Y₂)
    {Z₂ : Ω → Matrix (Fin n) (Fin ℓ₂) ℝ} (hZ₂_meas : Measurable Z₂)
    (hZ₁_det_cols : ∀ ω (i : Fin n) (a : Fin m₀), Z₁ ω i ⟨a.1, by omega⟩ = A₀ i a)
    {μ : EuclideanSpace ℝ (Fin (1 + k₂ + (d₁ + ℓ₂)))}
    {S : Matrix (Fin (1 + k₂ + (d₁ + ℓ₂))) (Fin (1 + k₂ + (d₁ + ℓ₂))) ℝ}
    (hS : S.PosDef)
    (h_iindep : iIndepFun (fun (i : Fin n) ω =>
      WithLp.toLp 2 fun q : Fin (1 + k₂ + (d₁ + ℓ₂)) =>
        if h0 : q.1 < 1 then Y₁ ω i
        else if h1 : q.1 < 1 + k₂ then Y₂ ω i ⟨q.1 - 1, by omega⟩
        else if h2 : q.1 < 1 + k₂ + d₁ then Z₁ ω i ⟨m₀ + (q.1 - (1 + k₂)), by omega⟩
        else Z₂ ω i ⟨q.1 - (1 + k₂ + d₁), by omega⟩) P)
    (h_law : ∀ i : Fin n, HasLaw (fun ω =>
      WithLp.toLp 2 fun q : Fin (1 + k₂ + (d₁ + ℓ₂)) =>
        if h0 : q.1 < 1 then Y₁ ω i
        else if h1 : q.1 < 1 + k₂ then Y₂ ω i ⟨q.1 - 1, by omega⟩
        else if h2 : q.1 < 1 + k₂ + d₁ then Z₁ ω i ⟨m₀ + (q.1 - (1 + k₂)), by omega⟩
        else Z₂ ω i ⟨q.1 - (1 + k₂ + d₁), by omega⟩)
      (multivariateGaussian μ S) P) :
    let β₂_hat : Ω → Fin k₂ → ℝ := fun ω j =>
      twoSLSMat (stackCols (Z₁ ω) (Y₂ ω)) (stackCols (Z₁ ω) (Z₂ ω)) (Y₁ ω)
        (Fin.natAdd k₁ j)
    ∀ j : Fin k₂,
      (r < (ℓ₂ : ℝ) - (k₂ : ℝ) + 1 → Integrable (fun ω => |β₂_hat ω j| ^ r) P) ∧
        (Integrable (fun ω => |β₂_hat ω j| ^ r) P → r < (ℓ₂ : ℝ) - (k₂ : ℝ) + 1) := by
  intro β₂_hat
  let D_tot := 1 + k₂ + (d₁ + ℓ₂)
  let W_all : Fin n → Ω → EuclideanSpace ℝ (Fin D_tot) := fun i ω =>
    WithLp.toLp 2 fun q : Fin D_tot =>
      if h0 : q.1 < 1 then Y₁ ω i
      else if h1 : q.1 < 1 + k₂ then Y₂ ω i ⟨q.1 - 1, by omega⟩
      else if h2 : q.1 < 1 + k₂ + d₁ then Z₁ ω i ⟨m₀ + (q.1 - (1 + k₂)), by omega⟩
      else Z₂ ω i ⟨q.1 - (1 + k₂ + d₁), by omega⟩
  have hWall_meas : ∀ i : Fin n, Measurable (W_all i) := by
    intro i
    refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun q => ?_)
    dsimp only
    split_ifs with h0 h1 h2
    · exact (measurable_pi_apply i).comp hY₁_meas
    · exact (measurable_pi_apply ⟨q.1 - 1, by omega⟩).comp ((measurable_pi_apply i).comp hY₂_meas)
    · exact (measurable_pi_apply ⟨m₀ + (q.1 - (1 + k₂)), by omega⟩).comp
        ((measurable_pi_apply i).comp hZ₁_meas)
    · exact (measurable_pi_apply ⟨q.1 - (1 + k₂ + d₁), by omega⟩).comp
        ((measurable_pi_apply i).comp hZ₂_meas)
  have hZf_m : Measurable (fun ω => stackCols (Z₁ ω) (Z₂ ω)) := by
    refine measurable_pi_iff.mpr fun r' => measurable_pi_iff.mpr fun q => ?_
    by_cases hq : q.1 < k₁
    · simp only [stackCols, of_apply, hq, ↓reduceDIte]
      exact (measurable_pi_apply ⟨q.1, hq⟩).comp ((measurable_pi_apply r').comp hZ₁_meas)
    · simp only [stackCols, of_apply, hq, ↓reduceDIte]
      exact (measurable_pi_apply ⟨q.1 - k₁, by omega⟩).comp
        ((measurable_pi_apply r').comp hZ₂_meas)
  -- Helper: project W_all along any injective `emb : Fin p → Fin D_tot`
  have hsub_row : ∀ {p : ℕ} (emb : Fin p → Fin D_tot), Function.Injective emb →
      let P_emb : Matrix (Fin p) (Fin D_tot) ℝ := Matrix.of fun a b => if emb a = b then 1 else 0
      let W_sub : Fin n → Ω → EuclideanSpace ℝ (Fin p) :=
        fun i ω => ProbabilityTheory.matrixToEuclideanCLMRect P_emb (W_all i ω)
      (S.submatrix emb emb).PosDef ∧
      (∀ i, Measurable (W_sub i)) ∧
      iIndepFun W_sub P ∧
      (∀ i, HasLaw (W_sub i)
        (multivariateGaussian (ProbabilityTheory.matrixToEuclideanCLMRect P_emb μ)
          (S.submatrix emb emb)) P) ∧
      (∀ i ω a, W_sub i ω a = W_all i ω (emb a)) := by
    intro p emb hemb P_emb W_sub
    have hcov : P_emb * S * P_embᵀ = S.submatrix emb emb := by
      ext a₁ a₂; simp [P_emb, Matrix.mul_apply]
    refine ⟨hS.submatrix hemb,
      fun i => (ProbabilityTheory.matrixToEuclideanCLMRect P_emb).continuous.measurable.comp
        (hWall_meas i),
      h_iindep.comp (fun _ => ProbabilityTheory.matrixToEuclideanCLMRect P_emb)
        (fun _ => (ProbabilityTheory.matrixToEuclideanCLMRect P_emb).continuous.measurable),
      fun i => ?_, fun i ω a => ?_⟩
    · have hm := Ch05.theorem_5_2 0 P_emb hS.posSemidef (h_law i)
      rw [zero_add, hcov] at hm
      exact hm.congr (ae_of_all _ fun _ => (zero_add _).symm)
    · simp [W_sub, P_emb, ProbabilityTheory.ofLp_matrixToEuclideanCLMRect, mulVec, dotProduct]
  -- 1. Almost-sure full rank of Z_full = stackCols (Z₁ ω) (Z₂ ω)
  let emb_Z : Fin (d₁ + ℓ₂) → Fin D_tot := fun c => ⟨1 + k₂ + c.1, by omega⟩
  have hemb_Z_inj : Function.Injective emb_Z := fun a b h => Fin.ext (by
    have hv := congrArg Fin.val h; dsimp [emb_Z] at hv; omega)
  obtain ⟨hSZ_pd, hWZ_meas, hWZ_ind, hWZ_law, hWZ_pt⟩ := hsub_row emb_Z hemb_Z_inj
  have hZ_pd : ∀ᵐ ω ∂P, ((stackCols (Z₁ ω) (Z₂ ω))ᵀ * stackCols (Z₁ ω) (Z₂ ω)).PosDef := by
    have hrk := ae_rank_append_gaussian_cols (by omega : m₀ + (d₁ + ℓ₂) ≤ n)
      A₀ hA₀_rank hSZ_pd hWZ_meas hWZ_ind hWZ_law
    filter_upwards [hrk] with ω hrk_ω
    let e_cast : Fin (k₁ + ℓ₂) ≃ Fin (m₀ + (d₁ + ℓ₂)) :=
      (Fin.castOrderIso (by omega)).toEquiv
    have hmat_eq : stackCols (Z₁ ω) (Z₂ ω) =
        (Matrix.of fun i (q : Fin (m₀ + (d₁ + ℓ₂))) =>
          if h : q.1 < m₀ then A₀ i ⟨q.1, h⟩
          else (ProbabilityTheory.matrixToEuclideanCLMRect
            (Matrix.of fun a b => if emb_Z a = b then 1 else 0) (W_all i ω))
            ⟨q.1 - m₀, by omega⟩).submatrix (Equiv.refl _) e_cast := by
      ext i q
      have hq_val : (e_cast q).1 = q.1 := rfl
      by_cases h0 : q.1 < m₀
      · have h1 : q.1 < k₁ := by omega
        have h0' : (e_cast q).1 < m₀ := h0
        simp only [stackCols, of_apply, submatrix_apply, Equiv.refl_apply, h1, h0', ↓reduceDIte]
        exact hZ₁_det_cols ω i ⟨q.1, h0⟩
      · by_cases h1 : q.1 < k₁
        · have h0' : ¬ ((e_cast q).1 < m₀) := h0
          have hn0 : ¬ (1 + k₂ + ((e_cast q).1 - m₀) < 1) := by rw [hq_val]; omega
          have hn1 : ¬ (1 + k₂ + ((e_cast q).1 - m₀) < 1 + k₂) := by rw [hq_val]; omega
          have hy2 : 1 + k₂ + ((e_cast q).1 - m₀) < 1 + k₂ + d₁ := by rw [hq_val]; omega
          simp only [stackCols, of_apply, submatrix_apply, Equiv.refl_apply, h1, h0', ↓reduceDIte,
            hWZ_pt, W_all, emb_Z, hn0, hn1, hy2]
          exact congrArg (Z₁ ω i) (Fin.ext (by dsimp; omega))
        · have h0' : ¬ ((e_cast q).1 < m₀) := h0
          have hn0 : ¬ (1 + k₂ + ((e_cast q).1 - m₀) < 1) := by rw [hq_val]; omega
          have hn1 : ¬ (1 + k₂ + ((e_cast q).1 - m₀) < 1 + k₂) := by rw [hq_val]; omega
          have hn2 : ¬ (1 + k₂ + ((e_cast q).1 - m₀) < 1 + k₂ + d₁) := by rw [hq_val]; omega
          simp only [stackCols, of_apply, submatrix_apply, Equiv.refl_apply, h1, h0', ↓reduceDIte,
            hWZ_pt, W_all, emb_Z, hn0, hn1, hn2]
          exact congrArg (Z₂ ω i) (Fin.ext (by dsimp; omega))
    have hrk_Z : (stackCols (Z₁ ω) (Z₂ ω)).rank = k₁ + ℓ₂ := by
      rw [hmat_eq, Matrix.rank_submatrix]; omega
    exact ((rank_eq_iff_posDef_and_isUnit _).mp hrk_Z).1
  -- 2. Structural decomposition of Y₁ conditioned on (Y₂, Z_rand)
  obtain ⟨α_Y, γ_Y, ε, σ, hσ_pos, hY₁_cond, hε_ind_rem, hε_law⟩ :=
    gaussian_column_conditional_decomposition hS h_iindep h_law ⟨0, by omega⟩
  have hskip0 : ∀ m : Fin (D_tot - 1), skipIdx ⟨0, by omega⟩ m = ⟨m.1 + 1, by omega⟩ := by
    intro m; ext; simp [skipIdx]
  let ψ₂ : Fin k₂ → ℝ := fun b => γ_Y ⟨b.1, by omega⟩
  let δ_Z : Fin (k₁ + ℓ₂) → ℝ := fun q =>
    if q.1 < m₀ then 0 else γ_Y ⟨k₂ + (q.1 - m₀), by omega⟩
  let d_fn : Matrix (Fin n) (Fin (k₁ + ℓ₂)) ℝ → (Fin n → ℝ) :=
    fun Z i => α_Y + (Z *ᵥ δ_Z) i
  have hd_meas : Measurable d_fn := by
    refine measurable_pi_iff.mpr fun i => measurable_const.add ?_
    simp only [mulVec, dotProduct]
    exact Finset.measurable_sum Finset.univ fun q _ => (measurable_matEntry i q).mul_const (δ_Z q)
  have hY₁_decomp : ∀ ω,
      Y₁ ω = d_fn (stackCols (Z₁ ω) (Z₂ ω)) + Y₂ ω *ᵥ ψ₂ + (ε ω).ofLp := by
    intro ω; ext i
    have hrow := hY₁_cond ω i
    have hW0 : W_all i ω ⟨0, by omega⟩ = Y₁ ω i := by
      have h01 : (0 : ℕ) < 1 := by omega
      simp only [W_all, h01, ↓reduceDIte]
    rw [hW0] at hrow
    have hsum_eq : ((fun r m => W_all r ω (skipIdx ⟨0, by omega⟩ m)) *ᵥ γ_Y) i =
        (stackCols (Z₁ ω) (Z₂ ω) *ᵥ δ_Z) i + (Y₂ ω *ᵥ ψ₂) i := by
      simp only [mulVec, dotProduct]
      have hsplit1 : (∑ m : Fin (D_tot - 1), W_all i ω (skipIdx ⟨0, by omega⟩ m) * γ_Y m) =
          (∑ b : Fin k₂, Y₂ ω i b * ψ₂ b) +
          ∑ c : Fin (d₁ + ℓ₂), W_all i ω ⟨1 + k₂ + c.1, by omega⟩ * γ_Y ⟨k₂ + c.1, by omega⟩ := by
        let e_eq : Fin (k₂ + (d₁ + ℓ₂)) ≃ Fin (D_tot - 1) :=
          (Fin.castOrderIso (by omega)).toEquiv
        rw [← Equiv.sum_comp e_eq, Fin.sum_univ_add]
        congr 1
        · refine Finset.sum_congr rfl fun b _ => ?_
          have hev : e_eq (Fin.castAdd (d₁ + ℓ₂) b) = ⟨b.1, by omega⟩ := rfl
          rw [hev, hskip0]
          have hn0 : ¬ (b.1 + 1 < 1) := by omega
          have hy1 : b.1 + 1 < 1 + k₂ := by omega
          simp only [W_all, ψ₂, hn0, hy1, ↓reduceDIte]
          exact congrArg (· * γ_Y ⟨b.1, by omega⟩) (congrArg (Y₂ ω i) (Fin.ext (by dsimp)))
        · refine Finset.sum_congr rfl fun c _ => ?_
          have hev : e_eq (Fin.natAdd k₂ c) = ⟨k₂ + c.1, by omega⟩ := rfl
          rw [hev, hskip0]
          exact congrArg (· * γ_Y ⟨k₂ + c.1, by omega⟩)
            (congrArg (W_all i ω) (Fin.ext (by dsimp; omega)))
      have hsplit2 : (∑ q : Fin (k₁ + ℓ₂), stackCols (Z₁ ω) (Z₂ ω) i q * δ_Z q) =
          ∑ c : Fin (d₁ + ℓ₂), W_all i ω ⟨1 + k₂ + c.1, by omega⟩ * γ_Y ⟨k₂ + c.1, by omega⟩ := by
        let e_z : Fin (m₀ + (d₁ + ℓ₂)) ≃ Fin (k₁ + ℓ₂) :=
          (Fin.castOrderIso (by omega)).toEquiv
        rw [← Equiv.sum_comp e_z, Fin.sum_univ_add]
        have hs0 : (∑ a : Fin m₀, stackCols (Z₁ ω) (Z₂ ω) i (e_z (Fin.castAdd (d₁ + ℓ₂) a)) *
            δ_Z (e_z (Fin.castAdd (d₁ + ℓ₂) a))) = 0 := by
          refine Finset.sum_eq_zero fun a _ => ?_
          have ha : (e_z (Fin.castAdd (d₁ + ℓ₂) a)).1 < m₀ := a.isLt
          simp [δ_Z, ha]
        rw [hs0, zero_add]
        refine Finset.sum_congr rfl fun c _ => ?_
        have hc_val : (e_z (Fin.natAdd m₀ c)).1 = m₀ + c.1 := rfl
        have hc_not : ¬ ((e_z (Fin.natAdd m₀ c)).1 < m₀) := by rw [hc_val]; omega
        have hδ_eq : δ_Z (e_z (Fin.natAdd m₀ c)) = γ_Y ⟨k₂ + c.1, by omega⟩ := by
          dsimp only [δ_Z]
          rw [ite_eq_right hc_not]
          exact congrArg γ_Y (Fin.ext (by dsimp; omega))
        rw [hδ_eq]; congr 1
        have hn0 : ¬ (1 + k₂ + c.1 < 1) := by omega
        have hn1 : ¬ (1 + k₂ + c.1 < 1 + k₂) := by omega
        by_cases hcd : c.1 < d₁
        · have hq1 : (e_z (Fin.natAdd m₀ c)).1 < k₁ := by rw [hc_val]; omega
          have hy2 : 1 + k₂ + c.1 < 1 + k₂ + d₁ := by omega
          simp only [stackCols, W_all, of_apply, hq1, hn0, hn1, hy2, ↓reduceDIte]
          exact congrArg (Z₁ ω i) (Fin.ext (by dsimp; omega))
        · have hq1 : ¬ ((e_z (Fin.natAdd m₀ c)).1 < k₁) := by rw [hc_val]; omega
          have hn2 : ¬ (1 + k₂ + c.1 < 1 + k₂ + d₁) := by omega
          simp only [stackCols, W_all, of_apply, hq1, hn0, hn1, hn2, ↓reduceDIte]
          exact congrArg (Z₂ ω i) (Fin.ext (by dsimp; omega))
      rw [hsplit1, hsplit2, add_comm]
    simp only [Pi.add_apply, d_fn]
    linarith
  -- Independence of ε from (Y₂, stackCols Z₁ Z₂)
  have hε_meas : Measurable ε := by
    have heq_ε : ε = fun ω => WithLp.toLp 2 (fun i =>
        Y₁ ω i - d_fn (stackCols (Z₁ ω) (Z₂ ω)) i - (Y₂ ω *ᵥ ψ₂) i) := by
      ext ω i
      have h := congrFun (hY₁_decomp ω) i
      simp only [Pi.add_apply] at h; dsimp; linarith
    rw [heq_ε]
    refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun i => ?_)
    refine (((measurable_pi_apply i).comp hY₁_meas).sub
      ((measurable_pi_apply i).comp (hd_meas.comp hZf_m))).sub ?_
    simp only [mulVec, dotProduct]
    exact Finset.measurable_sum Finset.univ fun b _ =>
      ((measurable_matEntry i b).comp hY₂_meas).mul_const (ψ₂ b)
  have hε_ind : IndepFun ε (fun ω => (Y₂ ω, stackCols (Z₁ ω) (Z₂ ω))) P := by
    let rebuildYZ : Matrix (Fin n) (Fin (D_tot - 1)) ℝ →
        Matrix (Fin n) (Fin k₂) ℝ × Matrix (Fin n) (Fin (k₁ + ℓ₂)) ℝ :=
      fun M =>
        (Matrix.of fun i b => M i ⟨b.1, by omega⟩,
         Matrix.of fun i q =>
           if h0 : q.1 < m₀ then A₀ i ⟨q.1, h0⟩
           else M i ⟨k₂ + (q.1 - m₀), by omega⟩)
    have hreb_meas : Measurable rebuildYZ := by
      refine Measurable.prodMk
        (measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun b =>
          (measurable_pi_apply (⟨b.1, by omega⟩ : Fin (D_tot - 1))).comp (measurable_pi_apply i))
        (measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun q => ?_)
      by_cases h0 : q.1 < m₀
      · simp only [of_apply, h0, ↓reduceDIte]; exact measurable_const
      · simp only [of_apply, h0, ↓reduceDIte]
        exact (measurable_pi_apply (⟨k₂ + (q.1 - m₀), by omega⟩ : Fin (D_tot - 1))).comp
          (measurable_pi_apply i)
    have hreb_eq : (fun ω => rebuildYZ (fun i m => W_all i ω (skipIdx ⟨0, by omega⟩ m))) =
        fun ω => (Y₂ ω, stackCols (Z₁ ω) (Z₂ ω)) := by
      funext ω; apply Prod.ext
      · ext i b
        dsimp only [rebuildYZ]
        have hn0 : ¬ (b.1 + 1 < 1) := by omega
        have hy1 : b.1 + 1 < 1 + k₂ := by omega
        simp only [of_apply, hskip0, W_all, hn0, hy1, ↓reduceDIte]
        exact congrArg (Y₂ ω i) (Fin.ext (by dsimp))
      · ext i q
        dsimp only [rebuildYZ]
        by_cases h0 : q.1 < m₀
        · have h1 : q.1 < k₁ := by omega
          simp only [stackCols, of_apply, h0, h1, ↓reduceDIte]
          exact (hZ₁_det_cols ω i ⟨q.1, h0⟩).symm
        · have hn0 : ¬ (k₂ + (q.1 - m₀) + 1 < 1) := by omega
          have hn1 : ¬ (k₂ + (q.1 - m₀) + 1 < 1 + k₂) := by omega
          by_cases h1 : q.1 < k₁
          · have hy2 : k₂ + (q.1 - m₀) + 1 < 1 + k₂ + d₁ := by omega
            simp only [stackCols, of_apply, h0, h1, hskip0, W_all, hn0, hn1, hy2, ↓reduceDIte]
            exact congrArg (Z₁ ω i) (Fin.ext (by dsimp; omega))
          · have hn2 : ¬ (k₂ + (q.1 - m₀) + 1 < 1 + k₂ + d₁) := by omega
            simp only [stackCols, of_apply, h0, h1, hskip0, W_all, hn0, hn1, hn2, ↓reduceDIte]
            exact congrArg (Z₂ ω i) (Fin.ext (by dsimp; omega))
    change IndepFun (id ∘ ε) _ P
    rw [← hreb_eq]
    exact hε_ind_rem.comp measurable_id hreb_meas
  -- 3. Integrability of (∑ i, (d_fn (Z_full ω) i)²)^(r/2)
  have hd_int : Integrable
      (fun ω => (∑ i : Fin n, (d_fn (stackCols (Z₁ ω) (Z₂ ω)) i) ^ 2) ^ (r / 2)) P := by
    have hZentry_int : ∀ (i : Fin n) (q : Fin (k₁ + ℓ₂)),
        Integrable (fun ω => |stackCols (Z₁ ω) (Z₂ ω) i q| ^ r) P := by
      intro i q
      by_cases h0 : q.1 < m₀
      · have h1 : q.1 < k₁ := by omega
        have hconst : ∀ ω, |stackCols (Z₁ ω) (Z₂ ω) i q| ^ r = |A₀ i ⟨q.1, h0⟩| ^ r := by
          intro ω; simp only [stackCols, of_apply, h1, ↓reduceDIte]
          exact congrArg (fun x => |x| ^ r) (hZ₁_det_cols ω i ⟨q.1, h0⟩)
        exact (integrable_const _).congr (ae_of_all _ fun ω => (hconst ω).symm)
      · let c_idx : Fin D_tot := ⟨1 + k₂ + (q.1 - m₀), by omega⟩
        have hmp := measurePreserving_eval_multivariateGaussian (μ := μ) hS.posSemidef (i := c_idx)
        have hU_law : HasLaw (fun ω => W_all i ω c_idx)
            (gaussianReal (μ c_idx) (S c_idx c_idx).toNNReal) P := by
          refine ⟨((EuclideanSpace.proj (𝕜 := ℝ) c_idx).continuous.measurable.comp
            (hWall_meas i)).aemeasurable, ?_⟩
          change P.map ((fun v : EuclideanSpace ℝ (Fin D_tot) => v c_idx) ∘ W_all i) = _
          rw [← AEMeasurable.map_map_of_aemeasurable
            (PiLp.continuous_apply 2 _ c_idx).measurable.aemeasurable (h_law i).aemeasurable,
            (h_law i).map_eq]
          exact hmp.map_eq
        have hint_c := integrable_abs_rpow_of_gaussianReal hU_law hr_pos
        refine hint_c.congr (ae_of_all _ fun ω => ?_)
        have hn0 : ¬ (1 + k₂ + (q.1 - m₀) < 1) := by omega
        have hn1 : ¬ (1 + k₂ + (q.1 - m₀) < 1 + k₂) := by omega
        by_cases h1 : q.1 < k₁
        · have hy2 : 1 + k₂ + (q.1 - m₀) < 1 + k₂ + d₁ := by omega
          simp only [W_all, c_idx, stackCols, of_apply, hn0, hn1, hy2, h1, ↓reduceDIte]
          exact congrArg (fun x => |x| ^ r) (congrArg (Z₁ ω i) (Fin.ext (by dsimp; omega)))
        · have hn2 : ¬ (1 + k₂ + (q.1 - m₀) < 1 + k₂ + d₁) := by omega
          simp only [W_all, c_idx, stackCols, of_apply, hn0, hn1, hn2, h1, ↓reduceDIte]
          exact congrArg (fun x => |x| ^ r) (congrArg (Z₂ ω i) (Fin.ext (by dsimp; omega)))
    have hdi_int : ∀ i : Fin n,
        Integrable (fun ω => |d_fn (stackCols (Z₁ ω) (Z₂ ω)) i| ^ r) P := by
      intro i
      have hterm_int : Integrable (fun ω =>
          (∑ q : Fin (k₁ + ℓ₂), |stackCols (Z₁ ω) (Z₂ ω) i q * δ_Z q|) ^ r) P := by
        refine integrable_finset_sum_rpow hr_pos Finset.univ
          (fun q ω => |stackCols (Z₁ ω) (Z₂ ω) i q * δ_Z q|)
          (fun q _ => (((measurable_matEntry i q).comp hZf_m).mul_const (δ_Z q)).abs)
          (fun _ _ _ => abs_nonneg _)
          (fun q _ => ?_)
        have heq_q : (fun ω => |stackCols (Z₁ ω) (Z₂ ω) i q * δ_Z q| ^ r) =
            fun ω => |δ_Z q| ^ r * |stackCols (Z₁ ω) (Z₂ ω) i q| ^ r := by
          ext ω; rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), mul_comm]
        rw [heq_q]
        exact (hZentry_int i q).const_mul _
      refine Integrable.mono'
        ((((integrable_const (|α_Y| ^ r)).add hterm_int).const_mul ((2 : ℝ) ^ r)))
        ((((measurable_pi_apply i).comp (hd_meas.comp hZf_m)).abs).pow_const r).aestronglyMeasurable
        (ae_of_all _ fun ω => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      have htri : |d_fn (stackCols (Z₁ ω) (Z₂ ω)) i| ≤
          |α_Y| + ∑ q : Fin (k₁ + ℓ₂), |stackCols (Z₁ ω) (Z₂ ω) i q * δ_Z q| := by
        dsimp [d_fn, mulVec, dotProduct]
        exact (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
      exact (Real.rpow_le_rpow (abs_nonneg _) htri hr_pos.le).trans
        (add_rpow_le_two_rpow_mul (abs_nonneg _)
          (Finset.sum_nonneg fun _ _ => abs_nonneg _) hr_pos.le)
    have hsum_d_int : Integrable
        (fun ω => (∑ i : Fin n, |d_fn (stackCols (Z₁ ω) (Z₂ ω)) i|) ^ r) P :=
      integrable_finset_sum_rpow hr_pos Finset.univ
        (fun i ω => |d_fn (stackCols (Z₁ ω) (Z₂ ω)) i|)
        (fun i _ => ((measurable_pi_apply i).comp (hd_meas.comp hZf_m)).abs)
        (fun _ _ _ => abs_nonneg _)
        (fun i _ => hdi_int i)
    have htarget_m : Measurable (fun ω =>
        (∑ i : Fin n, (d_fn (stackCols (Z₁ ω) (Z₂ ω)) i) ^ 2) ^ (r / 2)) :=
      (Finset.measurable_sum Finset.univ fun i _ =>
        ((measurable_pi_apply i).comp (hd_meas.comp hZf_m)).pow_const 2).pow_const (r / 2)
    refine Integrable.mono' hsum_d_int htarget_m.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    have hnn_sq : 0 ≤ ∑ i : Fin n, (d_fn (stackCols (Z₁ ω) (Z₂ ω)) i) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hnn_sq _)]
    have hle_sq : ∑ i : Fin n, (d_fn (stackCols (Z₁ ω) (Z₂ ω)) i) ^ 2 ≤
        (∑ i : Fin n, |d_fn (stackCols (Z₁ ω) (Z₂ ω)) i|) ^ 2 := by
      have h1 : ∑ i : Fin n, (d_fn (stackCols (Z₁ ω) (Z₂ ω)) i) ^ 2 =
          ∑ i : Fin n, |d_fn (stackCols (Z₁ ω) (Z₂ ω)) i| ^ 2 :=
        Finset.sum_congr rfl fun _ _ => (sq_abs _).symm
      rw [h1]
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _
    calc
      (∑ i : Fin n, (d_fn (stackCols (Z₁ ω) (Z₂ ω)) i) ^ 2) ^ (r / 2)
        ≤ ((∑ i : Fin n, |d_fn (stackCols (Z₁ ω) (Z₂ ω)) i|) ^ 2) ^ (r / 2) :=
          Real.rpow_le_rpow hnn_sq hle_sq (by linarith)
      _ = (∑ i : Fin n, |d_fn (stackCols (Z₁ ω) (Z₂ ω)) i|) ^ r := by
          rw [← Real.rpow_natCast (∑ i : Fin n, |d_fn (stackCols (Z₁ ω) (Z₂ ω)) i|) 2,
            ← Real.rpow_mul (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
          congr 1; push_cast; ring
  -- 4. Almost-sure full rank of P₂(Z_full ω) * Y₂ ω by induction on m ≤ k₂
  have hW_prefix_rank : ∀ (m : ℕ) (hm : m ≤ k₂),
      ∀ᵐ ω ∂P,
        (projMat (annihMat (Z₁ ω) * Z₂ ω) *
          Matrix.of fun i (q : Fin m) => Y₂ ω i ⟨q.1, lt_of_lt_of_le q.2 hm⟩).rank = m := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ae_of_all _ fun ω => ?_
      rw [rank_eq_iff_posDef_and_isUnit]
      have hpd0 : (((projMat (annihMat (Z₁ ω) * Z₂ ω) *
          Matrix.of fun i (q : Fin 0) => Y₂ ω i ⟨q.1, by omega⟩))ᵀ *
          (projMat (annihMat (Z₁ ω) * Z₂ ω) *
            Matrix.of fun i (q : Fin 0) => Y₂ ω i ⟨q.1, by omega⟩)).PosDef :=
        Matrix.posDef_iff_dotProduct_mulVec.mpr
          ⟨by ext a b; exact Fin.elim0 a,
            fun v hv => False.elim (hv (funext fun a => Fin.elim0 a))⟩
      exact ⟨hpd0, isUnit_iff_ne_zero.mpr hpd0.det_pos.ne'⟩
    | succ m ih =>
      intro hm
      have hprev := ih (by omega)
      let emb_m : Fin ((m + 1) + (d₁ + ℓ₂)) → Fin D_tot := fun c =>
        if hc : c.1 < m + 1 then ⟨1 + c.1, by omega⟩
        else ⟨1 + k₂ + (c.1 - (m + 1)), by omega⟩
      have hemb_m_inj : Function.Injective emb_m := by
        intro a b hab
        have hv := congrArg Fin.val hab; dsimp only [emb_m] at hv
        split_ifs at hv <;> (dsimp only at hv; exact Fin.ext (by omega))
      obtain ⟨hSm_pd, _, hWm_ind, hWm_law, hWm_pt⟩ := hsub_row emb_m hemb_m_inj
      let j_m : Fin ((m + 1) + (d₁ + ℓ₂)) := ⟨m, by omega⟩
      obtain ⟨α_m, γ_m, v_m, τ_m, hτ_m_pos, hym_cond, hvm_ind_rem, hvm_law⟩ :=
        gaussian_column_conditional_decomposition hSm_pd hWm_ind hWm_law j_m
      let γ_Yprev : Fin m → ℝ := fun a => γ_m ⟨a.1, by omega⟩
      let γ_Zf : Fin (k₁ + ℓ₂) → ℝ := fun q =>
        if q.1 < m₀ then 0 else γ_m ⟨m + (q.1 - m₀), by omega⟩
      let m_fn : Matrix (Fin n) (Fin m) ℝ × Matrix (Fin n) (Fin (k₁ + ℓ₂)) ℝ → (Fin n → ℝ) :=
        fun yz i => α_m + (yz.1 *ᵥ γ_Yprev) i + (yz.2 *ᵥ γ_Zf) i
      have hm_meas : Measurable m_fn := by
        refine measurable_pi_iff.mpr fun i => (Measurable.add measurable_const ?_).add ?_
        · simp only [mulVec, dotProduct]
          exact Finset.measurable_sum Finset.univ fun a _ =>
            ((measurable_matEntry i a).comp measurable_fst).mul_const (γ_Yprev a)
        · simp only [mulVec, dotProduct]
          exact Finset.measurable_sum Finset.univ fun q _ =>
            ((measurable_matEntry i q).comp measurable_snd).mul_const (γ_Zf q)
      let Y_prev : Ω → Matrix (Fin n) (Fin m) ℝ :=
        fun ω => Matrix.of fun i (q : Fin m) => Y₂ ω i ⟨q.1, by omega⟩
      have hYprev_meas : Measurable Y_prev :=
        measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun q =>
          (measurable_matEntry i (⟨q.1, by omega⟩ : Fin k₂)).comp hY₂_meas
      have hvm_ind : IndepFun v_m (fun ω => (Y_prev ω, stackCols (Z₁ ω) (Z₂ ω))) P := by
        let rebuild_m : Matrix (Fin n) (Fin ((m + 1) + (d₁ + ℓ₂) - 1)) ℝ →
            Matrix (Fin n) (Fin m) ℝ × Matrix (Fin n) (Fin (k₁ + ℓ₂)) ℝ :=
          fun M =>
            (Matrix.of fun i a => M i ⟨a.1, by omega⟩,
             Matrix.of fun i q =>
               if h0 : q.1 < m₀ then A₀ i ⟨q.1, h0⟩
               else M i ⟨m + (q.1 - m₀), by omega⟩)
        have hreb_m : Measurable rebuild_m := by
          refine Measurable.prodMk
            (measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun a =>
              (measurable_pi_apply (⟨a.1, by omega⟩ : Fin ((m + 1) + (d₁ + ℓ₂) - 1))).comp
                (measurable_pi_apply i))
            (measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun q => ?_)
          by_cases h0 : q.1 < m₀
          · simp only [of_apply, h0, ↓reduceDIte]; exact measurable_const
          · simp only [of_apply, h0, ↓reduceDIte]
            exact (measurable_pi_apply
              (⟨m + (q.1 - m₀), by omega⟩ : Fin ((m + 1) + (d₁ + ℓ₂) - 1))).comp
              (measurable_pi_apply i)
        have hreb_eq : (fun ω => rebuild_m (fun i c =>
            (ProbabilityTheory.matrixToEuclideanCLMRect
              (Matrix.of fun a b => if emb_m a = b then 1 else 0) (W_all i ω))
              (skipIdx j_m c))) =
            fun ω => (Y_prev ω, stackCols (Z₁ ω) (Z₂ ω)) := by
          funext ω; apply Prod.ext
          · ext i a
            dsimp only [rebuild_m, Y_prev]
            have hsk : skipIdx j_m ⟨a.1, by omega⟩ = ⟨a.1, by omega⟩ := by
              ext; simp [skipIdx, j_m, a.isLt]
            have ham1 : a.1 < m + 1 := by omega
            have hn0 : ¬ (1 + a.1 < 1) := by omega
            have hy1 : 1 + a.1 < 1 + k₂ := by omega
            simp only [of_apply, hWm_pt, hsk, emb_m, ham1, W_all, hn0, hy1, ↓reduceDIte]
            exact congrArg (Y₂ ω i) (Fin.ext (by dsimp; omega))
          · ext i q
            dsimp only [rebuild_m]
            by_cases h0 : q.1 < m₀
            · have h1 : q.1 < k₁ := by omega
              simp only [stackCols, of_apply, h0, h1, ↓reduceDIte]
              exact (hZ₁_det_cols ω i ⟨q.1, h0⟩).symm
            · have hsk : skipIdx j_m ⟨m + (q.1 - m₀), by omega⟩ =
                  ⟨m + 1 + (q.1 - m₀), by omega⟩ := by
                ext; dsimp [skipIdx, j_m]
                rw [ite_eq_right (by omega : ¬ (m + (q.1 - m₀) < m))]; omega
              have hnm : ¬ (m + 1 + (q.1 - m₀) < m + 1) := by omega
              have hn0 : ¬ (1 + k₂ + (m + 1 + (q.1 - m₀) - (m + 1)) < 1) := by omega
              have hn1 : ¬ (1 + k₂ + (m + 1 + (q.1 - m₀) - (m + 1)) < 1 + k₂) := by omega
              by_cases h1 : q.1 < k₁
              · have hy2 : 1 + k₂ + (m + 1 + (q.1 - m₀) - (m + 1)) < 1 + k₂ + d₁ := by omega
                simp only [stackCols, of_apply, h0, h1, hWm_pt, hsk, emb_m, hnm, W_all,
                  hn0, hn1, hy2, ↓reduceDIte]
                exact congrArg (Z₁ ω i) (Fin.ext (by dsimp; omega))
              · have hn2 : ¬ (1 + k₂ + (m + 1 + (q.1 - m₀) - (m + 1)) < 1 + k₂ + d₁) := by omega
                simp only [stackCols, of_apply, h0, h1, hWm_pt, hsk, emb_m, hnm, W_all,
                  hn0, hn1, hn2, ↓reduceDIte]
                exact congrArg (Z₂ ω i) (Fin.ext (by dsimp; omega))
        change IndepFun (id ∘ v_m) _ P
        rw [← hreb_eq]
        exact hvm_ind_rem.comp measurable_id hreb_m
      have hym_eq : ∀ ω i,
          Y₂ ω i ⟨m, hm⟩ = m_fn (Y_prev ω, stackCols (Z₁ ω) (Z₂ ω)) i + v_m ω i := by
        intro ω i
        have hc := hym_cond ω i
        rw [hWm_pt] at hc
        have hjm_val : W_all i ω (emb_m j_m) = Y₂ ω i ⟨m, hm⟩ := by
          have hm1 : m < m + 1 := by omega
          have hn0 : ¬ (1 + m < 1) := by omega
          have hy1 : 1 + m < 1 + k₂ := by omega
          simp only [emb_m, j_m, hm1, W_all, hn0, hy1, ↓reduceDIte]
          exact congrArg (Y₂ ω i) (Fin.ext (by dsimp; omega))
        rw [hjm_val] at hc
        have hlin_eq : ((fun r c => (ProbabilityTheory.matrixToEuclideanCLMRect
            (Matrix.of fun a b => if emb_m a = b then 1 else 0) (W_all r ω)) (skipIdx j_m c)) *ᵥ γ_m) i =
            (Y_prev ω *ᵥ γ_Yprev) i + (stackCols (Z₁ ω) (Z₂ ω) *ᵥ γ_Zf) i := by
          simp only [mulVec, dotProduct]
          let e_m : Fin (m + (d₁ + ℓ₂)) ≃ Fin ((m + 1) + (d₁ + ℓ₂) - 1) :=
            (Fin.castOrderIso (by omega)).toEquiv
          rw [← Equiv.sum_comp e_m, Fin.sum_univ_add]
          congr 1
          · refine Finset.sum_congr rfl fun a _ => ?_
            rw [hWm_pt]
            have hev : e_m (Fin.castAdd (d₁ + ℓ₂) a) = ⟨a.1, by omega⟩ := rfl
            rw [hev]
            have hsk : skipIdx j_m ⟨a.1, by omega⟩ = ⟨a.1, by omega⟩ := by
              ext; simp [skipIdx, j_m, a.isLt]
            have ham1 : a.1 < m + 1 := by omega
            have hn0 : ¬ (1 + a.1 < 1) := by omega
            have hy1 : 1 + a.1 < 1 + k₂ := by omega
            simp only [hsk, emb_m, γ_Yprev, Y_prev, of_apply, ham1, W_all, hn0, hy1, ↓reduceDIte]
            exact congrArg (· * γ_m ⟨a.1, by omega⟩)
              (congrArg (Y₂ ω i) (Fin.ext (by dsimp; omega)))
          · symm
            let e_z : Fin (m₀ + (d₁ + ℓ₂)) ≃ Fin (k₁ + ℓ₂) :=
              (Fin.castOrderIso (by omega)).toEquiv
            rw [← Equiv.sum_comp e_z, Fin.sum_univ_add]
            have hs0 : (∑ a : Fin m₀, stackCols (Z₁ ω) (Z₂ ω) i (e_z (Fin.castAdd (d₁ + ℓ₂) a)) *
                γ_Zf (e_z (Fin.castAdd (d₁ + ℓ₂) a))) = 0 := by
              refine Finset.sum_eq_zero fun a _ => ?_
              have ha : (e_z (Fin.castAdd (d₁ + ℓ₂) a)).1 < m₀ := a.isLt
              simp [γ_Zf, ha]
            rw [hs0, zero_add]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [hWm_pt]
            have hev : e_m (Fin.natAdd m c) = ⟨m + c.1, by omega⟩ := rfl
            rw [hev]
            have hsk : skipIdx j_m ⟨m + c.1, by omega⟩ = ⟨m + 1 + c.1, by omega⟩ := by
              ext; dsimp [skipIdx, j_m]; rw [ite_eq_right (by omega : ¬ (m + c.1 < m))]; omega
            have hnm : ¬ (m + 1 + c.1 < m + 1) := by omega
            have hc_val : (e_z (Fin.natAdd m₀ c)).1 = m₀ + c.1 := rfl
            have hc_not : ¬ ((e_z (Fin.natAdd m₀ c)).1 < m₀) := by rw [hc_val]; omega
            have hγ_eq : γ_Zf (e_z (Fin.natAdd m₀ c)) = γ_m ⟨m + c.1, by omega⟩ := by
              dsimp only [γ_Zf]
              rw [ite_eq_right hc_not]
              exact congrArg γ_m (Fin.ext (by dsimp; omega))
            rw [hγ_eq]; congr 1
            have hn0 : ¬ (1 + k₂ + (m + 1 + c.1 - (m + 1)) < 1) := by omega
            have hn1 : ¬ (1 + k₂ + (m + 1 + c.1 - (m + 1)) < 1 + k₂) := by omega
            by_cases hcd : c.1 < d₁
            · have hq1 : (e_z (Fin.natAdd m₀ c)).1 < k₁ := by rw [hc_val]; omega
              have hy2 : 1 + k₂ + (m + 1 + c.1 - (m + 1)) < 1 + k₂ + d₁ := by omega
              simp only [hsk, emb_m, hnm, stackCols, W_all, of_apply,
                hq1, hn0, hn1, hy2, ↓reduceDIte]
              exact congrArg (Z₁ ω i) (Fin.ext (by dsimp; omega))
            · have hq1 : ¬ ((e_z (Fin.natAdd m₀ c)).1 < k₁) := by rw [hc_val]; omega
              have hn2 : ¬ (1 + k₂ + (m + 1 + c.1 - (m + 1)) < 1 + k₂ + d₁) := by omega
              simp only [hsk, emb_m, hnm, stackCols, W_all, of_apply,
                hq1, hn0, hn1, hn2, ↓reduceDIte]
              exact congrArg (Z₂ ω i) (Fin.ext (by dsimp; omega))
        rw [hlin_eq] at hc
        dsimp [m_fn]; linarith
      have hsucc := ae_rank_proj_succ_of_indep_gaussian_col (by omega : m + 1 ≤ ℓ₂)
        hZ₁_meas hZ₂_meas hZ_pd hYprev_meas hprev hm_meas hτ_m_pos hvm_ind hvm_law
      filter_upwards [hsucc] with ω hrk_ω
      have hcol_eq : (Matrix.of fun i (q : Fin (m + 1)) => Y₂ ω i ⟨q.1, lt_of_lt_of_le q.2 hm⟩) =
          Matrix.of fun i (q : Fin (m + 1)) =>
            if h : q.1 < m then Y_prev ω i ⟨q.1, h⟩
            else m_fn (Y_prev ω, stackCols (Z₁ ω) (Z₂ ω)) i + v_m ω i := by
        ext i q
        by_cases hqm : q.1 < m
        · simp [Y_prev, hqm]
        · have hqe : q.1 = m := by omega
          simp only [of_apply, hqm, ↓reduceDIte, ← hym_eq ω i]
          exact congrArg (Y₂ ω i) (Fin.ext hqe)
      rwa [hcol_eq]
  have hW_rank : ∀ᵐ ω ∂P, (projMat (annihMat (Z₁ ω) * Z₂ ω) * Y₂ ω).rank = k₂ := by
    filter_upwards [hW_prefix_rank k₂ le_rfl] with ω hrk
    have hid_Y : (Matrix.of fun i (q : Fin k₂) => Y₂ ω i ⟨q.1, q.2⟩) = Y₂ ω := rfl
    rwa [hid_Y] at hrk
  -- 5. Coordinatewise FWL Gaussian conditioning on (Y₂, Z_rand) for each j : Fin k₂
  intro j
  let emb_YZ : Fin (k₂ + (d₁ + ℓ₂)) → Fin D_tot := fun c => ⟨1 + c.1, by omega⟩
  have hemb_YZ_inj : Function.Injective emb_YZ := fun a b h => Fin.ext (by
    have hv := congrArg Fin.val h; dsimp [emb_YZ] at hv; omega)
  obtain ⟨hSYZ_pd, _, hWYZ_ind, hWYZ_law, hWYZ_pt⟩ := hsub_row emb_YZ hemb_YZ_inj
  let j_YZ : Fin (k₂ + (d₁ + ℓ₂)) := ⟨j.1, by omega⟩
  obtain ⟨α_j, γ_j, v_j, τ_j, hτ_j_pos, hyj_cond, hvj_ind_rem, hvj_law⟩ :=
    gaussian_column_conditional_decomposition hSYZ_pd hWYZ_ind hWYZ_law j_YZ
  let γ_Yrem : Fin (k₂ - 1) → ℝ := fun a => γ_j ⟨a.1, by omega⟩
  let γ_Zrem : Fin (k₁ + ℓ₂) → ℝ := fun q =>
    if q.1 < m₀ then 0 else γ_j ⟨(k₂ - 1) + (q.1 - m₀), by omega⟩
  let m_j : Matrix (Fin n) (Fin (k₂ - 1)) ℝ × Matrix (Fin n) (Fin (k₁ + ℓ₂)) ℝ →
      (Fin n → ℝ) :=
    fun yz i => α_j + (yz.1 *ᵥ γ_Yrem) i + (yz.2 *ᵥ γ_Zrem) i
  have hmj_meas : Measurable m_j := by
    refine measurable_pi_iff.mpr fun i => (Measurable.add measurable_const ?_).add ?_
    · simp only [mulVec, dotProduct]
      exact Finset.measurable_sum Finset.univ fun a _ =>
        ((measurable_matEntry i a).comp measurable_fst).mul_const (γ_Yrem a)
    · simp only [mulVec, dotProduct]
      exact Finset.measurable_sum Finset.univ fun q _ =>
        ((measurable_matEntry i q).comp measurable_snd).mul_const (γ_Zrem q)
  have hy_j : ∀ ω i, Y₂ ω i j = m_j (fwlRem j (Y₂ ω), stackCols (Z₁ ω) (Z₂ ω)) i + v_j ω i := by
    intro ω i
    have hc := hyj_cond ω i
    rw [hWYZ_pt] at hc
    have hj_val : W_all i ω (emb_YZ j_YZ) = Y₂ ω i j := by
      have hn0 : ¬ (1 + j.1 < 1) := by omega
      have hy1 : 1 + j.1 < 1 + k₂ := by omega
      simp only [emb_YZ, j_YZ, W_all, hn0, hy1, ↓reduceDIte]
      exact congrArg (Y₂ ω i) (Fin.ext (by dsimp; omega))
    rw [hj_val] at hc
    have hlin_eq : ((fun r c => (ProbabilityTheory.matrixToEuclideanCLMRect
        (Matrix.of fun a b => if emb_YZ a = b then 1 else 0) (W_all r ω)) (skipIdx j_YZ c)) *ᵥ γ_j) i =
        (fwlRem j (Y₂ ω) *ᵥ γ_Yrem) i + (stackCols (Z₁ ω) (Z₂ ω) *ᵥ γ_Zrem) i := by
      simp only [mulVec, dotProduct]
      let e_k : Fin ((k₂ - 1) + (d₁ + ℓ₂)) ≃ Fin (k₂ + (d₁ + ℓ₂) - 1) :=
        (Fin.castOrderIso (by omega)).toEquiv
      rw [← Equiv.sum_comp e_k, Fin.sum_univ_add]
      congr 1
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [hWYZ_pt]
        have hev : e_k (Fin.castAdd (d₁ + ℓ₂) a) = ⟨a.1, by omega⟩ := rfl
        rw [hev]
        have hsk_val : (skipIdx j_YZ ⟨a.1, by omega⟩).1 = (skipIdx j a).1 := by
          dsimp [skipIdx, j_YZ]
        have hlt_k : (skipIdx j_YZ ⟨a.1, by omega⟩).1 < k₂ := by
          rw [hsk_val]; exact (skipIdx j a).isLt
        have hn0 : ¬ (1 + (skipIdx j_YZ ⟨a.1, by omega⟩).1 < 1) := by omega
        have hy1 : 1 + (skipIdx j_YZ ⟨a.1, by omega⟩).1 < 1 + k₂ := by omega
        simp only [emb_YZ, γ_Yrem, fwlRem, W_all, of_apply, hn0, hy1, ↓reduceDIte]
        exact congrArg (· * γ_j ⟨a.1, by omega⟩)
          (congrArg (Y₂ ω i) (Fin.ext (by dsimp; omega)))
      · symm
        let e_z : Fin (m₀ + (d₁ + ℓ₂)) ≃ Fin (k₁ + ℓ₂) :=
          (Fin.castOrderIso (by omega)).toEquiv
        rw [← Equiv.sum_comp e_z, Fin.sum_univ_add]
        have hs0 : (∑ a : Fin m₀, stackCols (Z₁ ω) (Z₂ ω) i (e_z (Fin.castAdd (d₁ + ℓ₂) a)) *
            γ_Zrem (e_z (Fin.castAdd (d₁ + ℓ₂) a))) = 0 := by
          refine Finset.sum_eq_zero fun a _ => ?_
          have ha : (e_z (Fin.castAdd (d₁ + ℓ₂) a)).1 < m₀ := a.isLt
          simp [γ_Zrem, ha]
        rw [hs0, zero_add]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [hWYZ_pt]
        have hev : e_k (Fin.natAdd (k₂ - 1) c) = ⟨(k₂ - 1) + c.1, by omega⟩ := rfl
        rw [hev]
        have hsk : (skipIdx j_YZ ⟨(k₂ - 1) + c.1, by omega⟩).1 = k₂ + c.1 := by
          dsimp [skipIdx, j_YZ]
          have := j.isLt
          rw [ite_eq_right (by omega : ¬ ((k₂ - 1) + c.1 < j.1))]; omega
        have hc_val : (e_z (Fin.natAdd m₀ c)).1 = m₀ + c.1 := rfl
        have hc_not : ¬ ((e_z (Fin.natAdd m₀ c)).1 < m₀) := by rw [hc_val]; omega
        have hγ_eq : γ_Zrem (e_z (Fin.natAdd m₀ c)) = γ_j ⟨(k₂ - 1) + c.1, by omega⟩ := by
          dsimp only [γ_Zrem]
          rw [ite_eq_right hc_not]
          exact congrArg γ_j (Fin.ext (by dsimp; omega))
        rw [hγ_eq]; congr 1
        have hn0 : ¬ (1 + (skipIdx j_YZ ⟨(k₂ - 1) + c.1, by omega⟩).1 < 1) := by omega
        have hn1 : ¬ (1 + (skipIdx j_YZ ⟨(k₂ - 1) + c.1, by omega⟩).1 < 1 + k₂) := by omega
        by_cases hcd : c.1 < d₁
        · have hq1 : (e_z (Fin.natAdd m₀ c)).1 < k₁ := by rw [hc_val]; omega
          have hy2 : 1 + (skipIdx j_YZ ⟨(k₂ - 1) + c.1, by omega⟩).1 < 1 + k₂ + d₁ := by omega
          simp only [stackCols, emb_YZ, W_all, of_apply, hq1, hn0, hn1, hy2, ↓reduceDIte]
          exact congrArg (Z₁ ω i) (Fin.ext (by dsimp; omega))
        · have hq1 : ¬ ((e_z (Fin.natAdd m₀ c)).1 < k₁) := by rw [hc_val]; omega
          have hn2 : ¬ (1 + (skipIdx j_YZ ⟨(k₂ - 1) + c.1, by omega⟩).1 < 1 + k₂ + d₁) := by omega
          simp only [stackCols, emb_YZ, W_all, of_apply, hq1, hn0, hn1, hn2, ↓reduceDIte]
          exact congrArg (Z₂ ω i) (Fin.ext (by dsimp; omega))
    rw [hlin_eq] at hc
    dsimp [m_j]; linarith
  have hvj_ind : IndepFun v_j (fun ω => (fwlRem j (Y₂ ω), stackCols (Z₁ ω) (Z₂ ω))) P := by
    let rebuild_j : Matrix (Fin n) (Fin (k₂ + (d₁ + ℓ₂) - 1)) ℝ →
        Matrix (Fin n) (Fin (k₂ - 1)) ℝ × Matrix (Fin n) (Fin (k₁ + ℓ₂)) ℝ :=
      fun M =>
        (Matrix.of fun i a => M i ⟨a.1, by omega⟩,
         Matrix.of fun i q =>
           if h0 : q.1 < m₀ then A₀ i ⟨q.1, h0⟩
           else M i ⟨(k₂ - 1) + (q.1 - m₀), by omega⟩)
    have hreb_m : Measurable rebuild_j := by
      refine Measurable.prodMk
        (measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun a =>
          (measurable_pi_apply (⟨a.1, by omega⟩ : Fin (k₂ + (d₁ + ℓ₂) - 1))).comp
            (measurable_pi_apply i))
        (measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun q => ?_)
      by_cases h0 : q.1 < m₀
      · simp only [of_apply, h0, ↓reduceDIte]; exact measurable_const
      · simp only [of_apply, h0, ↓reduceDIte]
        exact (measurable_pi_apply
          (⟨(k₂ - 1) + (q.1 - m₀), by omega⟩ : Fin (k₂ + (d₁ + ℓ₂) - 1))).comp
          (measurable_pi_apply i)
    have hreb_eq : (fun ω => rebuild_j (fun i c =>
        (ProbabilityTheory.matrixToEuclideanCLMRect
          (Matrix.of fun a b => if emb_YZ a = b then 1 else 0) (W_all i ω))
          (skipIdx j_YZ c))) =
        fun ω => (fwlRem j (Y₂ ω), stackCols (Z₁ ω) (Z₂ ω)) := by
      funext ω; apply Prod.ext
      · ext i a
        dsimp only [rebuild_j, fwlRem]
        have hsk_val : (skipIdx j_YZ ⟨a.1, by omega⟩).1 = (skipIdx j a).1 := by
          dsimp [skipIdx, j_YZ]
        have hlt_k : (skipIdx j_YZ ⟨a.1, by omega⟩).1 < k₂ := by
          rw [hsk_val]; exact (skipIdx j a).isLt
        have hn0 : ¬ (1 + (skipIdx j_YZ ⟨a.1, by omega⟩).1 < 1) := by omega
        have hy1 : 1 + (skipIdx j_YZ ⟨a.1, by omega⟩).1 < 1 + k₂ := by omega
        simp only [of_apply, hWYZ_pt, emb_YZ, W_all, hn0, hy1, ↓reduceDIte]
        exact congrArg (Y₂ ω i) (Fin.ext (by dsimp [skipIdx, j_YZ]; omega))
      · ext i q
        dsimp only [rebuild_j]
        by_cases h0 : q.1 < m₀
        · have h1 : q.1 < k₁ := by omega
          simp only [stackCols, of_apply, h0, h1, ↓reduceDIte]
          exact (hZ₁_det_cols ω i ⟨q.1, h0⟩).symm
        · have hsk : (skipIdx j_YZ ⟨(k₂ - 1) + (q.1 - m₀), by omega⟩).1 = k₂ + (q.1 - m₀) := by
            dsimp [skipIdx, j_YZ]; have := j.isLt
            rw [ite_eq_right (by omega : ¬ ((k₂ - 1) + (q.1 - m₀) < j.1))]; omega
          have hn0 : ¬ (1 + (skipIdx j_YZ ⟨(k₂ - 1) + (q.1 - m₀), by omega⟩).1 < 1) := by omega
          have hn1 : ¬ (1 + (skipIdx j_YZ ⟨(k₂ - 1) + (q.1 - m₀), by omega⟩).1 < 1 + k₂) := by omega
          by_cases h1 : q.1 < k₁
          · have hy2 : 1 + (skipIdx j_YZ ⟨(k₂ - 1) + (q.1 - m₀), by omega⟩).1 < 1 + k₂ + d₁ := by
              omega
            simp only [stackCols, of_apply, h0, h1, hWYZ_pt, emb_YZ, W_all, hn0, hn1, hy2,
              ↓reduceDIte]
            exact congrArg (Z₁ ω i) (Fin.ext (by dsimp; omega))
          · have hn2 : ¬ (1 + (skipIdx j_YZ ⟨(k₂ - 1) + (q.1 - m₀), by omega⟩).1 < 1 + k₂ + d₁) := by
              omega
            simp only [stackCols, of_apply, h0, h1, hWYZ_pt, emb_YZ, W_all, hn0, hn1, hn2,
              ↓reduceDIte]
            exact congrArg (Z₂ ω i) (Fin.ext (by dsimp; omega))
    change IndepFun (id ∘ v_j) _ P
    rw [← hreb_eq]
    exact hvj_ind_rem.comp measurable_id hreb_m
  have hvj_meas : Measurable v_j := by
    have heq_vj : v_j = fun ω => WithLp.toLp 2 (fun i =>
        Y₂ ω i j - m_j (fwlRem j (Y₂ ω), stackCols (Z₁ ω) (Z₂ ω)) i) := by
      ext ω i; have h := hy_j ω i; dsimp; linarith
    rw [heq_vj]
    have hYrem_m : Measurable (fun ω => fwlRem j (Y₂ ω)) :=
      measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun a =>
        (measurable_matEntry i (skipIdx j a)).comp hY₂_meas
    refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun i => ?_)
    exact ((measurable_matEntry i j).comp hY₂_meas).sub
      ((measurable_pi_apply i).comp (hmj_meas.comp (hYrem_m.prodMk hZf_m)))
  exact integrable_twoSLS_endog_coord_iff hk₂ hkℓ j hr_pos hZ₁_meas hZ₂_meas hZ_pd hY₂_meas
    hW_rank hd_meas hd_int ψ₂ hσ_pos hε_meas hε_ind hε_law hY₁_meas hY₁_decomp hmj_meas hvj_meas
    hτ_j_pos hy_j hvj_ind hvj_law

/-- ECON Theorem 12.7.
Kinal's (1980) finite-sample moment characterization for the endogenous subvector `β̂_{2sls,2}` of
two-stage least squares in the joint normal simultaneous-equations model:
for `1 ≤ k₂`, `k₂ ≤ ℓ₂`, `k₁ + ℓ₂ ≤ n`, and real moment order `0 ≤ r`, suppose the `n` sample rows
are mutually independent and identically distributed, with either:
1. (no-intercept joint normal design) `(Y_{1i}, Y_{2i}, Z_{1i}, Z_{2i}) ~ N(μ, S)` with `S.PosDef`
   (equivalently, positive-definite instrument covariance, positive-definite first-stage conditional
   covariance `Σ₂₂ ≻ 0`, and strictly positive conditional structural variance `σ²_{e | u₂, Z} > 0`), or
2. (with-intercept joint normal design, `1 ≤ k₁`) `Z_{1,i,0} = 1` and the remaining random
   coordinates `(Y_{1i}, Y_{2i}, Z_{1,i,1..}, Z_{2i}) ~ N(μ', S')` with `S'.PosDef`.
Then `Integrable (fun ω => ‖β̂_{2sls,2} ω‖ ^ r) P ↔ r < ℓ₂ - k₂ + 1`. -/
theorem theorem_12_7 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n k₁ k₂ ℓ₂ : ℕ} (hk₂ : 1 ≤ k₂) (hkℓ : k₂ ≤ ℓ₂) (hn : k₁ + ℓ₂ ≤ n)
    {r : ℝ} (hr0 : 0 ≤ r)
    {Y₁ : Ω → Fin n → ℝ} (hY₁_meas : Measurable Y₁)
    {Z₁ : Ω → Matrix (Fin n) (Fin k₁) ℝ} (hZ₁_meas : Measurable Z₁)
    {Y₂ : Ω → Matrix (Fin n) (Fin k₂) ℝ} (hY₂_meas : Measurable Y₂)
    {Z₂ : Ω → Matrix (Fin n) (Fin ℓ₂) ℝ} (hZ₂_meas : Measurable Z₂)
    (hDesign :
      (∃ (μ : EuclideanSpace ℝ (Fin (1 + k₂ + (k₁ + ℓ₂))))
         (S : Matrix (Fin (1 + k₂ + (k₁ + ℓ₂))) (Fin (1 + k₂ + (k₁ + ℓ₂))) ℝ),
        S.PosDef ∧
        iIndepFun (fun (i : Fin n) ω =>
          WithLp.toLp 2 fun q : Fin (1 + k₂ + (k₁ + ℓ₂)) =>
            if h0 : q.1 < 1 then Y₁ ω i
            else if h1 : q.1 < 1 + k₂ then Y₂ ω i ⟨q.1 - 1, by omega⟩
            else if h2 : q.1 < 1 + k₂ + k₁ then Z₁ ω i ⟨q.1 - (1 + k₂), by omega⟩
            else Z₂ ω i ⟨q.1 - (1 + k₂ + k₁), by omega⟩) P ∧
        ∀ i : Fin n, HasLaw (fun ω =>
          WithLp.toLp 2 fun q : Fin (1 + k₂ + (k₁ + ℓ₂)) =>
            if h0 : q.1 < 1 then Y₁ ω i
            else if h1 : q.1 < 1 + k₂ then Y₂ ω i ⟨q.1 - 1, by omega⟩
            else if h2 : q.1 < 1 + k₂ + k₁ then Z₁ ω i ⟨q.1 - (1 + k₂), by omega⟩
            else Z₂ ω i ⟨q.1 - (1 + k₂ + k₁), by omega⟩)
          (multivariateGaussian μ S) P) ∨
      (∃ (hk₁ : 1 ≤ k₁)
         (μ' : EuclideanSpace ℝ (Fin (1 + k₂ + ((k₁ - 1) + ℓ₂))))
         (S' : Matrix (Fin (1 + k₂ + ((k₁ - 1) + ℓ₂))) (Fin (1 + k₂ + ((k₁ - 1) + ℓ₂))) ℝ),
        S'.PosDef ∧
        (∀ ω (i : Fin n), Z₁ ω i ⟨0, hk₁⟩ = 1) ∧
        iIndepFun (fun (i : Fin n) ω =>
          WithLp.toLp 2 fun q : Fin (1 + k₂ + ((k₁ - 1) + ℓ₂)) =>
            if h0 : q.1 < 1 then Y₁ ω i
            else if h1 : q.1 < 1 + k₂ then Y₂ ω i ⟨q.1 - 1, by omega⟩
            else if h2 : q.1 < 1 + k₂ + (k₁ - 1) then Z₁ ω i ⟨1 + (q.1 - (1 + k₂)), by omega⟩
            else Z₂ ω i ⟨q.1 - (1 + k₂ + (k₁ - 1)), by omega⟩) P ∧
        ∀ i : Fin n, HasLaw (fun ω =>
          WithLp.toLp 2 fun q : Fin (1 + k₂ + ((k₁ - 1) + ℓ₂)) =>
            if h0 : q.1 < 1 then Y₁ ω i
            else if h1 : q.1 < 1 + k₂ then Y₂ ω i ⟨q.1 - 1, by omega⟩
            else if h2 : q.1 < 1 + k₂ + (k₁ - 1) then Z₁ ω i ⟨1 + (q.1 - (1 + k₂)), by omega⟩
            else Z₂ ω i ⟨q.1 - (1 + k₂ + (k₁ - 1)), by omega⟩)
          (multivariateGaussian μ' S') P)) :
    let β₂_hat : Ω → EuclideanSpace ℝ (Fin k₂) := fun ω =>
      WithLp.toLp 2 fun j =>
        twoSLSMat (stackCols (Z₁ ω) (Y₂ ω)) (stackCols (Z₁ ω) (Z₂ ω)) (Y₁ ω) (Fin.natAdd k₁ j)
    Integrable (fun ω => ‖β₂_hat ω‖ ^ r) P ↔ r < (ℓ₂ : ℝ) - (k₂ : ℝ) + 1 := by
  intro β₂_hat
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · simp only [Real.rpow_zero, integrable_const, true_iff]
    have hle : (k₂ : ℝ) ≤ (ℓ₂ : ℝ) := Nat.cast_le.mpr hkℓ
    linarith
  -- Norm integrability ↔ coordinatewise integrability
  have hβ_coord_meas : ∀ j : Fin k₂, Measurable (fun ω => β₂_hat ω j) := by
    intro j
    have hX_meas : Measurable (fun ω => stackCols (Z₁ ω) (Y₂ ω)) := by
      refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun q => ?_
      by_cases hq : q.1 < k₁
      · simp only [stackCols, of_apply, hq, ↓reduceDIte]
        exact (measurable_pi_apply ⟨q.1, hq⟩).comp ((measurable_pi_apply i).comp hZ₁_meas)
      · simp only [stackCols, of_apply, hq, ↓reduceDIte]
        exact (measurable_pi_apply ⟨q.1 - k₁, by omega⟩).comp ((measurable_pi_apply i).comp hY₂_meas)
    have hZf_meas : Measurable (fun ω => stackCols (Z₁ ω) (Z₂ ω)) := by
      refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun q => ?_
      by_cases hq : q.1 < k₁
      · simp only [stackCols, of_apply, hq, ↓reduceDIte]
        exact (measurable_pi_apply ⟨q.1, hq⟩).comp ((measurable_pi_apply i).comp hZ₁_meas)
      · simp only [stackCols, of_apply, hq, ↓reduceDIte]
        exact (measurable_pi_apply ⟨q.1 - k₁, by omega⟩).comp ((measurable_pi_apply i).comp hZ₂_meas)
    exact measurable_twoSLSMat_coord (Fin.natAdd k₁ j) hX_meas hZf_meas hY₁_meas
  have hβ_meas : Measurable β₂_hat :=
    (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr hβ_coord_meas)
  have hnorm_iff_coords :
      Integrable (fun ω => ‖β₂_hat ω‖ ^ r) P ↔
        ∀ j : Fin k₂, Integrable (fun ω => |β₂_hat ω j| ^ r) P := by
    constructor
    · intro hnorm j
      refine Integrable.mono' hnorm (((hβ_coord_meas j).abs).pow_const r).aestronglyMeasurable
        (ae_of_all _ fun ω => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      have hle_j : |β₂_hat ω j| ≤ ‖β₂_hat ω‖ := by
        have hsq : |β₂_hat ω j| ^ 2 ≤ ‖β₂_hat ω‖ ^ 2 := by
          rw [sq_abs, EuclideanSpace.real_norm_sq_eq]
          exact Finset.single_le_sum (fun q _ => sq_nonneg (β₂_hat ω q)) (Finset.mem_univ j)
        have hrt := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (abs_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hrt
      exact Real.rpow_le_rpow (abs_nonneg _) hle_j hr_pos.le
    · intro hcoords
      have hsum_rpow_int : ∀ s : Finset (Fin k₂),
          Integrable (fun ω => (∑ j ∈ s, |β₂_hat ω j|) ^ r) P := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [Real.zero_rpow hr_pos.ne']
        | @insert a s ha ih =>
          have hm : Measurable (fun ω => (∑ j ∈ insert a s, |β₂_hat ω j|) ^ r) :=
            (Finset.measurable_sum _ fun j _ => (hβ_coord_meas j).abs).pow_const r
          refine Integrable.mono' (((hcoords a).add ih).const_mul ((2 : ℝ) ^ r))
            hm.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
          rw [Real.norm_of_nonneg (by positivity), Finset.sum_insert ha]
          exact add_rpow_le_two_rpow_mul (abs_nonneg _)
            (Finset.sum_nonneg fun _ _ => abs_nonneg _) hr_pos.le
      refine Integrable.mono' (hsum_rpow_int Finset.univ)
        ((continuous_norm.measurable.comp hβ_meas).pow_const r).aestronglyMeasurable
        (ae_of_all _ fun ω => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      have hle_sum : ‖β₂_hat ω‖ ≤ ∑ j : Fin k₂, |β₂_hat ω j| := by
        have hsq : ‖β₂_hat ω‖ ^ 2 ≤ (∑ j : Fin k₂, |β₂_hat ω j|) ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq]
          have h1 : ∑ j : Fin k₂, (β₂_hat ω j) ^ 2 = ∑ j : Fin k₂, |β₂_hat ω j| ^ 2 :=
            Finset.sum_congr rfl fun j _ => (sq_abs _).symm
          rw [h1]
          exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _
        have hrt := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (norm_nonneg _),
          Real.sqrt_sq (Finset.sum_nonneg fun _ _ => abs_nonneg _)] at hrt
      exact Real.rpow_le_rpow (norm_nonneg _) hle_sum hr_pos.le
  rw [hnorm_iff_coords]
  rcases hDesign with ⟨μ, S, hS, h_iindep, h_law⟩ | ⟨hk₁, μ', S', hS', h_ones, h_iindep, h_law⟩
  · -- Branch 1: m₀ = 0, d₁ = k₁
    let A₀ : Matrix (Fin n) (Fin 0) ℝ := 0
    have hA₀_rank : A₀.rank = 0 := by
      rw [rank_eq_iff_posDef_and_isUnit]
      have hpd0 : (A₀ᵀ * A₀).PosDef :=
        Matrix.posDef_iff_dotProduct_mulVec.mpr
          ⟨by ext a b; exact Fin.elim0 a,
            fun v hv => False.elim (hv (funext fun a => Fin.elim0 a))⟩
      exact ⟨hpd0, isUnit_iff_ne_zero.mpr hpd0.det_pos.ne'⟩
    have hall := kinal_2sls_from_iid_gaussian (Nat.zero_add k₁) hk₂ hkℓ hn hr_pos
      A₀ hA₀_rank hY₁_meas hZ₁_meas hY₂_meas hZ₂_meas (fun _ _ a => Fin.elim0 a) hS
      (by
        convert h_iindep using 4 with i ω q
        simp only [Nat.zero_add])
      (fun i => by
        convert h_law i using 3 with ω q
        simp only [Nat.zero_add])
    exact ⟨fun hall_int => (hall ⟨0, hk₂⟩).2 (hall_int ⟨0, hk₂⟩),
      fun hr_lt j => (hall j).1 hr_lt⟩
  · -- Branch 2: m₀ = 1, d₁ = k₁ - 1
    have hn_pos : 0 < n := lt_of_lt_of_le (by omega) hn
    let A₁ : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun _ _ => 1
    have hA₁_rank : A₁.rank = 1 := by
      rw [rank_eq_iff_posDef_and_isUnit]
      have hgram1 : A₁ᵀ * A₁ = Matrix.of fun _ _ : Fin 1 => (n : ℝ) := by
        ext a b; simp [A₁, Matrix.mul_apply]
      have hdet1 : IsUnit (A₁ᵀ * A₁).det := by
        rw [hgram1, Matrix.det_fin_one, of_apply]
        exact isUnit_iff_ne_zero.mpr (Nat.cast_pos.mpr hn_pos).ne'
      have hpd1 : (A₁ᵀ * A₁).PosDef := by
        rw [hgram1, Matrix.posDef_iff_dotProduct_mulVec]
        refine ⟨by ext a b; rfl, fun c hc => ?_⟩
        have hc0 : c 0 ≠ 0 := fun h0 => hc (funext fun u => Subsingleton.elim u 0 ▸ h0)
        have hpos_val : 0 < c 0 * ((n : ℝ) * c 0) :=
          mul_pos_iff.mpr (Or.casesOn (lt_or_gt_of_ne hc0)
            (fun hneg => Or.inr ⟨hneg, mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hn_pos) hneg⟩)
            (fun hp => Or.inl ⟨hp, mul_pos (Nat.cast_pos.mpr hn_pos) hp⟩))
        simpa [star_trivial, dotProduct, mulVec, of_apply, Fintype.univ_ofSubsingleton]
          using hpos_val
      exact ⟨hpd1, hdet1⟩
    have hZ₁_ones : ∀ ω (i : Fin n) (a : Fin 1), Z₁ ω i ⟨a.1, by omega⟩ = A₁ i a := by
      intro ω i a
      have ha0 : a = 0 := Subsingleton.elim a 0; subst ha0
      dsimp [A₁]; exact h_ones ω i
    have hall := kinal_2sls_from_iid_gaussian (by omega : 1 + (k₁ - 1) = k₁) hk₂ hkℓ hn hr_pos
      A₁ hA₁_rank hY₁_meas hZ₁_meas hY₂_meas hZ₂_meas hZ₁_ones hS' h_iindep h_law
    exact ⟨fun hall_int => (hall ⟨0, hk₂⟩).2 (hall_int ⟨0, hk₂⟩),
      fun hr_lt j => (hall j).1 hr_lt⟩

end Kinal2SLS

private lemma abs_res_sq_zz_sub_le {k ℓ : ℕ}
    (y : ℝ) (x b_hat b_true : EuclideanSpace ℝ (Fin k))
    (z : EuclideanSpace ℝ (Fin ℓ)) (a b : Fin ℓ) :
    |(y - ⟪x, b_hat⟫) ^ 2 * (z a * z b) - z a * z b * (y - ⟪x, b_true⟫) ^ 2| ≤
      2 * ‖b_hat - b_true‖ * (‖z‖ ^ 2 * ‖x‖ * |y - ⟪x, b_true⟫|) +
        ‖b_hat - b_true‖ ^ 2 * (‖z‖ ^ 2 * ‖x‖ ^ 2) := by
  have hZ_ab : |z a * z b| ≤ ‖z‖ ^ 2 := by
    rw [abs_mul, sq]
    exact mul_le_mul (PiLp.norm_apply_le z a) (PiLp.norm_apply_le z b)
      (abs_nonneg _) (norm_nonneg _)
  set ei := y - ⟪x, b_true⟫
  set d := ⟪x, b_hat - b_true⟫
  have hres : y - ⟪x, b_hat⟫ = ei - d := by
    dsimp [ei, d]; rw [inner_sub_right]; ring
  have hcs : |d| ≤ ‖x‖ * ‖b_hat - b_true‖ := abs_real_inner_le_norm _ _
  have hsq_d : d ^ 2 ≤ ‖b_hat - b_true‖ ^ 2 * ‖x‖ ^ 2 := by
    have h1 : |d| ^ 2 ≤ (‖x‖ * ‖b_hat - b_true‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg d) hcs 2
    rw [sq_abs] at h1
    linarith [show (‖x‖ * ‖b_hat - b_true‖) ^ 2 = ‖b_hat - b_true‖ ^ 2 * ‖x‖ ^ 2 by ring]
  have hfactor : (y - ⟪x, b_hat⟫) ^ 2 * (z a * z b) - z a * z b * ei ^ 2 =
      (z a * z b) * (-2 * ei * d + d ^ 2) := by
    rw [hres]; ring
  rw [hfactor, abs_mul]
  have hed : |-2 * ei * d + d ^ 2| ≤
      2 * ‖b_hat - b_true‖ * (‖x‖ * |ei|) + ‖b_hat - b_true‖ ^ 2 * ‖x‖ ^ 2 := by
    have htri : |-2 * ei * d + d ^ 2| ≤ 2 * |ei| * |d| + d ^ 2 := by
      calc |-2 * ei * d + d ^ 2|
          ≤ |-2 * ei * d| + |d ^ 2| := abs_add_le _ _
        _ = 2 * |ei| * |d| + d ^ 2 := by
            rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
              abs_of_nonneg (sq_nonneg d)]
    have hm := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ 2 * |ei|)
    linarith [show 2 * |ei| * (‖x‖ * ‖b_hat - b_true‖) =
      2 * ‖b_hat - b_true‖ * (‖x‖ * |ei|) by ring]
  have hmul_le := mul_le_mul hZ_ab hed (abs_nonneg _) (sq_nonneg _)
  linarith [show ‖z‖ ^ 2 *
      (2 * ‖b_hat - b_true‖ * (‖x‖ * |ei|) + ‖b_hat - b_true‖ ^ 2 * ‖x‖ ^ 2) =
      2 * ‖b_hat - b_true‖ * (‖z‖ ^ 2 * ‖x‖ * |ei|) +
        ‖b_hat - b_true‖ ^ 2 * (‖z‖ ^ 2 * ‖x‖ ^ 2) by ring]

/-! ### Public Pairs-Bootstrap Definitions (Procedure 12.23 & Theorem 12.8) -/

/-- ECON Procedure (12.23 pairs bootstrap for 2SLS).
Conditional pairs-bootstrap resampling measure on `Fin n → Fin n`: uniform i.i.d. draws from
`Fin n` when `n ≥ 1`, and the point mass at the unique empty index map when `n = 0`. -/
def bootMeasure (n : ℕ) : Measure (Fin n → Fin n) :=
  if h : n = 0 then
    Measure.dirac (fun i => Fin.elim0 (h ▸ i))
  else
    Measure.pi (fun _ : Fin n => (n : ℝ≥0∞)⁻¹ • Measure.count)

private lemma isProbabilityMeasure_unifFin {n : ℕ} (hn : n ≠ 0) :
    IsProbabilityMeasure (((n : ℝ≥0∞)⁻¹ • Measure.count : Measure (Fin n))) := by
  refine ⟨?_⟩
  rw [Measure.smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  simp only [ENat.toENNReal_coe, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hn) (ENNReal.natCast_ne_top n)

/-- ECON Procedure (12.23 pairs bootstrap for 2SLS).
The pairs-bootstrap resampling measure `bootMeasure n` is a probability measure for every `n`. -/
instance instIsProbabilityMeasure_bootMeasure (n : ℕ) :
    IsProbabilityMeasure (bootMeasure n) := by
  unfold bootMeasure
  by_cases hn : n = 0
  · simp only [hn, ↓reduceDIte]
    infer_instance
  · simp only [hn, ↓reduceDIte]
    have : IsProbabilityMeasure (((n : ℝ≥0∞)⁻¹ • Measure.count : Measure (Fin n))) :=
      isProbabilityMeasure_unifFin hn
    infer_instance

/-- ECON Procedure (12.23 pairs bootstrap for 2SLS).
Resampled cross-moment matrix `Q̂*_{UV} = n⁻¹ ∑_{i : Fin n} U_{ι(i)} V_{ι(i)}'`. -/
def sampleCrossMatBoot {Ω : Type*} {m p : ℕ}
    (U : ℕ → Ω → EuclideanSpace ℝ (Fin m)) (V : ℕ → Ω → EuclideanSpace ℝ (Fin p))
    (n : ℕ) (ω : Ω) (ι : Fin n → Fin n) : Matrix (Fin m) (Fin p) ℝ :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, Matrix.of fun a b => U (ι i).1 ω a * V (ι i).1 ω b

/-- ECON Procedure (12.23 pairs bootstrap for 2SLS).
Resampled cross-moment vector `Q̂*_{ZY₁} = n⁻¹ ∑_{i : Fin n} Y_{1, ι(i)} • Z_{ι(i)}`. -/
def sampleCrossBoot {Ω : Type*} {m : ℕ}
    (U : ℕ → Ω → EuclideanSpace ℝ (Fin m)) (Y : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) (ι : Fin n → Fin n) : EuclideanSpace ℝ (Fin m) :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, Y (ι i).1 ω • U (ι i).1 ω

/-- ECON Procedure (12.23 pairs bootstrap for 2SLS).
Pairs-bootstrap 2SLS estimator
`β̂*_{2sls} = (Q̂*_{XZ} (Q̂*_{ZZ})⁻¹ Q̂*_{ZX})⁻¹ Q̂*_{XZ} (Q̂*_{ZZ})⁻¹ Q̂*_{ZY₁}`. -/
def twoSLSEstimatorBoot {Ω : Type*} {k ℓ : ℕ}
    (Y₁ : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)) (n : ℕ) (ω : Ω) (ι : Fin n → Fin n) :
    EuclideanSpace ℝ (Fin k) :=
  let QXZ := sampleCrossMatBoot X Z n ω ι
  let QZZ := sampleCrossMatBoot Z Z n ω ι
  let QZX := sampleCrossMatBoot Z X n ω ι
  let QZY := sampleCrossBoot Z Y₁ n ω ι
  WithLp.toLp 2 (((QXZ * QZZ⁻¹ * QZX)⁻¹ * QXZ * QZZ⁻¹) *ᵥ QZY.ofLp)

/-- ECON Procedure (12.23 pairs bootstrap for 2SLS).
Bootstrap 2SLS residual `ê*_i = Y_{1, ι(i)} - ⟪X_{ι(i)}, β̂*_{2sls}⟫`. -/
def twoSLSResidualBoot {Ω : Type*} {k ℓ : ℕ}
    (Y₁ : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)) (n : ℕ) (ω : Ω) (ι : Fin n → Fin n) (i : Fin n) :
    ℝ :=
  Y₁ (ι i).1 ω - ⟪X (ι i).1 ω, twoSLSEstimatorBoot Y₁ X Z n ω ι⟫

/-- ECON Procedure (12.23 pairs bootstrap for 2SLS).
Bootstrap 2SLS score-covariance matrix estimator
`Ω̂* = n⁻¹ ∑_{i : Fin n} Z_{ι(i)} Z_{ι(i)}' (ê*_i)²`. -/
def omegaHat2SLSBoot {Ω : Type*} {k ℓ : ℕ}
    (Y₁ : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)) (n : ℕ) (ω : Ω) (ι : Fin n → Fin n) :
    Matrix (Fin ℓ) (Fin ℓ) ℝ :=
  (n : ℝ)⁻¹ • ∑ i : Fin n,
    (twoSLSResidualBoot Y₁ X Z n ω ι i) ^ 2 •
      Matrix.of fun a b => Z (ι i).1 ω a * Z (ι i).1 ω b

/-- ECON Procedure (12.23 pairs bootstrap for 2SLS).
Heteroskedasticity-robust bootstrap 2SLS covariance matrix estimator `V̂*_β`. -/
def varHat2SLSBoot {Ω : Type*} {k ℓ : ℕ}
    (Y₁ : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)) (n : ℕ) (ω : Ω) (ι : Fin n → Fin n) :
    Matrix (Fin k) (Fin k) ℝ :=
  let QXZ := sampleCrossMatBoot X Z n ω ι
  let QZZ := sampleCrossMatBoot Z Z n ω ι
  let QZX := sampleCrossMatBoot Z X n ω ι
  let M := (QXZ * QZZ⁻¹ * QZX)⁻¹
  M * (QXZ * QZZ⁻¹ * omegaHat2SLSBoot Y₁ X Z n ω ι * QZZ⁻¹ * QZX) * M

/-- ECON Theorem 12.8.
Studentized pairs-bootstrap 2SLS `t`-statistic
`T*_j = √n (β̂*_{2sls, j} - β̂_{2sls, j}) / √([V̂*_β]_{j j})` for coordinate `j : Fin k`. -/
def tStat2SLSBoot {Ω : Type*} {k ℓ : ℕ}
    (Y₁ : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)) (j : Fin k) (n : ℕ) (ω : Ω) (ι : Fin n → Fin n) :
    ℝ :=
  Real.sqrt (n : ℝ) * (twoSLSEstimatorBoot Y₁ X Z n ω ι j - twoSLSEstimator Y₁ X Z n ω j) /
    Real.sqrt (varHat2SLSBoot Y₁ X Z n ω ι j j)

/-! ### Step A: Measurability of Uniform Box-CDF Supremum via Rational Density -/

private lemma measureReal_fintype_eq_sum {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] (s : Set α) :
    μ.real s = ∑ x : α, (s.indicator (fun _ => μ.real {x}) x) := by
  classical
  let F : Finset α := Finset.univ.filter (fun x => x ∈ s)
  have hs : s = (F : Set α) := by ext x; simp [F]
  have hfin : ∀ G : Finset α, μ.real (G : Set α) = ∑ x ∈ G, μ.real {x} := by
    intro G
    induction G using Finset.induction_on with
    | empty => simp
    | insert a G' ha ih =>
      rw [Finset.coe_insert, Set.insert_eq,
        measureReal_union (Set.disjoint_singleton_left.mpr (by simpa using ha))
          (MeasurableSet.of_discrete),
        Finset.sum_insert ha, ih]
  calc μ.real s = μ.real (F : Set α) := by rw [hs]
    _ = ∑ x ∈ F, μ.real {x} := hfin F
    _ = ∑ x : α, if x ∈ s then μ.real {x} else 0 :=
        Finset.sum_filter (fun x => x ∈ s) (fun x => μ.real {x})
    _ = ∑ x : α, (s.indicator (fun _ => μ.real {x}) x) :=
        Finset.sum_congr rfl fun x _ => by by_cases hx : x ∈ s <;> simp [hx]

private lemma ciSup_box_eq_rat {k : ℕ}
    (μ ν : Measure (EuclideanSpace ℝ (Fin k))) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (⨆ t : Fin k → ℝ,
      |μ.real {z : EuclideanSpace ℝ (Fin k) | ∀ j : Fin k, z j ≤ t j} -
        ν.real {z : EuclideanSpace ℝ (Fin k) | ∀ j : Fin k, z j ≤ t j}|) =
    (⨆ q : Fin k → ℚ,
      |μ.real {z : EuclideanSpace ℝ (Fin k) | ∀ j : Fin k, z j ≤ (q j : ℝ)} -
        ν.real {z : EuclideanSpace ℝ (Fin k) | ∀ j : Fin k, z j ≤ (q j : ℝ)}|) := by
  let B : (Fin k → ℝ) → Set (EuclideanSpace ℝ (Fin k)) := fun t => {z | ∀ j : Fin k, z j ≤ t j}
  let φ : (Fin k → ℝ) → ℝ := fun t => |μ.real (B t) - ν.real (B t)|
  have hφ_bdd : ∀ t : Fin k → ℝ, φ t ≤ μ.real Set.univ + ν.real Set.univ := by
    intro t
    have h1 : 0 ≤ μ.real (B t) := measureReal_nonneg
    have h2 : μ.real (B t) ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ _)
    have h3 : 0 ≤ ν.real (B t) := measureReal_nonneg
    have h4 : ν.real (B t) ≤ ν.real Set.univ := measureReal_mono (Set.subset_univ _)
    dsimp [φ]; rw [abs_le]; constructor <;> linarith
  have hbdd_R : BddAbove (Set.range φ) := ⟨μ.real Set.univ + ν.real Set.univ, by
    rintro _ ⟨t, rfl⟩; exact hφ_bdd t⟩
  have hbdd_Q : BddAbove (Set.range fun q : Fin k → ℚ => φ (fun j => (q j : ℝ))) :=
    ⟨μ.real Set.univ + ν.real Set.univ, by rintro _ ⟨q, rfl⟩; exact hφ_bdd _⟩
  refine le_antisymm (ciSup_le fun t => ?_)
    (ciSup_le fun q => le_ciSup hbdd_R (fun j => (q j : ℝ)))
  have hex : ∀ (m : ℕ) (j : Fin k), ∃ q : ℚ, t j < (q : ℝ) ∧ (q : ℝ) < t j + ((m : ℝ) + 1)⁻¹ :=
    fun m j => exists_rat_btwn (lt_add_of_pos_right (t j) (by positivity))
  choose q_seq hq_seq using hex
  have hB_meas : ∀ u : Fin k → ℝ, MeasurableSet (B u) := fun u => by
    have heq : B u = ⋂ j : Fin k, (fun z : EuclideanSpace ℝ (Fin k) => z j) ⁻¹' Iic (u j) := by
      ext z; simp [B]
    rw [heq]
    exact MeasurableSet.iInter fun j =>
      measurableSet_Iic.preimage (PiLp.continuous_apply 2 _ j).measurable
  let U : ℕ → Set (EuclideanSpace ℝ (Fin k)) := fun m => B (fun j => t j + ((m : ℝ) + 1)⁻¹)
  have hU_anti : Antitone U := by
    intro m₁ m₂ hm z hz j
    have hle : ((m₂ : ℝ) + 1)⁻¹ ≤ ((m₁ : ℝ) + 1)⁻¹ :=
      inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
    exact (hz j).trans (add_le_add le_rfl hle)
  have hinv0 : Tendsto (fun m : ℕ => ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hU_inter : (⋂ m : ℕ, U m) = B t := by
    ext z
    simp only [Set.mem_iInter, U, B, Set.mem_ofPred_eq]
    constructor
    · intro hz j
      have hlim : Tendsto (fun m : ℕ => t j + ((m : ℝ) + 1)⁻¹) atTop (𝓝 (t j)) := by
        simpa using tendsto_const_nhds.add hinv0
      exact ge_of_tendsto' hlim fun m => hz m j
    · intro hz m j
      have hp : (0 : ℝ) ≤ ((m : ℝ) + 1)⁻¹ := by positivity
      linarith [hz j]
  have hconv_meas : ∀ (ρ : Measure (EuclideanSpace ℝ (Fin k))) [IsFiniteMeasure ρ],
      Tendsto (fun m : ℕ => ρ.real (B (fun j => (q_seq m j : ℝ)))) atTop (𝓝 (ρ.real (B t))) := by
    intro ρ _
    have h1 := tendsto_measure_iInter_atTop
      (fun m => (hB_meas _).nullMeasurableSet) hU_anti ⟨0, measure_ne_top ρ _⟩
    rw [hU_inter] at h1
    have hreal : Tendsto (fun m : ℕ => ρ.real (U m)) atTop (𝓝 (ρ.real (B t))) := by
      simpa [Measure.real, Function.comp_def] using
        (ENNReal.tendsto_toReal (measure_ne_top ρ (B t))).comp h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hreal
      (fun m => measureReal_mono fun z hz j => (hz j).trans (hq_seq m j).1.le)
      (fun m => measureReal_mono fun z hz j => (hz j).trans (hq_seq m j).2.le)
  have hφ_lim : Tendsto (fun m : ℕ => φ (fun j => (q_seq m j : ℝ))) atTop (𝓝 (φ t)) :=
    ((hconv_meas μ).sub (hconv_meas ν)).abs
  exact le_of_tendsto' hφ_lim fun m => le_ciSup hbdd_Q (q_seq m)

private lemma ciSup_Iic_eq_rat (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (⨆ x : ℝ, |μ.real (Iic x) - ν.real (Iic x)|) =
    (⨆ q : ℚ, |μ.real (Iic (q : ℝ)) - ν.real (Iic (q : ℝ))|) := by
  let e : ℝ → EuclideanSpace ℝ (Fin 1) := fun x => WithLp.toLp 2 (fun _ => x)
  have he_meas : Measurable e :=
    (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun _ => measurable_id)
  have : IsFiniteMeasure (μ.map e) := inferInstance
  have : IsFiniteMeasure (ν.map e) := inferInstance
  have hbox := ciSup_box_eq_rat (k := 1) (μ.map e) (ν.map e)
  have hval : ∀ (ρ : Measure ℝ) [IsFiniteMeasure ρ] (x : ℝ),
      (ρ.map e).real {z : EuclideanSpace ℝ (Fin 1) | ∀ j : Fin 1, z j ≤ x} = ρ.real (Iic x) := by
    intro ρ _ x
    have hms : MeasurableSet {z : EuclideanSpace ℝ (Fin 1) | ∀ j : Fin 1, z j ≤ x} := by
      have heq : {z : EuclideanSpace ℝ (Fin 1) | ∀ j : Fin 1, z j ≤ x} =
          ⋂ j : Fin 1, (fun z : EuclideanSpace ℝ (Fin 1) => z j) ⁻¹' Iic x := by ext z; simp
      rw [heq]
      exact MeasurableSet.iInter fun j =>
        measurableSet_Iic.preimage (PiLp.continuous_apply 2 _ j).measurable
    rw [measureReal_def, Measure.map_apply he_meas hms, ← measureReal_def]
    congr 1; ext y; simp [e]
  have hbdd_R : BddAbove (Set.range fun x : ℝ => |μ.real (Iic x) - ν.real (Iic x)|) := by
    refine ⟨μ.real Set.univ + ν.real Set.univ, ?_⟩
    rintro _ ⟨x, rfl⟩
    have h1 : 0 ≤ μ.real (Iic x) := measureReal_nonneg
    have h2 : μ.real (Iic x) ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ _)
    have h3 : 0 ≤ ν.real (Iic x) := measureReal_nonneg
    have h4 : ν.real (Iic x) ≤ ν.real Set.univ := measureReal_mono (Set.subset_univ _)
    rw [abs_le]; constructor <;> linarith
  have hbdd_1R : BddAbove (Set.range fun t : Fin 1 → ℝ =>
      |(μ.map e).real {z : EuclideanSpace ℝ (Fin 1) | ∀ j : Fin 1, z j ≤ t j} -
        (ν.map e).real {z : EuclideanSpace ℝ (Fin 1) | ∀ j : Fin 1, z j ≤ t j}|) := by
    refine ⟨(μ.map e).real Set.univ + (ν.map e).real Set.univ, ?_⟩
    rintro _ ⟨t, rfl⟩
    have h1 : 0 ≤ (μ.map e).real {z | ∀ j, z j ≤ t j} := measureReal_nonneg
    have h2 : (μ.map e).real {z | ∀ j, z j ≤ t j} ≤ (μ.map e).real Set.univ :=
      measureReal_mono (Set.subset_univ _)
    have h3 : 0 ≤ (ν.map e).real {z | ∀ j, z j ≤ t j} := measureReal_nonneg
    have h4 : (ν.map e).real {z | ∀ j, z j ≤ t j} ≤ (ν.map e).real Set.univ :=
      measureReal_mono (Set.subset_univ _)
    rw [abs_le]; constructor <;> linarith
  have hlhs : (⨆ x : ℝ, |μ.real (Iic x) - ν.real (Iic x)|) =
      ⨆ t : Fin 1 → ℝ,
        |(μ.map e).real {z : EuclideanSpace ℝ (Fin 1) | ∀ j : Fin 1, z j ≤ t j} -
          (ν.map e).real {z : EuclideanSpace ℝ (Fin 1) | ∀ j : Fin 1, z j ≤ t j}| := by
    refine le_antisymm (ciSup_le fun x => ?_) (ciSup_le fun t => ?_)
    · rw [← hval μ x, ← hval ν x]
      exact le_ciSup hbdd_1R (fun _ => x)
    · have hs_eq : {z : EuclideanSpace ℝ (Fin 1) | ∀ j : Fin 1, z j ≤ t j} =
          {z : EuclideanSpace ℝ (Fin 1) | ∀ j : Fin 1, z j ≤ t 0} := by ext z; simp
      rw [hs_eq, hval μ (t 0), hval ν (t 0)]
      exact le_ciSup hbdd_R (t 0)
  have hbdd_Q' : BddAbove (Set.range fun q : ℚ => |μ.real (Iic (q : ℝ)) - ν.real (Iic (q : ℝ))|) := by
    refine ⟨μ.real Set.univ + ν.real Set.univ, ?_⟩
    rintro _ ⟨q, rfl⟩
    have h1 : 0 ≤ μ.real (Iic (q : ℝ)) := measureReal_nonneg
    have h2 : μ.real (Iic (q : ℝ)) ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ _)
    have h3 : 0 ≤ ν.real (Iic (q : ℝ)) := measureReal_nonneg
    have h4 : ν.real (Iic (q : ℝ)) ≤ ν.real Set.univ := measureReal_mono (Set.subset_univ _)
    rw [abs_le]; constructor <;> linarith
  have hbdd_1Q : BddAbove (Set.range fun q : Fin 1 → ℚ =>
      |(μ.map e).real {z : EuclideanSpace ℝ (Fin 1) | ∀ j : Fin 1, z j ≤ (q j : ℝ)} -
        (ν.map e).real {z : EuclideanSpace ℝ (Fin 1) | ∀ j : Fin 1, z j ≤ (q j : ℝ)}|) := by
    refine ⟨(μ.map e).real Set.univ + (ν.map e).real Set.univ, ?_⟩
    rintro _ ⟨q, rfl⟩
    have h1 : 0 ≤ (μ.map e).real {z | ∀ j, z j ≤ (q j : ℝ)} := measureReal_nonneg
    have h2 : (μ.map e).real {z | ∀ j, z j ≤ (q j : ℝ)} ≤ (μ.map e).real Set.univ :=
      measureReal_mono (Set.subset_univ _)
    have h3 : 0 ≤ (ν.map e).real {z | ∀ j, z j ≤ (q j : ℝ)} := measureReal_nonneg
    have h4 : (ν.map e).real {z | ∀ j, z j ≤ (q j : ℝ)} ≤ (ν.map e).real Set.univ :=
      measureReal_mono (Set.subset_univ _)
    rw [abs_le]; constructor <;> linarith
  have hrhs : (⨆ q : ℚ, |μ.real (Iic (q : ℝ)) - ν.real (Iic (q : ℝ))|) =
      ⨆ q : Fin 1 → ℚ,
        |(μ.map e).real {z : EuclideanSpace ℝ (Fin 1) | ∀ j : Fin 1, z j ≤ (q j : ℝ)} -
          (ν.map e).real {z : EuclideanSpace ℝ (Fin 1) | ∀ j : Fin 1, z j ≤ (q j : ℝ)}| := by
    refine le_antisymm (ciSup_le fun q => ?_) (ciSup_le fun q => ?_)
    · rw [← hval μ (q : ℝ), ← hval ν (q : ℝ)]
      exact le_ciSup hbdd_1Q (fun _ => q)
    · have hs_eq : {z : EuclideanSpace ℝ (Fin 1) | ∀ j : Fin 1, z j ≤ (q j : ℝ)} =
          {z : EuclideanSpace ℝ (Fin 1) | ∀ j : Fin 1, z j ≤ (q 0 : ℝ)} := by ext z; simp
      rw [hs_eq, hval μ (q 0 : ℝ), hval ν (q 0 : ℝ)]
      exact le_ciSup hbdd_Q' (q 0)
  rw [hlhs, hrhs, hbox]

private lemma aestronglyMeasurable_ciSup_boot_box {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k n : ℕ} {val : Ω → (Fin n → Fin n) → EuclideanSpace ℝ (Fin k)}
    (hval : ∀ ι : Fin n → Fin n, AEMeasurable (fun ω => val ω ι) P)
    (ν : Measure (EuclideanSpace ℝ (Fin k))) [IsFiniteMeasure ν] :
    AEStronglyMeasurable (fun ω =>
      ⨆ t : Fin k → ℝ,
        |(bootMeasure n).real {ι : Fin n → Fin n | ∀ j : Fin k, val ω ι j ≤ t j} -
          ν.real {z : EuclideanSpace ℝ (Fin k) | ∀ j : Fin k, z j ≤ t j}|) P := by
  let val' : (Fin n → Fin n) → Ω → EuclideanSpace ℝ (Fin k) := fun ι => (hval ι).mk (fun ω => val ω ι)
  have hmk_meas : ∀ ι, Measurable (val' ι) := fun ι => (hval ι).measurable_mk
  have hae_all : ∀ᵐ ω ∂P, ∀ ι : Fin n → Fin n, val ω ι = val' ι ω :=
    ae_all_iff.mpr fun ι => (hval ι).ae_eq_mk
  let F_mk : Ω → ℝ := fun ω =>
    ⨆ q : Fin k → ℚ,
      |(bootMeasure n).real {ι : Fin n → Fin n | ∀ j : Fin k, val' ι ω j ≤ (q j : ℝ)} -
        ν.real {z : EuclideanSpace ℝ (Fin k) | ∀ j : Fin k, z j ≤ (q j : ℝ)}|
  have hF_aem : AEMeasurable F_mk P := by
    refine AEMeasurable.iSup fun q => ?_
    have hboot_meas : Measurable (fun ω : Ω =>
        (bootMeasure n).real {ι : Fin n → Fin n | ∀ j : Fin k, val' ι ω j ≤ (q j : ℝ)}) := by
      have heq : (fun ω : Ω =>
          (bootMeasure n).real {ι : Fin n → Fin n | ∀ j : Fin k, val' ι ω j ≤ (q j : ℝ)}) =
          fun ω => ∑ ι : Fin n → Fin n,
            ({ω' : Ω | ∀ j : Fin k, val' ι ω' j ≤ (q j : ℝ)}).indicator
              (fun _ => (bootMeasure n).real {ι}) ω := by
        ext ω
        rw [measureReal_fintype_eq_sum]
        refine Finset.sum_congr rfl fun ι _ => ?_
        by_cases h : ∀ j : Fin k, val' ι ω j ≤ (q j : ℝ) <;> simp [h]
      rw [heq]
      refine Finset.measurable_sum Finset.univ fun ι _ =>
        measurable_const.indicator ?_
      have hset_eq : {ω' : Ω | ∀ j : Fin k, val' ι ω' j ≤ (q j : ℝ)} =
          ⋂ j : Fin k, {ω' : Ω | val' ι ω' j ≤ (q j : ℝ)} := by ext ω'; simp
      rw [hset_eq]
      exact MeasurableSet.iInter fun j =>
        measurableSet_le ((PiLp.continuous_apply 2 _ j).measurable.comp (hmk_meas ι))
          measurable_const
    exact (hboot_meas.sub_const _).abs.aemeasurable
  refine hF_aem.aestronglyMeasurable.congr ?_
  filter_upwards [hae_all] with ω hω
  dsimp only [F_mk]
  let g_meas : (Fin n → Fin n) → EuclideanSpace ℝ (Fin k) := fun ι => val ω ι
  have hg_m : Measurable g_meas := Measurable.of_discrete
  have : IsFiniteMeasure ((bootMeasure n).map g_meas) := inferInstance
  have hpush : ∀ u : Fin k → ℝ,
      (bootMeasure n).real {ι : Fin n → Fin n | ∀ j : Fin k, val ω ι j ≤ u j} =
      ((bootMeasure n).map g_meas).real {z : EuclideanSpace ℝ (Fin k) | ∀ j : Fin k, z j ≤ u j} := by
    intro u
    have hms : MeasurableSet {z : EuclideanSpace ℝ (Fin k) | ∀ j : Fin k, z j ≤ u j} := by
      have heq : {z : EuclideanSpace ℝ (Fin k) | ∀ j : Fin k, z j ≤ u j} =
          ⋂ j : Fin k, (fun z : EuclideanSpace ℝ (Fin k) => z j) ⁻¹' Iic (u j) := by ext z; simp
      rw [heq]
      exact MeasurableSet.iInter fun j =>
        measurableSet_Iic.preimage (PiLp.continuous_apply 2 _ j).measurable
    symm
    rw [measureReal_def, Measure.map_apply hg_m hms, ← measureReal_def]
    rfl
  calc (⨆ q : Fin k → ℚ,
      |(bootMeasure n).real {ι : Fin n → Fin n | ∀ j : Fin k, val' ι ω j ≤ (q j : ℝ)} -
        ν.real {z : EuclideanSpace ℝ (Fin k) | ∀ j : Fin k, z j ≤ (q j : ℝ)}|)
      = ⨆ q : Fin k → ℚ,
          |((bootMeasure n).map g_meas).real {z | ∀ j : Fin k, z j ≤ (q j : ℝ)} -
            ν.real {z | ∀ j : Fin k, z j ≤ (q j : ℝ)}| := by
        congr 1; ext q
        have hs : {ι : Fin n → Fin n | ∀ j : Fin k, val' ι ω j ≤ (q j : ℝ)} =
            {ι : Fin n → Fin n | ∀ j : Fin k, val ω ι j ≤ (q j : ℝ)} := by
          ext ι; simp [hω ι]
        rw [hs, hpush]
    _ = ⨆ t : Fin k → ℝ,
          |((bootMeasure n).map g_meas).real {z | ∀ j : Fin k, z j ≤ t j} -
            ν.real {z | ∀ j : Fin k, z j ≤ t j}| := (ciSup_box_eq_rat _ _).symm
    _ = ⨆ t : Fin k → ℝ,
          |(bootMeasure n).real {ι : Fin n → Fin n | ∀ j : Fin k, val ω ι j ≤ t j} -
            ν.real {z | ∀ j : Fin k, z j ≤ t j}| := by
        congr 1; ext t; rw [hpush]

private lemma aestronglyMeasurable_ciSup_boot_Iic {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {val : Ω → (Fin n → Fin n) → ℝ}
    (hval : ∀ ι : Fin n → Fin n, AEMeasurable (fun ω => val ω ι) P)
    (ν : Measure ℝ) [IsFiniteMeasure ν] :
    AEStronglyMeasurable (fun ω =>
      ⨆ x : ℝ, |(bootMeasure n).real {ι : Fin n → Fin n | val ω ι ≤ x} - ν.real (Iic x)|) P := by
  let val' : (Fin n → Fin n) → Ω → ℝ := fun ι => (hval ι).mk (fun ω => val ω ι)
  have hmk_meas : ∀ ι, Measurable (val' ι) := fun ι => (hval ι).measurable_mk
  have hae_all : ∀ᵐ ω ∂P, ∀ ι : Fin n → Fin n, val ω ι = val' ι ω :=
    ae_all_iff.mpr fun ι => (hval ι).ae_eq_mk
  let F_mk : Ω → ℝ := fun ω =>
    ⨆ q : ℚ, |(bootMeasure n).real {ι : Fin n → Fin n | val' ι ω ≤ (q : ℝ)} - ν.real (Iic (q : ℝ))|
  have hF_aem : AEMeasurable F_mk P := by
    refine AEMeasurable.iSup fun q => ?_
    have hboot_meas : Measurable (fun ω : Ω =>
        (bootMeasure n).real {ι : Fin n → Fin n | val' ι ω ≤ (q : ℝ)}) := by
      have heq : (fun ω : Ω => (bootMeasure n).real {ι : Fin n → Fin n | val' ι ω ≤ (q : ℝ)}) =
          fun ω => ∑ ι : Fin n → Fin n,
            ({ω' : Ω | val' ι ω' ≤ (q : ℝ)}).indicator
              (fun _ => (bootMeasure n).real {ι}) ω := by
        ext ω
        rw [measureReal_fintype_eq_sum]
        refine Finset.sum_congr rfl fun ι _ => ?_
        by_cases h : val' ι ω ≤ (q : ℝ) <;> simp [h]
      rw [heq]
      exact Finset.measurable_sum Finset.univ fun ι _ =>
        measurable_const.indicator (measurableSet_le (hmk_meas ι) measurable_const)
    exact (hboot_meas.sub_const _).abs.aemeasurable
  refine hF_aem.aestronglyMeasurable.congr ?_
  filter_upwards [hae_all] with ω hω
  dsimp only [F_mk]
  let g_meas : (Fin n → Fin n) → ℝ := fun ι => val ω ι
  have hg_m : Measurable g_meas := Measurable.of_discrete
  have : IsFiniteMeasure ((bootMeasure n).map g_meas) := inferInstance
  have hpush : ∀ x : ℝ,
      (bootMeasure n).real {ι : Fin n → Fin n | val ω ι ≤ x} =
      ((bootMeasure n).map g_meas).real (Iic x) := by
    intro x
    symm
    rw [measureReal_def, Measure.map_apply hg_m measurableSet_Iic, ← measureReal_def]
    rfl
  calc (⨆ q : ℚ,
      |(bootMeasure n).real {ι : Fin n → Fin n | val' ι ω ≤ (q : ℝ)} - ν.real (Iic (q : ℝ))|)
      = ⨆ q : ℚ, |((bootMeasure n).map g_meas).real (Iic (q : ℝ)) - ν.real (Iic (q : ℝ))| := by
        congr 1; ext q
        have hs : {ι : Fin n → Fin n | val' ι ω ≤ (q : ℝ)} =
            {ι : Fin n → Fin n | val ω ι ≤ (q : ℝ)} := by ext ι; simp [hω ι]
        rw [hs, hpush]
    _ = ⨆ x : ℝ, |((bootMeasure n).map g_meas).real (Iic x) - ν.real (Iic x)| :=
        (ciSup_Iic_eq_rat _ _).symm
    _ = ⨆ x : ℝ, |(bootMeasure n).real {ι : Fin n → Fin n | val ω ι ≤ x} - ν.real (Iic x)| := by
        congr 1; ext x; rw [hpush]

/-! ### Step D: Uniform Box-CDF Convergence for Nondegenerate Multivariate Gaussian Limits -/

private lemma multivariateGaussian_marginal_eq_gaussianReal {k : ℕ}
    {V : Matrix (Fin k) (Fin k) ℝ} (hV : V.PosDef) (j : Fin k) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) V).map
      (fun z : EuclideanSpace ℝ (Fin k) => z j) =
    gaussianReal 0 (V j j).toNNReal := by
  let ej : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single j 1
  have heq_fn : (fun z : EuclideanSpace ℝ (Fin k) => z j) = fun z => ⟪ej, z⟫ := by
    ext z
    simp [ej, PiLp.inner_apply]
  rw [heq_fn, ProbabilityTheory.multivariateGaussian_map_inner_eq_gaussianReal ej hV.posSemidef]
  congr 2
  simp [ej, dotProduct, Matrix.mulVec]

private lemma posDef_diag_pos {k : ℕ} {V : Matrix (Fin k) (Fin k) ℝ} (hV : V.PosDef) (j : Fin k) :
    0 < V j j := by
  let ej : Fin k → ℝ := Pi.single j 1
  have hej_ne : ej ≠ 0 := by
    intro h0
    have h1 := congrFun h0 j
    simp [ej] at h1
  have hp : 0 < ej ⬝ᵥ (V *ᵥ ej) := by simpa [star_trivial] using hV.dotProduct_mulVec_pos hej_ne
  have heq : ej ⬝ᵥ (V *ᵥ ej) = V j j := by
    simp [ej, dotProduct, Matrix.mulVec, Pi.single_apply]
  rwa [heq] at hp

private lemma multivariateGaussian_frontier_box_null {k : ℕ}
    {V : Matrix (Fin k) (Fin k) ℝ} (hV : V.PosDef) (t : Fin k → ℝ) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) V)
      (frontier {z : EuclideanSpace ℝ (Fin k) | ∀ j : Fin k, z j ≤ t j}) = 0 := by
  let B : Set (EuclideanSpace ℝ (Fin k)) := {z | ∀ j : Fin k, z j ≤ t j}
  have hB_closed : IsClosed B := by
    have heq : B = ⋂ j : Fin k, (fun z : EuclideanSpace ℝ (Fin k) => z j) ⁻¹' Iic (t j) := by
      ext z; simp [B]
    rw [heq]
    exact isClosed_iInter fun j => isClosed_Iic.preimage (PiLp.continuous_apply 2 _ j)
  let B_open : Set (EuclideanSpace ℝ (Fin k)) := {z | ∀ j : Fin k, z j < t j}
  have hBo_open : IsOpen B_open := by
    have heq : B_open = ⋂ j : Fin k, (fun z : EuclideanSpace ℝ (Fin k) => z j) ⁻¹' Iio (t j) := by
      ext z; simp [B_open]
    rw [heq]
    exact isOpen_iInter_of_finite fun j => isOpen_Iio.preimage (PiLp.continuous_apply 2 _ j)
  have hBo_sub : B_open ⊆ interior B :=
    interior_maximal (fun z hz j => (hz j).le) hBo_open
  have hfr_sub : frontier B ⊆ ⋃ j : Fin k, {z : EuclideanSpace ℝ (Fin k) | z j = t j} := by
    intro z hz
    rw [frontier, hB_closed.closure_eq, Set.mem_sdiff] at hz
    rcases hz with ⟨hzB, hz_not_int⟩
    have hnot_open : ¬ z ∈ B_open := fun h => hz_not_int (hBo_sub h)
    simp only [B_open, Set.mem_ofPred_eq, not_forall, not_lt] at hnot_open
    rcases hnot_open with ⟨j, htj_le⟩
    exact Set.mem_iUnion.mpr ⟨j, le_antisymm (hzB j) htj_le⟩
  refine measure_mono_null hfr_sub (measure_iUnion_null fun j => ?_)
  have hv_pos : 0 < V j j := posDef_diag_pos hV j
  have hv_ne : (V j j).toNNReal ≠ 0 := by simp [hv_pos]
  have : NullSingletonClass (gaussianReal 0 (V j j).toNNReal) :=
    ProbabilityTheory.nullSingletonClass_gaussianReal hv_ne
  have hpre : {z : EuclideanSpace ℝ (Fin k) | z j = t j} =
      (fun z : EuclideanSpace ℝ (Fin k) => z j) ⁻¹' {t j} := rfl
  rw [hpre, ← Measure.map_apply (PiLp.continuous_apply 2 _ j).measurable (measurableSet_singleton _),
    multivariateGaussian_marginal_eq_gaussianReal hV j, measure_singleton]

private lemma gaussianReal_Ioc_le_inv_sqrt {v : ℝ≥0} (hv : v ≠ 0) {a b : ℝ} (hab : a ≤ b) :
    (gaussianReal 0 v).real (Ioc a b) ≤ (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * (b - a) := by
  rw [measureReal_def, ProbabilityTheory.gaussianReal_apply_eq_integral 0 hv (Ioc a b),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun x _ =>
      ProbabilityTheory.gaussianPDFReal_nonneg 0 v x)]
  have hbound : ∀ x ∈ Ioc a b,
      ProbabilityTheory.gaussianPDFReal 0 v x ≤ (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ := by
    intro x _
    rw [ProbabilityTheory.gaussianPDFReal]
    have hexp_le : Real.exp (-(x - 0) ^ 2 / (2 * (v : ℝ))) ≤ 1 := by
      rw [← Real.exp_zero]
      refine Real.exp_le_exp.mpr ?_
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
    exact mul_le_of_le_one_right (by positivity) hexp_le
  calc (∫ x in Ioc a b, ProbabilityTheory.gaussianPDFReal 0 v x)
      ≤ ∫ _ in Ioc a b, (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ :=
        setIntegral_mono_on (ProbabilityTheory.integrable_gaussianPDFReal 0 v).integrableOn
          (integrableOn_const (hs := by simp [Real.volume_Ioc])) measurableSet_Ioc hbound
    _ = (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * (b - a) := by
        rw [setIntegral_const, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab),
          smul_eq_mul, mul_comm]

private lemma tendsto_probReal_box_of_tendstoInDistribution
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {k : ℕ} {V : Matrix (Fin k) (Fin k) ℝ} (hV : V.PosDef)
    {W : ℕ → Ω → EuclideanSpace ℝ (Fin k)} {Ξ : Ω' → EuclideanSpace ℝ (Fin k)}
    (hW : TendstoInDistribution W atTop Ξ (fun _ => P) P')
    (hΞ : HasLaw Ξ (multivariateGaussian 0 V) P') (t : Fin k → ℝ) :
    Tendsto (fun n => P.real {ω | ∀ j : Fin k, W n ω j ≤ t j}) atTop
      (𝓝 ((multivariateGaussian 0 V).real {z : EuclideanSpace ℝ (Fin k) | ∀ j : Fin k, z j ≤ t j})) := by
  let B : Set (EuclideanSpace ℝ (Fin k)) := {z | ∀ j : Fin k, z j ≤ t j}
  have hB_meas : MeasurableSet B := by
    have heq : B = ⋂ j : Fin k, (fun z : EuclideanSpace ℝ (Fin k) => z j) ⁻¹' Iic (t j) := by
      ext z; simp [B]
    rw [heq]
    exact MeasurableSet.iInter fun j =>
      measurableSet_Iic.preimage (PiLp.continuous_apply 2 _ j).measurable
  have h0 : IsProbabilityMeasure (P'.map Ξ) :=
    isProbabilityMeasure_map_of_aemeasurable hW.aemeasurable_limit
  have hfr : (((⟨P'.map Ξ, h0⟩ : ProbabilityMeasure (EuclideanSpace ℝ (Fin k))) :
      Measure (EuclideanSpace ℝ (Fin k)))) (frontier B) = 0 := by
    change (P'.map Ξ) (frontier B) = 0
    rw [hΞ.map_eq]
    exact multivariateGaussian_frontier_box_null hV t
  have hport := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hW.tendsto hfr
  have hfin : (((⟨P'.map Ξ, h0⟩ : ProbabilityMeasure (EuclideanSpace ℝ (Fin k))) :
      Measure (EuclideanSpace ℝ (Fin k)))) B ≠ ⊤ := measure_ne_top _ _
  have hreal : Tendsto (fun n => ((P.map (W n)) B).toReal) atTop
      (𝓝 (((P'.map Ξ) B).toReal)) := by
    simpa [Function.comp_def] using (ENNReal.tendsto_toReal hfin).comp hport
  rw [hΞ.map_eq, ← measureReal_def] at hreal
  refine hreal.congr fun n => ?_
  rw [Measure.map_apply_of_aemeasurable (hW.forall_aemeasurable n) hB_meas, ← measureReal_def]
  rfl

private lemma tendsto_ciSup_box_of_tendstoInDistribution
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {k : ℕ} {V : Matrix (Fin k) (Fin k) ℝ} (hV : V.PosDef)
    {W : ℕ → Ω → EuclideanSpace ℝ (Fin k)} {Ξ : Ω' → EuclideanSpace ℝ (Fin k)}
    (hW : TendstoInDistribution W atTop Ξ (fun _ => P) P')
    (hΞ : HasLaw Ξ (multivariateGaussian 0 V) P') :
    Tendsto (fun n =>
      ⨆ t : Fin k → ℝ,
        |P.real {ω | ∀ j : Fin k, W n ω j ≤ t j} -
          (multivariateGaussian 0 V).real {z : EuclideanSpace ℝ (Fin k) | ∀ j : Fin k, z j ≤ t j}|)
      atTop (𝓝 0) := by
  set G := multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) V
  let B : (Fin k → ℝ) → Set (EuclideanSpace ℝ (Fin k)) := fun t => {z | ∀ j : Fin k, z j ≤ t j}
  have hB_meas : ∀ t, MeasurableSet (B t) := fun t => by
    have heq : B t = ⋂ j : Fin k, (fun z : EuclideanSpace ℝ (Fin k) => z j) ⁻¹' Iic (t j) := by
      ext z; simp [B]
    rw [heq]
    exact MeasurableSet.iInter fun j =>
      measurableSet_Iic.preimage (PiLp.continuous_apply 2 _ j).measurable
  rw [Metric.tendsto_nhds]
  intro ε hε
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · refine Eventually.of_forall fun n => ?_
    have hzero : (⨆ t : Fin 0 → ℝ,
        |P.real {ω | ∀ j : Fin 0, W n ω j ≤ t j} - G.real (B t)|) = 0 := by
      have heq : (fun t : Fin 0 → ℝ =>
          |P.real {ω | ∀ j : Fin 0, W n ω j ≤ t j} - G.real (B t)|) = fun _ => 0 := by
        ext t
        have hs1 : {ω : Ω | ∀ j : Fin 0, W n ω j ≤ t j} = Set.univ := by ext ω; simp
        have hs2 : B t = Set.univ := by ext z; simp [B]
        rw [hs1, hs2, probReal_univ, probReal_univ, sub_self, abs_zero]
      rw [heq, ciSup_const]
    rw [hzero, dist_self]; exact hε
  · have hk_real : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
    set δ : ℝ := ε / (10 * (k : ℝ))
    have hδ_pos : 0 < δ := by positivity
    let v : Fin k → ℝ≥0 := fun j => (V j j).toNNReal
    have hv_pos : ∀ j : Fin k, 0 < V j j := fun j => posDef_diag_pos hV j
    have hv_ne : ∀ j : Fin k, v j ≠ 0 := fun j => by simp [v, hv_pos j]
    let C : ℝ := (∑ j : Fin k, (Real.sqrt (2 * Real.pi * (v j : ℝ)))⁻¹) + 1
    have hC_ge : ∀ j : Fin k, (Real.sqrt (2 * Real.pi * (v j : ℝ)))⁻¹ ≤ C := fun j => by
      have hle := Finset.single_le_sum
        (f := fun i : Fin k => (Real.sqrt (2 * Real.pi * (v i : ℝ)))⁻¹)
        (fun i _ => by positivity) (Finset.mem_univ j)
      dsimp [C]; linarith
    have htail_lo : ∀ j : Fin k,
        Tendsto (fun m : ℕ => G.real {z : EuclideanSpace ℝ (Fin k) | z j ≤ -((m : ℝ) + 1)})
          atTop (𝓝 0) := by
      intro j
      let S : ℕ → Set (EuclideanSpace ℝ (Fin k)) := fun m => {z | z j ≤ -((m : ℝ) + 1)}
      have hS_meas : ∀ m, NullMeasurableSet (S m) G := fun m =>
        (measurableSet_le (PiLp.continuous_apply 2 _ j).measurable measurable_const).nullMeasurableSet
      have hS_anti : Antitone S := fun m₁ m₂ hm z hz => by
        have hle : (m₁ : ℝ) ≤ (m₂ : ℝ) := Nat.cast_le.mpr hm
        dsimp [S] at hz ⊢; linarith
      have hS_empty : (⋂ m : ℕ, S m) = ∅ := by
        ext z; simp only [Set.mem_iInter, S, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          not_forall, not_le]
        obtain ⟨m, hm⟩ := exists_nat_gt (-z j)
        exact ⟨m, by linarith⟩
      have h1 := tendsto_measure_iInter_atTop hS_meas hS_anti ⟨0, measure_ne_top G _⟩
      rw [hS_empty, measure_empty] at h1
      exact ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1).congr fun _ => rfl
    have htail_hi : ∀ j : Fin k,
        Tendsto (fun m : ℕ => G.real {z : EuclideanSpace ℝ (Fin k) | ((m : ℝ) + 1) < z j})
          atTop (𝓝 0) := by
      intro j
      let S : ℕ → Set (EuclideanSpace ℝ (Fin k)) := fun m => {z | ((m : ℝ) + 1) < z j}
      have hS_meas : ∀ m, NullMeasurableSet (S m) G := fun m =>
        (measurableSet_lt measurable_const (PiLp.continuous_apply 2 _ j).measurable).nullMeasurableSet
      have hS_anti : Antitone S := fun m₁ m₂ hm z hz => by
        have hle : (m₁ : ℝ) ≤ (m₂ : ℝ) := Nat.cast_le.mpr hm
        dsimp [S] at hz ⊢; linarith
      have hS_empty : (⋂ m : ℕ, S m) = ∅ := by
        ext z; simp only [Set.mem_iInter, S, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          not_forall, not_lt]
        obtain ⟨m, hm⟩ := exists_nat_gt (z j)
        exact ⟨m, by linarith⟩
      have h1 := tendsto_measure_iInter_atTop hS_meas hS_anti ⟨0, measure_ne_top G _⟩
      rw [hS_empty, measure_empty] at h1
      exact ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1).congr fun _ => rfl
    have hev_M : ∀ᶠ m : ℕ in atTop,
        (∀ j : Fin k, G.real {z : EuclideanSpace ℝ (Fin k) | z j ≤ -((m : ℝ) + 1)} < δ) ∧
        (∀ j : Fin k, G.real {z : EuclideanSpace ℝ (Fin k) | ((m : ℝ) + 1) < z j} < δ) :=
      (eventually_all.mpr fun j => (htail_lo j).eventually (Iio_mem_nhds hδ_pos)).and
        (eventually_all.mpr fun j => (htail_hi j).eventually (Iio_mem_nhds hδ_pos))
    obtain ⟨m₀, hm₀⟩ := hev_M.exists
    set M : ℝ := (m₀ : ℝ) + 1
    have hM_pos : 0 < M := by positivity
    rcases hm₀ with ⟨hG_lo, hG_hi⟩
    let N : ℕ := Nat.ceil (2 * M * C / δ) + 1
    have hN_pos : 0 < N := Nat.succ_pos _
    have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    set step : ℝ := 2 * M / (N : ℝ)
    have hstep_pos : 0 < step := by positivity
    have hC_step : C * step < δ := by
      have hgt : 2 * M * C / δ < (N : ℝ) := by
        dsimp [N]
        push_cast
        linarith [Nat.le_ceil (2 * M * C / δ)]
      have h1 := (div_lt_iff₀ hδ_pos).mp hgt
      dsimp [step]
      rw [mul_div_assoc']
      exact (div_lt_iff₀ hN_real_pos).mpr (by linarith)
    let grid : Fin (N + 1) → ℝ := fun r => -M + (r.1 : ℝ) * step
    have hconv_coord : ∀ (j : Fin k) (c : ℝ),
        Tendsto (fun n => P.real {ω | W n ω j ≤ c}) atTop
          (𝓝 (G.real {z : EuclideanSpace ℝ (Fin k) | z j ≤ c})) := by
      intro j c
      have hwj : TendstoInDistribution (fun n ω => W n ω j) atTop (fun ω' => Ξ ω' j) (fun _ => P) P' :=
        hW.continuous_comp (PiLp.continuous_apply 2 _ j)
      have hcomp_map : P'.map (fun ω' => Ξ ω' j) =
          G.map (fun z : EuclideanSpace ℝ (Fin k) => z j) := by
        rw [← hΞ.map_eq]
        exact (AEMeasurable.map_map_of_aemeasurable
          (PiLp.continuous_apply 2 _ j).measurable.aemeasurable hΞ.aemeasurable).symm
      have : NullSingletonClass (gaussianReal 0 (v j)) :=
        ProbabilityTheory.nullSingletonClass_gaussianReal (hv_ne j)
      have hnull_c : (P'.map (fun ω' => Ξ ω' j)) {c} = 0 := by
        rw [hcomp_map, multivariateGaussian_marginal_eq_gaussianReal hV j, measure_singleton]
      have hp := tendsto_probReal_Iic_of_tendstoInDistribution hwj hnull_c
      have hrhs : (P'.map (fun ω' => Ξ ω' j)).real (Iic c) = G.real {z | z j ≤ c} := by
        rw [hcomp_map, measureReal_def,
          Measure.map_apply (PiLp.continuous_apply 2 _ j).measurable measurableSet_Iic,
          ← measureReal_def]
        rfl
      rwa [hrhs] at hp
    have hev_lo : ∀ᶠ n in atTop, ∀ j : Fin k,
        |P.real {ω | W n ω j ≤ -M} - G.real {z | z j ≤ -M}| < δ :=
      eventually_all.mpr fun j =>
        Metric.tendsto_nhds.mp (hconv_coord j (-M)) δ hδ_pos
    have hev_hi : ∀ᶠ n in atTop, ∀ j : Fin k,
        |P.real {ω | W n ω j ≤ M} - G.real {z | z j ≤ M}| < δ :=
      eventually_all.mpr fun j =>
        Metric.tendsto_nhds.mp (hconv_coord j M) δ hδ_pos
    have hev_grid : ∀ᶠ n in atTop, ∀ idx : Fin k → Fin (N + 1),
        |P.real {ω | ∀ j : Fin k, W n ω j ≤ grid (idx j)} -
          G.real (B (fun j => grid (idx j)))| < δ :=
      eventually_all.mpr fun idx =>
        Metric.tendsto_nhds.mp
          (tendsto_probReal_box_of_tendstoInDistribution hV hW hΞ (fun j => grid (idx j))) δ hδ_pos
    filter_upwards [hev_lo, hev_hi, hev_grid] with n hn_lo hn_hi hn_grid
    have hW_aem : AEMeasurable (W n) P := hW.forall_aemeasurable n
    have : IsProbabilityMeasure (P.map (W n)) := isProbabilityMeasure_map_of_aemeasurable hW_aem
    have hP_box : ∀ u : Fin k → ℝ,
        P.real {ω | ∀ j : Fin k, W n ω j ≤ u j} = (P.map (W n)).real (B u) := by
      intro u
      symm
      rw [measureReal_def, Measure.map_apply_of_aemeasurable hW_aem (hB_meas u), ← measureReal_def]
      rfl
    have hbdd_n : BddAbove (Set.range fun t : Fin k → ℝ =>
        |P.real {ω | ∀ j : Fin k, W n ω j ≤ t j} - G.real (B t)|) := by
      refine ⟨2, ?_⟩
      rintro _ ⟨t, rfl⟩
      have h1 : 0 ≤ P.real {ω | ∀ j : Fin k, W n ω j ≤ t j} := measureReal_nonneg
      have h2 : P.real {ω | ∀ j : Fin k, W n ω j ≤ t j} ≤ 1 :=
        (measureReal_mono (Set.subset_univ _)).trans (le_of_eq probReal_univ)
      have h3 : 0 ≤ G.real (B t) := measureReal_nonneg
      have h4 : G.real (B t) ≤ 1 :=
        (measureReal_mono (Set.subset_univ _)).trans (le_of_eq probReal_univ)
      rw [abs_le]; constructor <;> linarith
    have hsup_nn : 0 ≤ ⨆ t : Fin k → ℝ,
        |P.real {ω | ∀ j : Fin k, W n ω j ≤ t j} - G.real (B t)| :=
      le_trans (abs_nonneg _) (le_ciSup hbdd_n (fun _ => 0))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nn]
    suffices hall : ∀ t : Fin k → ℝ,
        |P.real {ω | ∀ j : Fin k, W n ω j ≤ t j} - G.real (B t)| ≤ ε / 2 by
      exact (ciSup_le hall).trans_lt (half_lt_self hε)
    intro t
    have h5kδ : 5 * (k : ℝ) * δ = ε / 2 := by
      dsimp [δ]; field_simp [hk_real.ne']; ring
    by_cases hlow : ∃ j₀ : Fin k, t j₀ ≤ -M
    · rcases hlow with ⟨j₀, hj₀⟩
      have hG_sub : G.real (B t) ≤ G.real {z | z j₀ ≤ -M} :=
        measureReal_mono fun z hz => (hz j₀).trans hj₀
      have hP_sub : P.real {ω | ∀ j : Fin k, W n ω j ≤ t j} ≤ P.real {ω | W n ω j₀ ≤ -M} :=
        measureReal_mono fun ω hω => (hω j₀).trans hj₀
      have hG_lt : G.real (B t) < δ := hG_sub.trans_lt (hG_lo j₀)
      have hP_lt : P.real {ω | ∀ j : Fin k, W n ω j ≤ t j} < 2 * δ := by
        linarith [(abs_lt.mp (hn_lo j₀)).2, hG_lo j₀, hP_sub]
      have h1 : 0 ≤ P.real {ω | ∀ j : Fin k, W n ω j ≤ t j} := measureReal_nonneg
      have h2 : 0 ≤ G.real (B t) := measureReal_nonneg
      rw [abs_le]; constructor <;> nlinarith [hk_ge1, hδ_pos, h5kδ]
    · push Not at hlow
      let t' : Fin k → ℝ := fun j => min (t j) M
      have ht'_gt : ∀ j : Fin k, -M < t' j := fun j => lt_min (hlow j) (by linarith)
      have ht'_le_M : ∀ j : Fin k, t' j ≤ M := fun j => min_le_right _ _
      have ht'_le_t : ∀ j : Fin k, t' j ≤ t j := fun j => min_le_left _ _
      have hdiff_sub : B t \ B t' ⊆ ⋃ j : Fin k, {z : EuclideanSpace ℝ (Fin k) | M < z j} := by
        intro z hz
        rw [Set.mem_sdiff] at hz
        rcases hz with ⟨hz_t, hz_not⟩
        simp only [B, t', Set.mem_ofPred_eq, not_forall, not_le] at hz_t hz_not
        rcases hz_not with ⟨j, hj⟩
        exact Set.mem_iUnion.mpr ⟨j, (min_lt_iff.mp hj).resolve_left (not_lt.mpr (hz_t j))⟩
      have hclip_meas : ∀ (ρ : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure ρ],
          0 ≤ ρ.real (B t) - ρ.real (B t') ∧
            ρ.real (B t) - ρ.real (B t') ≤ ∑ j : Fin k, ρ.real {z | M < z j} := by
        intro ρ _
        have hsub_bt : B t' ⊆ B t := fun z hz j => (hz j).trans (ht'_le_t j)
        refine ⟨sub_nonneg.mpr (measureReal_mono hsub_bt), ?_⟩
        have hu : ρ.real (B t' ∪ (B t \ B t')) = ρ.real (B t') + ρ.real (B t \ B t') :=
          measureReal_union disjoint_sdiff_self_right ((hB_meas t).diff (hB_meas t'))
        rw [Set.union_sdiff_cancel hsub_bt] at hu
        have hdiff_eq : ρ.real (B t) - ρ.real (B t') = ρ.real (B t \ B t') := by linarith
        rw [hdiff_eq]
        exact (measureReal_mono hdiff_sub).trans (measureReal_iUnion_fintype_le _)
      have hG_clip_ub : G.real (B t) - G.real (B t') ≤ (k : ℝ) * δ := by
        calc G.real (B t) - G.real (B t')
            ≤ ∑ j : Fin k, G.real {z | M < z j} := (hclip_meas G).2
          _ ≤ ∑ _ : Fin k, δ := Finset.sum_le_sum fun j _ => (hG_hi j).le
          _ = (k : ℝ) * δ := by simp
      have hcompl_prob : ∀ (ρ : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure ρ]
          {s : Set (EuclideanSpace ℝ (Fin k))} (hs : MeasurableSet s),
          ρ.real (sᶜ) = 1 - ρ.real s := by
        intro ρ _ s hs
        have hu : ρ.real (s ∪ sᶜ) = ρ.real s + ρ.real (sᶜ) :=
          measureReal_union disjoint_compl_right hs.compl
        rw [Set.union_compl_self, probReal_univ] at hu
        linarith
      have hP_tail_hi : ∀ j : Fin k, (P.map (W n)).real {z | M < z j} ≤ 2 * δ := by
        intro j
        have hms_j : MeasurableSet {z : EuclideanSpace ℝ (Fin k) | z j ≤ M} :=
          measurableSet_le (PiLp.continuous_apply 2 _ j).measurable measurable_const
        have hc : {z : EuclideanSpace ℝ (Fin k) | M < z j} =
            ({z : EuclideanSpace ℝ (Fin k) | z j ≤ M})ᶜ := by ext z; simp [not_le]
        have hcompl_P : (P.map (W n)).real {z | M < z j} = 1 - P.real {ω | W n ω j ≤ M} := by
          rw [hc, hcompl_prob (P.map (W n)) hms_j]
          congr 1
          rw [measureReal_def, Measure.map_apply_of_aemeasurable hW_aem hms_j, ← measureReal_def]
          rfl
        have hcompl_G : G.real {z | M < z j} = 1 - G.real {z | z j ≤ M} := by
          rw [hc, hcompl_prob G hms_j]
        linarith [(abs_lt.mp (hn_hi j)).1, hG_hi j, hcompl_P, hcompl_G]
      have hP_clip_ub : P.real {ω | ∀ j : Fin k, W n ω j ≤ t j} -
          P.real {ω | ∀ j : Fin k, W n ω j ≤ t' j} ≤ 2 * (k : ℝ) * δ := by
        rw [hP_box t, hP_box t']
        calc (P.map (W n)).real (B t) - (P.map (W n)).real (B t')
            ≤ ∑ j : Fin k, (P.map (W n)).real {z | M < z j} := (hclip_meas (P.map (W n))).2
          _ ≤ ∑ _ : Fin k, (2 * δ) := Finset.sum_le_sum fun j _ => hP_tail_hi j
          _ = 2 * (k : ℝ) * δ := by simp; ring
      have hP_clip_nn : 0 ≤ P.real {ω | ∀ j : Fin k, W n ω j ≤ t j} -
          P.real {ω | ∀ j : Fin k, W n ω j ≤ t' j} := by
        rw [hP_box t, hP_box t']; exact (hclip_meas (P.map (W n))).1
      have hG_clip_nn : 0 ≤ G.real (B t) - G.real (B t') := (hclip_meas G).1
      let r_idx : Fin k → ℕ := fun j => min (Nat.floor ((t' j + M) / step)) (N - 1)
      have hr_lt_N : ∀ j : Fin k, r_idx j < N := fun j =>
        (min_le_right _ _).trans_lt (Nat.sub_lt hN_pos Nat.one_pos)
      let idx_lo : Fin k → Fin (N + 1) := fun j => ⟨r_idx j, (hr_lt_N j).trans (Nat.lt_succ_self N)⟩
      let idx_hi : Fin k → Fin (N + 1) := fun j => ⟨r_idx j + 1, Nat.succ_lt_succ (hr_lt_N j)⟩
      have hgrid_bracket : ∀ j : Fin k,
          grid (idx_lo j) ≤ t' j ∧ t' j ≤ grid (idx_hi j) ∧
            grid (idx_hi j) - grid (idx_lo j) = step := by
        intro j
        have hpos_num : 0 ≤ (t' j + M) / step := div_nonneg (by linarith [ht'_gt j]) hstep_pos.le
        have hstep_diff : grid (idx_hi j) - grid (idx_lo j) = step := by
          dsimp [grid, idx_lo, idx_hi]
          push_cast; ring
        by_cases hfl : Nat.floor ((t' j + M) / step) ≤ N - 1
        · have hr_eq : r_idx j = Nat.floor ((t' j + M) / step) := min_eq_left hfl
          have hlo : (r_idx j : ℝ) * step ≤ t' j + M := by
            rw [hr_eq]
            exact (le_div_iff₀ hstep_pos).mp (Nat.floor_le hpos_num)
          have hhi : t' j + M ≤ ((r_idx j : ℝ) + 1) * step := by
            rw [hr_eq]
            exact ((div_lt_iff₀ hstep_pos).mp (Nat.lt_floor_add_one _)).le
          refine ⟨?_, ?_, hstep_diff⟩
          · dsimp [grid, idx_lo]; linarith
          · dsimp [grid, idx_hi]; push_cast; linarith
        · push Not at hfl
          have hr_eq : r_idx j = N - 1 := min_eq_right hfl.le
          have hN_le : N ≤ Nat.floor ((t' j + M) / step) := by omega
          have hNs : (N : ℝ) * step = 2 * M := by dsimp [step]; exact mul_div_cancel₀ _ hN_real_pos.ne'
          have hge_2M : 2 * M ≤ t' j + M := by
            have h1 : (N : ℝ) ≤ (t' j + M) / step :=
              (Nat.cast_le.mpr hN_le).trans (Nat.floor_le hpos_num)
            have h2 := (le_div_iff₀ hstep_pos).mp h1
            linarith
          have ht'_eq_M : t' j = M := le_antisymm (ht'_le_M j) (by linarith)
          have hr1 : r_idx j + 1 = N := by omega
          refine ⟨?_, ?_, hstep_diff⟩
          · dsimp [grid, idx_lo]
            have hlt : (r_idx j : ℝ) ≤ (N : ℝ) := by exact_mod_cast (hr_lt_N j).le
            have hm := mul_le_mul_of_nonneg_right hlt hstep_pos.le
            linarith [ht'_eq_M, hNs]
          · dsimp [grid, idx_hi]
            rw [hr1, hNs, ht'_eq_M]; linarith
      have hG_grid_gap : G.real (B (fun j => grid (idx_hi j))) -
          G.real (B (fun j => grid (idx_lo j))) ≤ (k : ℝ) * δ := by
        have hsub : B (fun j => grid (idx_lo j)) ⊆ B (fun j => grid (idx_hi j)) :=
          fun z hz j => (hz j).trans ((hgrid_bracket j).1.trans (hgrid_bracket j).2.1)
        have hdiff : B (fun j => grid (idx_hi j)) \ B (fun j => grid (idx_lo j)) ⊆
            ⋃ j : Fin k, {z : EuclideanSpace ℝ (Fin k) |
              grid (idx_lo j) < z j ∧ z j ≤ grid (idx_hi j)} := by
          intro z hz
          rw [Set.mem_sdiff] at hz
          rcases hz with ⟨hz_hi, hz_not_lo⟩
          simp only [B, Set.mem_ofPred_eq, not_forall, not_le] at hz_hi hz_not_lo
          rcases hz_not_lo with ⟨j, hj⟩
          exact Set.mem_iUnion.mpr ⟨j, hj, hz_hi j⟩
        have hu_g : G.real (B (fun j => grid (idx_lo j)) ∪
            (B (fun j => grid (idx_hi j)) \ B (fun j => grid (idx_lo j)))) =
            G.real (B (fun j => grid (idx_lo j))) +
              G.real (B (fun j => grid (idx_hi j)) \ B (fun j => grid (idx_lo j))) :=
          measureReal_union disjoint_sdiff_self_right ((hB_meas _).diff (hB_meas _))
        rw [Set.union_sdiff_cancel hsub] at hu_g
        have hdiff_g : G.real (B (fun j => grid (idx_hi j))) -
            G.real (B (fun j => grid (idx_lo j))) =
            G.real (B (fun j => grid (idx_hi j)) \ B (fun j => grid (idx_lo j))) := by linarith
        rw [hdiff_g]
        calc G.real (B (fun j => grid (idx_hi j)) \ B (fun j => grid (idx_lo j)))
            ≤ ∑ j : Fin k, G.real {z | grid (idx_lo j) < z j ∧ z j ≤ grid (idx_hi j)} :=
              (measureReal_mono hdiff).trans (measureReal_iUnion_fintype_le _)
          _ ≤ ∑ _ : Fin k, δ := by
              refine Finset.sum_le_sum fun j _ => ?_
              have hpre : {z : EuclideanSpace ℝ (Fin k) |
                  grid (idx_lo j) < z j ∧ z j ≤ grid (idx_hi j)} =
                  (fun z : EuclideanSpace ℝ (Fin k) => z j) ⁻¹'
                    Ioc (grid (idx_lo j)) (grid (idx_hi j)) := rfl
              rw [hpre, measureReal_def,
                ← Measure.map_apply (PiLp.continuous_apply 2 _ j).measurable measurableSet_Ioc,
                multivariateGaussian_marginal_eq_gaussianReal hV j, ← measureReal_def]
              have hle_ab : grid (idx_lo j) ≤ grid (idx_hi j) :=
                (hgrid_bracket j).1.trans (hgrid_bracket j).2.1
              calc (gaussianReal 0 (v j)).real (Ioc (grid (idx_lo j)) (grid (idx_hi j)))
                  ≤ (Real.sqrt (2 * Real.pi * (v j : ℝ)))⁻¹ *
                      (grid (idx_hi j) - grid (idx_lo j)) :=
                    gaussianReal_Ioc_le_inv_sqrt (hv_ne j) hle_ab
                _ = (Real.sqrt (2 * Real.pi * (v j : ℝ)))⁻¹ * step := by
                    rw [(hgrid_bracket j).2.2]
                _ ≤ C * step := mul_le_mul_of_nonneg_right (hC_ge j) hstep_pos.le
                _ ≤ δ := hC_step.le
          _ = (k : ℝ) * δ := by simp
      have hG_lo_le : G.real (B (fun j => grid (idx_lo j))) ≤ G.real (B t') :=
        measureReal_mono fun z hz j => (hz j).trans (hgrid_bracket j).1
      have hG_hi_ge : G.real (B t') ≤ G.real (B (fun j => grid (idx_hi j))) :=
        measureReal_mono fun z hz j => (hz j).trans (hgrid_bracket j).2.1
      have hP_lo_le : P.real {ω | ∀ j : Fin k, W n ω j ≤ grid (idx_lo j)} ≤
          P.real {ω | ∀ j : Fin k, W n ω j ≤ t' j} :=
        measureReal_mono fun ω hω j => (hω j).trans (hgrid_bracket j).1
      have hP_hi_ge : P.real {ω | ∀ j : Fin k, W n ω j ≤ t' j} ≤
          P.real {ω | ∀ j : Fin k, W n ω j ≤ grid (idx_hi j)} :=
        measureReal_mono fun ω hω j => (hω j).trans (hgrid_bracket j).2.1
      have ht'_err : |P.real {ω | ∀ j : Fin k, W n ω j ≤ t' j} - G.real (B t')| ≤
          ((k : ℝ) + 1) * δ := by
        rw [abs_le]
        constructor
        · linarith [(abs_lt.mp (hn_grid idx_lo)).1, hP_lo_le, hG_hi_ge, hG_grid_gap]
        · linarith [(abs_lt.mp (hn_grid idx_hi)).2, hP_hi_ge, hG_lo_le, hG_grid_gap]
      rw [abs_le] at ht'_err ⊢
      constructor <;> nlinarith [ht'_err.1, ht'_err.2, hP_clip_nn, hP_clip_ub, hG_clip_nn,
        hG_clip_ub, hk_ge1, hδ_pos, h5kδ]

private lemma tendsto_ciSup_Iic_stdNormal_of_tendstoInDistribution
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {T : ℕ → Ω → ℝ} {Z₀ : Ω' → ℝ}
    (hT : TendstoInDistribution T atTop Z₀ (fun _ => P) P')
    (hZ₀ : HasLaw Z₀ (gaussianReal 0 1) P') :
    Tendsto (fun n =>
      ⨆ x : ℝ, |P.real {ω | T n ω ≤ x} - ProbabilityTheory.cdf (gaussianReal 0 1) x|)
      atTop (𝓝 0) := by
  let emb : ℝ → EuclideanSpace ℝ (Fin 1) := fun x => WithLp.toLp 2 (fun _ => x)
  have hemb_cont : Continuous emb :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_id)
  have hW : TendstoInDistribution (fun n ω => emb (T n ω)) atTop (fun ω' => emb (Z₀ ω'))
      (fun _ => P) P' := hT.continuous_comp (g := emb) hemb_cont
  have h1_pd : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
  have hG1_map : (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)).map
      (fun z : EuclideanSpace ℝ (Fin 1) => z 0) = gaussianReal 0 1 := by
    have hm := multivariateGaussian_marginal_eq_gaussianReal h1_pd 0
    have h1_nn : ((1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0).toNNReal = 1 := by
      ext; simp
    rwa [h1_nn] at hm
  have hΞ_law : HasLaw (fun ω' => emb (Z₀ ω'))
      (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)) P' := by
    refine ⟨hemb_cont.measurable.comp_aemeasurable hZ₀.aemeasurable, ?_⟩
    have hmap_comp : P'.map (fun ω' => emb (Z₀ ω')) = (P'.map Z₀).map emb :=
      (AEMeasurable.map_map_of_aemeasurable hemb_cont.measurable.aemeasurable
        hZ₀.aemeasurable).symm
    rw [hmap_comp, hZ₀.map_eq, ← hG1_map,
      Measure.map_map hemb_cont.measurable (PiLp.continuous_apply 2 _ 0).measurable]
    have hid_eq : (emb ∘ fun z : EuclideanSpace ℝ (Fin 1) => z 0) = id := by
      ext z j; rw [Fin.eq_zero j]; rfl
    rw [hid_eq, Measure.map_id]
  have hbox := tendsto_ciSup_box_of_tendstoInDistribution h1_pd hW hΞ_law
  refine hbox.congr fun n => ?_
  have hval : ∀ x : ℝ,
      |P.real {ω | ∀ j : Fin 1, (emb (T n ω)) j ≤ x} -
        (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)).real
          {z : EuclideanSpace ℝ (Fin 1) | ∀ j : Fin 1, z j ≤ x}| =
      |P.real {ω | T n ω ≤ x} - ProbabilityTheory.cdf (gaussianReal 0 1) x| := by
    intro x
    congr 2
    · congr 1; ext ω; simp [emb]
    · rw [cdf_eq_real, ← hG1_map]
      symm
      rw [measureReal_def,
        Measure.map_apply (PiLp.continuous_apply 2 _ 0).measurable measurableSet_Iic,
        ← measureReal_def]
      congr 1; ext z; simp
  have hbdd_R : BddAbove (Set.range fun x : ℝ =>
      |P.real {ω | T n ω ≤ x} - ProbabilityTheory.cdf (gaussianReal 0 1) x|) := by
    refine ⟨2, ?_⟩
    rintro _ ⟨x, rfl⟩
    have h1 : 0 ≤ P.real {ω | T n ω ≤ x} := measureReal_nonneg
    have h2 : P.real {ω | T n ω ≤ x} ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans (le_of_eq probReal_univ)
    have h3 : 0 ≤ ProbabilityTheory.cdf (gaussianReal 0 1) x := cdf_nonneg _ _
    have h4 : ProbabilityTheory.cdf (gaussianReal 0 1) x ≤ 1 := cdf_le_one _ _
    rw [abs_le]; constructor <;> linarith
  have hbdd_1R : BddAbove (Set.range fun t : Fin 1 → ℝ =>
      |P.real {ω | ∀ j : Fin 1, (emb (T n ω)) j ≤ t j} -
        (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)).real
          {z : EuclideanSpace ℝ (Fin 1) | ∀ j : Fin 1, z j ≤ t j}|) := by
    refine ⟨2, ?_⟩
    rintro _ ⟨t, rfl⟩
    dsimp only
    have hs1 : {ω : Ω | ∀ j : Fin 1, (emb (T n ω)) j ≤ t j} =
        {ω : Ω | ∀ j : Fin 1, (emb (T n ω)) j ≤ t 0} := by ext ω; simp
    have hs2 : {z : EuclideanSpace ℝ (Fin 1) | ∀ j : Fin 1, z j ≤ t j} =
        {z : EuclideanSpace ℝ (Fin 1) | ∀ j : Fin 1, z j ≤ t 0} := by ext z; simp
    rw [hs1, hs2, hval (t 0)]
    exact le_trans (le_ciSup hbdd_R (t 0)) (ciSup_le fun x => by
      have h1 : 0 ≤ P.real {ω | T n ω ≤ x} := measureReal_nonneg
      have h2 : P.real {ω | T n ω ≤ x} ≤ 1 :=
        (measureReal_mono (Set.subset_univ _)).trans (le_of_eq probReal_univ)
      have h3 : 0 ≤ ProbabilityTheory.cdf (gaussianReal 0 1) x := cdf_nonneg _ _
      have h4 : ProbabilityTheory.cdf (gaussianReal 0 1) x ≤ 1 := cdf_le_one _ _
      rw [abs_le]; constructor <;> linarith)
  refine le_antisymm (ciSup_le fun t => ?_) (ciSup_le fun x => ?_)
  · have hs1 : {ω : Ω | ∀ j : Fin 1, (emb (T n ω)) j ≤ t j} =
        {ω : Ω | ∀ j : Fin 1, (emb (T n ω)) j ≤ t 0} := by ext ω; simp
    have hs2 : {z : EuclideanSpace ℝ (Fin 1) | ∀ j : Fin 1, z j ≤ t j} =
        {z : EuclideanSpace ℝ (Fin 1) | ∀ j : Fin 1, z j ≤ t 0} := by ext z; simp
    rw [hs1, hs2, hval (t 0)]
    exact le_ciSup hbdd_R (t 0)
  · rw [← hval x]
    exact le_ciSup hbdd_1R (fun _ => x)

/-! ### Step B: Strong Law of Large Numbers with Tail Truncations -/

private lemma slln_from_iid_triple {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k ℓ : ℕ}
    {Y₁ : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)}
    (hindep : iIndepFun (fun i ω => (Y₁ i ω, X i ω, Z i ω)) P)
    (hident : ∀ i : ℕ, IdentDistrib (fun ω => (Y₁ i ω, X i ω, Z i ω))
      (fun ω => (Y₁ 0 ω, X 0 ω, Z 0 ω)) P P)
    {g : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin ℓ) → ℝ}
    (hg_meas : Measurable g)
    (hg_int : Integrable (fun ω => g (Y₁ 0 ω, X 0 ω, Z 0 ω)) P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (Y₁ i ω, X i ω, Z i ω))
      atTop (𝓝 (∫ ω', g (Y₁ 0 ω', X 0 ω', Z 0 ω') ∂P)) := by
  have hind := hindep.comp (fun _ => g) (fun _ => hg_meas)
  have hid : ∀ i, IdentDistrib (fun ω => g (Y₁ i ω, X i ω, Z i ω))
      (fun ω => g (Y₁ 0 ω, X 0 ω, Z 0 ω)) P P := fun i => (hident i).comp hg_meas
  filter_upwards [Hansen_PSE.Ch07.theorem_7_12 hind hid hg_int] with ω hω
  refine hω.congr fun n => ?_
  rw [div_eq_inv_mul]
  rfl

private lemma slln_with_tails {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k ℓ : ℕ}
    {Y₁ : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)}
    (hindep : iIndepFun (fun i ω => (Y₁ i ω, X i ω, Z i ω)) P)
    (hident : ∀ i : ℕ, IdentDistrib (fun ω => (Y₁ i ω, X i ω, Z i ω))
      (fun ω => (Y₁ 0 ω, X 0 ω, Z 0 ω)) P P)
    {g : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin ℓ) → ℝ}
    (hg_meas : Measurable g)
    (hg_int : Integrable (fun ω => g (Y₁ 0 ω, X 0 ω, Z 0 ω)) P) :
    (Tendsto (fun M : ℕ => ∫ ω',
        (if (M : ℝ) < |g (Y₁ 0 ω', X 0 ω', Z 0 ω')|
          then |g (Y₁ 0 ω', X 0 ω', Z 0 ω')| else 0) ∂P) atTop (𝓝 0)) ∧
    ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (Y₁ i ω, X i ω, Z i ω))
        atTop (𝓝 (∫ ω', g (Y₁ 0 ω', X 0 ω', Z 0 ω') ∂P)) ∧
      (∀ M : ℕ, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          (if (M : ℝ) < |g (Y₁ i ω, X i ω, Z i ω)|
            then |g (Y₁ i ω, X i ω, Z i ω)| else 0))
        atTop (𝓝 (∫ ω', (if (M : ℝ) < |g (Y₁ 0 ω', X 0 ω', Z 0 ω')|
          then |g (Y₁ 0 ω', X 0 ω', Z 0 ω')| else 0) ∂P))) := by
  let tailFn : ℕ → ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin ℓ) → ℝ :=
    fun M t => ({u : ℝ | (M : ℝ) < u}.indicator id) (|g t|)
  have htail_eq : ∀ M t, tailFn M t = if (M : ℝ) < |g t| then |g t| else 0 := by
    intro M t; dsimp [tailFn]; split_ifs with h <;> simp [h]
  have htail_meas : ∀ M : ℕ, Measurable (tailFn M) := fun M =>
    (measurable_id.indicator (measurableSet_lt measurable_const measurable_id)).comp hg_meas.abs
  have htail_int : ∀ M : ℕ, Integrable (fun ω => tailFn M (Y₁ 0 ω, X 0 ω, Z 0 ω)) P := by
    intro M
    refine hg_int.abs.mono'
      (((htail_meas M).comp_aemeasurable (hident 0).aemeasurable_fst).aestronglyMeasurable)
      (ae_of_all P fun ω => ?_)
    rw [htail_eq]
    split_ifs with h
    · simp
    · simp [abs_nonneg]
  have hdct : Tendsto (fun M : ℕ => ∫ ω',
      (if (M : ℝ) < |g (Y₁ 0 ω', X 0 ω', Z 0 ω')|
        then |g (Y₁ 0 ω', X 0 ω', Z 0 ω')| else 0) ∂P) atTop (𝓝 0) := by
    have hlim_pt : ∀ ω', Tendsto (fun M : ℕ =>
        if (M : ℝ) < |g (Y₁ 0 ω', X 0 ω', Z 0 ω')|
          then |g (Y₁ 0 ω', X 0 ω', Z 0 ω')| else 0) atTop (𝓝 0) := by
      intro ω'
      obtain ⟨M₀, hM₀⟩ := exists_nat_gt |g (Y₁ 0 ω', X 0 ω', Z 0 ω')|
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop M₀] with M hM
      have hle : |g (Y₁ 0 ω', X 0 ω', Z 0 ω')| ≤ (M : ℝ) :=
        hM₀.le.trans (Nat.cast_le.mpr hM)
      simp [not_lt.mpr hle]
    have hd := tendsto_integral_of_dominated_convergence
      (fun ω' => |g (Y₁ 0 ω', X 0 ω', Z 0 ω')|)
      (fun M => (htail_int M).aestronglyMeasurable.congr
        (ae_of_all P fun ω' => htail_eq M _))
      hg_int.abs
      (fun M => ae_of_all P fun ω' => by
        split_ifs <;> simp [abs_nonneg])
      (ae_of_all P hlim_pt)
    simpa using hd
  refine ⟨hdct, ?_⟩
  have hae_main := slln_from_iid_triple hindep hident hg_meas hg_int
  have hae_tails : ∀ᵐ ω ∂P, ∀ M : ℕ, Tendsto
      (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, tailFn M (Y₁ i ω, X i ω, Z i ω))
      atTop (𝓝 (∫ ω', tailFn M (Y₁ 0 ω', X 0 ω', Z 0 ω') ∂P)) :=
    ae_all_iff.mpr fun M => slln_from_iid_triple hindep hident (htail_meas M) (htail_int M)
  filter_upwards [hae_main, hae_tails] with ω hmain htails
  refine ⟨hmain, fun M => ?_⟩
  simpa only [htail_eq] using htails M

/-! ### Step C: Bootstrap Sequence Space `(BΩ, Q)` Moments, WLLN, Hahn Cancellation & CLT -/

private abbrev BootSeqSpace : Type := ∀ n : ℕ, Fin n → Fin n

private def bootSeqMeasure : Measure BootSeqSpace := Measure.infinitePi bootMeasure

private instance instIsProbabilityMeasure_bootSeqMeasure :
    IsProbabilityMeasure bootSeqMeasure := by
  unfold bootSeqMeasure; infer_instance

private lemma measurePreserving_bootEval (n : ℕ) :
    MeasurePreserving (fun q : BootSeqSpace => q n) bootSeqMeasure (bootMeasure n) :=
  measurePreserving_eval_infinitePi bootMeasure n

private lemma measurePreserving_bootCoord {n : ℕ} (hn : n ≠ 0) (i : Fin n) :
    MeasurePreserving (fun q : BootSeqSpace => q n i) bootSeqMeasure
      (((n : ℝ≥0∞)⁻¹ • Measure.count : Measure (Fin n))) := by
  have : IsProbabilityMeasure (((n : ℝ≥0∞)⁻¹ • Measure.count : Measure (Fin n))) :=
    isProbabilityMeasure_unifFin hn
  have hpi : bootMeasure n = Measure.pi (fun _ : Fin n => (n : ℝ≥0∞)⁻¹ • Measure.count) := by
    simp [bootMeasure, hn]
  have hev : MeasurePreserving (fun ι : Fin n → Fin n => ι i) (bootMeasure n)
      (((n : ℝ≥0∞)⁻¹ • Measure.count : Measure (Fin n))) := by
    rw [hpi]
    exact MeasureTheory.measurePreserving_eval _ i
  exact hev.comp (measurePreserving_bootEval n)

private lemma integral_bootCoord {n : ℕ} (hn : n ≠ 0) (i : Fin n) (f : Fin n → ℝ) :
    (∫ q : BootSeqSpace, f (q n i) ∂bootSeqMeasure) = (n : ℝ)⁻¹ * ∑ m : Fin n, f m := by
  have hmp := measurePreserving_bootCoord hn i
  have hf_meas : Measurable f := Measurable.of_discrete
  have hcomp : (∫ q : BootSeqSpace, f (q n i) ∂bootSeqMeasure) =
      ∫ m : Fin n, f m ∂(((n : ℝ≥0∞)⁻¹ • Measure.count : Measure (Fin n))) := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hf_meas.aestronglyMeasurable]
  rw [hcomp, integral_smul_measure, integral_fintype]
  · simp [ENNReal.toReal_inv, smul_eq_mul]
  · exact Integrable.of_bound hf_meas.aestronglyMeasurable (∑ m : Fin n, ‖f m‖)
      (ae_of_all _ fun m => Finset.single_le_sum (fun j _ => norm_nonneg (f j)) (Finset.mem_univ m))

private lemma iIndepFun_bootRow (n : ℕ) {α : Type*} [MeasurableSpace α] (g : Fin n → α) :
    iIndepFun (fun (i : Fin n) (q : BootSeqSpace) => g (q n i)) bootSeqMeasure := by
  by_cases hn : n = 0
  · subst hn
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S _ _
    have hS : S = ∅ := Finset.eq_empty_of_isEmpty S
    subst hS; simp
  · have : IsProbabilityMeasure (((n : ℝ≥0∞)⁻¹ • Measure.count : Measure (Fin n))) :=
      isProbabilityMeasure_unifFin hn
    have hg_meas : Measurable g := Measurable.of_discrete
    have hind_pi : iIndepFun (fun (i : Fin n) (ι : Fin n → Fin n) => g (ι i)) (bootMeasure n) := by
      have hpi : bootMeasure n = Measure.pi (fun _ : Fin n => (n : ℝ≥0∞)⁻¹ • Measure.count) := by
        simp [bootMeasure, hn]
      rw [hpi]
      exact ProbabilityTheory.iIndepFun_pi fun _ => hg_meas.aemeasurable
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hind_pi ⊢
    intro S sets hsets
    have hmp := measurePreserving_bootEval n
    have hms_inter : MeasurableSet (⋂ i ∈ S, (fun ι : Fin n → Fin n => g (ι i)) ⁻¹' sets i) :=
      MeasurableSet.biInter S.countable_toSet fun i hi =>
        (hsets i hi).preimage (hg_meas.comp (measurable_pi_apply i))
    have hpre_inter' : (⋂ i ∈ S, (fun q : BootSeqSpace => g (q n i)) ⁻¹' sets i) =
        (fun q : BootSeqSpace => q n) ⁻¹'
          (⋂ i ∈ S, (fun ι : Fin n → Fin n => g (ι i)) ⁻¹' sets i) := by
      ext q; simp
    rw [hpre_inter', hmp.measure_preimage hms_inter.nullMeasurableSet, hind_pi S hsets]
    refine Finset.prod_congr rfl fun i hi => ?_
    exact (hmp.measure_preimage
      ((hsets i hi).preimage (hg_meas.comp (measurable_pi_apply i))).nullMeasurableSet).symm

private lemma memLp_of_bootEval {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    (f : (Fin n → Fin n) → E) (p : ℝ≥0∞) :
    MemLp (fun q : BootSeqSpace => f (q n)) p bootSeqMeasure := by
  have hm : Measurable (fun q : BootSeqSpace => f (q n)) :=
    (Measurable.of_discrete (f := f)).comp (measurable_pi_apply n)
  refine MemLp.of_bound hm.aestronglyMeasurable (∑ ι : Fin n → Fin n, ‖f ι‖)
    (ae_of_all _ fun q => ?_)
  exact Finset.single_le_sum (fun ι _ => norm_nonneg (f ι)) (Finset.mem_univ (q n))

private lemma boot_mean_sq_diff_le {n : ℕ} (hn : n ≠ 0) (a : Fin n → ℝ) :
    (∫ q : BootSeqSpace,
      (((n : ℝ)⁻¹ * ∑ i : Fin n, a (q n i)) - ((n : ℝ)⁻¹ * ∑ m : Fin n, a m)) ^ 2
      ∂bootSeqMeasure) ≤
    (n : ℝ)⁻¹ * ((n : ℝ)⁻¹ * ∑ m : Fin n, (a m) ^ 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  set ā : ℝ := (n : ℝ)⁻¹ * ∑ m : Fin n, a m
  let Y : Fin n → BootSeqSpace → ℝ := fun i q => a (q n i) - ā
  have hY_L2 : ∀ i, MemLp (Y i) 2 bootSeqMeasure := fun i =>
    memLp_of_bootEval (fun ι => a (ι i) - ā) 2
  have hY_indep : iIndepFun Y bootSeqMeasure := iIndepFun_bootRow n (fun m => a m - ā)
  have hY_mean0 : ∀ i : Fin n, (∫ q, Y i q ∂bootSeqMeasure) = 0 := by
    intro i
    dsimp [Y]
    rw [integral_bootCoord hn i (fun m => a m - ā), Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp [ā]
    field_simp [hn_pos.ne']; ring
  have hdiff_eq : ∀ q : BootSeqSpace,
      ((n : ℝ)⁻¹ * ∑ i : Fin n, a (q n i)) - ā = (n : ℝ)⁻¹ * ∑ i : Fin n, Y i q := by
    intro q
    dsimp [Y]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hn_pos.ne']
  have hsum_mean0 : (∫ q, ((n : ℝ)⁻¹ * ∑ i : Fin n, Y i q) ∂bootSeqMeasure) = 0 := by
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ => (hY_L2 i).integrable one_le_two]
    simp [hY_mean0]
  have hsum_L2 : MemLp (fun q => (n : ℝ)⁻¹ * ∑ i : Fin n, Y i q) 2 bootSeqMeasure :=
    (memLp_finsetSum Finset.univ fun i _ => hY_L2 i).const_mul _
  have hvar_eq : (∫ q, (((n : ℝ)⁻¹ * ∑ i : Fin n, a (q n i)) - ā) ^ 2 ∂bootSeqMeasure) =
      Var[fun q => (n : ℝ)⁻¹ * ∑ i : Fin n, Y i q; bootSeqMeasure] := by
    rw [variance_eq_integral hsum_L2.aemeasurable, hsum_mean0]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    dsimp only
    rw [sub_zero, hdiff_eq q]
  have hfn_sum : (fun q : BootSeqSpace => ∑ i : Fin n, Y i q) = ∑ i ∈ Finset.univ, Y i := by
    ext q; simp
  rw [hvar_eq, variance_const_mul, hfn_sum,
    IndepFun.variance_sum (fun i _ => hY_L2 i) (fun i _ j _ hij => hY_indep.indepFun hij)]
  have hvar_each : ∀ i : Fin n, Var[Y i; bootSeqMeasure] ≤ (n : ℝ)⁻¹ * ∑ m : Fin n, (a m) ^ 2 := by
    intro i
    rw [variance_eq_integral (hY_L2 i).aemeasurable, hY_mean0 i]
    have hi : (∫ q, (Y i q - 0) ^ 2 ∂bootSeqMeasure) =
        (n : ℝ)⁻¹ * ∑ m : Fin n, (a m - ā) ^ 2 := by
      simpa only [sub_zero] using integral_bootCoord hn i (fun m => (a m - ā) ^ 2)
    rw [hi]
    have hexpand : (n : ℝ)⁻¹ * ∑ m : Fin n, (a m - ā) ^ 2 =
        ((n : ℝ)⁻¹ * ∑ m : Fin n, (a m) ^ 2) - ā ^ 2 := by
      have hs : (∑ m : Fin n, (a m - ā) ^ 2) =
          (∑ m : Fin n, (a m) ^ 2) - 2 * ā * (∑ m : Fin n, a m) + (n : ℝ) * ā ^ 2 := by
        calc (∑ m : Fin n, (a m - ā) ^ 2)
            = ∑ m : Fin n, ((a m) ^ 2 - 2 * ā * a m + ā ^ 2) :=
              Finset.sum_congr rfl fun m _ => by ring
          _ = (∑ m : Fin n, (a m) ^ 2) - (∑ m : Fin n, 2 * ā * a m) + ∑ _ : Fin n, ā ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
          _ = (∑ m : Fin n, (a m) ^ 2) - 2 * ā * (∑ m : Fin n, a m) + (n : ℝ) * ā ^ 2 := by
              rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hs]
      have hsum_a : ∑ m : Fin n, a m = (n : ℝ) * ā := by
        dsimp [ā]; field_simp [hn_pos.ne']
      rw [hsum_a]
      field_simp [hn_pos.ne']; ring
    rw [hexpand]
    linarith [sq_nonneg ā]
  calc ((n : ℝ)⁻¹) ^ 2 * ∑ i : Fin n, Var[Y i; bootSeqMeasure]
      ≤ ((n : ℝ)⁻¹) ^ 2 * ∑ _ : Fin n, ((n : ℝ)⁻¹ * ∑ m : Fin n, (a m) ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hvar_each i) (sq_nonneg _)
    _ = (n : ℝ)⁻¹ * ((n : ℝ)⁻¹ * ∑ m : Fin n, (a m) ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hn_pos.ne']

private lemma tendstoInMeasure_of_l2_tendsto_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : ℕ → Ω → ℝ}
    (hf_meas : ∀ n, Measurable (f n))
    (hf_int : ∀ᶠ n in atTop, Integrable (fun ω => (f n ω) ^ 2) P)
    (hl2 : Tendsto (fun n => ∫ ω, (f n ω) ^ 2 ∂P) atTop (𝓝 0)) :
    TendstoInMeasure P f atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hscaled : Tendsto (fun n => ENNReal.ofReal ((ε ^ 2)⁻¹ * ∫ ω, (f n ω) ^ 2 ∂P))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => (ε ^ 2)⁻¹ * ∫ ω, (f n ω) ^ 2 ∂P) atTop (𝓝 0) := by
      simpa using hl2.const_mul (ε ^ 2)⁻¹
    simpa using ENNReal.tendsto_ofReal h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hscaled
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hf_int] with n hint
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := P)
    ((((hf_meas n).pow_const 2).aemeasurable (μ := P)).ennreal_ofReal) (ENNReal.ofReal (ε ^ 2))
  have hl_eq : (∫⁻ ω, ENNReal.ofReal ((f n ω) ^ 2) ∂P) =
      ENNReal.ofReal (∫ ω, (f n ω) ^ 2 ∂P) :=
    (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all P fun _ => sq_nonneg _)).symm
  rw [hl_eq] at hmarkov
  have hsub : {ω : Ω | ε ≤ ‖f n ω - 0‖} ⊆
      {ω : Ω | ENNReal.ofReal (ε ^ 2) ≤ ENNReal.ofReal ((f n ω) ^ 2)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs] at hω ⊢
    refine ENNReal.ofReal_le_ofReal ?_
    have hsq := pow_le_pow_left₀ hε.le hω 2
    rwa [sq_abs] at hsq
  have hpos_enn : ENNReal.ofReal (ε ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr hε2).ne'
  have htop_enn : ENNReal.ofReal (ε ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
  calc P {ω | ε ≤ ‖f n ω - 0‖}
      ≤ P {ω | ENNReal.ofReal (ε ^ 2) ≤ ENNReal.ofReal ((f n ω) ^ 2)} := measure_mono hsub
    _ ≤ (ENNReal.ofReal (ε ^ 2))⁻¹ * ENNReal.ofReal (∫ ω, (f n ω) ^ 2 ∂P) := by
        rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl hpos_enn) (Or.inl htop_enn),
          div_eq_mul_inv, mul_comm] at hmarkov
        exact hmarkov
    _ = ENNReal.ofReal ((ε ^ 2)⁻¹ * ∫ ω, (f n ω) ^ 2 ∂P) := by
        rw [← ENNReal.ofReal_inv_of_pos hε2,
          ENNReal.ofReal_mul (inv_nonneg.mpr hε2.le)]

private lemma boot_wlln_of_tails {a : ∀ n : ℕ, Fin n → ℝ} {μ : ℝ} {r : ℕ → ℝ}
    (hmean : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ m : Fin n, a n m) atTop (𝓝 μ))
    (htails : ∀ M : ℕ, Tendsto (fun n : ℕ =>
      (n : ℝ)⁻¹ * ∑ m : Fin n, (if (M : ℝ) < |a n m| then |a n m| else 0)) atTop (𝓝 (r M)))
    (hr0 : Tendsto r atTop (𝓝 0)) :
    TendstoInMeasure bootSeqMeasure
      (fun (n : ℕ) (q : BootSeqSpace) => (n : ℝ)⁻¹ * ∑ i : Fin n, a n (q n i))
      atTop (fun _ => μ) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  rw [ENNReal.tendsto_atTop_zero]
  intro η hη
  refine eventually_atTop.mp ?_
  have hη_real : 0 < (min η 1).toReal :=
    ENNReal.toReal_pos (lt_min hη zero_lt_one).ne' (min_le_right η 1 |>.trans_lt ENNReal.one_lt_top).ne
  set τ : ℝ := (min η 1).toReal / 3
  have hτ_pos : 0 < τ := by positivity
  have hM_ev := (Metric.tendsto_nhds.mp hr0) ((ε / 3) * (τ / 2)) (by positivity)
  obtain ⟨M, hM_dist⟩ := hM_ev.exists
  rw [Real.dist_eq, sub_zero] at hM_dist
  have hrM_lt : r M < (ε / 3) * (τ / 2) := (le_abs_self _).trans_lt hM_dist
  let b : ∀ n : ℕ, Fin n → ℝ := fun n m => if (M : ℝ) < |a n m| then 0 else a n m
  let c : ∀ n : ℕ, Fin n → ℝ := fun n m => if (M : ℝ) < |a n m| then a n m else 0
  have habc : ∀ n m, a n m = b n m + c n m := by
    intro n m; dsimp [b, c]; split_ifs <;> ring
  have hev_det : ∀ᶠ n : ℕ in atTop, |((n : ℝ)⁻¹ * ∑ m : Fin n, a n m) - μ| < ε / 3 := by
    filter_upwards [Metric.tendsto_nhds.mp hmean (ε / 3) hε3] with n hn
    simpa [Real.dist_eq] using hn
  let err_b : ℕ → BootSeqSpace → ℝ := fun n q =>
    ((n : ℝ)⁻¹ * ∑ i : Fin n, b n (q n i)) - ((n : ℝ)⁻¹ * ∑ m : Fin n, b n m)
  have herr_b_inm : TendstoInMeasure bootSeqMeasure err_b atTop (fun _ => 0) := by
    refine tendstoInMeasure_of_l2_tendsto_zero
      (fun n => ((Measurable.of_discrete (f := fun ι : Fin n → Fin n =>
        ((n : ℝ)⁻¹ * ∑ i : Fin n, b n (ι i)) - ((n : ℝ)⁻¹ * ∑ m : Fin n, b n m))).comp
        (measurable_pi_apply n)))
      (Eventually.of_forall fun n => (memLp_of_bootEval
        (f := fun ι : Fin n → Fin n =>
          ((n : ℝ)⁻¹ * ∑ i : Fin n, b n (ι i)) - ((n : ℝ)⁻¹ * ∑ m : Fin n, b n m)) 2).integrable_sq) ?_
    have hinv0 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * (M : ℝ) ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const ((M : ℝ) ^ 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv0
      (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_ne : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    calc (∫ q, (err_b n q) ^ 2 ∂bootSeqMeasure)
        ≤ (n : ℝ)⁻¹ * ((n : ℝ)⁻¹ * ∑ m : Fin n, (b n m) ^ 2) := boot_mean_sq_diff_le hn_ne (b n)
      _ ≤ (n : ℝ)⁻¹ * ((n : ℝ)⁻¹ * ∑ _ : Fin n, (M : ℝ) ^ 2) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun m _ => ?_) (inv_nonneg.mpr hn_pos.le)) (inv_nonneg.mpr hn_pos.le)
          dsimp [b]
          split_ifs with h
          · simp only [zero_pow two_ne_zero]; exact sq_nonneg _
          · push Not at h
            have hsq := pow_le_pow_left₀ (abs_nonneg (a n m)) h 2
            rwa [sq_abs] at hsq
      _ = (n : ℝ)⁻¹ * (M : ℝ) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            inv_mul_cancel_left₀ hn_pos.ne']
  have hev_b : ∀ᶠ n : ℕ in atTop,
      bootSeqMeasure {q | ε / 3 ≤ ‖err_b n q - 0‖} ≤ ENNReal.ofReal τ :=
    ((tendstoInMeasure_iff_norm.mp herr_b_inm) (ε / 3) hε3).eventually
      (Iic_mem_nhds (ENNReal.ofReal_pos.mpr hτ_pos))
  have hev_c_tail : ∀ᶠ n : ℕ in atTop,
      (n : ℝ)⁻¹ * ∑ m : Fin n, (if (M : ℝ) < |a n m| then |a n m| else 0) <
        (ε / 3) * (τ / 2) :=
    (htails M).eventually (Iio_mem_nhds hrM_lt)
  filter_upwards [eventually_ge_atTop 1, hev_det, hev_b, hev_c_tail] with n hn1 hdet hb hc_tail
  have hn_ne : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  let err_c : BootSeqSpace → ℝ := fun q =>
    ((n : ℝ)⁻¹ * ∑ i : Fin n, c n (q n i)) - ((n : ℝ)⁻¹ * ∑ m : Fin n, c n m)
  have herr_c_meas : Measurable err_c :=
    (Measurable.of_discrete (f := fun ι : Fin n → Fin n =>
      ((n : ℝ)⁻¹ * ∑ i : Fin n, c n (ι i)) - ((n : ℝ)⁻¹ * ∑ m : Fin n, c n m))).comp
      (measurable_pi_apply n)
  have herr_c_int : Integrable (fun q => |err_c q|) bootSeqMeasure :=
    (memLp_of_bootEval (f := fun ι : Fin n → Fin n =>
      ((n : ℝ)⁻¹ * ∑ i : Fin n, c n (ι i)) - ((n : ℝ)⁻¹ * ∑ m : Fin n, c n m)) 1).abs.integrable le_rfl
  have hc_abs_eq : ∀ m : Fin n, |c n m| = if (M : ℝ) < |a n m| then |a n m| else 0 := by
    intro m; dsimp [c]; split_ifs <;> simp
  have hEc_le : (∫ q, |err_c q| ∂bootSeqMeasure) ≤ 2 * ((ε / 3) * (τ / 2)) := by
    have hpt : ∀ q : BootSeqSpace, |err_c q| ≤
        ((n : ℝ)⁻¹ * ∑ i : Fin n, |c n (q n i)|) + ((n : ℝ)⁻¹ * ∑ m : Fin n, |c n m|) := by
      intro q
      dsimp [err_c]
      calc |((n : ℝ)⁻¹ * ∑ i : Fin n, c n (q n i)) - ((n : ℝ)⁻¹ * ∑ m : Fin n, c n m)|
          ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, c n (q n i)| + |(n : ℝ)⁻¹ * ∑ m : Fin n, c n m| :=
            abs_sub _ _
        _ ≤ ((n : ℝ)⁻¹ * ∑ i : Fin n, |c n (q n i)|) + ((n : ℝ)⁻¹ * ∑ m : Fin n, |c n m|) := by
            rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
            exact add_le_add
              (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hn_pos.le))
              (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hn_pos.le))
    have hi_sum : Integrable (fun q : BootSeqSpace =>
        ((n : ℝ)⁻¹ * ∑ i : Fin n, |c n (q n i)|) + ((n : ℝ)⁻¹ * ∑ m : Fin n, |c n m|))
        bootSeqMeasure :=
      (memLp_of_bootEval (f := fun ι : Fin n → Fin n =>
        ((n : ℝ)⁻¹ * ∑ i : Fin n, |c n (ι i)|) + ((n : ℝ)⁻¹ * ∑ m : Fin n, |c n m|)) 1).integrable le_rfl
    have heval_sum : (∫ q : BootSeqSpace,
        (((n : ℝ)⁻¹ * ∑ i : Fin n, |c n (q n i)|) + ((n : ℝ)⁻¹ * ∑ m : Fin n, |c n m|))
        ∂bootSeqMeasure) = 2 * ((n : ℝ)⁻¹ * ∑ m : Fin n, |c n m|) := by
      rw [integral_add
        ((memLp_of_bootEval (f := fun ι : Fin n → Fin n =>
          (n : ℝ)⁻¹ * ∑ i : Fin n, |c n (ι i)|) 1).integrable le_rfl)
        (integrable_const _),
        integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
        integral_finsetSum Finset.univ fun i _ =>
          (memLp_of_bootEval (f := fun ι : Fin n → Fin n => |c n (ι i)|) 1).integrable le_rfl]
      have heach : ∀ i : Fin n,
          (∫ q : BootSeqSpace, |c n (q n i)| ∂bootSeqMeasure) =
            (n : ℝ)⁻¹ * ∑ m : Fin n, |c n m| :=
        fun i => integral_bootCoord hn_ne i (fun m => |c n m|)
      simp_rw [heach]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        inv_mul_cancel_left₀ hn_pos.ne']
      ring
    calc (∫ q, |err_c q| ∂bootSeqMeasure)
        ≤ ∫ q, (((n : ℝ)⁻¹ * ∑ i : Fin n, |c n (q n i)|) + ((n : ℝ)⁻¹ * ∑ m : Fin n, |c n m|))
            ∂bootSeqMeasure := integral_mono herr_c_int hi_sum hpt
      _ = 2 * ((n : ℝ)⁻¹ * ∑ m : Fin n, |c n m|) := heval_sum
      _ = 2 * ((n : ℝ)⁻¹ * ∑ m : Fin n, (if (M : ℝ) < |a n m| then |a n m| else 0)) := by
          simp_rw [hc_abs_eq]
      _ ≤ 2 * ((ε / 3) * (τ / 2)) := by linarith
  have hc_prob : bootSeqMeasure {q | ε / 3 ≤ |err_c q|} ≤ ENNReal.ofReal τ := by
    have hmarkov := mul_meas_ge_le_lintegral₀ (μ := bootSeqMeasure)
      ((herr_c_meas.abs.aemeasurable (μ := bootSeqMeasure)).ennreal_ofReal) (ENNReal.ofReal (ε / 3))
    have hl_eq : (∫⁻ q, ENNReal.ofReal |err_c q| ∂bootSeqMeasure) =
        ENNReal.ofReal (∫ q, |err_c q| ∂bootSeqMeasure) :=
      (ofReal_integral_eq_lintegral_ofReal herr_c_int (ae_of_all _ fun _ => abs_nonneg _)).symm
    rw [hl_eq] at hmarkov
    have hsub : {q : BootSeqSpace | ε / 3 ≤ |err_c q|} ⊆
        {q : BootSeqSpace | ENNReal.ofReal (ε / 3) ≤ ENNReal.ofReal |err_c q|} :=
      fun _ hq => ENNReal.ofReal_le_ofReal hq
    have hpos_enn : ENNReal.ofReal (ε / 3) ≠ 0 := (ENNReal.ofReal_pos.mpr hε3).ne'
    have htop_enn : ENNReal.ofReal (ε / 3) ≠ ⊤ := ENNReal.ofReal_ne_top
    calc bootSeqMeasure {q | ε / 3 ≤ |err_c q|}
        ≤ bootSeqMeasure {q | ENNReal.ofReal (ε / 3) ≤ ENNReal.ofReal |err_c q|} :=
          measure_mono hsub
      _ ≤ (ENNReal.ofReal (ε / 3))⁻¹ * ENNReal.ofReal (∫ q, |err_c q| ∂bootSeqMeasure) := by
          rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl hpos_enn) (Or.inl htop_enn),
            ENNReal.div_eq_inv_mul] at hmarkov
          exact hmarkov
      _ = ENNReal.ofReal ((ε / 3)⁻¹ * ∫ q, |err_c q| ∂bootSeqMeasure) := by
          rw [← ENNReal.ofReal_inv_of_pos hε3, ENNReal.ofReal_mul (inv_nonneg.mpr hε3.le)]
      _ ≤ ENNReal.ofReal τ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : (ε / 3)⁻¹ * ∫ q, |err_c q| ∂bootSeqMeasure ≤
              (ε / 3)⁻¹ * (2 * ((ε / 3) * (τ / 2))) :=
            mul_le_mul_of_nonneg_left hEc_le (inv_nonneg.mpr hε3.le)
          have h2 : (ε / 3)⁻¹ * (2 * ((ε / 3) * (τ / 2))) = τ := by
            field_simp [hε3.ne']
          linarith
  have hsub_tot : {q : BootSeqSpace |
      ε ≤ ‖((n : ℝ)⁻¹ * ∑ i : Fin n, a n (q n i)) - μ‖} ⊆
      {q : BootSeqSpace | ε / 3 ≤ ‖err_b n q - 0‖} ∪ {q : BootSeqSpace | ε / 3 ≤ |err_c q|} := by
    intro q hq
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    have hb_lt : |err_b n q| < ε / 3 := by
      have hb1 := hnot.1
      simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs] at hb1
      exact not_le.mp hb1
    have hc_lt : |err_c q| < ε / 3 := not_le.mp hnot.2
    have hdecomp : ((n : ℝ)⁻¹ * ∑ i : Fin n, a n (q n i)) - μ =
        err_b n q + err_c q + (((n : ℝ)⁻¹ * ∑ m : Fin n, a n m) - μ) := by
      dsimp [err_b, err_c]
      simp_rw [habc]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      ring
    simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at hq
    rw [hdecomp] at hq
    have htri : |err_b n q + err_c q + (((n : ℝ)⁻¹ * ∑ m : Fin n, a n m) - μ)| ≤
        |err_b n q| + |err_c q| + |((n : ℝ)⁻¹ * ∑ m : Fin n, a n m) - μ| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    linarith
  calc bootSeqMeasure {q | ε ≤ ‖((n : ℝ)⁻¹ * ∑ i : Fin n, a n (q n i)) - μ‖}
      ≤ bootSeqMeasure {q | ε / 3 ≤ ‖err_b n q - 0‖} +
          bootSeqMeasure {q | ε / 3 ≤ |err_c q|} :=
        (measure_mono hsub_tot).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal τ + ENNReal.ofReal τ := add_le_add hb hc_prob
    _ = ENNReal.ofReal (2 * τ) := by rw [← ENNReal.ofReal_add hτ_pos.le hτ_pos.le]; ring_nf
    _ ≤ ENNReal.ofReal (min η 1).toReal := ENNReal.ofReal_le_ofReal (by dsimp [τ]; linarith)
    _ ≤ η := by
        rw [ENNReal.ofReal_toReal (min_le_right η 1 |>.trans_lt ENNReal.one_lt_top).ne]
        exact min_le_left η 1

private lemma matrix_inv_sub_inv {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℝ}
    (hA : IsUnit A.det) (hB : IsUnit B.det) :
    B⁻¹ - A⁻¹ = -(B⁻¹ * (B - A) * A⁻¹) := by
  have h1 : B⁻¹ * B * A⁻¹ = A⁻¹ := by rw [Matrix.nonsing_inv_mul _ hB, Matrix.one_mul]
  have h2 : B⁻¹ * A * A⁻¹ = B⁻¹ := by
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hA, Matrix.mul_one]
  rw [Matrix.mul_sub, Matrix.sub_mul, h1, h2, neg_sub]

private lemma tendstoInMeasure_scaled_inv_diff {m : ℕ}
    {A : ℕ → Matrix (Fin m) (Fin m) ℝ}
    {B : ℕ → BootSeqSpace → Matrix (Fin m) (Fin m) ℝ}
    {M_lim : Matrix (Fin m) (Fin m) ℝ} {r : ℕ → ℝ}
    (hM_pd : M_lim.PosDef)
    (hA : Tendsto A atTop (𝓝 M_lim))
    (hB : TendstoInMeasure bootSeqMeasure B atTop (fun _ => M_lim))
    (hdiff : TendstoInMeasure bootSeqMeasure
      (fun n q => r n • (B n q - A n)) atTop (fun _ => 0)) :
    TendstoInMeasure bootSeqMeasure
      (fun n q => r n • ((B n q)⁻¹ - (A n)⁻¹)) atTop (fun _ => 0) := by
  have hB_inv : TendstoInMeasure bootSeqMeasure (fun n q => (B n q)⁻¹) atTop
      (fun _ => M_lim⁻¹) :=
    tendstoInMeasure_comp_continuousAt_const (h := Inv.inv)
      (Ch07.continuousAt_inv_of_posDef hM_pd) hB
  have hA_inv : Tendsto (fun n => (A n)⁻¹) atTop (𝓝 M_lim⁻¹) :=
    (Ch07.continuousAt_inv_of_posDef hM_pd).tendsto.comp hA
  have hA_inv_inm : TendstoInMeasure bootSeqMeasure (fun n _ => (A n)⁻¹) atTop
      (fun _ => M_lim⁻¹) := by
    rw [Ch07.tendstoInMeasure_matrix_iff_entry]
    intro a b
    refine tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (ae_of_all _ fun _ => ?_)
    have hev : Continuous (fun M : Matrix (Fin m) (Fin m) ℝ => M a b) :=
      (continuous_apply b).comp (continuous_apply a)
    exact (hev.tendsto M_lim⁻¹).comp hA_inv
  let prod_cand : ℕ → BootSeqSpace → Matrix (Fin m) (Fin m) ℝ :=
    fun n q => -((B n q)⁻¹ * (r n • (B n q - A n)) * (A n)⁻¹)
  have hprod_inm : TendstoInMeasure bootSeqMeasure prod_cand atTop (fun _ => 0) := by
    have hm1 := tendstoInMeasure_matMul_const
      (tendstoInMeasure_matMul_const hB_inv hdiff) hA_inv_inm
    have hneg := tendstoInMeasure_comp_continuousAt_const
      (h := fun U : Matrix (Fin m) (Fin m) ℝ => -U) continuous_neg.continuousAt hm1
    have h0 : -(M_lim⁻¹ * (0 : Matrix (Fin m) (Fin m) ℝ) * M_lim⁻¹) = 0 := by simp
    rw [h0] at hneg
    exact hneg.congr (fun _ => Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)
  have hdetA : Tendsto (fun n => (A n).det) atTop (𝓝 M_lim.det) :=
    (continuous_id.matrix_det.tendsto M_lim).comp hA
  have hevA : ∀ᶠ n in atTop, IsUnit (A n).det := by
    filter_upwards [hdetA.eventually (Ioi_mem_nhds (half_lt_self hM_pd.det_pos))] with n hn
    exact Ne.isUnit (by linarith [hM_pd.det_pos])
  have hdetB : TendstoInMeasure bootSeqMeasure (fun n q => (B n q).det) atTop
      (fun _ => M_lim.det) :=
    tendstoInMeasure_comp_continuousAt_const (h := Matrix.det)
      continuous_id.matrix_det.continuousAt hB
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have h1 := (tendstoInMeasure_iff_norm.mp hprod_inm) ε hε
  have h2 := (tendstoInMeasure_iff_norm.mp hdetB) (M_lim.det / 2) (half_pos hM_pd.det_pos)
  have hsum : Tendsto (fun n =>
      bootSeqMeasure {q | ε ≤ ‖prod_cand n q - 0‖} +
        bootSeqMeasure {q | M_lim.det / 2 ≤ ‖(B n q).det - M_lim.det‖}) atTop (𝓝 0) := by
    simpa using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hevA] with n hA_unit
  have hsub : {q : BootSeqSpace | ε ≤ ‖r n • ((B n q)⁻¹ - (A n)⁻¹) - 0‖} ⊆
      {q | ε ≤ ‖prod_cand n q - 0‖} ∪ {q | M_lim.det / 2 ≤ ‖(B n q).det - M_lim.det‖} := by
    intro q hq
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    have hclose : |(B n q).det - M_lim.det| < M_lim.det / 2 := by
      simpa [Real.norm_eq_abs] using not_le.mp hnot.2
    have hB_unit : IsUnit (B n q).det :=
      Ne.isUnit (by linarith [(abs_lt.mp hclose).1, hM_pd.det_pos])
    have heq_q : r n • ((B n q)⁻¹ - (A n)⁻¹) = prod_cand n q := by
      rw [matrix_inv_sub_inv hA_unit hB_unit]
      dsimp [prod_cand]
      rw [smul_neg, Matrix.mul_smul, Matrix.smul_mul]
    rw [Set.mem_ofPred_eq, heq_q] at hq
    exact hnot.1 hq
  exact (measure_mono hsub).trans (measure_union_le _ _)

private lemma tendstoInMeasure_scaled_mul3_diff {a b c d : ℕ}
    {A : ℕ → Matrix (Fin a) (Fin b) ℝ} {B : ℕ → Matrix (Fin b) (Fin c) ℝ}
    {C : ℕ → Matrix (Fin c) (Fin d) ℝ}
    {As : ℕ → BootSeqSpace → Matrix (Fin a) (Fin b) ℝ}
    {Bs : ℕ → BootSeqSpace → Matrix (Fin b) (Fin c) ℝ}
    {Cs : ℕ → BootSeqSpace → Matrix (Fin c) (Fin d) ℝ}
    {A₀ : Matrix (Fin a) (Fin b) ℝ} {B₀ : Matrix (Fin b) (Fin c) ℝ}
    {C₀ : Matrix (Fin c) (Fin d) ℝ} {r : ℕ → ℝ}
    (hA : Tendsto A atTop (𝓝 A₀)) (hB : Tendsto B atTop (𝓝 B₀)) (_hC : Tendsto C atTop (𝓝 C₀))
    (_hAs : TendstoInMeasure bootSeqMeasure As atTop (fun _ => A₀))
    (hBs : TendstoInMeasure bootSeqMeasure Bs atTop (fun _ => B₀))
    (hCs : TendstoInMeasure bootSeqMeasure Cs atTop (fun _ => C₀))
    (hdA : TendstoInMeasure bootSeqMeasure (fun n q => r n • (As n q - A n)) atTop (fun _ => 0))
    (hdB : TendstoInMeasure bootSeqMeasure (fun n q => r n • (Bs n q - B n)) atTop (fun _ => 0))
    (hdC : TendstoInMeasure bootSeqMeasure (fun n q => r n • (Cs n q - C n)) atTop (fun _ => 0)) :
    TendstoInMeasure bootSeqMeasure
      (fun n q => r n • (As n q * Bs n q * Cs n q - A n * B n * C n)) atTop (fun _ => 0) := by
  have hA_inm : TendstoInMeasure bootSeqMeasure (fun n _ => A n) atTop (fun _ => A₀) := by
    rw [Ch07.tendstoInMeasure_matrix_iff_entry]; intro i j
    have hev : Continuous (fun M : Matrix (Fin a) (Fin b) ℝ => M i j) :=
      (continuous_apply j).comp (continuous_apply i)
    exact tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (ae_of_all _ fun _ => (hev.tendsto A₀).comp hA)
  have hB_inm : TendstoInMeasure bootSeqMeasure (fun n _ => B n) atTop (fun _ => B₀) := by
    rw [Ch07.tendstoInMeasure_matrix_iff_entry]; intro i j
    have hev : Continuous (fun M : Matrix (Fin b) (Fin c) ℝ => M i j) :=
      (continuous_apply j).comp (continuous_apply i)
    exact tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (ae_of_all _ fun _ => (hev.tendsto B₀).comp hB)
  have ht1 : TendstoInMeasure bootSeqMeasure
      (fun n q => (r n • (As n q - A n)) * Bs n q * Cs n q) atTop (fun _ => 0) := by
    have hm := tendstoInMeasure_matMul_const (tendstoInMeasure_matMul_const hdA hBs) hCs
    simpa using hm
  have ht2 : TendstoInMeasure bootSeqMeasure
      (fun n q => A n * (r n • (Bs n q - B n)) * Cs n q) atTop (fun _ => 0) := by
    have hm := tendstoInMeasure_matMul_const (tendstoInMeasure_matMul_const hA_inm hdB) hCs
    simpa using hm
  have ht3 : TendstoInMeasure bootSeqMeasure
      (fun n q => A n * B n * (r n • (Cs n q - C n))) atTop (fun _ => 0) := by
    have hm := tendstoInMeasure_matMul_const (tendstoInMeasure_matMul_const hA_inm hB_inm) hdC
    simpa using hm
  have hadd12 := tendstoInMeasure_comp_continuousAt_const
    (h := fun p : Matrix (Fin a) (Fin d) ℝ × Matrix (Fin a) (Fin d) ℝ => p.1 + p.2)
    (continuous_fst.add continuous_snd).continuousAt (tendstoInMeasure_prodMk_const ht1 ht2)
  rw [add_zero] at hadd12
  have hadd123 := tendstoInMeasure_comp_continuousAt_const
    (h := fun p : Matrix (Fin a) (Fin d) ℝ × Matrix (Fin a) (Fin d) ℝ => p.1 + p.2)
    (continuous_fst.add continuous_snd).continuousAt (tendstoInMeasure_prodMk_const hadd12 ht3)
  rw [add_zero] at hadd123
  refine hadd123.congr (fun n => Eventually.of_forall fun q => ?_)
    (Eventually.of_forall fun _ => rfl)
  dsimp only
  simp only [Matrix.smul_mul, Matrix.mul_smul, ← smul_add]
  congr 1
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  abel

private lemma boot_score_clt {ℓ : ℕ}
    (w : ∀ n : ℕ, Fin n → EuclideanSpace ℝ (Fin ℓ))
    (Ω_mat : Matrix (Fin ℓ) (Fin ℓ) ℝ) (hΩ_pd : Ω_mat.PosDef)
    (hm_bar : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • ∑ m : Fin n, w n m) atTop (𝓝 0))
    (hcov : ∀ a b : Fin ℓ, Tendsto
      (fun n : ℕ => (n : ℝ)⁻¹ * ∑ m : Fin n, w n m a * w n m b) atTop (𝓝 (Ω_mat a b)))
    (hlin_w : ∀ δ : ℝ, 0 < δ → Tendsto
      (fun n : ℕ => (n : ℝ)⁻¹ * ∑ m : Fin n,
        if δ * (n : ℝ) ≤ ‖w n m - ((n : ℝ)⁻¹ • ∑ r : Fin n, w n r)‖ ^ 2
        then ‖w n m - ((n : ℝ)⁻¹ • ∑ r : Fin n, w n r)‖ ^ 2 else 0) atTop (𝓝 0)) :
    let m_bar : ℕ → EuclideanSpace ℝ (Fin ℓ) := fun n => (n : ℝ)⁻¹ • ∑ m : Fin n, w n m
    let S_boot : ℕ → BootSeqSpace → EuclideanSpace ℝ (Fin ℓ) := fun n q =>
      (Real.sqrt (n : ℝ))⁻¹ • ∑ i : Fin n, (w n (q n i) - m_bar n)
    TendstoInDistribution S_boot atTop
      (id : EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin ℓ))
      (fun _ => bootSeqMeasure) (multivariateGaussian 0 Ω_mat) := by
  intro m_bar S_boot
  have hS_meas : ∀ n, Measurable (S_boot n) := fun n =>
    (Measurable.of_discrete (f := fun ι : Fin n → Fin n =>
      (Real.sqrt (n : ℝ))⁻¹ • ∑ i : Fin n, (w n (ι i) - m_bar n))).comp (measurable_pi_apply n)
  have hG_law : HasLaw (id : EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin ℓ))
      (multivariateGaussian 0 Ω_mat) (multivariateGaussian 0 Ω_mat) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  rw [tendstoInDistribution_iff_weakConverges
    (fun n => (hS_meas n).aemeasurable) hG_law.aemeasurable, hG_law.map_eq]
  have : ∀ n, IsProbabilityMeasure (bootSeqMeasure.map (S_boot n)) :=
    fun n => isProbabilityMeasure_map_of_aemeasurable (hS_meas n).aemeasurable
  refine AsymptoticStatistics.ForMathlib.cramerWold_weakConverges_euclidean fun lam => ?_
  have hproj_meas : Measurable (fun v : EuclideanSpace ℝ (Fin ℓ) => ⟪lam, v⟫) :=
    (continuous_const.inner continuous_id).measurable
  have hmap_n : ∀ n, (bootSeqMeasure.map (S_boot n)).map (fun v => ⟪lam, v⟫) =
      bootSeqMeasure.map (fun q => ⟪lam, S_boot n q⟫) :=
    fun n => Measure.map_map hproj_meas (hS_meas n)
  have hmap_lim : (multivariateGaussian 0 Ω_mat).map (fun v => ⟪lam, v⟫) =
      gaussianReal 0 (lam.ofLp ⬝ᵥ Ω_mat *ᵥ lam.ofLp).toNNReal :=
    ProbabilityTheory.multivariateGaussian_map_inner_eq_gaussianReal lam hΩ_pd.posSemidef
  simp_rw [hmap_n, hmap_lim]
  rcases eq_or_ne lam 0 with rfl | hlam_ne
  · have h0_eq : (fun n => bootSeqMeasure.map (fun q => ⟪(0 : EuclideanSpace ℝ (Fin ℓ)), S_boot n q⟫)) =
        fun _ => Measure.dirac 0 := by
      ext n s hs; simp [inner_zero_left]
    have h0_nn : (((0 : EuclideanSpace ℝ (Fin ℓ)).ofLp ⬝ᵥ
        Ω_mat *ᵥ (0 : EuclideanSpace ℝ (Fin ℓ)).ofLp).toNNReal) = 0 := by
      ext; simp
    rw [h0_eq, h0_nn, gaussianReal_zero_var]
    intro f; exact tendsto_const_nhds
  · have hlam_pos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam_ne
    set v_lam : ℝ := lam.ofLp ⬝ᵥ (Ω_mat *ᵥ lam.ofLp)
    have hv_lam_pos : 0 < v_lam := by
      have hne : lam.ofLp ≠ 0 := fun h0 => hlam_ne (by ext a; exact congrFun h0 a)
      simpa [v_lam, star_trivial] using hΩ_pd.dotProduct_mulVec_pos hne
    let ξ : ∀ n : ℕ, Fin n → EuclideanSpace ℝ (Fin ℓ) := fun n m => w n m - m_bar n
    let U : ∀ n : ℕ, Fin n → BootSeqSpace → ℝ :=
      fun n i q => (Real.sqrt (n : ℝ))⁻¹ * ⟪lam, ξ n (q n i)⟫
    have hU_meas : ∀ n i, Measurable (U n i) := fun n i =>
      (Measurable.of_discrete (f := fun ι : Fin n → Fin n =>
        (Real.sqrt (n : ℝ))⁻¹ * ⟪lam, ξ n (ι i)⟫)).comp (measurable_pi_apply n)
    have hU_indep : ∀ n, iIndepFun (U n) bootSeqMeasure :=
      fun n => iIndepFun_bootRow n (fun m => (Real.sqrt (n : ℝ))⁻¹ * ⟪lam, ξ n m⟫)
    have hU_L2 : ∀ n i, MemLp (U n i) 2 bootSeqMeasure :=
      fun n i => memLp_of_bootEval (f := fun ι : Fin n → Fin n =>
        (Real.sqrt (n : ℝ))⁻¹ * ⟪lam, ξ n (ι i)⟫) 2
    have hξ_sum0 : ∀ {n : ℕ}, n ≠ 0 → ∑ m : Fin n, ξ n m = 0 := by
      intro n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      ext a
      have hs1 := euclideanSpace_sum_apply Finset.univ (fun m : Fin n => ξ n m) a
      have hs2 := euclideanSpace_sum_apply Finset.univ (fun m : Fin n => w n m) a
      change (∑ m : Fin n, ξ n m).ofLp a = 0
      rw [hs1]
      simp only [ξ, m_bar, PiLp.sub_apply, PiLp.smul_apply, hs2, smul_eq_mul,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hn_pos.ne']; ring
    have hU_mean : ∀ n i, (∫ q, U n i q ∂bootSeqMeasure) = 0 := by
      intro n i
      by_cases hn : n = 0
      · subst hn; exact Fin.elim0 i
      · dsimp [U]
        rw [integral_const_mul, integral_bootCoord hn i (fun m => ⟪lam, ξ n m⟫),
          ← inner_sum, hξ_sum0 hn, inner_zero_right, mul_zero, mul_zero]
    have hvar_sum_eq : ∀ {n : ℕ}, n ≠ 0 →
        (∑ i : Fin n, Var[U n i; bootSeqMeasure]) =
          ((n : ℝ)⁻¹ * ∑ m : Fin n, ⟪lam, w n m⟫ ^ 2) - ⟪lam, m_bar n⟫ ^ 2 := by
      intro n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have heach : ∀ i : Fin n, Var[U n i; bootSeqMeasure] =
          (n : ℝ)⁻¹ * ((n : ℝ)⁻¹ * ∑ m : Fin n, ⟪lam, ξ n m⟫ ^ 2) := by
        intro i
        rw [variance_eq_integral (hU_L2 n i).aemeasurable, hU_mean n i]
        have hi : (∫ q, (U n i q - 0) ^ 2 ∂bootSeqMeasure) =
            (n : ℝ)⁻¹ * ∑ m : Fin n, ((Real.sqrt (n : ℝ))⁻¹ * ⟪lam, ξ n m⟫) ^ 2 := by
          simpa only [sub_zero] using
            integral_bootCoord hn i (fun m => ((Real.sqrt (n : ℝ))⁻¹ * ⟪lam, ξ n m⟫) ^ 2)
        rw [hi]
        congr 1
        have hsqn : ((Real.sqrt (n : ℝ))⁻¹) ^ 2 = (n : ℝ)⁻¹ := by
          rw [inv_pow, Real.sq_sqrt hn_pos.le]
        calc (∑ m : Fin n, ((Real.sqrt (n : ℝ))⁻¹ * ⟪lam, ξ n m⟫) ^ 2)
            = ((Real.sqrt (n : ℝ))⁻¹) ^ 2 * ∑ m : Fin n, ⟪lam, ξ n m⟫ ^ 2 := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          _ = (n : ℝ)⁻¹ * ∑ m : Fin n, ⟪lam, ξ n m⟫ ^ 2 := by rw [hsqn]
      simp_rw [heach]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_inv_cancel_left₀ hn_pos.ne']
      have hsum_w : (n : ℝ)⁻¹ * ∑ m : Fin n, ⟪lam, w n m⟫ = ⟪lam, m_bar n⟫ := by
        dsimp [m_bar]; rw [inner_smul_right, inner_sum]
      have hexp : (∑ m : Fin n, ⟪lam, ξ n m⟫ ^ 2) =
          (∑ m : Fin n, ⟪lam, w n m⟫ ^ 2) - 2 * ⟪lam, m_bar n⟫ * (∑ m : Fin n, ⟪lam, w n m⟫) +
            (n : ℝ) * ⟪lam, m_bar n⟫ ^ 2 := by
        calc (∑ m : Fin n, ⟪lam, ξ n m⟫ ^ 2)
            = ∑ m : Fin n, (⟪lam, w n m⟫ ^ 2 - 2 * ⟪lam, m_bar n⟫ * ⟪lam, w n m⟫ +
                ⟪lam, m_bar n⟫ ^ 2) := by
              refine Finset.sum_congr rfl fun m _ => ?_
              dsimp [ξ]; rw [inner_sub_right]; ring
          _ = (∑ m : Fin n, ⟪lam, w n m⟫ ^ 2) -
                (∑ m : Fin n, 2 * ⟪lam, m_bar n⟫ * ⟪lam, w n m⟫) +
                ∑ _ : Fin n, ⟪lam, m_bar n⟫ ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
          _ = (∑ m : Fin n, ⟪lam, w n m⟫ ^ 2) -
                2 * ⟪lam, m_bar n⟫ * (∑ m : Fin n, ⟪lam, w n m⟫) +
                (n : ℝ) * ⟪lam, m_bar n⟫ ^ 2 := by
              rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul]
      rw [hexp]
      have hsw : ∑ m : Fin n, ⟪lam, w n m⟫ = (n : ℝ) * ⟪lam, m_bar n⟫ := by
        rw [← hsum_w]; field_simp [hn_pos.ne']
      rw [hsw]
      field_simp [hn_pos.ne']; ring
    have hvar_lim : Tendsto (fun n => ∑ i : Fin n, Var[U n i; bootSeqMeasure]) atTop
        (𝓝 v_lam) := by
      have hquad_lim : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ m : Fin n, ⟪lam, w n m⟫ ^ 2)
          atTop (𝓝 v_lam) := by
        have hrew : ∀ n : ℕ, (n : ℝ)⁻¹ * ∑ m : Fin n, ⟪lam, w n m⟫ ^ 2 =
            ∑ a : Fin ℓ, ∑ b : Fin ℓ,
              lam a * lam b * ((n : ℝ)⁻¹ * ∑ m : Fin n, w n m a * w n m b) := by
          intro n
          have h1 : ∀ m : Fin n, ⟪lam, w n m⟫ ^ 2 =
              ∑ a : Fin ℓ, ∑ b : Fin ℓ, lam a * lam b * (w n m a * w n m b) := by
            intro m
            simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, sq, Finset.sum_mul,
              Finset.mul_sum]
            exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
          simp_rw [h1]
          calc (n : ℝ)⁻¹ * ∑ m : Fin n, ∑ a : Fin ℓ, ∑ b : Fin ℓ,
                lam a * lam b * (w n m a * w n m b)
              = (n : ℝ)⁻¹ * ∑ a : Fin ℓ, ∑ m : Fin n, ∑ b : Fin ℓ,
                  lam a * lam b * (w n m a * w n m b) := by rw [Finset.sum_comm]
            _ = (n : ℝ)⁻¹ * ∑ a : Fin ℓ, ∑ b : Fin ℓ, ∑ m : Fin n,
                  lam a * lam b * (w n m a * w n m b) := by
                congr 1; exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
            _ = ∑ a : Fin ℓ, ∑ b : Fin ℓ,
                  lam a * lam b * ((n : ℝ)⁻¹ * ∑ m : Fin n, w n m a * w n m b) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun b _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
                exact Finset.sum_congr rfl fun m _ => by ring
        have hlim_ab : Tendsto (fun n : ℕ => ∑ a : Fin ℓ, ∑ b : Fin ℓ,
            lam a * lam b * ((n : ℝ)⁻¹ * ∑ m : Fin n, w n m a * w n m b))
            atTop (𝓝 (∑ a : Fin ℓ, ∑ b : Fin ℓ, lam a * lam b * Ω_mat a b)) :=
          tendsto_finsetSum Finset.univ fun a _ =>
            tendsto_finsetSum Finset.univ fun b _ => (hcov a b).const_mul (lam a * lam b)
        have hv_eq : (∑ a : Fin ℓ, ∑ b : Fin ℓ, lam a * lam b * Ω_mat a b) = v_lam := by
          dsimp [v_lam, dotProduct, Matrix.mulVec]
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        rw [hv_eq] at hlim_ab
        exact hlim_ab.congr fun n => (hrew n).symm
      have hm_lim : Tendsto (fun n : ℕ => ⟪lam, m_bar n⟫ ^ 2) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ => ⟪lam, m_bar n⟫) atTop (𝓝 ⟪lam, 0⟫) :=
          ((continuous_const.inner continuous_id).tendsto 0).comp hm_bar
        rw [inner_zero_right] at h1
        simpa using h1.pow 2
      have hdiff_lim : Tendsto (fun n : ℕ =>
          ((n : ℝ)⁻¹ * ∑ m : Fin n, ⟪lam, w n m⟫ ^ 2) - ⟪lam, m_bar n⟫ ^ 2)
          atTop (𝓝 v_lam) := by simpa using hquad_lim.sub hm_lim
      refine hdiff_lim.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn1
      exact (hvar_sum_eq (Nat.pos_iff_ne_zero.mp hn1)).symm
    have hσ_pos : ∀ᶠ n in atTop, 0 < ∑ i : Fin n, Var[U n i; bootSeqMeasure] :=
      hvar_lim.eventually (Ioi_mem_nhds hv_lam_pos)
    have hU_lin : ∀ ε : ℝ, 0 < ε →
        Tendsto (fun n => (∑ j : Fin n, Var[U n j; bootSeqMeasure])⁻¹ *
          ∑ i : Fin n, ∫ q in {q | ε * (∑ j : Fin n, Var[U n j; bootSeqMeasure]) ≤ (U n i q) ^ 2},
            (U n i q) ^ 2 ∂bootSeqMeasure) atTop (𝓝 0) := by
      intro ε hε
      set δ : ℝ := ε * (v_lam / 2) / ‖lam‖ ^ 2
      have hδ_pos : 0 < δ := by positivity
      have hw_maj : Tendsto (fun n : ℕ =>
          (v_lam / 2)⁻¹ * ‖lam‖ ^ 2 * ((n : ℝ)⁻¹ * ∑ m : Fin n,
            if δ * (n : ℝ) ≤ ‖ξ n m‖ ^ 2 then ‖ξ n m‖ ^ 2 else 0)) atTop (𝓝 0) := by
        simpa using (hlin_w δ hδ_pos).const_mul ((v_lam / 2)⁻¹ * ‖lam‖ ^ 2)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hw_maj
        (Eventually.of_forall fun n => mul_nonneg
          (inv_nonneg.mpr (Finset.sum_nonneg fun _ _ => variance_nonneg _ _))
          (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)) ?_
      filter_upwards [eventually_ge_atTop 1,
        hvar_lim.eventually (Ici_mem_nhds (half_lt_self hv_lam_pos))] with n hn1 hv_half
      have hn_ne : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      set s2 : ℝ := ∑ j : Fin n, Var[U n j; bootSeqMeasure]
      have heach_int : ∀ i : Fin n,
          (∫ q in {q | ε * s2 ≤ (U n i q) ^ 2}, (U n i q) ^ 2 ∂bootSeqMeasure) =
            (n : ℝ)⁻¹ * ((n : ℝ)⁻¹ * ∑ m : Fin n,
              if ε * s2 * (n : ℝ) ≤ ⟪lam, ξ n m⟫ ^ 2 then ⟪lam, ξ n m⟫ ^ 2 else 0) := by
        intro i
        have hms : MeasurableSet {q : BootSeqSpace | ε * s2 ≤ (U n i q) ^ 2} :=
          measurableSet_le measurable_const ((hU_meas n i).pow_const 2)
        have hind_eq : {q : BootSeqSpace | ε * s2 ≤ (U n i q) ^ 2}.indicator
            (fun q => (U n i q) ^ 2) =
            fun q => (fun m : Fin n =>
              if ε * s2 ≤ ((Real.sqrt (n : ℝ))⁻¹ * ⟪lam, ξ n m⟫) ^ 2
              then ((Real.sqrt (n : ℝ))⁻¹ * ⟪lam, ξ n m⟫) ^ 2 else 0) (q n i) := by
          ext q
          dsimp only [U]
          by_cases h : ε * s2 ≤ ((Real.sqrt (n : ℝ))⁻¹ * ⟪lam, ξ n (q n i)⟫) ^ 2 <;> simp [h]
        rw [← integral_indicator hms, hind_eq,
          integral_bootCoord hn_ne i (fun m : Fin n =>
            if ε * s2 ≤ ((Real.sqrt (n : ℝ))⁻¹ * ⟪lam, ξ n m⟫) ^ 2
            then ((Real.sqrt (n : ℝ))⁻¹ * ⟪lam, ξ n m⟫) ^ 2 else 0)]
        have hsqn : ((Real.sqrt (n : ℝ))⁻¹) ^ 2 = (n : ℝ)⁻¹ := by
          rw [inv_pow, Real.sq_sqrt hn_pos.le]
        have hsum_step : (∑ m : Fin n,
            if ε * s2 ≤ ((Real.sqrt (n : ℝ))⁻¹ * ⟪lam, ξ n m⟫) ^ 2
            then ((Real.sqrt (n : ℝ))⁻¹ * ⟪lam, ξ n m⟫) ^ 2 else 0) =
            ∑ m : Fin n, (n : ℝ)⁻¹ *
              (if ε * s2 * (n : ℝ) ≤ ⟪lam, ξ n m⟫ ^ 2 then ⟪lam, ξ n m⟫ ^ 2 else 0) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          have hval_sq : ((Real.sqrt (n : ℝ))⁻¹ * ⟪lam, ξ n m⟫) ^ 2 =
              (n : ℝ)⁻¹ * ⟪lam, ξ n m⟫ ^ 2 := by
            calc ((Real.sqrt (n : ℝ))⁻¹ * ⟪lam, ξ n m⟫) ^ 2
                = ((Real.sqrt (n : ℝ))⁻¹) ^ 2 * ⟪lam, ξ n m⟫ ^ 2 := by ring
              _ = (n : ℝ)⁻¹ * ⟪lam, ξ n m⟫ ^ 2 := by rw [hsqn]
          have hcond_iff : ε * s2 ≤ ((Real.sqrt (n : ℝ))⁻¹ * ⟪lam, ξ n m⟫) ^ 2 ↔
              ε * s2 * (n : ℝ) ≤ ⟪lam, ξ n m⟫ ^ 2 := by
            rw [hval_sq, ← div_eq_inv_mul, le_div_iff₀ hn_pos]
          by_cases hc : ε * s2 * (n : ℝ) ≤ ⟪lam, ξ n m⟫ ^ 2
          · have hc' := hcond_iff.mpr hc
            simp only [hc', ↓reduceIte]
            simp only [hc, ↓reduceIte, hval_sq]
          · have hc' : ¬ (ε * s2 ≤ ((Real.sqrt (n : ℝ))⁻¹ * ⟪lam, ξ n m⟫) ^ 2) :=
              fun h => hc (hcond_iff.mp h)
            simp [hc, hc']
        rw [hsum_step, ← Finset.mul_sum]
      simp_rw [heach_int]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_inv_cancel_left₀ hn_pos.ne']
      have hs2_inv_le : s2⁻¹ ≤ (v_lam / 2)⁻¹ :=
        inv_anti₀ (half_pos hv_lam_pos) hv_half
      have hterm_le : ∀ m : Fin n,
          (if ε * s2 * (n : ℝ) ≤ ⟪lam, ξ n m⟫ ^ 2 then ⟪lam, ξ n m⟫ ^ 2 else 0) ≤
            ‖lam‖ ^ 2 * (if δ * (n : ℝ) ≤ ‖ξ n m‖ ^ 2 then ‖ξ n m‖ ^ 2 else 0) := by
        intro m
        have hcs : ⟪lam, ξ n m⟫ ^ 2 ≤ ‖lam‖ ^ 2 * ‖ξ n m‖ ^ 2 := by
          have h1 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm lam (ξ n m)) 2
          rw [sq_abs] at h1
          linarith [show (‖lam‖ * ‖ξ n m‖) ^ 2 = ‖lam‖ ^ 2 * ‖ξ n m‖ ^ 2 by ring]
        by_cases hc : ε * s2 * (n : ℝ) ≤ ⟪lam, ξ n m⟫ ^ 2
        · have hd : δ * (n : ℝ) ≤ ‖ξ n m‖ ^ 2 := by
            have h1 : ε * (v_lam / 2) * (n : ℝ) ≤ ‖lam‖ ^ 2 * ‖ξ n m‖ ^ 2 := by
              have hm1 : ε * (v_lam / 2) * (n : ℝ) ≤ ε * s2 * (n : ℝ) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hv_half hε.le) hn_pos.le
              exact hm1.trans (hc.trans hcs)
            dsimp [δ]
            rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hlam_pos)]
            linarith
          simp only [hc, hd, ↓reduceIte]; exact hcs
        · simp only [hc, ↓reduceIte]
          split_ifs <;> positivity
      calc s2⁻¹ * ((n : ℝ)⁻¹ * ∑ m : Fin n,
            if ε * s2 * (n : ℝ) ≤ ⟪lam, ξ n m⟫ ^ 2 then ⟪lam, ξ n m⟫ ^ 2 else 0)
          ≤ (v_lam / 2)⁻¹ * ((n : ℝ)⁻¹ * ∑ m : Fin n,
              ‖lam‖ ^ 2 * (if δ * (n : ℝ) ≤ ‖ξ n m‖ ^ 2 then ‖ξ n m‖ ^ 2 else 0)) :=
            mul_le_mul hs2_inv_le
              (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => hterm_le m)
                (inv_nonneg.mpr hn_pos.le))
              (mul_nonneg (inv_nonneg.mpr hn_pos.le)
                (Finset.sum_nonneg fun m _ => by split_ifs <;> positivity))
              (inv_nonneg.mpr (half_pos hv_lam_pos).le)
        _ = (v_lam / 2)⁻¹ * ‖lam‖ ^ 2 * ((n : ℝ)⁻¹ * ∑ m : Fin n,
              if δ * (n : ℝ) ≤ ‖ξ n m‖ ^ 2 then ‖ξ n m‖ ^ 2 else 0) := by
            rw [← Finset.mul_sum]; ring
    have hZ0 : HasLaw (id : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1) :=
      ⟨aemeasurable_id, Measure.map_id⟩
    have hclt_u := Hansen_PSE.Ch09.theorem_9_1_eventually hU_meas hU_indep hU_L2 hU_mean
      hσ_pos hU_lin hZ0
    let scale_n : ℕ → BootSeqSpace → ℝ :=
      fun n _ => Real.sqrt (∑ j : Fin n, Var[U n j; bootSeqMeasure])
    have hscale_inm : TendstoInMeasure bootSeqMeasure scale_n atTop
        (fun _ => Real.sqrt v_lam) :=
      tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
        (ae_of_all _ fun _ => (Real.continuous_sqrt.tendsto v_lam).comp hvar_lim)
    have hmul_clt := hclt_u.continuous_comp_prodMk_of_tendstoInMeasure_const
      (g := fun p : ℝ × ℝ => p.2 * p.1) (continuous_snd.mul continuous_fst)
      hscale_inm (fun _ => aemeasurable_const)
    let R_u : ℕ → BootSeqSpace → ℝ := fun n q =>
      ⟪lam, S_boot n q⟫ -
        scale_n n q * ((Real.sqrt (∑ j : Fin n, Var[U n j; bootSeqMeasure]))⁻¹ *
          ∑ i : Fin n, U n i q)
    have hRu_inm : TendstoInMeasure bootSeqMeasure R_u atTop (fun _ => 0) := by
      refine tendstoInMeasure_of_tendsto_ae
        (fun n => ((hproj_meas.comp (hS_meas n)).sub
          (measurable_const.mul (measurable_const.mul
            (Finset.measurable_sum Finset.univ fun i _ => hU_meas n i)))).aestronglyMeasurable)
        (ae_of_all _ fun q => ?_)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hσ_pos] with n hs_pos
      have hs_sqrt : Real.sqrt (∑ j : Fin n, Var[U n j; bootSeqMeasure]) ≠ 0 :=
        (Real.sqrt_pos.mpr hs_pos).ne'
      dsimp [R_u, scale_n, U, S_boot, ξ]
      rw [← mul_assoc, mul_inv_cancel₀ hs_sqrt, one_mul, inner_smul_right, inner_sum,
        Finset.mul_sum]
      exact (sub_self _).symm
    have hRu_aem : ∀ n, AEMeasurable (R_u n) bootSeqMeasure := fun n =>
      ((hproj_meas.comp (hS_meas n)).aemeasurable).sub (hmul_clt.forall_aemeasurable n)
    have htot_clt := hmul_clt.add_of_tendstoInMeasure_const hRu_inm hRu_aem
    have hlhs_eq : (fun n => (fun q => scale_n n q *
        ((Real.sqrt (∑ j : Fin n, Var[U n j; bootSeqMeasure]))⁻¹ * ∑ i : Fin n, U n i q)) + R_u n) =
        fun n q => ⟪lam, S_boot n q⟫ := by
      ext n q; dsimp [R_u]; ring
    rw [hlhs_eq] at htot_clt
    have hlim_law : (gaussianReal 0 1).map (fun x : ℝ => Real.sqrt v_lam * id x + 0) =
        gaussianReal 0 v_lam.toNNReal := by
      have heq_fn : (fun x : ℝ => Real.sqrt v_lam * id x + 0) = fun x => Real.sqrt v_lam * x := by
        ext x; simp
      rw [heq_fn, gaussianReal_map_const_mul]
      simp only [mul_zero, mul_one]
      congr 1
      ext; change (Real.sqrt v_lam) ^ 2 = max v_lam 0
      rw [Real.sq_sqrt hv_lam_pos.le, max_eq_left hv_lam_pos.le]
    have hw := (tendstoInDistribution_iff_weakConverges
      (fun n => htot_clt.forall_aemeasurable n) htot_clt.aemeasurable_limit).mp htot_clt
    rwa [hlim_law] at hw

/-! ### Entrywise AEMeasurable Helpers for Bootstrap Estimators on `(Ω, P)` -/

private lemma aemeasurable_sampleCrossMatBoot_entry {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m p : ℕ} {U : ℕ → Ω → EuclideanSpace ℝ (Fin m)} {V : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hU : ∀ i, AEMeasurable (U i) P) (hV : ∀ i, AEMeasurable (V i) P)
    (n : ℕ) (ι : Fin n → Fin n) (a : Fin m) (b : Fin p) :
    AEMeasurable (fun ω => sampleCrossMatBoot U V n ω ι a b) P := by
  simp only [sampleCrossMatBoot, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul]
  exact (Finset.aemeasurable_fun_sum Finset.univ fun i _ =>
    ((PiLp.continuous_apply 2 _ a).measurable.comp_aemeasurable (hU (ι i).1)).mul
      ((PiLp.continuous_apply 2 _ b).measurable.comp_aemeasurable (hV (ι i).1))).const_mul _


private lemma aemeasurable_twoSLSEstimatorBoot {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k ℓ : ℕ} {Y₁ : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)}
    (hY : ∀ i, AEMeasurable (Y₁ i) P) (hX : ∀ i, AEMeasurable (X i) P)
    (hZ : ∀ i, AEMeasurable (Z i) P) (n : ℕ) (ι : Fin n → Fin n) :
    AEMeasurable (fun ω => twoSLSEstimatorBoot Y₁ X Z n ω ι) P := by
  have hZZ : ∀ r s, AEMeasurable (fun ω => sampleCrossMatBoot Z Z n ω ι r s) P :=
    fun r s => aemeasurable_sampleCrossMatBoot_entry hZ hZ n ι r s
  have hXZ : ∀ r s, AEMeasurable (fun ω => sampleCrossMatBoot X Z n ω ι r s) P :=
    fun r s => aemeasurable_sampleCrossMatBoot_entry hX hZ n ι r s
  have hZX : ∀ r s, AEMeasurable (fun ω => sampleCrossMatBoot Z X n ω ι r s) P :=
    fun r s => aemeasurable_sampleCrossMatBoot_entry hZ hX n ι r s
  have hZZinv : ∀ r s, AEMeasurable (fun ω => (sampleCrossMatBoot Z Z n ω ι)⁻¹ r s) P :=
    fun r s => aemeasurable_matrix_inv_entry hZZ r s
  have hbread : ∀ r s, AEMeasurable (fun ω =>
      (sampleCrossMatBoot X Z n ω ι * (sampleCrossMatBoot Z Z n ω ι)⁻¹ *
        sampleCrossMatBoot Z X n ω ι) r s) P := by
    intro r s
    simp only [Matrix.mul_apply]
    exact Finset.aemeasurable_fun_sum Finset.univ fun c _ =>
      (Finset.aemeasurable_fun_sum Finset.univ fun d _ => (hXZ r d).mul (hZZinv d c)).mul (hZX c s)
  have hbreadinv : ∀ r s, AEMeasurable (fun ω =>
      (sampleCrossMatBoot X Z n ω ι * (sampleCrossMatBoot Z Z n ω ι)⁻¹ *
        sampleCrossMatBoot Z X n ω ι)⁻¹ r s) P :=
    fun r s => aemeasurable_matrix_inv_entry hbread r s
  have hG : ∀ a b, AEMeasurable (fun ω =>
      ((sampleCrossMatBoot X Z n ω ι * (sampleCrossMatBoot Z Z n ω ι)⁻¹ *
        sampleCrossMatBoot Z X n ω ι)⁻¹ * sampleCrossMatBoot X Z n ω ι *
        (sampleCrossMatBoot Z Z n ω ι)⁻¹) a b) P := by
    intro a b
    simp only [Matrix.mul_apply]
    exact Finset.aemeasurable_fun_sum Finset.univ fun c _ =>
      (Finset.aemeasurable_fun_sum Finset.univ fun d _ => (hbreadinv a d).mul (hXZ d c)).mul
        (hZZinv c b)
  have hZY : AEMeasurable (fun ω => sampleCrossBoot Z Y₁ n ω ι) P :=
    (Finset.aemeasurable_fun_sum Finset.univ fun i _ =>
      (hY (ι i).1).smul (hZ (ι i).1)).const_smul (n : ℝ)⁻¹
  refine (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable (AEMeasurable.of_eval fun a => ?_)
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.aemeasurable_fun_sum Finset.univ fun b _ =>
    (hG a b).mul ((PiLp.continuous_apply 2 _ b).measurable.comp_aemeasurable hZY)

private lemma aemeasurable_varHat2SLSBoot_entry {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k ℓ : ℕ} {Y₁ : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)}
    (hY : ∀ i, AEMeasurable (Y₁ i) P) (hX : ∀ i, AEMeasurable (X i) P)
    (hZ : ∀ i, AEMeasurable (Z i) P) (n : ℕ) (ι : Fin n → Fin n) (r s : Fin k) :
    AEMeasurable (fun ω => varHat2SLSBoot Y₁ X Z n ω ι r s) P := by
  have hβb := aemeasurable_twoSLSEstimatorBoot hY hX hZ n ι
  have hres : ∀ i : Fin n, AEMeasurable (fun ω => twoSLSResidualBoot Y₁ X Z n ω ι i) P := by
    intro i
    exact (hY (ι i).1).sub (continuous_inner.measurable.comp_aemeasurable ((hX (ι i).1).prodMk hβb))
  have hΩb : ∀ a b : Fin ℓ, AEMeasurable (fun ω => omegaHat2SLSBoot Y₁ X Z n ω ι a b) P := by
    intro a b
    simp only [omegaHat2SLSBoot, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul]
    exact (Finset.aemeasurable_fun_sum Finset.univ fun i _ =>
      ((hres i).pow_const 2).mul
        (((PiLp.continuous_apply 2 _ a).measurable.comp_aemeasurable (hZ (ι i).1)).mul
          ((PiLp.continuous_apply 2 _ b).measurable.comp_aemeasurable (hZ (ι i).1)))).const_mul _
  have hZZ : ∀ a b, AEMeasurable (fun ω => sampleCrossMatBoot Z Z n ω ι a b) P :=
    fun a b => aemeasurable_sampleCrossMatBoot_entry hZ hZ n ι a b
  have hXZ : ∀ a b, AEMeasurable (fun ω => sampleCrossMatBoot X Z n ω ι a b) P :=
    fun a b => aemeasurable_sampleCrossMatBoot_entry hX hZ n ι a b
  have hZX : ∀ a b, AEMeasurable (fun ω => sampleCrossMatBoot Z X n ω ι a b) P :=
    fun a b => aemeasurable_sampleCrossMatBoot_entry hZ hX n ι a b
  have hZZinv : ∀ a b, AEMeasurable (fun ω => (sampleCrossMatBoot Z Z n ω ι)⁻¹ a b) P :=
    fun a b => aemeasurable_matrix_inv_entry hZZ a b
  have hbread : ∀ a b, AEMeasurable (fun ω =>
      (sampleCrossMatBoot X Z n ω ι * (sampleCrossMatBoot Z Z n ω ι)⁻¹ *
        sampleCrossMatBoot Z X n ω ι) a b) P := by
    intro a b; simp only [Matrix.mul_apply]
    exact Finset.aemeasurable_fun_sum Finset.univ fun c _ =>
      (Finset.aemeasurable_fun_sum Finset.univ fun d _ => (hXZ a d).mul (hZZinv d c)).mul (hZX c b)
  have hM : ∀ a b, AEMeasurable (fun ω =>
      (sampleCrossMatBoot X Z n ω ι * (sampleCrossMatBoot Z Z n ω ι)⁻¹ *
        sampleCrossMatBoot Z X n ω ι)⁻¹ a b) P :=
    fun a b => aemeasurable_matrix_inv_entry hbread a b
  have h1 : ∀ a b, AEMeasurable (fun ω =>
      (sampleCrossMatBoot X Z n ω ι * (sampleCrossMatBoot Z Z n ω ι)⁻¹) a b) P := by
    intro a b; simp only [Matrix.mul_apply]
    exact Finset.aemeasurable_fun_sum Finset.univ fun c _ => (hXZ a c).mul (hZZinv c b)
  have h2 : ∀ a b, AEMeasurable (fun ω =>
      (sampleCrossMatBoot X Z n ω ι * (sampleCrossMatBoot Z Z n ω ι)⁻¹ *
        omegaHat2SLSBoot Y₁ X Z n ω ι) a b) P := by
    intro a b; simp only [Matrix.mul_apply]
    exact Finset.aemeasurable_fun_sum Finset.univ fun c _ => (h1 a c).mul (hΩb c b)
  have h3 : ∀ a b, AEMeasurable (fun ω =>
      (sampleCrossMatBoot X Z n ω ι * (sampleCrossMatBoot Z Z n ω ι)⁻¹ *
        omegaHat2SLSBoot Y₁ X Z n ω ι * (sampleCrossMatBoot Z Z n ω ι)⁻¹) a b) P := by
    intro a b; simp only [Matrix.mul_apply]
    exact Finset.aemeasurable_fun_sum Finset.univ fun c _ => (h2 a c).mul (hZZinv c b)
  have h4 : ∀ a b, AEMeasurable (fun ω =>
      (sampleCrossMatBoot X Z n ω ι * (sampleCrossMatBoot Z Z n ω ι)⁻¹ *
        omegaHat2SLSBoot Y₁ X Z n ω ι * (sampleCrossMatBoot Z Z n ω ι)⁻¹ *
        sampleCrossMatBoot Z X n ω ι) a b) P := by
    intro a b; simp only [Matrix.mul_apply]
    exact Finset.aemeasurable_fun_sum Finset.univ fun c _ => (h3 a c).mul (hZX c b)
  have h5 : ∀ a b, AEMeasurable (fun ω =>
      ((sampleCrossMatBoot X Z n ω ι * (sampleCrossMatBoot Z Z n ω ι)⁻¹ *
        sampleCrossMatBoot Z X n ω ι)⁻¹ *
        (sampleCrossMatBoot X Z n ω ι * (sampleCrossMatBoot Z Z n ω ι)⁻¹ *
          omegaHat2SLSBoot Y₁ X Z n ω ι * (sampleCrossMatBoot Z Z n ω ι)⁻¹ *
          sampleCrossMatBoot Z X n ω ι)) a b) P := by
    intro a b; simp only [Matrix.mul_apply]
    exact Finset.aemeasurable_fun_sum Finset.univ fun c _ => (hM a c).mul (h4 c b)
  simp only [varHat2SLSBoot, Matrix.mul_apply]
  exact Finset.aemeasurable_fun_sum Finset.univ fun c _ => (h5 r c).mul (hM c s)

/-! ### Modular Pathwise SLLN & Bootstrap CLT Lemmas for Theorem 12.8 -/

private structure SllnBundle12_2 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {k ℓ : ℕ} (Y₁ : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)) (β : EuclideanSpace ℝ (Fin k)) (ω : Ω) : Prop where
  qzz : ∀ a b : Fin ℓ,
    Tendsto (fun n : ℕ => sampleCrossMat Z Z n ω a b)
      atTop (𝓝 (popCrossMat P (Z 0) (Z 0) a b)) ∧
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧ ∀ M : ℕ,
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        if (M : ℝ) < |Z i ω a * Z i ω b| then |Z i ω a * Z i ω b| else 0)
        atTop (𝓝 (r M))
  qxz : ∀ a : Fin k, ∀ b : Fin ℓ,
    Tendsto (fun n : ℕ => sampleCrossMat X Z n ω a b)
      atTop (𝓝 (popCrossMat P (X 0) (Z 0) a b)) ∧
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧ ∀ M : ℕ,
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        if (M : ℝ) < |X i ω a * Z i ω b| then |X i ω a * Z i ω b| else 0)
        atTop (𝓝 (r M))
  qzy : ∀ a : Fin ℓ,
    Tendsto (fun n : ℕ => (Ch07.sampleCross Z Y₁ n ω) a)
      atTop (𝓝 ((Ch07.popCross P (Z 0) (Y₁ 0)) a)) ∧
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧ ∀ M : ℕ,
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        if (M : ℝ) < |Y₁ i ω * Z i ω a| then |Y₁ i ω * Z i ω a| else 0)
        atTop (𝓝 (r M))
  qze : ∀ a : Fin ℓ,
    Tendsto (fun n : ℕ => (Ch07.sampleCross Z (structError Y₁ X β) n ω) a) atTop (𝓝 0)
  omega : ∀ a b : Fin ℓ,
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
      Z i ω a * Z i ω b * (structError Y₁ X β i ω) ^ 2)
      atTop (𝓝 (scoreCov2SLS P (Y₁ 0) (X 0) (Z 0) β a b)) ∧
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧ ∀ M : ℕ,
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        if (M : ℝ) < |Z i ω a * Z i ω b * (structError Y₁ X β i ω) ^ 2|
        then |Z i ω a * Z i ω b * (structError Y₁ X β i ω) ^ 2| else 0)
        atTop (𝓝 (r M))
  z2xe :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
      ‖Z i ω‖ ^ 2 * ‖X i ω‖ * |structError Y₁ X β i ω|)
      atTop (𝓝 (∫ ω', ‖Z 0 ω'‖ ^ 2 * ‖X 0 ω'‖ * |structError Y₁ X β 0 ω'| ∂P)) ∧
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧ ∀ M : ℕ,
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        if (M : ℝ) < |(‖Z i ω‖ ^ 2 * ‖X i ω‖ * |structError Y₁ X β i ω|)|
        then |(‖Z i ω‖ ^ 2 * ‖X i ω‖ * |structError Y₁ X β i ω|)| else 0)
        atTop (𝓝 (r M))
  z2x2 :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ‖Z i ω‖ ^ 2 * ‖X i ω‖ ^ 2)
      atTop (𝓝 (∫ ω', ‖Z 0 ω'‖ ^ 2 * ‖X 0 ω'‖ ^ 2 ∂P)) ∧
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧ ∀ M : ℕ,
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        if (M : ℝ) < |‖Z i ω‖ ^ 2 * ‖X i ω‖ ^ 2|
        then |‖Z i ω‖ ^ 2 * ‖X i ω‖ ^ 2| else 0)
        atTop (𝓝 (r M))
  scSq :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
      ‖structError Y₁ X β i ω • Z i ω‖ ^ 2)
      atTop (𝓝 (∫ ω', ‖structError Y₁ X β 0 ω' • Z 0 ω'‖ ^ 2 ∂P)) ∧
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧ ∀ M : ℕ,
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        if (M : ℝ) < |‖structError Y₁ X β i ω • Z i ω‖ ^ 2|
        then |‖structError Y₁ X β i ω • Z i ω‖ ^ 2| else 0)
        atTop (𝓝 (r M))
  z4 :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ‖Z i ω‖ ^ 4)
      atTop (𝓝 (∫ ω', ‖Z 0 ω'‖ ^ 4 ∂P))

private lemma ae_sllnBundle_of_assumption12_2 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {k ℓ : ℕ} {Y₁ : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)} {β : EuclideanSpace ℝ (Fin k)}
    (h : Assumption12_2 P Y₁ X Z β) :
    ∀ᵐ ω ∂P, SllnBundle12_2 P Y₁ X Z β ω := by
  obtain ⟨he4, hscore_L2, hentry, hZ2Xe_int, hZ2X2_int⟩ := moments_of_assumption12_2 h
  have hZ2 : MemLp (Z 0) 2 P := h.memLp_Z.mono_exponent (by norm_num)
  have hX2 : MemLp (X 0) 2 P := h.memLp_X.mono_exponent (by norm_num)
  have hY2 : MemLp (Y₁ 0) 2 P := h.memLp_Y₁.mono_exponent (by norm_num)
  have he2 : MemLp (structError Y₁ X β 0) 2 P := he4.mono_exponent (by norm_num)
  have hZ4_int : Integrable (fun ω => ‖Z 0 ω‖ ^ 4) P := integrable_norm_pow_four h.memLp_Z
  have hscore_sq_int : Integrable (fun ω => ‖structError Y₁ X β 0 ω • Z 0 ω‖ ^ 2) P :=
    hscore_L2.integrable_norm_pow'
  have hslln_ZZ : ∀ p : Fin ℓ × Fin ℓ, ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ => sampleCrossMat Z Z n ω p.1 p.2)
        atTop (𝓝 (popCrossMat P (Z 0) (Z 0) p.1 p.2)) ∧
      ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧ ∀ M : ℕ,
        Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          if (M : ℝ) < |Z i ω p.1 * Z i ω p.2| then |Z i ω p.1 * Z i ω p.2| else 0)
          atTop (𝓝 (r M)) := by
    intro ⟨a, b⟩
    have hm : Measurable (fun t : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin ℓ) =>
        t.2.2 a * t.2.2 b) :=
      (((PiLp.continuous_apply 2 _ a).comp (continuous_snd.comp continuous_snd)).mul
        ((PiLp.continuous_apply 2 _ b).comp (continuous_snd.comp continuous_snd))).measurable
    have hint : Integrable (fun ω => Z 0 ω a * Z 0 ω b) P :=
      (hZ2.eval_piLp a).integrable_mul (hZ2.eval_piLp b)
    obtain ⟨hdct, hae⟩ := slln_with_tails (g := fun t => t.2.2 a * t.2.2 b) h.indep h.ident hm hint
    filter_upwards [hae] with ω ⟨h1, h2⟩
    exact ⟨h1.congr fun n => by simp [sampleCrossMat, Matrix.sum_apply], _, hdct, h2⟩
  have hslln_XZ : ∀ p : Fin k × Fin ℓ, ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ => sampleCrossMat X Z n ω p.1 p.2)
        atTop (𝓝 (popCrossMat P (X 0) (Z 0) p.1 p.2)) ∧
      ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧ ∀ M : ℕ,
        Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          if (M : ℝ) < |X i ω p.1 * Z i ω p.2| then |X i ω p.1 * Z i ω p.2| else 0)
          atTop (𝓝 (r M)) := by
    intro ⟨a, b⟩
    have hm : Measurable (fun t : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin ℓ) =>
        t.2.1 a * t.2.2 b) :=
      (((PiLp.continuous_apply 2 _ a).comp (continuous_fst.comp continuous_snd)).mul
        ((PiLp.continuous_apply 2 _ b).comp (continuous_snd.comp continuous_snd))).measurable
    have hint : Integrable (fun ω => X 0 ω a * Z 0 ω b) P :=
      (hX2.eval_piLp a).integrable_mul (hZ2.eval_piLp b)
    obtain ⟨hdct, hae⟩ := slln_with_tails (g := fun t => t.2.1 a * t.2.2 b) h.indep h.ident hm hint
    filter_upwards [hae] with ω ⟨h1, h2⟩
    exact ⟨h1.congr fun n => by simp [sampleCrossMat, Matrix.sum_apply], _, hdct, h2⟩
  have hslln_ZY : ∀ a : Fin ℓ, ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ => (Ch07.sampleCross Z Y₁ n ω) a)
        atTop (𝓝 ((Ch07.popCross P (Z 0) (Y₁ 0)) a)) ∧
      ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧ ∀ M : ℕ,
        Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          if (M : ℝ) < |Y₁ i ω * Z i ω a| then |Y₁ i ω * Z i ω a| else 0)
          atTop (𝓝 (r M)) := by
    intro a
    have hc : Continuous (fun t : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin ℓ) =>
        t.1 * t.2.2 a) :=
      continuous_fst.mul
        ((PiLp.continuous_apply 2 _ a).comp (continuous_snd.comp continuous_snd))
    have hm : Measurable (fun t : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin ℓ) =>
        t.1 * t.2.2 a) := hc.measurable
    have hint : Integrable (fun ω => Y₁ 0 ω * Z 0 ω a) P :=
      hY2.integrable_mul (hZ2.eval_piLp a)
    obtain ⟨hdct, hae⟩ := slln_with_tails (g := fun t => t.1 * t.2.2 a) h.indep h.ident hm hint
    have hmean_eq : (∫ ω, Y₁ 0 ω * Z 0 ω a ∂P) = (Ch07.popCross P (Z 0) (Y₁ 0)) a := by
      have hp : (Ch07.popCross P (Z 0) (Y₁ 0)) a = ∫ ω, Z 0 ω a * Y₁ 0 ω ∂P := rfl
      rw [hp]; exact integral_congr_ae (ae_of_all P fun _ => mul_comm _ _)
    filter_upwards [hae] with ω ⟨h1, h2⟩
    rw [hmean_eq] at h1
    refine ⟨h1.congr fun n => ?_, _, hdct, h2⟩
    have hsc := euclideanSpace_sum_apply (Finset.range n) (fun i => Y₁ i ω • Z i ω) a
    simp only [Ch07.sampleCross, PiLp.smul_apply, hsc, smul_eq_mul]
  have hslln_Ze : ∀ a : Fin ℓ, ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ => (Ch07.sampleCross Z (structError Y₁ X β) n ω) a) atTop (𝓝 0) := by
    intro a
    have hc : Continuous (fun t : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin ℓ) =>
        t.2.2 a * (t.1 - ⟪t.2.1, β⟫)) :=
      ((PiLp.continuous_apply 2 _ a).comp (continuous_snd.comp continuous_snd)).mul
        (continuous_fst.sub ((continuous_inner_const β).comp (continuous_fst.comp continuous_snd)))
    have hm : Measurable (fun t : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin ℓ) =>
        t.2.2 a * (t.1 - ⟪t.2.1, β⟫)) := hc.measurable
    have hint : Integrable (fun ω => Z 0 ω a * structError Y₁ X β 0 ω) P :=
      (hZ2.eval_piLp a).integrable_mul he2
    have hae := slln_from_iid_triple (g := fun t => t.2.2 a * (t.1 - ⟪t.2.1, β⟫))
      h.indep h.ident hm hint
    have h0 : (∫ ω, Z 0 ω a * (Y₁ 0 ω - ⟪X 0 ω, β⟫) ∂P) = 0 := h.exog a
    filter_upwards [hae] with ω hω
    rw [h0] at hω
    refine hω.congr fun n => ?_
    have hsc := euclideanSpace_sum_apply (Finset.range n)
      (fun i => structError Y₁ X β i ω • Z i ω) a
    dsimp only [Ch07.sampleCross]
    rw [PiLp.smul_apply, hsc]
    simp only [structError, PiLp.smul_apply, smul_eq_mul]
    congr 1; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hslln_Ω : ∀ p : Fin ℓ × Fin ℓ, ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        Z i ω p.1 * Z i ω p.2 * (structError Y₁ X β i ω) ^ 2)
        atTop (𝓝 (scoreCov2SLS P (Y₁ 0) (X 0) (Z 0) β p.1 p.2)) ∧
      ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧ ∀ M : ℕ,
        Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          if (M : ℝ) < |Z i ω p.1 * Z i ω p.2 * (structError Y₁ X β i ω) ^ 2|
          then |Z i ω p.1 * Z i ω p.2 * (structError Y₁ X β i ω) ^ 2| else 0)
          atTop (𝓝 (r M)) := by
    intro ⟨a, b⟩
    have hm : Measurable (fun t : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin ℓ) =>
        t.2.2 a * t.2.2 b * (t.1 - ⟪t.2.1, β⟫) ^ 2) :=
      ((((PiLp.continuous_apply 2 _ a).comp (continuous_snd.comp continuous_snd)).mul
        ((PiLp.continuous_apply 2 _ b).comp (continuous_snd.comp continuous_snd))).mul
        ((continuous_fst.sub ((continuous_inner_const β).comp (continuous_fst.comp continuous_snd))).pow 2)).measurable
    obtain ⟨hdct, hae⟩ := slln_with_tails
      (g := fun t => t.2.2 a * t.2.2 b * (t.1 - ⟪t.2.1, β⟫) ^ 2) h.indep h.ident hm (hentry a b)
    filter_upwards [hae] with ω ⟨h1, h2⟩
    exact ⟨h1, _, hdct, h2⟩
  have hslln_Z2Xe : ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        ‖Z i ω‖ ^ 2 * ‖X i ω‖ * |structError Y₁ X β i ω|)
        atTop (𝓝 (∫ ω', ‖Z 0 ω'‖ ^ 2 * ‖X 0 ω'‖ * |structError Y₁ X β 0 ω'| ∂P)) ∧
      ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧ ∀ M : ℕ,
        Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          if (M : ℝ) < |(‖Z i ω‖ ^ 2 * ‖X i ω‖ * |structError Y₁ X β i ω|)|
          then |(‖Z i ω‖ ^ 2 * ‖X i ω‖ * |structError Y₁ X β i ω|)| else 0)
          atTop (𝓝 (r M)) := by
    have hm : Measurable (fun t : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin ℓ) =>
        ‖t.2.2‖ ^ 2 * ‖t.2.1‖ * |t.1 - ⟪t.2.1, β⟫|) :=
      ((((continuous_snd.comp continuous_snd).norm.pow 2).mul
        ((continuous_fst.comp continuous_snd).norm)).mul
        ((continuous_fst.sub ((continuous_inner_const β).comp (continuous_fst.comp continuous_snd))).abs)).measurable
    obtain ⟨hdct, hae⟩ := slln_with_tails
      (g := fun t => ‖t.2.2‖ ^ 2 * ‖t.2.1‖ * |t.1 - ⟪t.2.1, β⟫|) h.indep h.ident hm hZ2Xe_int
    filter_upwards [hae] with ω ⟨h1, h2⟩
    exact ⟨h1, _, hdct, h2⟩
  have hslln_Z2X2 : ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ‖Z i ω‖ ^ 2 * ‖X i ω‖ ^ 2)
        atTop (𝓝 (∫ ω', ‖Z 0 ω'‖ ^ 2 * ‖X 0 ω'‖ ^ 2 ∂P)) ∧
      ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧ ∀ M : ℕ,
        Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          if (M : ℝ) < |‖Z i ω‖ ^ 2 * ‖X i ω‖ ^ 2|
          then |‖Z i ω‖ ^ 2 * ‖X i ω‖ ^ 2| else 0)
          atTop (𝓝 (r M)) := by
    have hm : Measurable (fun t : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin ℓ) =>
        ‖t.2.2‖ ^ 2 * ‖t.2.1‖ ^ 2) :=
      (((continuous_snd.comp continuous_snd).norm.pow 2).mul
        ((continuous_fst.comp continuous_snd).norm.pow 2)).measurable
    obtain ⟨hdct, hae⟩ := slln_with_tails
      (g := fun t => ‖t.2.2‖ ^ 2 * ‖t.2.1‖ ^ 2) h.indep h.ident hm hZ2X2_int
    filter_upwards [hae] with ω ⟨h1, h2⟩
    exact ⟨h1, _, hdct, h2⟩
  have hslln_scSq : ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        ‖structError Y₁ X β i ω • Z i ω‖ ^ 2)
        atTop (𝓝 (∫ ω', ‖structError Y₁ X β 0 ω' • Z 0 ω'‖ ^ 2 ∂P)) ∧
      ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧ ∀ M : ℕ,
        Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          if (M : ℝ) < |‖structError Y₁ X β i ω • Z i ω‖ ^ 2|
          then |‖structError Y₁ X β i ω • Z i ω‖ ^ 2| else 0)
          atTop (𝓝 (r M)) := by
    have hm : Measurable (fun t : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin ℓ) =>
        ‖(t.1 - ⟪t.2.1, β⟫) • t.2.2‖ ^ 2) :=
      ((((continuous_fst.sub ((continuous_inner_const β).comp (continuous_fst.comp continuous_snd))).smul
        (continuous_snd.comp continuous_snd)).norm).pow 2).measurable
    obtain ⟨hdct, hae⟩ := slln_with_tails
      (g := fun t => ‖(t.1 - ⟪t.2.1, β⟫) • t.2.2‖ ^ 2) h.indep h.ident hm hscore_sq_int
    filter_upwards [hae] with ω ⟨h1, h2⟩
    exact ⟨h1, _, hdct, h2⟩
  have hslln_Z4 : ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ‖Z i ω‖ ^ 4)
        atTop (𝓝 (∫ ω', ‖Z 0 ω'‖ ^ 4 ∂P)) := by
    have hm : Measurable (fun t : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin ℓ) =>
        ‖t.2.2‖ ^ 4) :=
      (((continuous_snd.comp continuous_snd).norm).pow 4).measurable
    exact slln_from_iid_triple (g := fun t => ‖t.2.2‖ ^ 4) h.indep h.ident hm hZ4_int
  filter_upwards [ae_all_iff.mpr hslln_ZZ, ae_all_iff.mpr hslln_XZ, ae_all_iff.mpr hslln_ZY,
    ae_all_iff.mpr hslln_Ze, ae_all_iff.mpr hslln_Ω, hslln_Z2Xe, hslln_Z2X2, hslln_scSq,
    hslln_Z4] with ω hZZ hXZ hZY hZe hΩ hZ2Xe hZ2X2 hscSq hZ4
  exact ⟨fun a b => hZZ (a, b), fun a b => hXZ (a, b), hZY, hZe, fun a b => hΩ (a, b),
    hZ2Xe, hZ2X2, hscSq, hZ4⟩

private lemma popCross_ZY_eq_mulVec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k ℓ : ℕ}
    {Y₁ : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)} {β : EuclideanSpace ℝ (Fin k)}
    (h : Assumption12_2 P Y₁ X Z β) :
    (Ch07.popCross P (Z 0) (Y₁ 0)).ofLp = popCrossMat P (Z 0) (X 0) *ᵥ β.ofLp := by
  have hZ2 : MemLp (Z 0) 2 P := h.memLp_Z.mono_exponent (by norm_num)
  have hX2 : MemLp (X 0) 2 P := h.memLp_X.mono_exponent (by norm_num)
  have hY2 : MemLp (Y₁ 0) 2 P := h.memLp_Y₁.mono_exponent (by norm_num)
  ext a
  have h0 := h.exog a
  have hZY_int : Integrable (fun ω => Z 0 ω a * Y₁ 0 ω) P :=
    (hZ2.eval_piLp a).integrable_mul hY2
  have hZX_int : ∀ b : Fin k, Integrable (fun ω => Z 0 ω a * X 0 ω b) P :=
    fun b => (hZ2.eval_piLp a).integrable_mul (hX2.eval_piLp b)
  have hsum_int : Integrable (fun ω => ∑ b : Fin k, β b * (Z 0 ω a * X 0 ω b)) P :=
    integrable_finsetSum Finset.univ fun b _ => (hZX_int b).const_mul (β b)
  have hpt : (fun ω => Z 0 ω a * (Y₁ 0 ω - ⟪X 0 ω, β⟫)) =
      fun ω => Z 0 ω a * Y₁ 0 ω - ∑ b : Fin k, β b * (Z 0 ω a * X 0 ω b) := by
    ext ω
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_sub, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun b _ => by ring
  rw [hpt, integral_sub hZY_int hsum_int,
    integral_finsetSum Finset.univ fun b _ => (hZX_int b).const_mul (β b)] at h0
  have hval : (Ch07.popCross P (Z 0) (Y₁ 0)).ofLp a -
      (popCrossMat P (Z 0) (X 0) *ᵥ β.ofLp) a = 0 := by
    rw [← h0]; congr 1
    simp only [popCrossMat, Matrix.mulVec, dotProduct, Matrix.of_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [integral_const_mul, mul_comm]
  exact sub_eq_zero.mp hval

private def scoreVec2SLS {Ω : Type*} {k ℓ : ℕ}
    (Y₁ : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)) (ω : Ω) (n : ℕ) (m : Fin n) :
    EuclideanSpace ℝ (Fin ℓ) :=
  twoSLSResidual Y₁ X Z n m.1 ω • Z m.1 ω

private def scoreMean2SLS {Ω : Type*} {k ℓ : ℕ}
    (Y₁ : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)) (ω : Ω) (n : ℕ) :
    EuclideanSpace ℝ (Fin ℓ) :=
  (n : ℝ)⁻¹ • ∑ m : Fin n, scoreVec2SLS Y₁ X Z ω n m

private def scoreBoot2SLS {Ω : Type*} {k ℓ : ℕ}
    (Y₁ : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)) (ω : Ω) (n : ℕ) (q : BootSeqSpace) :
    EuclideanSpace ℝ (Fin ℓ) :=
  (Real.sqrt (n : ℝ))⁻¹ •
    ∑ i : Fin n, (scoreVec2SLS Y₁ X Z ω n (q n i) - scoreMean2SLS Y₁ X Z ω n)

private def breadHat2SLS {Ω : Type*} {k ℓ : ℕ}
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin k)) (Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ))
    (ω : Ω) (n : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹ * sampleCrossMat Z X n ω

private def gainHat2SLS {Ω : Type*} {k ℓ : ℕ}
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin k)) (Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ))
    (ω : Ω) (n : ℕ) : Matrix (Fin k) (Fin ℓ) ℝ :=
  (breadHat2SLS X Z ω n)⁻¹ * sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹

private def breadHat2SLSBoot {Ω : Type*} {k ℓ : ℕ}
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin k)) (Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ))
    (ω : Ω) (n : ℕ) (q : BootSeqSpace) : Matrix (Fin k) (Fin k) ℝ :=
  sampleCrossMatBoot X Z n ω (q n) * (sampleCrossMatBoot Z Z n ω (q n))⁻¹ *
    sampleCrossMatBoot Z X n ω (q n)

private def gainHat2SLSBoot {Ω : Type*} {k ℓ : ℕ}
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin k)) (Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ))
    (ω : Ω) (n : ℕ) (q : BootSeqSpace) : Matrix (Fin k) (Fin ℓ) ℝ :=
  (breadHat2SLSBoot X Z ω n q)⁻¹ * sampleCrossMatBoot X Z n ω (q n) *
    (sampleCrossMatBoot Z Z n ω (q n))⁻¹

private def hahnRem2SLS {Ω : Type*} {k ℓ : ℕ}
    (Y₁ : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)) (ω : Ω) (n : ℕ) (q : BootSeqSpace) :
    EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2
    ((Real.sqrt (n : ℝ) • (gainHat2SLSBoot X Z ω n q - gainHat2SLS X Z ω n)) *ᵥ
      (scoreMean2SLS Y₁ X Z ω n).ofLp)

private lemma tendsto_matMul {ι : Type*} {l : Filter ι} {a b c : ℕ}
    {A : ι → Matrix (Fin a) (Fin b) ℝ} {B : ι → Matrix (Fin b) (Fin c) ℝ}
    {A₀ : Matrix (Fin a) (Fin b) ℝ} {B₀ : Matrix (Fin b) (Fin c) ℝ}
    (hA : Tendsto A l (𝓝 A₀)) (hB : Tendsto B l (𝓝 B₀)) :
    Tendsto (fun n => A n * B n) l (𝓝 (A₀ * B₀)) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  simp only [Matrix.mul_apply]
  exact tendsto_finsetSum Finset.univ fun m _ =>
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hA i) m).mul
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hB m) j)

private lemma boot_mbar_and_cov_of_sllnBundle {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k ℓ : ℕ}
    {Y₁ : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)} {β : EuclideanSpace ℝ (Fin k)}
    (h : Assumption12_2 P Y₁ X Z β) {ω : Ω} (hω : SllnBundle12_2 P Y₁ X Z β ω) :
    Tendsto (fun n => ‖twoSLSEstimator Y₁ X Z n ω - β‖) atTop (𝓝 0) ∧
      Tendsto (scoreMean2SLS Y₁ X Z ω) atTop (𝓝 0) ∧
      (∀ a b : Fin ℓ, Tendsto
        (fun n : ℕ => (n : ℝ)⁻¹ * ∑ m : Fin n,
          scoreVec2SLS Y₁ X Z ω n m a * scoreVec2SLS Y₁ X Z ω n m b)
        atTop (𝓝 (scoreCov2SLS P (Y₁ 0) (X 0) (Z 0) β a b))) := by
  set QZZ := popCrossMat P (Z 0) (Z 0)
  set QXZ := popCrossMat P (X 0) (Z 0)
  set QZX := popCrossMat P (Z 0) (X 0)
  set M_pop := QXZ * QZZ⁻¹ * QZX
  set Ω_mat := scoreCov2SLS P (Y₁ 0) (X 0) (Z 0) β
  set G_pop : Matrix (Fin k) (Fin ℓ) ℝ := M_pop⁻¹ * QXZ * QZZ⁻¹
  have hM_pd : M_pop.PosDef := posDef_bread2SLS h.posDef_QZZ h.rank_QZX
  have hQZY_eq := popCross_ZY_eq_mulVec h
  have hQZZ_det_lim : Tendsto (fun n => sampleCrossMat Z Z n ω) atTop (𝓝 QZZ) :=
    tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => (hω.qzz a b).1
  have hQXZ_det_lim : Tendsto (fun n => sampleCrossMat X Z n ω) atTop (𝓝 QXZ) :=
    tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => (hω.qxz a b).1
  have hQZX_det_lim : Tendsto (fun n => sampleCrossMat Z X n ω) atTop (𝓝 QZX) := by
    refine tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => ?_
    have ht := (hω.qxz b a).1
    have htr : popCrossMat P (X 0) (Z 0) b a = QZX a b := by
      dsimp [QZX, popCrossMat]
      exact integral_congr_ae (ae_of_all P fun _ => mul_comm _ _)
    rw [htr] at ht
    exact ht.congr fun n => by rw [← sampleCrossMat_transpose X Z n ω]; rfl
  have hQZZ_inv_det : Tendsto (fun n => (sampleCrossMat Z Z n ω)⁻¹) atTop (𝓝 QZZ⁻¹) :=
    (Ch07.continuousAt_inv_of_posDef h.posDef_QZZ).tendsto.comp hQZZ_det_lim
  have hMhat_det_lim : Tendsto (breadHat2SLS X Z ω) atTop (𝓝 M_pop) :=
    tendsto_matMul (tendsto_matMul hQXZ_det_lim hQZZ_inv_det) hQZX_det_lim
  have hMhat_inv_det : Tendsto (fun n => (breadHat2SLS X Z ω n)⁻¹) atTop (𝓝 M_pop⁻¹) :=
    (Ch07.continuousAt_inv_of_posDef hM_pd).tendsto.comp hMhat_det_lim
  have hGhat_det_lim : Tendsto (gainHat2SLS X Z ω) atTop (𝓝 G_pop) :=
    tendsto_matMul (tendsto_matMul hMhat_inv_det hQXZ_det_lim) hQZZ_inv_det
  have hβhat_det_lim : Tendsto (fun n => twoSLSEstimator Y₁ X Z n ω) atTop (𝓝 β) := by
    have hM_det : IsUnit M_pop.det := (Matrix.isUnit_iff_isUnit_det _).mp hM_pd.isUnit
    have hlim_β : WithLp.toLp 2 (G_pop *ᵥ (Ch07.popCross P (Z 0) (Y₁ 0)).ofLp) = β := by
      ext a
      change (G_pop *ᵥ (Ch07.popCross P (Z 0) (Y₁ 0)).ofLp) a = β a
      rw [hQZY_eq, Matrix.mulVec_mulVec]
      have hassoc : G_pop * QZX = M_pop⁻¹ * M_pop := by
        dsimp [G_pop, M_pop]; simp only [Matrix.mul_assoc]
      rw [hassoc, Matrix.nonsing_inv_mul _ hM_det, Matrix.one_mulVec]
    rw [← hlim_β]
    have heq_est : (fun n => twoSLSEstimator Y₁ X Z n ω) =
        fun n => WithLp.toLp 2 (gainHat2SLS X Z ω n *ᵥ (Ch07.sampleCross Z Y₁ n ω).ofLp) := rfl
    rw [heq_est]
    refine ((PiLp.continuous_toLp 2 _).tendsto _).comp (tendsto_pi_nhds.mpr fun a => ?_)
    simp only [Matrix.mulVec, dotProduct]
    exact tendsto_finsetSum Finset.univ fun c _ => by
      have hev : Continuous (fun M : Matrix (Fin k) (Fin ℓ) ℝ => M a c) :=
        (continuous_apply c).comp (continuous_apply a)
      exact ((hev.tendsto G_pop).comp hGhat_det_lim).mul ((hω.qzy c).1)
  have hΔβ_det_lim : Tendsto (fun n => ‖twoSLSEstimator Y₁ X Z n ω - β‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero] using (hβhat_det_lim.sub_const β).norm
  have hm_bar_eq : ∀ n : ℕ, (scoreMean2SLS Y₁ X Z ω n).ofLp =
      (Ch07.sampleCross Z (structError Y₁ X β) n ω).ofLp -
        sampleCrossMat Z X n ω *ᵥ (twoSLSEstimator Y₁ X Z n ω - β).ofLp := by
    intro n
    ext c
    have hsc1 := euclideanSpace_sum_apply Finset.univ
      (fun m : Fin n => scoreVec2SLS Y₁ X Z ω n m) c
    have hsc2 := euclideanSpace_sum_apply (Finset.range n)
      (fun i => structError Y₁ X β i ω • Z i ω) c
    change (scoreMean2SLS Y₁ X Z ω n).ofLp c =
      (Ch07.sampleCross Z (structError Y₁ X β) n ω).ofLp c -
        (sampleCrossMat Z X n ω *ᵥ (twoSLSEstimator Y₁ X Z n ω - β).ofLp) c
    dsimp only [scoreMean2SLS, Ch07.sampleCross]
    rw [PiLp.smul_apply, PiLp.smul_apply, hsc1, hsc2]
    dsimp only [scoreVec2SLS]
    rw [Fin.sum_univ_eq_sum_range (fun i => (twoSLSResidual Y₁ X Z n i ω • Z i ω).ofLp c) n]
    simp only [twoSLSResidual, structError, sampleCrossMat, PiLp.smul_apply,
      PiLp.sub_apply, Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.sum_apply,
      Matrix.of_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : ∑ b : Fin k, (n : ℝ)⁻¹ * (Z i ω c * X i ω b) *
        (twoSLSEstimator Y₁ X Z n ω b - β b) =
        (n : ℝ)⁻¹ * (((∑ b : Fin k, twoSLSEstimator Y₁ X Z n ω b * X i ω b) -
          ∑ b : Fin k, β b * X i ω b) * Z i ω c) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [h2]; ring
  have hm_bar_lim : Tendsto (scoreMean2SLS Y₁ X Z ω) atTop (𝓝 0) := by
    have hzero_eq : (0 : EuclideanSpace ℝ (Fin ℓ)) = WithLp.toLp 2 0 := rfl
    have heq_mbar : scoreMean2SLS Y₁ X Z ω =
        fun n => WithLp.toLp 2 (scoreMean2SLS Y₁ X Z ω n).ofLp := rfl
    rw [hzero_eq, heq_mbar]
    refine ((PiLp.continuous_toLp 2 _).tendsto 0).comp (tendsto_pi_nhds.mpr fun c => ?_)
    simp_rw [hm_bar_eq]
    have hsub_lim : Tendsto (fun n =>
        (Ch07.sampleCross Z (structError Y₁ X β) n ω).ofLp c -
          (sampleCrossMat Z X n ω *ᵥ (twoSLSEstimator Y₁ X Z n ω - β).ofLp) c)
        atTop (𝓝 (0 - ∑ b : Fin k, QZX c b * 0)) := by
      refine (hω.qze c).sub ?_
      simp only [Matrix.mulVec, dotProduct]
      exact tendsto_finsetSum Finset.univ fun b _ => by
        have hev : Continuous (fun M : Matrix (Fin ℓ) (Fin k) ℝ => M c b) :=
          (continuous_apply b).comp (continuous_apply c)
        have hdiff0 : Tendsto (fun n => twoSLSEstimator Y₁ X Z n ω - β) atTop (𝓝 0) := by
          simpa only [sub_self] using hβhat_det_lim.sub_const β
        exact ((hev.tendsto QZX).comp hQZX_det_lim).mul
          (((PiLp.continuous_apply 2 _ b).tendsto 0).comp hdiff0)
    simpa using hsub_lim
  have hw_cov_lim : ∀ a b : Fin ℓ, Tendsto
      (fun n : ℕ => (n : ℝ)⁻¹ * ∑ m : Fin n,
        scoreVec2SLS Y₁ X Z ω n m a * scoreVec2SLS Y₁ X Z ω n m b)
      atTop (𝓝 (Ω_mat a b)) := by
    intro a b
    have hmaj_lim : Tendsto (fun n : ℕ =>
        2 * ‖twoSLSEstimator Y₁ X Z n ω - β‖ *
          ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
            ‖Z i ω‖ ^ 2 * ‖X i ω‖ * |structError Y₁ X β i ω|) +
        ‖twoSLSEstimator Y₁ X Z n ω - β‖ ^ 2 *
          ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ‖Z i ω‖ ^ 2 * ‖X i ω‖ ^ 2))
        atTop (𝓝 0) := by
      have h1 := ((hΔβ_det_lim.const_mul 2).mul hω.z2xe.1).add
        ((hΔβ_det_lim.pow 2).mul hω.z2x2.1)
      simpa using h1
    have hdiff_lim : Tendsto (fun n : ℕ =>
        ((n : ℝ)⁻¹ * ∑ m : Fin n,
          scoreVec2SLS Y₁ X Z ω n m a * scoreVec2SLS Y₁ X Z ω n m b) -
          ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
            Z i ω a * Z i ω b * (structError Y₁ X β i ω) ^ 2)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => ?_) hmaj_lim
      have hsum_eq : (∑ m : Fin n,
          scoreVec2SLS Y₁ X Z ω n m a * scoreVec2SLS Y₁ X Z ω n m b) =
          ∑ i ∈ Finset.range n,
            (twoSLSResidual Y₁ X Z n i ω) ^ 2 * (Z i ω a * Z i ω b) := by
        rw [← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun m _ => by simp [scoreVec2SLS]; ring
      rw [hsum_eq, Real.norm_eq_abs, ← mul_sub, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)), ← Finset.sum_sub_distrib]
      have hstep1 := (Finset.abs_sum_le_sum_abs _ (Finset.range n)).trans
        (Finset.sum_le_sum fun i (_ : i ∈ Finset.range n) =>
          abs_res_sq_zz_sub_le (Y₁ i ω) (X i ω) (twoSLSEstimator Y₁ X Z n ω) β (Z i ω) a b)
      calc (n : ℝ)⁻¹ * |∑ i ∈ Finset.range n,
            ((twoSLSResidual Y₁ X Z n i ω) ^ 2 * (Z i ω a * Z i ω b) -
              Z i ω a * Z i ω b * (structError Y₁ X β i ω) ^ 2)|
          ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
              (2 * ‖twoSLSEstimator Y₁ X Z n ω - β‖ *
                  (‖Z i ω‖ ^ 2 * ‖X i ω‖ * |structError Y₁ X β i ω|) +
                ‖twoSLSEstimator Y₁ X Z n ω - β‖ ^ 2 * (‖Z i ω‖ ^ 2 * ‖X i ω‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hstep1 (inv_nonneg.mpr (Nat.cast_nonneg n))
        _ = 2 * ‖twoSLSEstimator Y₁ X Z n ω - β‖ *
              ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
                ‖Z i ω‖ ^ 2 * ‖X i ω‖ * |structError Y₁ X β i ω|) +
            ‖twoSLSEstimator Y₁ X Z n ω - β‖ ^ 2 *
              ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ‖Z i ω‖ ^ 2 * ‖X i ω‖ ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
    have hadd := hdiff_lim.add (hω.omega a b).1
    simpa using hadd
  exact ⟨hΔβ_det_lim, hm_bar_lim, hw_cov_lim⟩

private lemma boot_score_clt_of_sllnBundle {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k ℓ : ℕ}
    {Y₁ : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)} {β : EuclideanSpace ℝ (Fin k)}
    (h : Assumption12_2 P Y₁ X Z β) {ω : Ω} (hω : SllnBundle12_2 P Y₁ X Z β ω) :
    TendstoInDistribution (scoreBoot2SLS Y₁ X Z ω) atTop
      (id : EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin ℓ))
      (fun _ => bootSeqMeasure)
      (multivariateGaussian 0 (scoreCov2SLS P (Y₁ 0) (X 0) (Z 0) β)) := by
  obtain ⟨hΔβ_det_lim, hm_bar_lim, hw_cov_lim⟩ := boot_mbar_and_cov_of_sllnBundle h hω
  set Ω_mat := scoreCov2SLS P (Y₁ 0) (X 0) (Z 0) β
  set w_seq := scoreVec2SLS Y₁ X Z ω
  set m_bar := scoreMean2SLS Y₁ X Z ω
  have hm_norm_lim : Tendsto (fun n => ‖m_bar n‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using hm_bar_lim.norm
  have hξ_pt_bound : ∀ (n : ℕ) (m : Fin n),
      ‖w_seq n m - m_bar n‖ ^ 2 ≤
        3 * ‖structError Y₁ X β m.1 ω • Z m.1 ω‖ ^ 2 +
          3 * ‖twoSLSEstimator Y₁ X Z n ω - β‖ ^ 2 * (‖Z m.1 ω‖ ^ 2 * ‖X m.1 ω‖ ^ 2) +
          3 * ‖m_bar n‖ ^ 2 := by
    intro n m
    have hw_split : w_seq n m - m_bar n =
        (structError Y₁ X β m.1 ω • Z m.1 ω) -
          (⟪X m.1 ω, twoSLSEstimator Y₁ X Z n ω - β⟫ • Z m.1 ω) - m_bar n := by
      ext a
      simp only [w_seq, scoreVec2SLS, twoSLSResidual, structError, inner_sub_right,
        PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    set u1 := ‖structError Y₁ X β m.1 ω • Z m.1 ω‖
    set u2 := ‖⟪X m.1 ω, twoSLSEstimator Y₁ X Z n ω - β⟫ • Z m.1 ω‖
    set u3 := ‖m_bar n‖
    have htri : ‖w_seq n m - m_bar n‖ ≤ u1 + u2 + u3 := by
      rw [hw_split]
      have ht1 := norm_sub_le
        ((structError Y₁ X β m.1 ω • Z m.1 ω) -
          (⟪X m.1 ω, twoSLSEstimator Y₁ X Z n ω - β⟫ • Z m.1 ω)) (m_bar n)
      have ht2 := norm_sub_le
        (structError Y₁ X β m.1 ω • Z m.1 ω)
        (⟪X m.1 ω, twoSLSEstimator Y₁ X Z n ω - β⟫ • Z m.1 ω)
      linarith
    have hsq3 : ‖w_seq n m - m_bar n‖ ^ 2 ≤ 3 * u1 ^ 2 + 3 * u2 ^ 2 + 3 * u3 ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (u1 - u2), sq_nonneg (u1 - u3), sq_nonneg (u2 - u3)]
    have hu2_sq : u2 ^ 2 ≤
        ‖twoSLSEstimator Y₁ X Z n ω - β‖ ^ 2 * (‖Z m.1 ω‖ ^ 2 * ‖X m.1 ω‖ ^ 2) := by
      dsimp [u2]
      rw [norm_smul, Real.norm_eq_abs]
      have hcs := mul_le_mul_of_nonneg_right
        (abs_real_inner_le_norm (X m.1 ω) (twoSLSEstimator Y₁ X Z n ω - β))
        (norm_nonneg (Z m.1 ω))
      have hp := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (norm_nonneg _)) hcs 2
      linarith [show (‖X m.1 ω‖ * ‖twoSLSEstimator Y₁ X Z n ω - β‖ * ‖Z m.1 ω‖) ^ 2 =
        ‖twoSLSEstimator Y₁ X Z n ω - β‖ ^ 2 * (‖Z m.1 ω‖ ^ 2 * ‖X m.1 ω‖ ^ 2) by ring]
    linarith
  have hw_lin : ∀ δ : ℝ, 0 < δ → Tendsto
      (fun n : ℕ => (n : ℝ)⁻¹ * ∑ m : Fin n,
        if δ * (n : ℝ) ≤ ‖w_seq n m - m_bar n‖ ^ 2
        then ‖w_seq n m - m_bar n‖ ^ 2 else 0) atTop (𝓝 0) := by
    intro δ hδ
    rcases hω.scSq.2 with ⟨r_scSq, hr_scSq, hscSq_tails⟩
    rw [Metric.tendsto_nhds]
    intro η hη
    have hM_ev := (Metric.tendsto_nhds.mp hr_scSq) (η / 12) (by positivity)
    obtain ⟨M, hM⟩ := hM_ev.exists
    rw [Real.dist_eq, sub_zero] at hM
    have hrM : 3 * r_scSq M < η / 4 := by linarith [le_abs_self (r_scSq M)]
    set C_ξ : ℝ := 3 * (∫ ω', ‖structError Y₁ X β 0 ω' • Z 0 ω'‖ ^ 2 ∂P) + 1
    have hmaj_ξ_lim : Tendsto (fun n : ℕ =>
        3 * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ‖structError Y₁ X β i ω • Z i ω‖ ^ 2) +
          3 * ‖twoSLSEstimator Y₁ X Z n ω - β‖ ^ 2 *
            ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ‖Z i ω‖ ^ 2 * ‖X i ω‖ ^ 2) +
          3 * ‖m_bar n‖ ^ 2)
        atTop (𝓝 (3 * ∫ ω', ‖structError Y₁ X β 0 ω' • Z 0 ω'‖ ^ 2 ∂P)) := by
      have h1 := ((hω.scSq.1.const_mul 3).add
        (((hΔβ_det_lim.pow 2).const_mul 3).mul hω.z2x2.1)).add
        ((hm_norm_lim.pow 2).const_mul 3)
      simpa using h1
    have hev_C : ∀ᶠ n : ℕ in atTop,
        (n : ℝ)⁻¹ * ∑ m : Fin n, ‖w_seq n m - m_bar n‖ ^ 2 ≤ C_ξ := by
      have hlt_C : 3 * (∫ ω', ‖structError Y₁ X β 0 ω' • Z 0 ω'‖ ^ 2 ∂P) < C_ξ := by
        linarith [show C_ξ = 3 * (∫ ω', ‖structError Y₁ X β 0 ω' • Z 0 ω'‖ ^ 2 ∂P) + 1 from rfl]
      filter_upwards [hmaj_ξ_lim.eventually (Iic_mem_nhds hlt_C)] with n hn
      refine le_trans ?_ hn
      have h1 : (n : ℝ)⁻¹ * ∑ m : Fin n, ‖w_seq n m - m_bar n‖ ^ 2 ≤
          (n : ℝ)⁻¹ * ∑ m : Fin n,
            (3 * ‖structError Y₁ X β m.1 ω • Z m.1 ω‖ ^ 2 +
              3 * ‖twoSLSEstimator Y₁ X Z n ω - β‖ ^ 2 * (‖Z m.1 ω‖ ^ 2 * ‖X m.1 ω‖ ^ 2) +
              3 * ‖m_bar n‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => hξ_pt_bound n m)
          (inv_nonneg.mpr (Nat.cast_nonneg n))
      refine h1.trans (le_of_eq ?_)
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · simp [m_bar, scoreMean2SLS]
      · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range,
          ← Finset.mul_sum, ← Finset.mul_sum]
        field_simp [hn_ne]
    have hp1_lim : Tendsto (fun n : ℕ => 3 * (M : ℝ) * (C_ξ / (δ * (n : ℝ)))) atTop (𝓝 0) := by
      have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have hrew : (fun n : ℕ => 3 * (M : ℝ) * (C_ξ / (δ * (n : ℝ)))) =
          fun n : ℕ => (3 * (M : ℝ) * C_ξ / δ) * (n : ℝ)⁻¹ := by ext n; ring
      rw [hrew]; simpa using hinv.const_mul (3 * (M : ℝ) * C_ξ / δ)
    have hp2_ev : ∀ᶠ n : ℕ in atTop,
        3 * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          if (M : ℝ) < |‖structError Y₁ X β i ω • Z i ω‖ ^ 2|
          then |‖structError Y₁ X β i ω • Z i ω‖ ^ 2| else 0) < η / 4 :=
      ((hscSq_tails M).const_mul 3).eventually (Iio_mem_nhds hrM)
    have hp3_lim : Tendsto (fun n : ℕ =>
        3 * ‖twoSLSEstimator Y₁ X Z n ω - β‖ ^ 2 *
          ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ‖Z i ω‖ ^ 2 * ‖X i ω‖ ^ 2) +
        3 * ‖m_bar n‖ ^ 2) atTop (𝓝 0) := by
      have h1 := (((hΔβ_det_lim.pow 2).const_mul 3).mul hω.z2x2.1).add
        ((hm_norm_lim.pow 2).const_mul 3)
      simpa using h1
    filter_upwards [eventually_ge_atTop 1, hev_C,
      hp1_lim.eventually (Iio_mem_nhds (by positivity : 0 < η / 4)),
      hp2_ev,
      hp3_lim.eventually (Iio_mem_nhds (by positivity : 0 < η / 4))] with
      n hn1 hC_n hp1 hp2 hp3
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    let S_fin : Finset (Fin n) :=
      Finset.univ.filter (fun m : Fin n => δ * (n : ℝ) ≤ ‖w_seq n m - m_bar n‖ ^ 2)
    have hcard_bound : (S_fin.card : ℝ) * (n : ℝ)⁻¹ ≤ C_ξ / (δ * (n : ℝ)) := by
      have h1 : (S_fin.card : ℝ) * (δ * (n : ℝ)) ≤ ∑ m ∈ S_fin, ‖w_seq n m - m_bar n‖ ^ 2 := by
        calc (S_fin.card : ℝ) * (δ * (n : ℝ))
            = ∑ _ ∈ S_fin, (δ * (n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ m ∈ S_fin, ‖w_seq n m - m_bar n‖ ^ 2 :=
              Finset.sum_le_sum fun m hm => (Finset.mem_filter.mp hm).2
      have h2 : ∑ m ∈ S_fin, ‖w_seq n m - m_bar n‖ ^ 2 ≤ ∑ m : Fin n, ‖w_seq n m - m_bar n‖ ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      have h3 : (n : ℝ)⁻¹ * ((S_fin.card : ℝ) * (δ * (n : ℝ))) ≤ C_ξ :=
        (mul_le_mul_of_nonneg_left (h1.trans h2) (inv_nonneg.mpr hn_pos.le)).trans hC_n
      rw [le_div_iff₀ (mul_pos hδ hn_pos)]
      linarith [show (S_fin.card : ℝ) * (n : ℝ)⁻¹ * (δ * (n : ℝ)) =
        (n : ℝ)⁻¹ * ((S_fin.card : ℝ) * (δ * (n : ℝ))) by ring]
    have hsum_nn : 0 ≤ (n : ℝ)⁻¹ * ∑ m : Fin n,
        if δ * (n : ℝ) ≤ ‖w_seq n m - m_bar n‖ ^ 2
        then ‖w_seq n m - m_bar n‖ ^ 2 else 0 :=
      mul_nonneg (inv_nonneg.mpr hn_pos.le)
        (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hsum_nn]
    have hfilt_eq : (∑ m : Fin n,
        if δ * (n : ℝ) ≤ ‖w_seq n m - m_bar n‖ ^ 2
        then ‖w_seq n m - m_bar n‖ ^ 2 else 0) =
        ∑ m ∈ S_fin, ‖w_seq n m - m_bar n‖ ^ 2 :=
      (Finset.sum_filter _ _).symm
    rw [hfilt_eq]
    have hsplit_sc : ∀ m : Fin n, ‖structError Y₁ X β m.1 ω • Z m.1 ω‖ ^ 2 ≤
        (M : ℝ) + (if (M : ℝ) < |‖structError Y₁ X β m.1 ω • Z m.1 ω‖ ^ 2|
          then |‖structError Y₁ X β m.1 ω • Z m.1 ω‖ ^ 2| else 0) := by
      intro m
      set u := ‖structError Y₁ X β m.1 ω • Z m.1 ω‖ ^ 2
      have hu_nn : 0 ≤ u := sq_nonneg _
      have habs : |u| = u := abs_of_nonneg hu_nn
      rw [habs]
      by_cases hlt : (M : ℝ) < u
      · simp only [hlt, ↓reduceIte]; linarith [Nat.cast_nonneg (α := ℝ) M]
      · simp only [hlt, ↓reduceIte, add_zero]; exact not_lt.mp hlt
    have hsum_le : (n : ℝ)⁻¹ * ∑ m ∈ S_fin, ‖w_seq n m - m_bar n‖ ^ 2 ≤
        3 * (M : ℝ) * ((S_fin.card : ℝ) * (n : ℝ)⁻¹) +
        3 * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          if (M : ℝ) < |‖structError Y₁ X β i ω • Z i ω‖ ^ 2|
          then |‖structError Y₁ X β i ω • Z i ω‖ ^ 2| else 0) +
        (3 * ‖twoSLSEstimator Y₁ X Z n ω - β‖ ^ 2 *
          ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ‖Z i ω‖ ^ 2 * ‖X i ω‖ ^ 2) +
          3 * ‖m_bar n‖ ^ 2) := by
      have h1 : ∑ m ∈ S_fin, ‖w_seq n m - m_bar n‖ ^ 2 ≤
          ∑ m ∈ S_fin,
            (3 * (M : ℝ) +
              3 * (if (M : ℝ) < |‖structError Y₁ X β m.1 ω • Z m.1 ω‖ ^ 2|
                then |‖structError Y₁ X β m.1 ω • Z m.1 ω‖ ^ 2| else 0) +
              3 * ‖twoSLSEstimator Y₁ X Z n ω - β‖ ^ 2 * (‖Z m.1 ω‖ ^ 2 * ‖X m.1 ω‖ ^ 2) +
              3 * ‖m_bar n‖ ^ 2) :=
        Finset.sum_le_sum fun m _ => by linarith [hξ_pt_bound n m, hsplit_sc m]
      have hsub2 : ∑ m ∈ S_fin,
          (if (M : ℝ) < |‖structError Y₁ X β m.1 ω • Z m.1 ω‖ ^ 2|
            then |‖structError Y₁ X β m.1 ω • Z m.1 ω‖ ^ 2| else 0) ≤
          ∑ i ∈ Finset.range n,
            (if (M : ℝ) < |‖structError Y₁ X β i ω • Z i ω‖ ^ 2|
              then |‖structError Y₁ X β i ω • Z i ω‖ ^ 2| else 0) :=
        (Finset.sum_le_univ_sum_of_nonneg fun _ => by split_ifs <;> positivity).trans
          (le_of_eq (Fin.sum_univ_eq_sum_range
            (fun i => if (M : ℝ) < |‖structError Y₁ X β i ω • Z i ω‖ ^ 2|
              then |‖structError Y₁ X β i ω • Z i ω‖ ^ 2| else 0) n))
      have hsub3 : ∑ m ∈ S_fin, (‖Z m.1 ω‖ ^ 2 * ‖X m.1 ω‖ ^ 2) ≤
          ∑ i ∈ Finset.range n, (‖Z i ω‖ ^ 2 * ‖X i ω‖ ^ 2) :=
        (Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity).trans
          (le_of_eq (Fin.sum_univ_eq_sum_range (fun i => ‖Z i ω‖ ^ 2 * ‖X i ω‖ ^ 2) n))
      have hcard_le : (S_fin.card : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (Finset.card_le_univ S_fin).trans (le_of_eq (Fintype.card_fin n))
      have hcard_mbar : (n : ℝ)⁻¹ * ((S_fin.card : ℝ) * (3 * ‖m_bar n‖ ^ 2)) ≤
          3 * ‖m_bar n‖ ^ 2 := by
        have hm := mul_le_mul_of_nonneg_right hcard_le (by positivity : 0 ≤ 3 * ‖m_bar n‖ ^ 2)
        calc (n : ℝ)⁻¹ * ((S_fin.card : ℝ) * (3 * ‖m_bar n‖ ^ 2))
            ≤ (n : ℝ)⁻¹ * ((n : ℝ) * (3 * ‖m_bar n‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr hn_pos.le)
          _ = 3 * ‖m_bar n‖ ^ 2 := inv_mul_cancel_left₀ hn_pos.ne' _
      have hexpand : ∑ m ∈ S_fin,
          (3 * (M : ℝ) +
            3 * (if (M : ℝ) < |‖structError Y₁ X β m.1 ω • Z m.1 ω‖ ^ 2|
              then |‖structError Y₁ X β m.1 ω • Z m.1 ω‖ ^ 2| else 0) +
            3 * ‖twoSLSEstimator Y₁ X Z n ω - β‖ ^ 2 * (‖Z m.1 ω‖ ^ 2 * ‖X m.1 ω‖ ^ 2) +
            3 * ‖m_bar n‖ ^ 2) =
          (S_fin.card : ℝ) * (3 * (M : ℝ)) +
          3 * (∑ m ∈ S_fin,
            (if (M : ℝ) < |‖structError Y₁ X β m.1 ω • Z m.1 ω‖ ^ 2|
              then |‖structError Y₁ X β m.1 ω • Z m.1 ω‖ ^ 2| else 0)) +
          3 * ‖twoSLSEstimator Y₁ X Z n ω - β‖ ^ 2 *
            (∑ m ∈ S_fin, (‖Z m.1 ω‖ ^ 2 * ‖X m.1 ω‖ ^ 2)) +
          (S_fin.card : ℝ) * (3 * ‖m_bar n‖ ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
          ← Finset.mul_sum, ← Finset.mul_sum]
      have hm1 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hn_pos.le)
      rw [hexpand] at hm1
      have hm2 : (n : ℝ)⁻¹ * (3 * ∑ m ∈ S_fin,
          (if (M : ℝ) < |‖structError Y₁ X β m.1 ω • Z m.1 ω‖ ^ 2|
            then |‖structError Y₁ X β m.1 ω • Z m.1 ω‖ ^ 2| else 0)) ≤
          3 * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
            (if (M : ℝ) < |‖structError Y₁ X β i ω • Z i ω‖ ^ 2|
              then |‖structError Y₁ X β i ω • Z i ω‖ ^ 2| else 0)) := by
        have h := mul_le_mul_of_nonneg_left hsub2 (by positivity : (0 : ℝ) ≤ 3 * (n : ℝ)⁻¹)
        linarith
      have hm3 : (n : ℝ)⁻¹ * (3 * ‖twoSLSEstimator Y₁ X Z n ω - β‖ ^ 2 *
          ∑ m ∈ S_fin, (‖Z m.1 ω‖ ^ 2 * ‖X m.1 ω‖ ^ 2)) ≤
          3 * ‖twoSLSEstimator Y₁ X Z n ω - β‖ ^ 2 *
            ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (‖Z i ω‖ ^ 2 * ‖X i ω‖ ^ 2)) := by
        have h := mul_le_mul_of_nonneg_left hsub3
          (by positivity : 0 ≤ 3 * ‖twoSLSEstimator Y₁ X Z n ω - β‖ ^ 2 * (n : ℝ)⁻¹)
        linarith
      linarith [show (n : ℝ)⁻¹ * ((S_fin.card : ℝ) * (3 * (M : ℝ))) =
        3 * (M : ℝ) * ((S_fin.card : ℝ) * (n : ℝ)⁻¹) by ring]
    have hp1_le : 3 * (M : ℝ) * ((S_fin.card : ℝ) * (n : ℝ)⁻¹) ≤
        3 * (M : ℝ) * (C_ξ / (δ * (n : ℝ))) :=
      mul_le_mul_of_nonneg_left hcard_bound (by positivity)
    linarith
  exact boot_score_clt w_seq Ω_mat h.posDef_Ω hm_bar_lim hw_cov_lim hw_lin

private lemma boot_cross_wlln_of_sllnBundle {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k ℓ : ℕ}
    {Y₁ : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)} {β : EuclideanSpace ℝ (Fin k)}
    (h : Assumption12_2 P Y₁ X Z β) {ω : Ω} (hω : SllnBundle12_2 P Y₁ X Z β ω) :
    let QZZ := popCrossMat P (Z 0) (Z 0)
    let QXZ := popCrossMat P (X 0) (Z 0)
    let QZX := popCrossMat P (Z 0) (X 0)
    let M_pop := QXZ * QZZ⁻¹ * QZX
    let G_pop : Matrix (Fin k) (Fin ℓ) ℝ := M_pop⁻¹ * QXZ * QZZ⁻¹
    Tendsto (fun n => sampleCrossMat Z Z n ω) atTop (𝓝 QZZ) ∧
      Tendsto (fun n => sampleCrossMat X Z n ω) atTop (𝓝 QXZ) ∧
      Tendsto (fun n => sampleCrossMat Z X n ω) atTop (𝓝 QZX) ∧
      Tendsto (fun n => (sampleCrossMat Z Z n ω)⁻¹) atTop (𝓝 QZZ⁻¹) ∧
      Tendsto (breadHat2SLS X Z ω) atTop (𝓝 M_pop) ∧
      Tendsto (fun n => (breadHat2SLS X Z ω n)⁻¹) atTop (𝓝 M_pop⁻¹) ∧
      TendstoInMeasure bootSeqMeasure
        (fun n q => sampleCrossMatBoot Z Z n ω (q n)) atTop (fun _ => QZZ) ∧
      TendstoInMeasure bootSeqMeasure
        (fun n q => sampleCrossMatBoot X Z n ω (q n)) atTop (fun _ => QXZ) ∧
      TendstoInMeasure bootSeqMeasure
        (fun n q => sampleCrossMatBoot Z X n ω (q n)) atTop (fun _ => QZX) ∧
      TendstoInMeasure bootSeqMeasure
        (fun n q => (sampleCrossMatBoot Z Z n ω (q n))⁻¹) atTop (fun _ => QZZ⁻¹) ∧
      TendstoInMeasure bootSeqMeasure (breadHat2SLSBoot X Z ω) atTop (fun _ => M_pop) ∧
      TendstoInMeasure bootSeqMeasure
        (fun n q => (breadHat2SLSBoot X Z ω n q)⁻¹) atTop (fun _ => M_pop⁻¹) ∧
      TendstoInMeasure bootSeqMeasure (gainHat2SLSBoot X Z ω) atTop (fun _ => G_pop) ∧
      TendstoInMeasure bootSeqMeasure
        (fun n q => twoSLSEstimatorBoot Y₁ X Z n ω (q n)) atTop (fun _ => β) := by
  intro QZZ QXZ QZX M_pop G_pop
  have hM_pd : M_pop.PosDef := posDef_bread2SLS h.posDef_QZZ h.rank_QZX
  have hQZY_eq := popCross_ZY_eq_mulVec h
  have hQZZ_det_lim : Tendsto (fun n => sampleCrossMat Z Z n ω) atTop (𝓝 QZZ) :=
    tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => (hω.qzz a b).1
  have hQXZ_det_lim : Tendsto (fun n => sampleCrossMat X Z n ω) atTop (𝓝 QXZ) :=
    tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => (hω.qxz a b).1
  have hQZX_det_lim : Tendsto (fun n => sampleCrossMat Z X n ω) atTop (𝓝 QZX) := by
    refine tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => ?_
    have ht := (hω.qxz b a).1
    have htr : popCrossMat P (X 0) (Z 0) b a = QZX a b := by
      dsimp [QZX, popCrossMat]
      exact integral_congr_ae (ae_of_all P fun _ => mul_comm _ _)
    rw [htr] at ht
    exact ht.congr fun n => by rw [← sampleCrossMat_transpose X Z n ω]; rfl
  have hQZZ_inv_det : Tendsto (fun n => (sampleCrossMat Z Z n ω)⁻¹) atTop (𝓝 QZZ⁻¹) :=
    (Ch07.continuousAt_inv_of_posDef h.posDef_QZZ).tendsto.comp hQZZ_det_lim
  have hMhat_det_lim : Tendsto (breadHat2SLS X Z ω) atTop (𝓝 M_pop) :=
    tendsto_matMul (tendsto_matMul hQXZ_det_lim hQZZ_inv_det) hQZX_det_lim
  have hMhat_inv_det : Tendsto (fun n => (breadHat2SLS X Z ω n)⁻¹) atTop (𝓝 M_pop⁻¹) :=
    (Ch07.continuousAt_inv_of_posDef hM_pd).tendsto.comp hMhat_det_lim
  have hQZZ_boot_inm : TendstoInMeasure bootSeqMeasure
      (fun n q => sampleCrossMatBoot Z Z n ω (q n)) atTop (fun _ => QZZ) := by
    rw [Ch07.tendstoInMeasure_matrix_iff_entry]; intro a b
    rcases (hω.qzz a b).2 with ⟨r, hr0, htails⟩
    have hw := boot_wlln_of_tails (a := fun n (m : Fin n) => Z m.1 ω a * Z m.1 ω b)
      ((hω.qzz a b).1.congr fun n => by
        simp only [sampleCrossMat, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply,
          smul_eq_mul, ← Fin.sum_univ_eq_sum_range])
      (fun M => (htails M).congr fun n => by rw [← Fin.sum_univ_eq_sum_range]) hr0
    exact hw.congr (fun n => Eventually.of_forall fun q => by
      simp [sampleCrossMatBoot, Matrix.sum_apply])
      (Eventually.of_forall fun _ => rfl)
  have hQXZ_boot_inm : TendstoInMeasure bootSeqMeasure
      (fun n q => sampleCrossMatBoot X Z n ω (q n)) atTop (fun _ => QXZ) := by
    rw [Ch07.tendstoInMeasure_matrix_iff_entry]; intro a b
    rcases (hω.qxz a b).2 with ⟨r, hr0, htails⟩
    have hw := boot_wlln_of_tails (a := fun n (m : Fin n) => X m.1 ω a * Z m.1 ω b)
      ((hω.qxz a b).1.congr fun n => by
        simp only [sampleCrossMat, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply,
          smul_eq_mul, ← Fin.sum_univ_eq_sum_range])
      (fun M => (htails M).congr fun n => by rw [← Fin.sum_univ_eq_sum_range]) hr0
    exact hw.congr (fun n => Eventually.of_forall fun q => by
      simp [sampleCrossMatBoot, Matrix.sum_apply])
      (Eventually.of_forall fun _ => rfl)
  have hQZX_boot_inm : TendstoInMeasure bootSeqMeasure
      (fun n q => sampleCrossMatBoot Z X n ω (q n)) atTop (fun _ => QZX) := by
    rw [Ch07.tendstoInMeasure_matrix_iff_entry]; intro a b
    have ht := (Ch07.tendstoInMeasure_matrix_iff_entry.mp hQXZ_boot_inm) b a
    have htr : QXZ b a = QZX a b := by
      dsimp [QXZ, QZX, popCrossMat]
      exact integral_congr_ae (ae_of_all P fun _ => mul_comm _ _)
    rw [htr] at ht
    exact ht.congr (fun n => Eventually.of_forall fun q => by
      simp [sampleCrossMatBoot, Matrix.sum_apply, mul_comm])
      (Eventually.of_forall fun _ => rfl)
  have hQZY_boot_inm : TendstoInMeasure bootSeqMeasure
      (fun n q => sampleCrossBoot Z Y₁ n ω (q n)) atTop
      (fun _ => Ch07.popCross P (Z 0) (Y₁ 0)) := by
    rw [tendstoInMeasure_euclideanSpace_iff_coord]; intro a
    rcases (hω.qzy a).2 with ⟨r, hr0, htails⟩
    have hw := boot_wlln_of_tails (a := fun n (m : Fin n) => Y₁ m.1 ω * Z m.1 ω a)
      ((hω.qzy a).1.congr fun n => by
        have hsc := euclideanSpace_sum_apply (Finset.range n) (fun i => Y₁ i ω • Z i ω) a
        change (Ch07.sampleCross Z Y₁ n ω).ofLp a = _
        dsimp only [Ch07.sampleCross]
        rw [PiLp.smul_apply, hsc, ← Fin.sum_univ_eq_sum_range]
        simp only [PiLp.smul_apply, smul_eq_mul])
      (fun M => (htails M).congr fun n => by rw [← Fin.sum_univ_eq_sum_range]) hr0
    exact hw.congr (fun n => Eventually.of_forall fun q => by
      have hsc := euclideanSpace_sum_apply Finset.univ
        (fun i : Fin n => Y₁ (q n i).1 ω • Z (q n i).1 ω) a
      simp [sampleCrossBoot, hsc])
      (Eventually.of_forall fun _ => rfl)
  have hQZZ_boot_inv : TendstoInMeasure bootSeqMeasure
      (fun n q => (sampleCrossMatBoot Z Z n ω (q n))⁻¹) atTop (fun _ => QZZ⁻¹) :=
    tendstoInMeasure_comp_continuousAt_const (h := Inv.inv)
      (Ch07.continuousAt_inv_of_posDef h.posDef_QZZ) hQZZ_boot_inm
  have hMhat_boot_inm : TendstoInMeasure bootSeqMeasure
      (breadHat2SLSBoot X Z ω) atTop (fun _ => M_pop) :=
    tendstoInMeasure_matMul_const
      (tendstoInMeasure_matMul_const hQXZ_boot_inm hQZZ_boot_inv) hQZX_boot_inm
  have hMhat_boot_inv : TendstoInMeasure bootSeqMeasure
      (fun n q => (breadHat2SLSBoot X Z ω n q)⁻¹) atTop (fun _ => M_pop⁻¹) :=
    tendstoInMeasure_comp_continuousAt_const (h := Inv.inv)
      (Ch07.continuousAt_inv_of_posDef hM_pd) hMhat_boot_inm
  have hGhat_boot_inm : TendstoInMeasure bootSeqMeasure
      (gainHat2SLSBoot X Z ω) atTop (fun _ => G_pop) :=
    tendstoInMeasure_matMul_const
      (tendstoInMeasure_matMul_const hMhat_boot_inv hQXZ_boot_inm) hQZZ_boot_inv
  have hβhat_boot_inm : TendstoInMeasure bootSeqMeasure
      (fun n q => twoSLSEstimatorBoot Y₁ X Z n ω (q n)) atTop (fun _ => β) := by
    have hm := tendstoInMeasure_matVec_const hGhat_boot_inm hQZY_boot_inm
    have hM_det : IsUnit M_pop.det := (Matrix.isUnit_iff_isUnit_det _).mp hM_pd.isUnit
    have hlim_β : WithLp.toLp 2 (G_pop *ᵥ (Ch07.popCross P (Z 0) (Y₁ 0)).ofLp) = β := by
      ext a
      change (G_pop *ᵥ (Ch07.popCross P (Z 0) (Y₁ 0)).ofLp) a = β a
      rw [hQZY_eq, Matrix.mulVec_mulVec]
      have hassoc : G_pop * QZX = M_pop⁻¹ * M_pop := by
        dsimp [G_pop, M_pop]; simp only [Matrix.mul_assoc]
      rw [hassoc, Matrix.nonsing_inv_mul _ hM_det, Matrix.one_mulVec]
    rw [hlim_β] at hm
    exact hm.congr (fun _ => Eventually.of_forall fun _ => rfl)
      (Eventually.of_forall fun _ => rfl)
  exact ⟨hQZZ_det_lim, hQXZ_det_lim, hQZX_det_lim, hQZZ_inv_det, hMhat_det_lim, hMhat_inv_det,
    hQZZ_boot_inm, hQXZ_boot_inm, hQZX_boot_inm, hQZZ_boot_inv, hMhat_boot_inm, hMhat_boot_inv,
    hGhat_boot_inm, hβhat_boot_inm⟩

private lemma boot_hahn_rem_of_sllnBundle {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k ℓ : ℕ}
    {Y₁ : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)} {β : EuclideanSpace ℝ (Fin k)}
    (h : Assumption12_2 P Y₁ X Z β) {ω : Ω} (hω : SllnBundle12_2 P Y₁ X Z β ω) :
    TendstoInMeasure bootSeqMeasure (hahnRem2SLS Y₁ X Z ω) atTop (fun _ => 0) := by
  obtain ⟨_, hm_bar_lim, _⟩ := boot_mbar_and_cov_of_sllnBundle h hω
  obtain ⟨hQZZ_det_lim, hQXZ_det_lim, hQZX_det_lim, hQZZ_inv_det, hMhat_det_lim, hMhat_inv_det,
    hQZZ_boot_inm, hQXZ_boot_inm, hQZX_boot_inm, hQZZ_boot_inv, hMhat_boot_inm, hMhat_boot_inv,
    _, _⟩ := boot_cross_wlln_of_sllnBundle h hω
  have hM_pd : (popCrossMat P (X 0) (Z 0) * (popCrossMat P (Z 0) (Z 0))⁻¹ *
      popCrossMat P (Z 0) (X 0)).PosDef := posDef_bread2SLS h.posDef_QZZ h.rank_QZX
  set m_bar := scoreMean2SLS Y₁ X Z ω
  have hm_norm_lim : Tendsto (fun n => ‖m_bar n‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using hm_bar_lim.norm
  set rate_n : ℕ → ℝ := fun n => ‖m_bar n‖ * Real.sqrt (n : ℝ)
  have hdZZ_inm : TendstoInMeasure bootSeqMeasure
      (fun n q => rate_n n • (sampleCrossMatBoot Z Z n ω (q n) - sampleCrossMat Z Z n ω))
      atTop (fun _ => 0) := by
    rw [Ch07.tendstoInMeasure_matrix_iff_entry]; intro a b
    refine tendstoInMeasure_of_l2_tendsto_zero
      (fun n => (Measurable.of_discrete (f := fun ι : Fin n → Fin n =>
        rate_n n * (sampleCrossMatBoot Z Z n ω ι a b - sampleCrossMat Z Z n ω a b))).comp
        (measurable_pi_apply n))
      (Eventually.of_forall fun n => (memLp_of_bootEval
        (f := fun ι : Fin n → Fin n =>
          rate_n n * (sampleCrossMatBoot Z Z n ω ι a b - sampleCrossMat Z Z n ω a b)) 2).integrable_sq) ?_
    have hmaj : Tendsto (fun n : ℕ =>
        ‖m_bar n‖ ^ 2 * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ‖Z i ω‖ ^ 4)) atTop (𝓝 0) := by
      simpa using (hm_norm_lim.pow 2).mul hω.z4
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmaj
      (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_ne : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hfn_eq : (fun q : BootSeqSpace =>
        (rate_n n * (sampleCrossMatBoot Z Z n ω (q n) a b - sampleCrossMat Z Z n ω a b)) ^ 2) =
        fun q => (rate_n n) ^ 2 *
          (((n : ℝ)⁻¹ * ∑ i : Fin n, Z (q n i).1 ω a * Z (q n i).1 ω b) -
            ((n : ℝ)⁻¹ * ∑ m : Fin n, Z m.1 ω a * Z m.1 ω b)) ^ 2 := by
      ext q
      simp only [sampleCrossMatBoot, sampleCrossMat, Matrix.smul_apply, Matrix.sum_apply,
        Matrix.of_apply, smul_eq_mul, ← Fin.sum_univ_eq_sum_range]
      ring
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    rw [integral_congr_ae (ae_of_all _ (congrFun hfn_eq)), integral_const_mul]
    have hrate_sq : (rate_n n) ^ 2 * (n : ℝ)⁻¹ = ‖m_bar n‖ ^ 2 := by
      dsimp [rate_n]; rw [mul_pow, Real.sq_sqrt hn_pos.le]; field_simp [hn_pos.ne']
    calc (rate_n n) ^ 2 * ∫ q, (((n : ℝ)⁻¹ * ∑ i : Fin n, Z (q n i).1 ω a * Z (q n i).1 ω b) -
            ((n : ℝ)⁻¹ * ∑ m : Fin n, Z m.1 ω a * Z m.1 ω b)) ^ 2 ∂bootSeqMeasure
        ≤ (rate_n n) ^ 2 * ((n : ℝ)⁻¹ * ((n : ℝ)⁻¹ * ∑ m : Fin n,
            (Z m.1 ω a * Z m.1 ω b) ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (boot_mean_sq_diff_le hn_ne (fun m => Z m.1 ω a * Z m.1 ω b)) (sq_nonneg _)
      _ = ‖m_bar n‖ ^ 2 * ((n : ℝ)⁻¹ * ∑ m : Fin n, (Z m.1 ω a * Z m.1 ω b) ^ 2) := by
          rw [← mul_assoc, hrate_sq]
      _ ≤ ‖m_bar n‖ ^ 2 * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ‖Z i ω‖ ^ 4) := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun m _ => ?_) (inv_nonneg.mpr hn_pos.le)) (sq_nonneg _)
          have hab : |Z m.1 ω a * Z m.1 ω b| ≤ ‖Z m.1 ω‖ ^ 2 := by
            rw [abs_mul, sq]
            exact mul_le_mul (PiLp.norm_apply_le (Z m.1 ω) a) (PiLp.norm_apply_le (Z m.1 ω) b)
              (abs_nonneg _) (norm_nonneg _)
          have hp := pow_le_pow_left₀ (abs_nonneg _) hab 2
          rw [sq_abs] at hp
          linarith [show (‖Z m.1 ω‖ ^ 2) ^ 2 = ‖Z m.1 ω‖ ^ 4 by ring]
  have hdXZ_inm : TendstoInMeasure bootSeqMeasure
      (fun n q => rate_n n • (sampleCrossMatBoot X Z n ω (q n) - sampleCrossMat X Z n ω))
      atTop (fun _ => 0) := by
    rw [Ch07.tendstoInMeasure_matrix_iff_entry]; intro a b
    refine tendstoInMeasure_of_l2_tendsto_zero
      (fun n => (Measurable.of_discrete (f := fun ι : Fin n → Fin n =>
        rate_n n * (sampleCrossMatBoot X Z n ω ι a b - sampleCrossMat X Z n ω a b))).comp
        (measurable_pi_apply n))
      (Eventually.of_forall fun n => (memLp_of_bootEval
        (f := fun ι : Fin n → Fin n =>
          rate_n n * (sampleCrossMatBoot X Z n ω ι a b - sampleCrossMat X Z n ω a b)) 2).integrable_sq) ?_
    have hmaj : Tendsto (fun n : ℕ =>
        ‖m_bar n‖ ^ 2 * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ‖Z i ω‖ ^ 2 * ‖X i ω‖ ^ 2))
        atTop (𝓝 0) := by
      simpa using (hm_norm_lim.pow 2).mul hω.z2x2.1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmaj
      (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_ne : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hfn_eq : (fun q : BootSeqSpace =>
        (rate_n n * (sampleCrossMatBoot X Z n ω (q n) a b - sampleCrossMat X Z n ω a b)) ^ 2) =
        fun q => (rate_n n) ^ 2 *
          (((n : ℝ)⁻¹ * ∑ i : Fin n, X (q n i).1 ω a * Z (q n i).1 ω b) -
            ((n : ℝ)⁻¹ * ∑ m : Fin n, X m.1 ω a * Z m.1 ω b)) ^ 2 := by
      ext q
      simp only [sampleCrossMatBoot, sampleCrossMat, Matrix.smul_apply, Matrix.sum_apply,
        Matrix.of_apply, smul_eq_mul, ← Fin.sum_univ_eq_sum_range]
      ring
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    rw [integral_congr_ae (ae_of_all _ (congrFun hfn_eq)), integral_const_mul]
    have hrate_sq : (rate_n n) ^ 2 * (n : ℝ)⁻¹ = ‖m_bar n‖ ^ 2 := by
      dsimp [rate_n]; rw [mul_pow, Real.sq_sqrt hn_pos.le]; field_simp [hn_pos.ne']
    calc (rate_n n) ^ 2 * ∫ q, (((n : ℝ)⁻¹ * ∑ i : Fin n, X (q n i).1 ω a * Z (q n i).1 ω b) -
            ((n : ℝ)⁻¹ * ∑ m : Fin n, X m.1 ω a * Z m.1 ω b)) ^ 2 ∂bootSeqMeasure
        ≤ (rate_n n) ^ 2 * ((n : ℝ)⁻¹ * ((n : ℝ)⁻¹ * ∑ m : Fin n,
            (X m.1 ω a * Z m.1 ω b) ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (boot_mean_sq_diff_le hn_ne (fun m => X m.1 ω a * Z m.1 ω b)) (sq_nonneg _)
      _ = ‖m_bar n‖ ^ 2 * ((n : ℝ)⁻¹ * ∑ m : Fin n, (X m.1 ω a * Z m.1 ω b) ^ 2) := by
          rw [← mul_assoc, hrate_sq]
      _ ≤ ‖m_bar n‖ ^ 2 * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ‖Z i ω‖ ^ 2 * ‖X i ω‖ ^ 2) := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun m _ => ?_) (inv_nonneg.mpr hn_pos.le)) (sq_nonneg _)
          have hab : |X m.1 ω a * Z m.1 ω b| ≤ ‖X m.1 ω‖ * ‖Z m.1 ω‖ := by
            rw [abs_mul]
            exact mul_le_mul (PiLp.norm_apply_le (X m.1 ω) a) (PiLp.norm_apply_le (Z m.1 ω) b)
              (abs_nonneg _) (norm_nonneg _)
          have hp := pow_le_pow_left₀ (abs_nonneg _) hab 2
          rw [sq_abs] at hp
          linarith [show (‖X m.1 ω‖ * ‖Z m.1 ω‖) ^ 2 = ‖Z m.1 ω‖ ^ 2 * ‖X m.1 ω‖ ^ 2 by ring]
  have hdZX_inm : TendstoInMeasure bootSeqMeasure
      (fun n q => rate_n n • (sampleCrossMatBoot Z X n ω (q n) - sampleCrossMat Z X n ω))
      atTop (fun _ => 0) := by
    rw [Ch07.tendstoInMeasure_matrix_iff_entry]; intro a b
    exact ((Ch07.tendstoInMeasure_matrix_iff_entry.mp hdXZ_inm) b a).congr
      (fun n => Eventually.of_forall fun q => by
        simp [sampleCrossMatBoot, sampleCrossMat, Matrix.sum_apply, mul_comm])
      (Eventually.of_forall fun _ => rfl)
  have hdZZ_inv_inm := tendstoInMeasure_scaled_inv_diff h.posDef_QZZ
    hQZZ_det_lim hQZZ_boot_inm hdZZ_inm
  have hdMhat_inm := tendstoInMeasure_scaled_mul3_diff
    hQXZ_det_lim hQZZ_inv_det hQZX_det_lim
    hQXZ_boot_inm hQZZ_boot_inv hQZX_boot_inm
    hdXZ_inm hdZZ_inv_inm hdZX_inm
  have hdMhat_inv_inm := tendstoInMeasure_scaled_inv_diff hM_pd
    hMhat_det_lim hMhat_boot_inm hdMhat_inm
  have hdGhat_inm := tendstoInMeasure_scaled_mul3_diff
    hMhat_inv_det hQXZ_det_lim hQZZ_inv_det
    hMhat_boot_inv hQXZ_boot_inm hQZZ_boot_inv
    hdMhat_inv_inm hdXZ_inm hdZZ_inv_inm
  rw [tendstoInMeasure_euclideanSpace_iff_coord]; intro a
  have hsum_abs_inm : TendstoInMeasure bootSeqMeasure
      (fun n q => ∑ b : Fin ℓ,
        |(rate_n n • (gainHat2SLSBoot X Z ω n q - gainHat2SLS X Z ω n)) a b|)
      atTop (fun _ => 0) := by
    have hvec_inm : TendstoInMeasure bootSeqMeasure
        (fun n q => WithLp.toLp 2 fun b : Fin ℓ =>
          (rate_n n • (gainHat2SLSBoot X Z ω n q - gainHat2SLS X Z ω n)) a b)
        atTop (fun _ => 0) := by
      rw [tendstoInMeasure_euclideanSpace_iff_coord]; intro b
      exact (Ch07.tendstoInMeasure_matrix_iff_entry.mp hdGhat_inm) a b
    let sumAbs : EuclideanSpace ℝ (Fin ℓ) → ℝ := fun v => ∑ b : Fin ℓ, |v b|
    have hsa_cont : Continuous sumAbs :=
      continuous_finsetSum Finset.univ fun b _ => (PiLp.continuous_apply 2 _ b).abs
    have hm := tendstoInMeasure_comp_continuousAt_const (h := sumAbs) hsa_cont.continuousAt hvec_inm
    have h0 : sumAbs 0 = 0 := by simp [sumAbs]
    rw [h0] at hm
    exact hm.congr (fun _ => Eventually.of_forall fun _ => rfl)
      (Eventually.of_forall fun _ => rfl)
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hb := (tendstoInMeasure_iff_norm.mp hsum_abs_inm) ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
    (fun _ => zero_le) fun n => measure_mono fun q hq => ?_
  have hle : |hahnRem2SLS Y₁ X Z ω n q a| ≤
      ∑ b : Fin ℓ, |(rate_n n • (gainHat2SLSBoot X Z ω n q - gainHat2SLS X Z ω n)) a b| := by
    dsimp only [hahnRem2SLS, rate_n]
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    simp only [abs_mul, abs_of_nonneg (norm_nonneg _)]
    have hmb : |m_bar n b| ≤ ‖m_bar n‖ := PiLp.norm_apply_le (m_bar n) b
    have hnonneg :
        0 ≤ |Real.sqrt (n : ℝ)| * |gainHat2SLSBoot X Z ω n q a b - gainHat2SLS X Z ω n a b| :=
      mul_nonneg (abs_nonneg _) (abs_nonneg _)
    have hm := mul_le_mul_of_nonneg_left hmb hnonneg
    linarith
  have hnn : 0 ≤ ∑ b : Fin ℓ,
      |(rate_n n • (gainHat2SLSBoot X Z ω n q - gainHat2SLS X Z ω n)) a b| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  simp only [Set.mem_ofPred_eq, PiLp.zero_apply, sub_zero,
    Real.norm_eq_abs] at hq ⊢
  rw [abs_of_nonneg hnn]
  exact hq.trans hle

private lemma boot_2sls_clt_of_sllnBundle {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k ℓ : ℕ}
    {Y₁ : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)} {β : EuclideanSpace ℝ (Fin k)}
    (h : Assumption12_2 P Y₁ X Z β) {ω : Ω} (hω : SllnBundle12_2 P Y₁ X Z β ω) :
    TendstoInDistribution
      (fun (n : ℕ) (q : BootSeqSpace) =>
        Real.sqrt (n : ℝ) • (twoSLSEstimatorBoot Y₁ X Z n ω (q n) - twoSLSEstimator Y₁ X Z n ω))
      atTop (id : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
      (fun _ => bootSeqMeasure)
      (multivariateGaussian 0 (asympVar2SLS P (Y₁ 0) (X 0) (Z 0) β)) := by
  have hS_clt := boot_score_clt_of_sllnBundle h hω
  obtain ⟨_, _, _, _, hMhat_det_lim, _, _, _, _, _, hMhat_boot_inm, _, hGhat_boot_inm, _⟩ :=
    boot_cross_wlln_of_sllnBundle h hω
  have hRhahn_inm := boot_hahn_rem_of_sllnBundle h hω
  set QZZ := popCrossMat P (Z 0) (Z 0)
  set QXZ := popCrossMat P (X 0) (Z 0)
  set QZX := popCrossMat P (Z 0) (X 0)
  set M_pop := QXZ * QZZ⁻¹ * QZX
  set Ω_mat := scoreCov2SLS P (Y₁ 0) (X 0) (Z 0) β
  set V_β := asympVar2SLS P (Y₁ 0) (X 0) (Z 0) β
  set G_pop : Matrix (Fin k) (Fin ℓ) ℝ := M_pop⁻¹ * QXZ * QZZ⁻¹
  have hM_pd : M_pop.PosDef := posDef_bread2SLS h.posDef_QZZ h.rank_QZX
  let matToVec : Matrix (Fin k) (Fin ℓ) ℝ → EuclideanSpace ℝ (Fin k × Fin ℓ) :=
    fun A => WithLp.toLp 2 fun p => A p.1 p.2
  have hB_inm : TendstoInMeasure bootSeqMeasure
      (fun n q => matToVec (gainHat2SLSBoot X Z ω n q))
      atTop (fun _ => matToVec G_pop) := by
    rw [tendstoInMeasure_euclideanSpace_iff_coord]; intro p
    exact (Ch07.tendstoInMeasure_matrix_iff_entry.mp hGhat_boot_inm) p.1 p.2
  have hB_aem : ∀ n, AEMeasurable (fun q : BootSeqSpace => matToVec (gainHat2SLSBoot X Z ω n q))
      bootSeqMeasure := fun n =>
    ((Measurable.of_discrete (f := fun ι : Fin n → Fin n =>
      matToVec ((sampleCrossMatBoot X Z n ω ι * (sampleCrossMatBoot Z Z n ω ι)⁻¹ *
        sampleCrossMatBoot Z X n ω ι)⁻¹ * sampleCrossMatBoot X Z n ω ι *
        (sampleCrossMatBoot Z Z n ω ι)⁻¹))).comp (measurable_pi_apply n)).aemeasurable
  let action : EuclideanSpace ℝ (Fin ℓ) × EuclideanSpace ℝ (Fin k × Fin ℓ) →
      EuclideanSpace ℝ (Fin k) :=
    fun p => WithLp.toLp 2 ((Matrix.of fun a b => p.2 (a, b)) *ᵥ p.1.ofLp)
  have hact_cont : Continuous action := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a => ?_)
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    exact continuous_finsetSum Finset.univ fun b _ =>
      ((PiLp.continuous_apply 2 _ (a, b)).comp continuous_snd).mul
        ((PiLp.continuous_apply 2 _ b).comp continuous_fst)
  have hmain_clt := hS_clt.continuous_comp_prodMk_of_tendstoInMeasure_const
    hact_cont hB_inm hB_aem
  let W_boot : ℕ → BootSeqSpace → EuclideanSpace ℝ (Fin k) :=
    fun n q => Real.sqrt (n : ℝ) •
      (twoSLSEstimatorBoot Y₁ X Z n ω (q n) - twoSLSEstimator Y₁ X Z n ω)
  let R_tot : ℕ → BootSeqSpace → EuclideanSpace ℝ (Fin k) :=
    fun n q => W_boot n q - action (scoreBoot2SLS Y₁ X Z ω n q, matToVec (gainHat2SLSBoot X Z ω n q))
  have hdet_Mhat_det : Tendsto (fun n => (breadHat2SLS X Z ω n).det) atTop (𝓝 M_pop.det) :=
    (continuous_id.matrix_det.tendsto M_pop).comp hMhat_det_lim
  have hev_Mhat_unit : ∀ᶠ n in atTop, IsUnit (breadHat2SLS X Z ω n).det := by
    filter_upwards [hdet_Mhat_det.eventually (Ioi_mem_nhds (half_lt_self hM_pd.det_pos))]
      with n hn
    exact Ne.isUnit (by linarith [hM_pd.det_pos])
  have hdet_Mhat_boot : TendstoInMeasure bootSeqMeasure
      (fun n q => (breadHat2SLSBoot X Z ω n q).det) atTop (fun _ => M_pop.det) :=
    tendstoInMeasure_comp_continuousAt_const (h := Matrix.det)
      continuous_id.matrix_det.continuousAt hMhat_boot_inm
  have hRtot_inm : TendstoInMeasure bootSeqMeasure R_tot atTop (fun _ => 0) := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have h1 := (tendstoInMeasure_iff_norm.mp hRhahn_inm) ε hε
    have h2 := (tendstoInMeasure_iff_norm.mp hdet_Mhat_boot)
      (M_pop.det / 2) (half_pos hM_pd.det_pos)
    have hsum : Tendsto (fun n =>
        bootSeqMeasure {q | ε ≤ ‖hahnRem2SLS Y₁ X Z ω n q - 0‖} +
          bootSeqMeasure {q | M_pop.det / 2 ≤ ‖(breadHat2SLSBoot X Z ω n q).det - M_pop.det‖})
        atTop (𝓝 0) := by simpa using h1.add h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop 1, hev_Mhat_unit] with n hn1 hM_det_u
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hFOC : gainHat2SLS X Z ω n *ᵥ (scoreMean2SLS Y₁ X Z ω n).ofLp = 0 := by
      have hm_zy : (scoreMean2SLS Y₁ X Z ω n).ofLp =
          (Ch07.sampleCross Z Y₁ n ω).ofLp -
            sampleCrossMat Z X n ω *ᵥ (twoSLSEstimator Y₁ X Z n ω).ofLp := by
        ext c
        have hsc1 := euclideanSpace_sum_apply Finset.univ
          (fun m : Fin n => scoreVec2SLS Y₁ X Z ω n m) c
        have hsc2 := euclideanSpace_sum_apply (Finset.range n) (fun i => Y₁ i ω • Z i ω) c
        change (scoreMean2SLS Y₁ X Z ω n).ofLp c =
          (Ch07.sampleCross Z Y₁ n ω).ofLp c -
            (sampleCrossMat Z X n ω *ᵥ (twoSLSEstimator Y₁ X Z n ω).ofLp) c
        dsimp only [scoreMean2SLS, Ch07.sampleCross]
        rw [PiLp.smul_apply, PiLp.smul_apply, hsc1, hsc2]
        dsimp only [scoreVec2SLS]
        rw [Fin.sum_univ_eq_sum_range (fun i => (twoSLSResidual Y₁ X Z n i ω • Z i ω).ofLp c) n]
        simp only [twoSLSResidual, sampleCrossMat, PiLp.smul_apply, Matrix.mulVec,
          dotProduct, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul,
          Finset.mul_sum, Finset.sum_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
        rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hb : ∑ b : Fin k, (n : ℝ)⁻¹ * (Z i ω c * X i ω b) * twoSLSEstimator Y₁ X Z n ω b =
            (n : ℝ)⁻¹ * ((∑ b : Fin k, twoSLSEstimator Y₁ X Z n ω b * X i ω b) * Z i ω c) := by
          rw [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ => by ring
        rw [hb]; ring
      have hG_ZX : gainHat2SLS X Z ω n * sampleCrossMat Z X n ω = 1 := by
        dsimp [gainHat2SLS, breadHat2SLS]
        have ha : (sampleCrossMat X Z n ω * (sampleCrossMat Z Z n ω)⁻¹ *
            sampleCrossMat Z X n ω)⁻¹ * sampleCrossMat X Z n ω *
            (sampleCrossMat Z Z n ω)⁻¹ * sampleCrossMat Z X n ω =
            (breadHat2SLS X Z ω n)⁻¹ * breadHat2SLS X Z ω n := by
          dsimp [breadHat2SLS]; simp only [Matrix.mul_assoc]
        rw [ha, Matrix.nonsing_inv_mul _ hM_det_u]
      rw [hm_zy, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hG_ZX, Matrix.one_mulVec]
      exact sub_self _
    have hsub : {q : BootSeqSpace | ε ≤ ‖R_tot n q - 0‖} ⊆
        {q | ε ≤ ‖hahnRem2SLS Y₁ X Z ω n q - 0‖} ∪
          {q | M_pop.det / 2 ≤ ‖(breadHat2SLSBoot X Z ω n q).det - M_pop.det‖} := by
      intro q hq
      by_contra hnot
      rw [Set.mem_union, not_or] at hnot
      have hclose : |(breadHat2SLSBoot X Z ω n q).det - M_pop.det| < M_pop.det / 2 := by
        simpa [Real.norm_eq_abs] using not_le.mp hnot.2
      have hMb_u : IsUnit (breadHat2SLSBoot X Z ω n q).det :=
        Ne.isUnit (by linarith [(abs_lt.mp hclose).1, hM_pd.det_pos])
      have hZYb_decomp : (sampleCrossBoot Z Y₁ n ω (q n)).ofLp =
          sampleCrossMatBoot Z X n ω (q n) *ᵥ (twoSLSEstimator Y₁ X Z n ω).ofLp +
            ((n : ℝ)⁻¹ • ∑ i : Fin n, scoreVec2SLS Y₁ X Z ω n (q n i)).ofLp := by
        ext c
        have hsc1 := euclideanSpace_sum_apply Finset.univ
          (fun i : Fin n => Y₁ (q n i).1 ω • Z (q n i).1 ω) c
        have hsc2 := euclideanSpace_sum_apply Finset.univ
          (fun i : Fin n => scoreVec2SLS Y₁ X Z ω n (q n i)) c
        dsimp only [sampleCrossBoot, Pi.add_apply]
        rw [PiLp.smul_apply, PiLp.smul_apply, hsc1, hsc2]
        simp only [scoreVec2SLS, twoSLSResidual, sampleCrossMatBoot, PiLp.smul_apply,
          Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply,
          smul_eq_mul, Finset.mul_sum, Finset.sum_mul, PiLp.inner_apply, RCLike.inner_apply,
          conj_trivial]
        rw [Finset.sum_comm, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hb : ∑ b : Fin k, (n : ℝ)⁻¹ * (Z (q n i).1 ω c * X (q n i).1 ω b) *
            twoSLSEstimator Y₁ X Z n ω b =
            (n : ℝ)⁻¹ * ((∑ b : Fin k, twoSLSEstimator Y₁ X Z n ω b * X (q n i).1 ω b) *
              Z (q n i).1 ω c) := by
          rw [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ => by ring
        rw [hb]; ring
      have hGb_ZX : gainHat2SLSBoot X Z ω n q * sampleCrossMatBoot Z X n ω (q n) = 1 := by
        dsimp [gainHat2SLSBoot]
        have ha : (breadHat2SLSBoot X Z ω n q)⁻¹ * sampleCrossMatBoot X Z n ω (q n) *
            (sampleCrossMatBoot Z Z n ω (q n))⁻¹ * sampleCrossMatBoot Z X n ω (q n) =
            (breadHat2SLSBoot X Z ω n q)⁻¹ * breadHat2SLSBoot X Z ω n q := by
          dsimp [breadHat2SLSBoot]; simp only [Matrix.mul_assoc]
        rw [ha, Matrix.nonsing_inv_mul _ hMb_u]
      have hdiff_βb : twoSLSEstimatorBoot Y₁ X Z n ω (q n) - twoSLSEstimator Y₁ X Z n ω =
          WithLp.toLp 2 (gainHat2SLSBoot X Z ω n q *ᵥ
            ((n : ℝ)⁻¹ • ∑ i : Fin n, scoreVec2SLS Y₁ X Z ω n (q n i)).ofLp) := by
        ext a
        simp only [twoSLSEstimatorBoot, gainHat2SLSBoot, breadHat2SLSBoot, PiLp.sub_apply]
        change (gainHat2SLSBoot X Z ω n q *ᵥ (sampleCrossBoot Z Y₁ n ω (q n)).ofLp) a -
          twoSLSEstimator Y₁ X Z n ω a = _
        rw [hZYb_decomp, Matrix.mulVec_add, Matrix.mulVec_mulVec, hGb_ZX, Matrix.one_mulVec,
          Pi.add_apply, add_sub_cancel_left]
        rfl
      have hscore_split :
          Real.sqrt (n : ℝ) • ((n : ℝ)⁻¹ • ∑ i : Fin n, scoreVec2SLS Y₁ X Z ω n (q n i)) =
            scoreBoot2SLS Y₁ X Z ω n q + Real.sqrt (n : ℝ) • scoreMean2SLS Y₁ X Z ω n := by
        ext c
        have hsc1 := euclideanSpace_sum_apply Finset.univ
          (fun i : Fin n => scoreVec2SLS Y₁ X Z ω n (q n i)) c
        have hsc2 := euclideanSpace_sum_apply Finset.univ
          (fun i : Fin n => scoreVec2SLS Y₁ X Z ω n (q n i) - scoreMean2SLS Y₁ X Z ω n) c
        change (Real.sqrt (n : ℝ) • ((n : ℝ)⁻¹ • ∑ i : Fin n,
            scoreVec2SLS Y₁ X Z ω n (q n i))).ofLp c =
          (scoreBoot2SLS Y₁ X Z ω n q).ofLp c +
            (Real.sqrt (n : ℝ) • scoreMean2SLS Y₁ X Z ω n).ofLp c
        dsimp only [scoreBoot2SLS]
        rw [PiLp.smul_apply, PiLp.smul_apply, PiLp.smul_apply, PiLp.smul_apply, hsc1, hsc2]
        simp only [PiLp.sub_apply, smul_eq_mul, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hp : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
        have hsqn : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
        have hsq : Real.sqrt (n : ℝ) * (n : ℝ)⁻¹ = (Real.sqrt (n : ℝ))⁻¹ := by
          field_simp [hn_pos.ne', hp.ne']
          exact hsqn
        rw [← mul_assoc, hsq, mul_sub]
        have hsn : (Real.sqrt (n : ℝ))⁻¹ * ((n : ℝ) * scoreMean2SLS Y₁ X Z ω n c) =
            Real.sqrt (n : ℝ) * scoreMean2SLS Y₁ X Z ω n c := by
          field_simp [hp.ne']
          rw [hsqn]
        rw [hsn, sub_add_cancel]
      have hR_eq : R_tot n q = hahnRem2SLS Y₁ X Z ω n q := by
        have hW_eq : (W_boot n q).ofLp =
            gainHat2SLSBoot X Z ω n q *ᵥ (scoreBoot2SLS Y₁ X Z ω n q).ofLp +
              (Real.sqrt (n : ℝ) • gainHat2SLSBoot X Z ω n q) *ᵥ
                (scoreMean2SLS Y₁ X Z ω n).ofLp := by
          have hWeq0 : W_boot n q = Real.sqrt (n : ℝ) •
              (twoSLSEstimatorBoot Y₁ X Z n ω (q n) - twoSLSEstimator Y₁ X Z n ω) := rfl
          rw [hWeq0, hdiff_βb]
          have hsmul_mv : (Real.sqrt (n : ℝ) • WithLp.toLp 2
              (gainHat2SLSBoot X Z ω n q *ᵥ
                ((n : ℝ)⁻¹ • ∑ i : Fin n, scoreVec2SLS Y₁ X Z ω n (q n i)).ofLp)).ofLp =
              gainHat2SLSBoot X Z ω n q *ᵥ
                (Real.sqrt (n : ℝ) •
                  ((n : ℝ)⁻¹ • ∑ i : Fin n, scoreVec2SLS Y₁ X Z ω n (q n i))).ofLp := by
            change Real.sqrt (n : ℝ) • (gainHat2SLSBoot X Z ω n q *ᵥ
                ((n : ℝ)⁻¹ • ∑ i : Fin n, scoreVec2SLS Y₁ X Z ω n (q n i)).ofLp) =
              gainHat2SLSBoot X Z ω n q *ᵥ
                (Real.sqrt (n : ℝ) •
                  ((n : ℝ)⁻¹ • ∑ i : Fin n, scoreVec2SLS Y₁ X Z ω n (q n i)).ofLp)
            exact (Matrix.mulVec_smul _ _ _).symm
          rw [hsmul_mv, hscore_split, WithLp.ofLp_add, Matrix.mulVec_add]
          congr 1
          change gainHat2SLSBoot X Z ω n q *ᵥ
              (Real.sqrt (n : ℝ) • (scoreMean2SLS Y₁ X Z ω n).ofLp) =
            (Real.sqrt (n : ℝ) • gainHat2SLSBoot X Z ω n q) *ᵥ
              (scoreMean2SLS Y₁ X Z ω n).ofLp
          rw [Matrix.mulVec_smul, Matrix.smul_mulVec]
        have hFOC_s : (Real.sqrt (n : ℝ) • gainHat2SLS X Z ω n) *ᵥ
            (scoreMean2SLS Y₁ X Z ω n).ofLp = 0 := by
          rw [Matrix.smul_mulVec, hFOC, smul_zero]
        ext a
        have hact_eq :
            (action (scoreBoot2SLS Y₁ X Z ω n q, matToVec (gainHat2SLSBoot X Z ω n q))).ofLp a =
              (gainHat2SLSBoot X Z ω n q *ᵥ (scoreBoot2SLS Y₁ X Z ω n q).ofLp) a := by
          simp [action, matToVec, Matrix.mulVec, dotProduct]
        change (W_boot n q).ofLp a -
            (action (scoreBoot2SLS Y₁ X Z ω n q, matToVec (gainHat2SLSBoot X Z ω n q))).ofLp a =
          ((Real.sqrt (n : ℝ) • (gainHat2SLSBoot X Z ω n q - gainHat2SLS X Z ω n)) *ᵥ
            (scoreMean2SLS Y₁ X Z ω n).ofLp) a
        rw [hW_eq, hact_eq, smul_sub, Matrix.sub_mulVec, hFOC_s, sub_zero]
        dsimp only [Pi.add_apply]; ring
      rw [Set.mem_ofPred_eq, hR_eq] at hq
      exact hnot.1 hq
    exact (measure_mono hsub).trans (measure_union_le _ _)
  have hW_meas : ∀ n, Measurable (W_boot n) := fun n =>
    (Measurable.of_discrete (f := fun ι : Fin n → Fin n =>
      Real.sqrt (n : ℝ) • (twoSLSEstimatorBoot Y₁ X Z n ω ι - twoSLSEstimator Y₁ X Z n ω))).comp
      (measurable_pi_apply n)
  have hRtot_aem : ∀ n, AEMeasurable (R_tot n) bootSeqMeasure := fun n =>
    (hW_meas n).aemeasurable.sub (hmain_clt.forall_aemeasurable n)
  have hsum_clt := hmain_clt.add_of_tendstoInMeasure_const hRtot_inm hRtot_aem
  have hlhs_W : (fun n => (fun q =>
      action (scoreBoot2SLS Y₁ X Z ω n q, matToVec (gainHat2SLSBoot X Z ω n q))) + R_tot n) =
      W_boot := by
    ext n q a; simp [R_tot]
  rw [hlhs_W] at hsum_clt
  let L_clm : EuclideanSpace ℝ (Fin ℓ) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    ProbabilityTheory.matrixToEuclideanCLMRect G_pop
  have hlim_L : (fun w : EuclideanSpace ℝ (Fin ℓ) => action (id w, matToVec G_pop) + 0) =
      L_clm := by
    ext w a
    simp only [action, matToVec, L_clm, id_eq, add_zero,
      ProbabilityTheory.ofLp_matrixToEuclideanCLMRect]
    rfl
  rw [hlim_L] at hsum_clt
  have hQZZinv_symm : (QZZ⁻¹)ᵀ = QZZ⁻¹ := by
    rw [← conjTranspose_eq_transpose_of_trivial]; exact h.posDef_QZZ.inv.isHermitian
  have hMinv_symm : (M_pop⁻¹)ᵀ = M_pop⁻¹ := by
    rw [← conjTranspose_eq_transpose_of_trivial]; exact hM_pd.inv.isHermitian
  have hG_tr : G_popᵀ = QZZ⁻¹ * QZX * M_pop⁻¹ := by
    dsimp [G_pop]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hQZZinv_symm, hMinv_symm,
      popCrossMat_transpose, ← Matrix.mul_assoc]
  have hV_eq : G_pop * Ω_mat * G_popᵀ = V_β := by
    rw [hG_tr]
    dsimp [G_pop, V_β, asympVar2SLS, QXZ, QZZ, QZX, M_pop, Ω_mat]
    simp only [Matrix.mul_assoc]
  have hmap_V : (multivariateGaussian 0 Ω_mat).map L_clm = multivariateGaussian 0 V_β := by
    rw [multivariateGaussian_map_clm L_clm 0 h.posDef_Ω.posSemidef, map_zero,
      clmToMatrix_matrixToEuclideanCLMRect, hV_eq]
  have : IsProbabilityMeasure ((multivariateGaussian 0 Ω_mat).map L_clm) :=
    isProbabilityMeasure_map_of_aemeasurable hsum_clt.aemeasurable_limit
  refine ⟨hsum_clt.forall_aemeasurable, aemeasurable_id, ?_⟩
  have hpt : (⟨(multivariateGaussian 0 Ω_mat).map L_clm, inferInstance⟩ :
      ProbabilityMeasure (EuclideanSpace ℝ (Fin k))) =
      ⟨(multivariateGaussian 0 V_β).map id, inferInstance⟩ := by
    apply Subtype.ext; dsimp; rw [Measure.map_id, hmap_V]
  rw [← hpt]; exact hsum_clt.tendsto

private lemma boot_2sls_cov_of_sllnBundle {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k ℓ : ℕ}
    {Y₁ : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)} {β : EuclideanSpace ℝ (Fin k)}
    (h : Assumption12_2 P Y₁ X Z β) {ω : Ω} (hω : SllnBundle12_2 P Y₁ X Z β ω) :
    TendstoInMeasure bootSeqMeasure
      (fun (n : ℕ) (q : BootSeqSpace) => varHat2SLSBoot Y₁ X Z n ω (q n))
      atTop (fun _ => asympVar2SLS P (Y₁ 0) (X 0) (Z 0) β) := by
  obtain ⟨_, _, _, _, _, _, _, hQXZ_boot_inm, hQZX_boot_inm, hQZZ_boot_inv, _, hMhat_boot_inv,
    _, hβhat_boot_inm⟩ := boot_cross_wlln_of_sllnBundle h hω
  set Ω_mat := scoreCov2SLS P (Y₁ 0) (X 0) (Z 0) β
  set V_β := asympVar2SLS P (Y₁ 0) (X 0) (Z 0) β
  let βhat_boot : ℕ → BootSeqSpace → EuclideanSpace ℝ (Fin k) :=
    fun n q => twoSLSEstimatorBoot Y₁ X Z n ω (q n)
  have hΩ_boot_inm : TendstoInMeasure bootSeqMeasure
      (fun n q => omegaHat2SLSBoot Y₁ X Z n ω (q n)) atTop (fun _ => Ω_mat) := by
    let Δb : ℕ → BootSeqSpace → ℝ := fun n q => ‖βhat_boot n q - β‖
    have hΔb_inm : TendstoInMeasure bootSeqMeasure Δb atTop (fun _ => 0) := by
      have hm := tendstoInMeasure_comp_continuousAt_const
        (h := fun v : EuclideanSpace ℝ (Fin k) => ‖v - β‖)
        (continuous_id.sub continuous_const).norm.continuousAt hβhat_boot_inm
      simpa [Δb] using hm
    rcases hω.z2xe.2 with ⟨r_Z2Xe, hr_Z2Xe, hZ2Xe_tails⟩
    let Z2Xe_b : ℕ → BootSeqSpace → ℝ := fun n q =>
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        ‖Z (q n i).1 ω‖ ^ 2 * ‖X (q n i).1 ω‖ * |structError Y₁ X β (q n i).1 ω|
    have hZ2Xe_b_inm : TendstoInMeasure bootSeqMeasure Z2Xe_b atTop
        (fun _ => ∫ ω', ‖Z 0 ω'‖ ^ 2 * ‖X 0 ω'‖ * |structError Y₁ X β 0 ω'| ∂P) :=
      boot_wlln_of_tails
        (a := fun n (m : Fin n) => ‖Z m.1 ω‖ ^ 2 * ‖X m.1 ω‖ * |structError Y₁ X β m.1 ω|)
        (hω.z2xe.1.congr fun n => by rw [← Fin.sum_univ_eq_sum_range])
        (fun M => (hZ2Xe_tails M).congr fun n => by rw [← Fin.sum_univ_eq_sum_range])
        hr_Z2Xe
    rcases hω.z2x2.2 with ⟨r_Z2X2, hr_Z2X2, hZ2X2_tails⟩
    let Z2X2_b : ℕ → BootSeqSpace → ℝ := fun n q =>
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖Z (q n i).1 ω‖ ^ 2 * ‖X (q n i).1 ω‖ ^ 2
    have hZ2X2_b_inm : TendstoInMeasure bootSeqMeasure Z2X2_b atTop
        (fun _ => ∫ ω', ‖Z 0 ω'‖ ^ 2 * ‖X 0 ω'‖ ^ 2 ∂P) :=
      boot_wlln_of_tails
        (a := fun n (m : Fin n) => ‖Z m.1 ω‖ ^ 2 * ‖X m.1 ω‖ ^ 2)
        (hω.z2x2.1.congr fun n => by rw [← Fin.sum_univ_eq_sum_range])
        (fun M => (hZ2X2_tails M).congr fun n => by rw [← Fin.sum_univ_eq_sum_range])
        hr_Z2X2
    let maj_b : ℕ → BootSeqSpace → ℝ := fun n q =>
      2 * Δb n q * Z2Xe_b n q + (Δb n q) ^ 2 * Z2X2_b n q
    have hmaj_b_inm : TendstoInMeasure bootSeqMeasure maj_b atTop (fun _ => 0) := by
      let comb : ℝ × (ℝ × ℝ) → ℝ := fun p => 2 * p.1 * p.2.1 + p.1 ^ 2 * p.2.2
      have hc : Continuous comb :=
        ((continuous_const.mul continuous_fst).mul (continuous_fst.comp continuous_snd)).add
          ((continuous_fst.pow 2).mul (continuous_snd.comp continuous_snd))
      have hm := tendstoInMeasure_comp_continuousAt_const (h := comb) hc.continuousAt
        (tendstoInMeasure_prodMk_const hΔb_inm
          (tendstoInMeasure_prodMk_const hZ2Xe_b_inm hZ2X2_b_inm))
      have h0 : comb (0, (∫ ω', ‖Z 0 ω'‖ ^ 2 * ‖X 0 ω'‖ * |structError Y₁ X β 0 ω'| ∂P,
          ∫ ω', ‖Z 0 ω'‖ ^ 2 * ‖X 0 ω'‖ ^ 2 ∂P)) = 0 := by simp [comb]
      rw [h0] at hm
      exact hm.congr (fun _ => Eventually.of_forall fun _ => rfl)
        (Eventually.of_forall fun _ => rfl)
    rw [Ch07.tendstoInMeasure_matrix_iff_entry]; intro a b
    rcases (hω.omega a b).2 with ⟨r_Ω, hr_Ω, hΩ_tails⟩
    let Ω_true_b : ℕ → BootSeqSpace → ℝ := fun n q =>
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        Z (q n i).1 ω a * Z (q n i).1 ω b * (structError Y₁ X β (q n i).1 ω) ^ 2
    have hΩ_true_inm : TendstoInMeasure bootSeqMeasure Ω_true_b atTop (fun _ => Ω_mat a b) :=
      boot_wlln_of_tails
        (a := fun n (m : Fin n) => Z m.1 ω a * Z m.1 ω b * (structError Y₁ X β m.1 ω) ^ 2)
        ((hω.omega a b).1.congr fun n => by rw [← Fin.sum_univ_eq_sum_range])
        (fun M => (hΩ_tails M).congr fun n => by rw [← Fin.sum_univ_eq_sum_range])
        hr_Ω
    have hrem_b : TendstoInMeasure bootSeqMeasure
        (fun n q => omegaHat2SLSBoot Y₁ X Z n ω (q n) a b - Ω_true_b n q)
        atTop (fun _ => 0) := by
      rw [tendstoInMeasure_iff_norm]; intro ε hε
      have hb := (tendstoInMeasure_iff_norm.mp hmaj_b_inm) ε hε
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
        (fun _ => zero_le) fun n => measure_mono fun q hq => ?_
      have hle : |omegaHat2SLSBoot Y₁ X Z n ω (q n) a b - Ω_true_b n q| ≤ maj_b n q := by
        simp only [omegaHat2SLSBoot, twoSLSResidualBoot, Ω_true_b, maj_b, Δb, Z2Xe_b, Z2X2_b,
          βhat_boot, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul]
        rw [← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)),
          ← Finset.sum_sub_distrib]
        have hstep1 := (Finset.abs_sum_le_sum_abs _ Finset.univ).trans
          (Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) =>
            abs_res_sq_zz_sub_le (Y₁ (q n i).1 ω) (X (q n i).1 ω)
              (twoSLSEstimatorBoot Y₁ X Z n ω (q n)) β (Z (q n i).1 ω) a b)
        have hstep2 : (n : ℝ)⁻¹ * ∑ i : Fin n,
            (2 * ‖twoSLSEstimatorBoot Y₁ X Z n ω (q n) - β‖ *
                (‖Z (q n i).1 ω‖ ^ 2 * ‖X (q n i).1 ω‖ * |structError Y₁ X β (q n i).1 ω|) +
              ‖twoSLSEstimatorBoot Y₁ X Z n ω (q n) - β‖ ^ 2 *
                (‖Z (q n i).1 ω‖ ^ 2 * ‖X (q n i).1 ω‖ ^ 2)) =
            2 * ‖twoSLSEstimatorBoot Y₁ X Z n ω (q n) - β‖ *
              ((n : ℝ)⁻¹ * ∑ i : Fin n,
                ‖Z (q n i).1 ω‖ ^ 2 * ‖X (q n i).1 ω‖ * |structError Y₁ X β (q n i).1 ω|) +
            ‖twoSLSEstimatorBoot Y₁ X Z n ω (q n) - β‖ ^ 2 *
              ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖Z (q n i).1 ω‖ ^ 2 * ‖X (q n i).1 ω‖ ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
        exact (mul_le_mul_of_nonneg_left hstep1 (inv_nonneg.mpr (Nat.cast_nonneg n))).trans
          (le_of_eq hstep2)
      have hnn : 0 ≤ maj_b n q := (abs_nonneg _).trans hle
      simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs] at hq ⊢
      rw [abs_of_nonneg hnn]
      exact hq.trans hle
    have hsum := tendstoInMeasure_comp_continuousAt_const
      (h := fun p : ℝ × ℝ => p.1 + p.2) (continuous_fst.add continuous_snd).continuousAt
      (tendstoInMeasure_prodMk_const hΩ_true_inm hrem_b)
    rw [add_zero] at hsum
    exact hsum.congr (fun n => Eventually.of_forall fun q => by dsimp; ring)
      (Eventually.of_forall fun _ => rfl)
  have hmid := tendstoInMeasure_matMul_const
    (tendstoInMeasure_matMul_const
      (tendstoInMeasure_matMul_const
        (tendstoInMeasure_matMul_const hQXZ_boot_inm hQZZ_boot_inv) hΩ_boot_inm)
      hQZZ_boot_inv) hQZX_boot_inm
  exact tendstoInMeasure_matMul_const (tendstoInMeasure_matMul_const hMhat_boot_inv hmid)
    hMhat_boot_inv

private lemma boot_pathwise_uniform_of_sllnBundle {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k ℓ : ℕ}
    {Y₁ : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)} {β : EuclideanSpace ℝ (Fin k)}
    (h : Assumption12_2 P Y₁ X Z β) {ω : Ω} (hω : SllnBundle12_2 P Y₁ X Z β ω) :
    Tendsto (fun n : ℕ =>
      ⨆ t : Fin k → ℝ,
        |(bootMeasure n).real {ι : Fin n → Fin n |
            ∀ j : Fin k, Real.sqrt (n : ℝ) *
              (twoSLSEstimatorBoot Y₁ X Z n ω ι j - twoSLSEstimator Y₁ X Z n ω j) ≤ t j} -
          (multivariateGaussian 0 (asympVar2SLS P (Y₁ 0) (X 0) (Z 0) β)).real
            {z : EuclideanSpace ℝ (Fin k) | ∀ j : Fin k, z j ≤ t j}|)
      atTop (𝓝 0) ∧
    (∀ j : Fin k, Tendsto (fun n : ℕ =>
      ⨆ x : ℝ,
        |(bootMeasure n).real {ι : Fin n → Fin n | tStat2SLSBoot Y₁ X Z j n ω ι ≤ x} -
          ProbabilityTheory.cdf (gaussianReal 0 1) x|)
      atTop (𝓝 0)) := by
  have hW_clt := boot_2sls_clt_of_sllnBundle h hω
  have hV_boot_inm := boot_2sls_cov_of_sllnBundle h hω
  set V_β := asympVar2SLS P (Y₁ 0) (X 0) (Z 0) β
  have hV_pd : V_β.PosDef := posDef_asympVar2SLS h
  have hΞ_id_law : HasLaw (id : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
      (multivariateGaussian 0 V_β) (multivariateGaussian 0 V_β) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hpart1_Q := tendsto_ciSup_box_of_tendstoInDistribution hV_pd hW_clt hΞ_id_law
  have hpart1_ω : Tendsto (fun n : ℕ =>
      ⨆ t : Fin k → ℝ,
        |(bootMeasure n).real {ι : Fin n → Fin n |
            ∀ j : Fin k, Real.sqrt (n : ℝ) *
              (twoSLSEstimatorBoot Y₁ X Z n ω ι j - twoSLSEstimator Y₁ X Z n ω j) ≤ t j} -
          (multivariateGaussian 0 V_β).real
            {z : EuclideanSpace ℝ (Fin k) | ∀ j : Fin k, z j ≤ t j}|)
      atTop (𝓝 0) := by
    refine hpart1_Q.congr fun n => ?_
    congr 1; ext t; congr 2
    have hmp := measurePreserving_bootEval n
    have hms : MeasurableSet {ι : Fin n → Fin n |
        ∀ j : Fin k, Real.sqrt (n : ℝ) *
          (twoSLSEstimatorBoot Y₁ X Z n ω ι j - twoSLSEstimator Y₁ X Z n ω j) ≤ t j} :=
      MeasurableSet.of_discrete
    simp only [measureReal_def]
    congr 1
    exact hmp.measure_preimage hms.nullMeasurableSet
  refine ⟨hpart1_ω, fun j => ?_⟩
  let W_boot : ℕ → BootSeqSpace → EuclideanSpace ℝ (Fin k) :=
    fun n q => Real.sqrt (n : ℝ) •
      (twoSLSEstimatorBoot Y₁ X Z n ω (q n) - twoSLSEstimator Y₁ X Z n ω)
  set vj : ℝ := V_β j j
  have hvj_pos : 0 < vj := posDef_diag_pos hV_pd j
  have hσj_pos : 0 < Real.sqrt vj := Real.sqrt_pos.mpr hvj_pos
  have hWj_clt : TendstoInDistribution (fun n q => W_boot n q j) atTop
      (fun z : EuclideanSpace ℝ (Fin k) => z j)
      (fun _ => bootSeqMeasure) (multivariateGaussian 0 V_β) :=
    hW_clt.continuous_comp (PiLp.continuous_apply 2 _ j)
  let se_boot : ℕ → BootSeqSpace → ℝ :=
    fun n q => Real.sqrt (varHat2SLSBoot Y₁ X Z n ω (q n) j j)
  have hse_inm : TendstoInMeasure bootSeqMeasure se_boot atTop (fun _ => Real.sqrt vj) := by
    have hvjj := (Ch07.tendstoInMeasure_matrix_iff_entry.mp hV_boot_inm) j j
    exact tendstoInMeasure_comp_continuousAt_const (h := Real.sqrt)
      Real.continuous_sqrt.continuousAt hvjj
  have hse_aem : ∀ n, AEMeasurable (se_boot n) bootSeqMeasure := fun n =>
    ((Measurable.of_discrete (f := fun ι : Fin n → Fin n =>
      Real.sqrt (varHat2SLSBoot Y₁ X Z n ω ι j j))).comp (measurable_pi_apply n)).aemeasurable
  let safeDiv : ℝ × ℝ → ℝ := fun p => p.1 / max p.2 (Real.sqrt vj / 2)
  have hsafediv_cont : Continuous safeDiv := by
    refine continuous_fst.div (continuous_snd.max continuous_const) fun p => ?_
    exact (lt_of_lt_of_le (half_pos hσj_pos) (le_max_right _ _)).ne'
  have hsafe_clt := hWj_clt.continuous_comp_prodMk_of_tendstoInMeasure_const
    hsafediv_cont hse_inm hse_aem
  let T_seq : ℕ → BootSeqSpace → ℝ := fun n q => tStat2SLSBoot Y₁ X Z j n ω (q n)
  let R_t : ℕ → BootSeqSpace → ℝ := fun n q => T_seq n q - safeDiv (W_boot n q j, se_boot n q)
  have hRt_inm : TendstoInMeasure bootSeqMeasure R_t atTop (fun _ => 0) := by
    rw [tendstoInMeasure_iff_norm]; intro ε hε
    have hb := (tendstoInMeasure_iff_norm.mp hse_inm) (Real.sqrt vj / 2) (half_pos hσj_pos)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
      (fun _ => zero_le) fun n => measure_mono fun q hq => ?_
    by_contra hlt
    have hclose : |se_boot n q - Real.sqrt vj| < Real.sqrt vj / 2 := by
      simpa [Real.norm_eq_abs] using not_le.mp hlt
    have hge : Real.sqrt vj / 2 ≤ se_boot n q := by linarith [(abs_lt.mp hclose).1]
    have h0 : R_t n q = 0 := by
      dsimp [R_t, T_seq, tStat2SLSBoot, safeDiv, W_boot, se_boot]
      rw [max_eq_left hge, sub_self]
    simp [h0, hε.not_ge] at hq
  have hT_meas : ∀ n, Measurable (T_seq n) := fun n =>
    (Measurable.of_discrete (f := fun ι : Fin n → Fin n => tStat2SLSBoot Y₁ X Z j n ω ι)).comp
      (measurable_pi_apply n)
  have hRt_aem : ∀ n, AEMeasurable (R_t n) bootSeqMeasure := fun n =>
    (hT_meas n).aemeasurable.sub (hsafe_clt.forall_aemeasurable n)
  have hT_raw := hsafe_clt.add_of_tendstoInMeasure_const hRt_inm hRt_aem
  have hlhs_T : (fun n => (fun q => safeDiv (W_boot n q j, se_boot n q)) + R_t n) = T_seq := by
    ext n q; dsimp [R_t]; ring
  rw [hlhs_T] at hT_raw
  have hlim_T_map : (multivariateGaussian 0 V_β).map
      (fun z : EuclideanSpace ℝ (Fin k) => safeDiv (z j, Real.sqrt vj) + 0) =
      gaussianReal 0 1 := by
    have hmax_eq : max (Real.sqrt vj) (Real.sqrt vj / 2) = Real.sqrt vj :=
      max_eq_left (half_lt_self hσj_pos).le
    have hfn_eq : (fun z : EuclideanSpace ℝ (Fin k) => safeDiv (z j, Real.sqrt vj) + 0) =
        (fun x : ℝ => (Real.sqrt vj)⁻¹ * x) ∘ (fun z : EuclideanSpace ℝ (Fin k) => z j) := by
      ext z; dsimp [safeDiv]; rw [hmax_eq, add_zero, div_eq_inv_mul]
    rw [hfn_eq,
      ← Measure.map_map (measurable_const_mul _) (PiLp.continuous_apply 2 _ j).measurable,
      multivariateGaussian_marginal_eq_gaussianReal hV_pd j, gaussianReal_map_const_mul]
    simp only [mul_zero]
    congr 1
    ext
    change ((Real.sqrt vj)⁻¹) ^ 2 * max vj 0 = 1
    rw [inv_pow, Real.sq_sqrt hvj_pos.le, max_eq_left hvj_pos.le, inv_mul_cancel₀ hvj_pos.ne']
  have hZ0_law : HasLaw (id : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hT_clt : TendstoInDistribution T_seq atTop (id : ℝ → ℝ)
      (fun _ => bootSeqMeasure) (gaussianReal 0 1) := by
    have : IsProbabilityMeasure ((multivariateGaussian 0 V_β).map
        (fun z : EuclideanSpace ℝ (Fin k) => safeDiv (z j, Real.sqrt vj) + 0)) :=
      isProbabilityMeasure_map_of_aemeasurable hT_raw.aemeasurable_limit
    refine ⟨hT_raw.forall_aemeasurable, aemeasurable_id, ?_⟩
    have hpt : (⟨(multivariateGaussian 0 V_β).map
        (fun z : EuclideanSpace ℝ (Fin k) => safeDiv (z j, Real.sqrt vj) + 0), inferInstance⟩ :
        ProbabilityMeasure ℝ) = ⟨(gaussianReal 0 1).map id, inferInstance⟩ := by
      apply Subtype.ext; dsimp; rw [Measure.map_id, hlim_T_map]
    rw [← hpt]; exact hT_raw.tendsto
  have hpart2_Q := tendsto_ciSup_Iic_stdNormal_of_tendstoInDistribution hT_clt hZ0_law
  refine hpart2_Q.congr fun n => ?_
  congr 1; ext x; congr 2
  have hmp := measurePreserving_bootEval n
  have hms : MeasurableSet {ι : Fin n → Fin n | tStat2SLSBoot Y₁ X Z j n ω ι ≤ x} :=
    MeasurableSet.of_discrete
  simp only [measureReal_def]
  congr 1
  exact hmp.measure_preimage hms.nullMeasurableSet

/-! ### Theorem 12.8 (Pairs Bootstrap for 2SLS) -/

/-- ECON Theorem 12.8.
Asymptotic Validity of the Pairs Bootstrap for Two-Stage Least Squares (Hahn 1996): under
`Assumption12_2 P Y₁ X Z β`:
1. Conditional multivariate bootstrap distribution consistency in `P`-probability:
   `sup_{t ∈ ℝ^k} |P*(√n (β̂*_{2sls} - β̂_{2sls}) ≤ t) - Φ_{V_β}(t)| →p 0`.
2. Conditional asymptotic standard normality of each studentized bootstrap `t`-statistic in
   `P`-probability: for every coordinate `j : Fin k`,
   `sup_{x ∈ ℝ} |P*(T*_j ≤ x) - Φ(x)| →p 0`. -/
theorem theorem_12_8 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k ℓ : ℕ} {Y₁ : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)} {β : EuclideanSpace ℝ (Fin k)}
    (h : Assumption12_2 P Y₁ X Z β) :
    TendstoInMeasure P
      (fun (n : ℕ) ω =>
        ⨆ t : Fin k → ℝ,
          |(bootMeasure n).real {ι : Fin n → Fin n |
              ∀ j : Fin k, Real.sqrt (n : ℝ) *
                (twoSLSEstimatorBoot Y₁ X Z n ω ι j - twoSLSEstimator Y₁ X Z n ω j) ≤ t j} -
            (multivariateGaussian 0 (asympVar2SLS P (Y₁ 0) (X 0) (Z 0) β)).real
              {z : EuclideanSpace ℝ (Fin k) | ∀ j : Fin k, z j ≤ t j}|)
      atTop (fun _ => 0) ∧
    (∀ j : Fin k, TendstoInMeasure P
      (fun (n : ℕ) ω =>
        ⨆ x : ℝ,
          |(bootMeasure n).real {ι : Fin n → Fin n | tStat2SLSBoot Y₁ X Z j n ω ι ≤ x} -
            ProbabilityTheory.cdf (gaussianReal 0 1) x|)
      atTop (fun _ => 0)) := by
  set V_β := asympVar2SLS P (Y₁ 0) (X 0) (Z 0) β
  have hY_aem : ∀ i, AEMeasurable (Y₁ i) P :=
    fun i => ((h.ident i).comp measurable_fst).aemeasurable_fst
  have hX_aem : ∀ i, AEMeasurable (X i) P :=
    fun i => ((h.ident i).comp (measurable_fst.comp measurable_snd)).aemeasurable_fst
  have hZ_aem : ∀ i, AEMeasurable (Z i) P :=
    fun i => ((h.ident i).comp (measurable_snd.comp measurable_snd)).aemeasurable_fst
  have hboot_vec_aem : ∀ (n : ℕ) (ι : Fin n → Fin n),
      AEMeasurable (fun ω => Real.sqrt (n : ℝ) •
        (twoSLSEstimatorBoot Y₁ X Z n ω ι - twoSLSEstimator Y₁ X Z n ω)) P :=
    fun n ι =>
      ((aemeasurable_twoSLSEstimatorBoot hY_aem hX_aem hZ_aem n ι).sub
        (aemeasurable_twoSLSEstimator h n)).const_smul (Real.sqrt (n : ℝ))
  have htstat_aem : ∀ (j : Fin k) (n : ℕ) (ι : Fin n → Fin n),
      AEMeasurable (fun ω => tStat2SLSBoot Y₁ X Z j n ω ι) P := by
    intro j n ι
    exact (((((PiLp.continuous_apply 2 _ j).measurable.comp_aemeasurable
      (aemeasurable_twoSLSEstimatorBoot hY_aem hX_aem hZ_aem n ι)).sub
      ((PiLp.continuous_apply 2 _ j).measurable.comp_aemeasurable
        (aemeasurable_twoSLSEstimator h n))).const_mul (Real.sqrt (n : ℝ)))).div
      (Real.continuous_sqrt.measurable.comp_aemeasurable
        (aemeasurable_varHat2SLSBoot_entry hY_aem hX_aem hZ_aem n ι j j))
  have hF1_aesm : ∀ n : ℕ, AEStronglyMeasurable
      (fun ω => ⨆ t : Fin k → ℝ,
        |(bootMeasure n).real {ι : Fin n → Fin n |
            ∀ j : Fin k, Real.sqrt (n : ℝ) *
              (twoSLSEstimatorBoot Y₁ X Z n ω ι j - twoSLSEstimator Y₁ X Z n ω j) ≤ t j} -
          (multivariateGaussian 0 V_β).real
            {z : EuclideanSpace ℝ (Fin k) | ∀ j : Fin k, z j ≤ t j}|) P :=
    fun n => aestronglyMeasurable_ciSup_boot_box (hboot_vec_aem n) (multivariateGaussian 0 V_β)
  have hF2_aesm : ∀ (j : Fin k) (n : ℕ), AEStronglyMeasurable
      (fun ω => ⨆ x : ℝ,
        |(bootMeasure n).real {ι : Fin n → Fin n | tStat2SLSBoot Y₁ X Z j n ω ι ≤ x} -
          ProbabilityTheory.cdf (gaussianReal 0 1) x|) P := by
    intro j n
    have ha := aestronglyMeasurable_ciSup_boot_Iic (htstat_aem j n) (gaussianReal 0 1)
    exact ha.congr (ae_of_all P fun ω => congrArg iSup (funext fun x => by rw [cdf_eq_real]))
  have hae_good := (ae_sllnBundle_of_assumption12_2 h).mono fun ω hω =>
    boot_pathwise_uniform_of_sllnBundle h hω
  exact ⟨tendstoInMeasure_of_tendsto_ae hF1_aesm (hae_good.mono fun _ hω => hω.1),
    fun j => tendstoInMeasure_of_tendsto_ae (hF2_aesm j) (hae_good.mono fun _ hω => hω.2 j)⟩


section Result12_24
set_option autoImplicit true
set_option relaxedAutoImplicit true
open Real
open scoped Nat

/-- ECON Result (12.24 failure of bootstrap 2SLS standard errors under fewer than two overidentifying restrictions).
Under the joint normal simultaneous-equations design of `Theorem 12.7` (`1 ≤ k₂`, `k₂ ≤ ℓ₂`,
`k₁ + ℓ₂ ≤ n`), the endogenous 2SLS subvector `β̂_{2sls,2}` has a finite second moment
`Integrable (fun ω => ‖β̂_{2sls,2} ω‖ ^ (2 : ℝ)) P` if and only if the degree of overidentification
is at least two (`2 ≤ ℓ₂ - k₂`). In particular, both for just-identified IV (`ℓ₂ = k₂`) and for
2SLS with a single overidentifying restriction (`ℓ₂ = k₂ + 1`), `¬ Integrable (fun ω => ‖β̂_{2sls,2} ω‖ ^ (2 : ℝ)) P`,
so the finite-sample variance of `β̂_{2sls,2}` is infinite. -/
theorem result_12_24_failure_bootstrap_2sls_standard
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n k₁ k₂ ℓ₂ : ℕ} (hk₂ : 1 ≤ k₂) (hkℓ : k₂ ≤ ℓ₂) (hn : k₁ + ℓ₂ ≤ n)
    {Y₁ : Ω → Fin n → ℝ} (hY₁_meas : Measurable Y₁)
    {Z₁ : Ω → Matrix (Fin n) (Fin k₁) ℝ} (hZ₁_meas : Measurable Z₁)
    {Y₂ : Ω → Matrix (Fin n) (Fin k₂) ℝ} (hY₂_meas : Measurable Y₂)
    {Z₂ : Ω → Matrix (Fin n) (Fin ℓ₂) ℝ} (hZ₂_meas : Measurable Z₂)
    (hDesign :
      (∃ (μ : EuclideanSpace ℝ (Fin (1 + k₂ + (k₁ + ℓ₂))))
         (S : Matrix (Fin (1 + k₂ + (k₁ + ℓ₂))) (Fin (1 + k₂ + (k₁ + ℓ₂))) ℝ),
        S.PosDef ∧
        iIndepFun (fun (i : Fin n) ω =>
          WithLp.toLp 2 fun q : Fin (1 + k₂ + (k₁ + ℓ₂)) =>
            if h0 : q.1 < 1 then Y₁ ω i
            else if h1 : q.1 < 1 + k₂ then Y₂ ω i ⟨q.1 - 1, by omega⟩
            else if h2 : q.1 < 1 + k₂ + k₁ then Z₁ ω i ⟨q.1 - (1 + k₂), by omega⟩
            else Z₂ ω i ⟨q.1 - (1 + k₂ + k₁), by omega⟩) P ∧
        ∀ i : Fin n, HasLaw (fun ω =>
          WithLp.toLp 2 fun q : Fin (1 + k₂ + (k₁ + ℓ₂)) =>
            if h0 : q.1 < 1 then Y₁ ω i
            else if h1 : q.1 < 1 + k₂ then Y₂ ω i ⟨q.1 - 1, by omega⟩
            else if h2 : q.1 < 1 + k₂ + k₁ then Z₁ ω i ⟨q.1 - (1 + k₂), by omega⟩
            else Z₂ ω i ⟨q.1 - (1 + k₂ + k₁), by omega⟩)
          (multivariateGaussian μ S) P) ∨
      (∃ (hk₁ : 1 ≤ k₁)
         (μ' : EuclideanSpace ℝ (Fin (1 + k₂ + ((k₁ - 1) + ℓ₂))))
         (S' : Matrix (Fin (1 + k₂ + ((k₁ - 1) + ℓ₂))) (Fin (1 + k₂ + ((k₁ - 1) + ℓ₂))) ℝ),
        S'.PosDef ∧
        (∀ ω (i : Fin n), Z₁ ω i ⟨0, hk₁⟩ = 1) ∧
        iIndepFun (fun (i : Fin n) ω =>
          WithLp.toLp 2 fun q : Fin (1 + k₂ + ((k₁ - 1) + ℓ₂)) =>
            if h0 : q.1 < 1 then Y₁ ω i
            else if h1 : q.1 < 1 + k₂ then Y₂ ω i ⟨q.1 - 1, by omega⟩
            else if h2 : q.1 < 1 + k₂ + (k₁ - 1) then Z₁ ω i ⟨1 + (q.1 - (1 + k₂)), by omega⟩
            else Z₂ ω i ⟨q.1 - (1 + k₂ + (k₁ - 1)), by omega⟩) P ∧
        ∀ i : Fin n, HasLaw (fun ω =>
          WithLp.toLp 2 fun q : Fin (1 + k₂ + ((k₁ - 1) + ℓ₂)) =>
            if h0 : q.1 < 1 then Y₁ ω i
            else if h1 : q.1 < 1 + k₂ then Y₂ ω i ⟨q.1 - 1, by omega⟩
            else if h2 : q.1 < 1 + k₂ + (k₁ - 1) then Z₁ ω i ⟨1 + (q.1 - (1 + k₂)), by omega⟩
            else Z₂ ω i ⟨q.1 - (1 + k₂ + (k₁ - 1)), by omega⟩)
          (multivariateGaussian μ' S') P)) :
    let β₂_hat : Ω → EuclideanSpace ℝ (Fin k₂) := fun ω =>
      WithLp.toLp 2 fun j =>
        twoSLSMat (stackCols (Z₁ ω) (Y₂ ω)) (stackCols (Z₁ ω) (Z₂ ω)) (Y₁ ω) (Fin.natAdd k₁ j)
    (Integrable (fun ω => ‖β₂_hat ω‖ ^ (2 : ℝ)) P ↔ 2 ≤ ℓ₂ - k₂) ∧
      (ℓ₂ - k₂ ≤ 1 → ¬ Integrable (fun ω => ‖β₂_hat ω‖ ^ (2 : ℝ)) P) := by
  intro β₂_hat
  have hkinal := theorem_12_7 hk₂ hkℓ hn (by norm_num : (0 : ℝ) ≤ 2)
    hY₁_meas hZ₁_meas hY₂_meas hZ₂_meas hDesign
  dsimp only at hkinal
  have hiff_nat : ((2 : ℝ) < (ℓ₂ : ℝ) - (k₂ : ℝ) + 1) ↔ 2 ≤ ℓ₂ - k₂ := by
    constructor
    · intro hlt
      have hcast : (k₂ : ℝ) + 1 < (ℓ₂ : ℝ) := by linarith
      have hnat : k₂ + 1 < ℓ₂ := by exact_mod_cast hcast
      omega
    · intro hge
      have hnat : k₂ + 2 ≤ ℓ₂ := by omega
      have hcast : (k₂ : ℝ) + 2 ≤ (ℓ₂ : ℝ) := by exact_mod_cast hnat
      linarith
  rw [hiff_nat] at hkinal
  refine ⟨hkinal, fun hle hint => ?_⟩
  have hge := hkinal.mp hint
  omega


end Result12_24

/-- In the pairs bootstrap every constant resample has a singular 2SLS normal matrix
when there are at least two regressors. Their total mass gives the stated lower bound. -/
theorem result_12_24_bootstrap_singular {Ω : Type*} {n k ℓ : ℕ}
    (hn : 0 < n) (hk : 2 ≤ k)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (Z : ℕ → Ω → EuclideanSpace ℝ (Fin ℓ)) (ω : Ω) :
    (n : ℝ≥0∞) * ((n : ℝ≥0∞)⁻¹)^n ≤ bootMeasure n
      {ι | (sampleCrossMatBoot X Z n ω ι * (sampleCrossMatBoot Z Z n ω ι)⁻¹ *
        sampleCrossMatBoot Z X n ω ι).det = 0} := by
  classical
  let J : Fin n → (Fin n → Fin n) := fun j _ => j
  have hJ : Function.Injective J := fun _ _ eq => congrFun eq ⟨0, hn⟩
  have hSingular (j : Fin n) :
      (sampleCrossMatBoot X Z n ω (J j) * (sampleCrossMatBoot Z Z n ω (J j))⁻¹ *
        sampleCrossMatBoot Z X n ω (J j)).det = 0 := by
    let A := sampleCrossMatBoot X Z n ω (J j) * (sampleCrossMatBoot Z Z n ω (J j))⁻¹
    let B : Matrix (Fin ℓ) (Fin 1) ℝ := Matrix.of fun i _ => Z j.val ω i
    let C : Matrix (Fin 1) (Fin k) ℝ := Matrix.of fun _ i => X j.val ω i
    have hFact : sampleCrossMatBoot Z X n ω (J j) = B * C := by
      ext i l
      have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      simp [sampleCrossMatBoot, J, B, C, Matrix.mul_apply, smul_eq_mul, Finset.sum_const,
        nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hnR]
    change (A * sampleCrossMatBoot Z X n ω (J j)).det = 0
    rw [hFact, ← Matrix.mul_assoc]
    by_contra h
    have hRank : ((A * B) * C).rank ≤ 1 :=
      (Matrix.rank_mul_le_left _ _).trans (by simpa using (A * B).rank_le_card_width)
    rw [Matrix.rank_of_det_ne_zero h, Fintype.card_fin] at hRank
    omega
  have hMass (j : Fin n) : bootMeasure n {J j} = ((n : ℝ≥0∞)⁻¹)^n := by
    have : IsProbabilityMeasure ((n : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin n))) :=
      isProbabilityMeasure_unifFin hn.ne'
    rw [bootMeasure, dite_eq_right hn.ne', Measure.pi_singleton]
    simp [Measure.smul_apply]
  have hDisj : Pairwise (fun i j : Fin n => Disjoint ({J i} : Set (Fin n → Fin n)) {J j}) :=
    fun i j hij => Set.disjoint_singleton.mpr (fun h => hij (hJ h))
  have hSet : (⋃ j : Fin n, {J j}) ⊆
      {ι | (sampleCrossMatBoot X Z n ω ι * (sampleCrossMatBoot Z Z n ω ι)⁻¹ *
        sampleCrossMatBoot Z X n ω ι).det = 0} := by
    intro ι hι
    obtain ⟨j, rfl⟩ := Set.mem_iUnion.mp hι
    exact hSingular j
  calc
    _ = bootMeasure n (⋃ j : Fin n, {J j}) := by
      rw [measure_iUnion hDisj (fun _ => MeasurableSet.singleton _), tsum_fintype]
      simp [hMass, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := measure_mono hSet


end Hansen_METRICS.Ch12

end
