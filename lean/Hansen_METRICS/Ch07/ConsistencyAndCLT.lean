import Hansen_PSE.Common.TendstoInMeasure
import Hansen_PSE.Common.MultivariateGaussian
import Hansen_PSE.Common.StochasticOrder
import Hansen_PSE.Ch07.ConvergenceAndWeakLaws
import Hansen_PSE.Ch08.CLTAndContinuousMapping
import Hansen_PSE.Ch09.UniformIntegrabilityAndMoments
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Basic.Real.Sign
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.FactorsThrough

/-!
ECON Chapter 7, Part 1: Consistency, Asymptotic Normality, Covariance Estimation, and Leverage.

Formalizes Sections 7.1-7.9 and 7.21 of Bruce E. Hansen (2022), *Econometrics*.
Population linear projection and score covariance objects (`popGram`, `popCross`, `projCoef`,
  `obsError`, `popErrorVar`, `scoreCov`, `asympVarBeta`, `asympVarBetaHomo`).
Sample moments, OLS estimator, residuals, error variance estimators, leverage, and HC0-HC3
  asymptotic covariance estimators (`sampleGram`, `sampleCross`, `sampleXe`, `olsEstimator`,
  `olsResidual`, `sigmaHatSq`, `sSq`, `varHatHomo`, `leverage`, `maxLeverage`, `omegaHat`,
  `omegaBar`, `omegaTilde`, `varHatHC0`, `varHatHC1`, `varHatHC2`, `varHatHC3`, `HCEstimator`,
  `varHatHC`).
`Assumption7_1`, `theorem_7_1`, `result_7_2_stochastic_order_form_ols`.
`Assumption7_2`, `theorem_7_2`, `theorem_7_3`, `result_7_3_scaled_conditional_covariance`,
  `result_7_3_covariance_simplification`.
`result_7_4_correlation_two_slope_estimators`, `result_7_4_homoskedastic_block_covariance`,
  `result_7_4_partitioned_sandwich_covariance`.
`theorem_7_4`, `theorem_7_5`, `theorem_7_6`, `theorem_7_17`, `theorem_7_7`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal NNReal Topology RealInnerProductSpace Matrix.Norms.Frobenius

namespace Hansen_METRICS.Ch07

open Hansen_PSE.Common

/-! ### Population and Sample Least Squares Definitions -/

/-- ECON Definition (7.1 linear projection coefficient).
Population regressor second-moment matrix `Q_{XX} = E[X X']`. -/
def popGram {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k : ℕ}
    (X₀ : Ω → EuclideanSpace ℝ (Fin k)) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun a b => ∫ ω, X₀ ω a * X₀ ω b ∂P

/-- ECON Definition (7.1 linear projection coefficient).
Population regressor-outcome cross-moment vector `Q_{XY} = E[X Y]`. -/
def popCross {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k : ℕ}
    (X₀ : Ω → EuclideanSpace ℝ (Fin k)) (Y₀ : Ω → ℝ) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun a => ∫ ω, X₀ ω a * Y₀ ω ∂P

/-- ECON Definition (7.1 linear projection coefficient).
Population linear projection coefficient `β = Q_{XX}⁻¹ Q_{XY}`. -/
def projCoef {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k : ℕ}
    (Y₀ : Ω → ℝ) (X₀ : Ω → EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 ((popGram P X₀)⁻¹ *ᵥ (popCross P X₀ Y₀).ofLp)

/-- ECON Definition (7.1 linear projection coefficient).
Population projection error `e_i = Y_i - ⟪X_i, β⟫` at observation index `i`. -/
def obsError {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k : ℕ}
    (Y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k)) (i : ℕ) (ω : Ω) : ℝ :=
  Y i ω - ⟪X i ω, projCoef P (Y 0) (X 0)⟫

/-- ECON Definition (7.5 error variance estimators).
Population projection error variance `σ² = E[e²]`. -/
def popErrorVar {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k : ℕ}
    (Y₀ : Ω → ℝ) (X₀ : Ω → EuclideanSpace ℝ (Fin k)) : ℝ :=
  ∫ ω, (Y₀ ω - ⟪X₀ ω, projCoef P Y₀ X₀⟫) ^ 2 ∂P

/-- ECON Definition (7.3 covariance of the regression score).
Population regression score second-moment matrix `Ω = E[X X' e²]`. -/
def scoreCov {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k : ℕ}
    (Y₀ : Ω → ℝ) (X₀ : Ω → EuclideanSpace ℝ (Fin k)) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun a b => ∫ ω, X₀ ω a * X₀ ω b * (Y₀ ω - ⟪X₀ ω, projCoef P Y₀ X₀⟫) ^ 2 ∂P

/-- ECON Definition (7.3 asymptotic covariance matrix and sandwich form).
Asymptotic sandwich covariance matrix `V_β = Q_{XX}⁻¹ Ω Q_{XX}⁻¹` of `√n (β̂ - β)`. -/
def asympVarBeta {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k : ℕ}
    (Y₀ : Ω → ℝ) (X₀ : Ω → EuclideanSpace ℝ (Fin k)) : Matrix (Fin k) (Fin k) ℝ :=
  (popGram P X₀)⁻¹ * scoreCov P Y₀ X₀ * (popGram P X₀)⁻¹

/-- ECON Definition (7.3 homoskedastic asymptotic covariance matrix).
Homoskedastic asymptotic covariance matrix `V_β⁰ = σ² Q_{XX}⁻¹`. -/
def asympVarBetaHomo {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k : ℕ}
    (Y₀ : Ω → ℝ) (X₀ : Ω → EuclideanSpace ℝ (Fin k)) : Matrix (Fin k) (Fin k) ℝ :=
  popErrorVar P Y₀ X₀ • (popGram P X₀)⁻¹

/-- ECON Definition (7.2 OLS sample moments).
Sample regressor second-moment matrix `Q̂_{XX} = n⁻¹ ∑_{i < n} X_i X_i'`. -/
def sampleGram {Ω : Type*} {k : ℕ}
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin k)) (n : ℕ) (ω : Ω) : Matrix (Fin k) (Fin k) ℝ :=
  (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Matrix.of fun a b => X i ω a * X i ω b

/-- ECON Definition (7.2 OLS sample moments).
Sample regressor-outcome cross-moment vector `Q̂_{XY} = n⁻¹ ∑_{i < n} X_i Y_i`. -/
def sampleCross {Ω : Type*} {k : ℕ}
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin k)) (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin k) :=
  (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Y i ω • X i ω

/-- ECON Theorem 7.1.
Sample regressor-error cross-moment vector `Q̂_{Xe} = n⁻¹ ∑_{i < n} X_i e_i`. -/
def sampleXe {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k : ℕ}
    (Y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k)) (n : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin k) :=
  sampleCross X (obsError P Y X) n ω

/-- ECON Definition (7.2 OLS sample moments).
Ordinary least squares estimator `β̂ = Q̂_{XX}⁻¹ Q̂_{XY}` using Mathlib's total matrix inverse. -/
def olsEstimator {Ω : Type*} {k : ℕ}
    (Y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k)) (n : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 ((sampleGram X n ω)⁻¹ *ᵥ (sampleCross X Y n ω).ofLp)

/-- ECON Definition (7.5 error variance estimators).
Ordinary least squares residual `ê_i = Y_i - ⟪X_i, β̂⟫`. -/
def olsResidual {Ω : Type*} {k : ℕ}
    (Y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k)) (n i : ℕ) (ω : Ω) : ℝ :=
  Y i ω - ⟪X i ω, olsEstimator Y X n ω⟫

/-- ECON Definition (7.5 error variance estimators).
Unadjusted residual error-variance estimator `σ̂² = n⁻¹ ∑_{i < n} ê_i²`. -/
def sigmaHatSq {Ω : Type*} {k : ℕ}
    (Y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k)) (n : ℕ) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (olsResidual Y X n i ω) ^ 2

/-- ECON Definition (7.5 error variance estimators).
Degrees-of-freedom adjusted error-variance estimator `s² = (n - k)⁻¹ ∑_{i < n} ê_i²`. -/
def sSq {Ω : Type*} {k : ℕ}
    (Y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k)) (n : ℕ) (ω : Ω) : ℝ :=
  ((n : ℝ) - (k : ℝ))⁻¹ * ∑ i ∈ Finset.range n, (olsResidual Y X n i ω) ^ 2

/-- ECON Definition (7.6 homoskedastic plug-in covariance estimator).
Homoskedastic plug-in asymptotic covariance estimator `V̂_β⁰ = s² Q̂_{XX}⁻¹`. -/
def varHatHomo {Ω : Type*} {k : ℕ}
    (Y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k)) (n : ℕ) (ω : Ω) :
    Matrix (Fin k) (Fin k) ℝ :=
  sSq Y X n ω • (sampleGram X n ω)⁻¹

/-- ECON Definition (7.21 leverage).
Sample leverage `h_{ii} = X_i' (X' X)⁻¹ X_i` for observation `i` in a sample of size `n`. -/
def leverage {Ω : Type*} {k : ℕ}
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin k)) (n i : ℕ) (ω : Ω) : ℝ :=
  (X i ω).ofLp ⬝ᵥ
    ((∑ j ∈ Finset.range n, Matrix.of fun a b => X j ω a * X j ω b)⁻¹ *ᵥ (X i ω).ofLp)

/-- ECON Theorem 7.17.
Maximum sample leverage `max_{i < n} |h_{ii}|` (equal to `max_{i < n} h_{ii}` since `h_{ii} ≥ 0`,
and `0` when `n = 0`). -/
def maxLeverage {Ω : Type*} {k : ℕ}
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin k)) (n : ℕ) (ω : Ω) : ℝ :=
  ((Finset.sup (Finset.range n) fun i => ‖leverage X n i ω‖₊ : ℝ≥0) : ℝ)

/-- ECON Definition (7.7 HC0 asymptotic covariance estimator).
HC0 score covariance estimator `Ω̂ = n⁻¹ ∑_{i < n} X_i X_i' ê_i²`. -/
def omegaHat {Ω : Type*} {k : ℕ}
    (Y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k)) (n : ℕ) (ω : Ω) :
    Matrix (Fin k) (Fin k) ℝ :=
  (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
    (olsResidual Y X n i ω) ^ 2 • Matrix.of fun a b => X i ω a * X i ω b

/-- ECON Definition (7.9 scaled HC1 HC2 and HC3 estimators).
HC2 leverage-adjusted score covariance estimator `Ω̄ = n⁻¹ ∑_{i < n} (1 - h_{ii})⁻¹ X_i X_i' ê_i²`. -/
def omegaBar {Ω : Type*} {k : ℕ}
    (Y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k)) (n : ℕ) (ω : Ω) :
    Matrix (Fin k) (Fin k) ℝ :=
  (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
    ((1 - leverage X n i ω)⁻¹ * (olsResidual Y X n i ω) ^ 2) •
      Matrix.of fun a b => X i ω a * X i ω b

/-- ECON Definition (7.9 scaled HC1 HC2 and HC3 estimators).
HC3 leverage-adjusted score covariance estimator `Ω̃ = n⁻¹ ∑_{i < n} (1 - h_{ii})⁻² X_i X_i' ê_i²`. -/
def omegaTilde {Ω : Type*} {k : ℕ}
    (Y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k)) (n : ℕ) (ω : Ω) :
    Matrix (Fin k) (Fin k) ℝ :=
  (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
    (((1 - leverage X n i ω) ^ 2)⁻¹ * (olsResidual Y X n i ω) ^ 2) •
      Matrix.of fun a b => X i ω a * X i ω b

/-- ECON Definition (7.7 HC0 asymptotic covariance estimator).
HC0 asymptotic covariance matrix estimator `V̂_β^{HC0} = Q̂_{XX}⁻¹ Ω̂ Q̂_{XX}⁻¹`. -/
def varHatHC0 {Ω : Type*} {k : ℕ}
    (Y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k)) (n : ℕ) (ω : Ω) :
    Matrix (Fin k) (Fin k) ℝ :=
  (sampleGram X n ω)⁻¹ * omegaHat Y X n ω * (sampleGram X n ω)⁻¹

/-- ECON Definition (7.9 scaled HC1 HC2 and HC3 estimators).
HC1 asymptotic covariance matrix estimator `V̂_β^{HC1} = (n / (n - k)) V̂_β^{HC0}`. -/
def varHatHC1 {Ω : Type*} {k : ℕ}
    (Y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k)) (n : ℕ) (ω : Ω) :
    Matrix (Fin k) (Fin k) ℝ :=
  ((n : ℝ) / ((n : ℝ) - (k : ℝ))) • varHatHC0 Y X n ω

/-- ECON Definition (7.9 scaled HC1 HC2 and HC3 estimators).
HC2 asymptotic covariance matrix estimator `V̂_β^{HC2} = Q̂_{XX}⁻¹ Ω̄ Q̂_{XX}⁻¹` using weights
`(1 - h_{ii})⁻¹`, matching (4.38). The printed Definition 7.9 swaps the HC2 and HC3 labels. -/
def varHatHC2 {Ω : Type*} {k : ℕ}
    (Y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k)) (n : ℕ) (ω : Ω) :
    Matrix (Fin k) (Fin k) ℝ :=
  (sampleGram X n ω)⁻¹ * omegaBar Y X n ω * (sampleGram X n ω)⁻¹

/-- ECON Definition (7.9 scaled HC1 HC2 and HC3 estimators).
HC3 asymptotic covariance matrix estimator `V̂_β^{HC3} = Q̂_{XX}⁻¹ Ω̃ Q̂_{XX}⁻¹` using weights
`(1 - h_{ii})⁻²`, matching (4.39). The printed Definition 7.9 swaps the HC2 and HC3 labels. -/
def varHatHC3 {Ω : Type*} {k : ℕ}
    (Y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k)) (n : ℕ) (ω : Ω) :
    Matrix (Fin k) (Fin k) ℝ :=
  (sampleGram X n ω)⁻¹ * omegaTilde Y X n ω * (sampleGram X n ω)⁻¹

/-- ECON Definition (7.9 scaled HC1 HC2 and HC3 estimators).
Enumeration of the four heteroskedasticity-consistent covariance estimators HC0, HC1, HC2, HC3. -/
inductive HCEstimator : Type
  | hc0
  | hc1
  | hc2
  | hc3
  deriving DecidableEq

/-- ECON Definition (7.9 scaled HC1 HC2 and HC3 estimators).
Selector dispatching `HCEstimator` to `varHatHC0`, `varHatHC1`, `varHatHC2`, or `varHatHC3`. -/
def varHatHC {Ω : Type*} {k : ℕ} (hc : HCEstimator)
    (Y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k)) (n : ℕ) (ω : Ω) :
    Matrix (Fin k) (Fin k) ℝ :=
  match hc with
  | .hc0 => varHatHC0 Y X n ω
  | .hc1 => varHatHC1 Y X n ω
  | .hc2 => varHatHC2 Y X n ω
  | .hc3 => varHatHC3 Y X n ω

/-! ### Assumptions 7.1 and 7.2 -/

/-- ECON Assumption 7.1.
i.i.d. sampling of `(Y_i, X_i)` with `Y_0 ∈ L²(P)`, `X_0 ∈ L²(P)`, and positive definite
regressor second-moment matrix `Q_{XX} = E[X X']`. -/
structure Assumption7_1 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {k : ℕ} (Y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k)) : Prop where
  indep : iIndepFun (fun i ω => (Y i ω, X i ω)) P
  ident : ∀ i : ℕ, IdentDistrib (fun ω => (Y i ω, X i ω)) (fun ω => (Y 0 ω, X 0 ω)) P P
  memLp_Y : MemLp (Y 0) 2 P
  memLp_X : MemLp (X 0) 2 P
  posDef_Q : (popGram P (X 0)).PosDef

/-- ECON Assumption 7.2.
i.i.d. sampling of `(Y_i, X_i)` with `Y_0 ∈ L⁴(P)`, `X_0 ∈ L⁴(P)`, and positive definite
regressor second-moment matrix `Q_{XX} = E[X X']`. -/
structure Assumption7_2 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {k : ℕ} (Y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k)) : Prop where
  indep : iIndepFun (fun i ω => (Y i ω, X i ω)) P
  ident : ∀ i : ℕ, IdentDistrib (fun ω => (Y i ω, X i ω)) (fun ω => (Y 0 ω, X 0 ω)) P P
  memLp_Y : MemLp (Y 0) 4 P
  memLp_X : MemLp (X 0) 4 P
  posDef_Q : (popGram P (X 0)).PosDef

/-! ### Reusable Matrix, Moment, and Convergence Helpers -/

private lemma euclideanSpace_sum_apply {ι : Type*} {k : ℕ} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin k)) (a : Fin k) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert j t hj ih => simp [Finset.sum_insert hj, ih]

/-- ECON Theorem 7.1.
Equivalence between Frobenius-norm convergence in probability of `m × k` matrices and entrywise
convergence in probability. -/
theorem tendstoInMeasure_matrix_iff_entry
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m k : ℕ}
    {M : ℕ → Ω → Matrix (Fin m) (Fin k) ℝ} {M₀ : Matrix (Fin m) (Fin k) ℝ} :
    TendstoInMeasure P M atTop (fun _ => M₀) ↔
      ∀ (a : Fin m) (b : Fin k),
        TendstoInMeasure P (fun n ω => M n ω a b) atTop (fun _ => M₀ a b) := by
  let toVec : Matrix (Fin m) (Fin k) ℝ → EuclideanSpace ℝ (Fin m × Fin k) :=
    fun A => WithLp.toLp 2 fun p => A p.1 p.2
  have hiso : ∀ A B : Matrix (Fin m) (Fin k) ℝ, ‖A - B‖ = ‖toVec A - toVec B‖ := by
    intro A B
    have hsqA : ‖A - B‖ ^ 2 = ∑ a : Fin m, ∑ b : Fin k, ‖(A - B) a b‖ ^ 2 := by
      rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
      simp_rw [Real.rpow_two]
      exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hsqV : ‖toVec A - toVec B‖ ^ 2 = ∑ p : Fin m × Fin k, ‖(toVec A - toVec B) p‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 _ _
    have heq_sq : ‖A - B‖ ^ 2 = ‖toVec A - toVec B‖ ^ 2 := by
      rw [hsqA, hsqV, ← Fintype.sum_prod_type']
      rfl
    have h1 := congrArg Real.sqrt heq_sq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h1
  have hvec : TendstoInMeasure P M atTop (fun _ => M₀) ↔
      TendstoInMeasure P (fun n ω => toVec (M n ω)) atTop (fun _ => toVec M₀) := by
    simp only [tendstoInMeasure_iff_norm, hiso]
  rw [hvec, tendstoInMeasure_euclideanSpace_iff_coord]
  exact ⟨fun h a b => h (a, b), fun h p => h p.1 p.2⟩

/-- ECON Theorem 7.1.
Continuity of `A ↦ A⁻¹` at any positive definite real matrix `A`. -/
theorem continuousAt_inv_of_posDef {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosDef) :
    ContinuousAt Inv.inv A := by
  refine continuousAt_matrix_inv A ?_
  have hdet : A.det ≠ 0 := hA.det_pos.ne'
  have heq : (Ring.inverse : ℝ → ℝ) = Inv.inv := funext Ring.inverse_eq_inv
  rw [heq]
  exact continuousAt_inv₀ hdet

/-- ECON Theorem 7.17.
Total matrix inverse scales as `(c • A)⁻¹ = c⁻¹ • A⁻¹` for any nonzero `c : ℝ` and square matrix `A`
(including singular `A` and `k = 0`). -/
theorem matrix_smul_inv {k : ℕ} {c : ℝ} (hc : c ≠ 0) (A : Matrix (Fin k) (Fin k) ℝ) :
    (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Subsingleton.elim _ _
  · rw [Matrix.inv_def, Matrix.inv_def, Matrix.det_smul, Matrix.adjugate_smul,
      Ring.inverse_eq_inv, Ring.inverse_eq_inv, Fintype.card_fin]
    rw [mul_inv, smul_smul, smul_smul]
    congr 1
    have hpow : c ^ k = c * c ^ (k - 1) := by
      conv_lhs => rw [← Nat.succ_pred_eq_of_pos hk]
      rw [Nat.pred_eq_sub_one, pow_succ']
    rw [hpow, mul_inv]
    have hck1 : c ^ (k - 1) ≠ 0 := pow_ne_zero (k - 1) hc
    field_simp [hc, hck1]

/-- ECON Definition (7.21 leverage).
For `1 ≤ n`, `leverage X n i ω = n⁻¹ * (X_i ⬝ᵥ Q̂_{XX}⁻¹ *ᵥ X_i)`. -/
theorem leverage_eq_inv_mul_sampleGram {Ω : Type*} {k : ℕ}
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin k)) {n : ℕ} (hn : 1 ≤ n) (i : ℕ) (ω : Ω) :
    leverage X n i ω =
      (n : ℝ)⁻¹ * ((X i ω).ofLp ⬝ᵥ ((sampleGram X n ω)⁻¹ *ᵥ (X i ω).ofLp)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum : (∑ j ∈ Finset.range n, Matrix.of fun a b => X j ω a * X j ω b) =
      (n : ℝ) • sampleGram X n ω := by
    simp [sampleGram, smul_smul, hn0]
  rw [leverage, hsum, matrix_smul_inv hn0, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- ECON Definition (7.21 leverage).
Frobenius norm of a rank-one symmetric outer product `x x'` equals `‖x‖²`. -/
theorem frobenius_norm_outer_self {k : ℕ} (x : EuclideanSpace ℝ (Fin k)) :
    ‖(Matrix.of fun a b => x a * x b)‖ = ‖x‖ ^ 2 := by
  have hsq : ‖(Matrix.of fun a b => x a * x b)‖ ^ 2 = (‖x‖ ^ 2) ^ 2 := by
    have h1 : ‖(Matrix.of fun a b => x a * x b)‖ ^ 2 =
        ∑ a : Fin k, ∑ b : Fin k, ‖(Matrix.of fun r s => x r * x s) a b‖ ^ 2 := by
      rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
      simp_rw [Real.rpow_two]
      exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [h1, PiLp.norm_sq_eq_of_L2]
    simp only [Matrix.of_apply, Real.norm_eq_abs, sq_abs, mul_pow, ← Finset.mul_sum]
    rw [← Finset.sum_mul, sq]
  have h1 := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (sq_nonneg _)] at h1

private lemma sum_outer_quadForm {k : ℕ} (n : ℕ) (u : ℕ → Fin k → ℝ) (v : Fin k → ℝ) :
    v ⬝ᵥ ((∑ j ∈ Finset.range n, Matrix.of fun a b => u j a * u j b) *ᵥ v) =
      ∑ j ∈ Finset.range n, (∑ a : Fin k, v a * u j a) ^ 2 := by
  classical
  induction n with
  | zero => simp [dotProduct, Matrix.mulVec]
  | succ m ih =>
    rw [Finset.sum_range_succ, Matrix.add_mulVec, dotProduct_add, ih, Finset.sum_range_succ]
    congr 1
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- ECON Definition (7.21 leverage).
Sample leverage `h_{ii}` is nonnegative everywhere (`0 ≤ leverage X n i ω`). -/
theorem leverage_nonneg {Ω : Type*} {k : ℕ}
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin k)) (n i : ℕ) (ω : Ω) :
    0 ≤ leverage X n i ω := by
  set G : Matrix (Fin k) (Fin k) ℝ :=
    ∑ j ∈ Finset.range n, Matrix.of fun a b => X j ω a * X j ω b
  have hG_quad : ∀ v : Fin k → ℝ, 0 ≤ v ⬝ᵥ (G *ᵥ v) := by
    intro v
    dsimp only [G]
    rw [sum_outer_quadForm n (fun j a => X j ω a) v]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases hdet : IsUnit G.det
  · set u := G⁻¹ *ᵥ (X i ω).ofLp
    have hGu : G *ᵥ u = (X i ω).ofLp := by
      dsimp [u]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G hdet, Matrix.one_mulVec]
    have heq : (X i ω).ofLp ⬝ᵥ (G⁻¹ *ᵥ (X i ω).ofLp) = u ⬝ᵥ (G *ᵥ u) := by
      change (X i ω).ofLp ⬝ᵥ u = u ⬝ᵥ (G *ᵥ u)
      rw [hGu, dotProduct_comm]
    dsimp [leverage]
    rw [heq]
    exact hG_quad u
  · have hdet0 : G.det = 0 := by
      by_contra hne
      exact hdet (Ne.isUnit hne)
    have hGinv0 : G⁻¹ = 0 := by
      rw [Matrix.inv_def, hdet0, Ring.inverse_zero, zero_smul]
    simp [leverage, G, hGinv0]

/-- ECON Assumption 7.2.
Lyapunov implication: `Assumption7_2 P Y X` implies `Assumption7_1 P Y X`. -/
theorem Assumption7_2.toAssumption7_1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {Y : ℕ → Ω → ℝ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)} (h : Assumption7_2 P Y X) :
    Assumption7_1 P Y X where
  indep := h.indep
  ident := h.ident
  memLp_Y := h.memLp_Y.mono_exponent (by norm_num)
  memLp_X := h.memLp_X.mono_exponent (by norm_num)
  posDef_Q := h.posDef_Q

private lemma assumption7_1_indep_Y {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h : Assumption7_1 P Y X) : iIndepFun Y P :=
  h.indep.comp (fun _ => Prod.fst) (fun _ => measurable_fst)

private lemma assumption7_1_ident_Y {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h : Assumption7_1 P Y X) (i : ℕ) : IdentDistrib (Y i) (Y 0) P P :=
  (h.ident i).comp measurable_fst

private lemma assumption7_1_indep_X {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h : Assumption7_1 P Y X) : iIndepFun X P :=
  h.indep.comp (fun _ => Prod.snd) (fun _ => measurable_snd)

private lemma assumption7_1_ident_X {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h : Assumption7_1 P Y X) (i : ℕ) : IdentDistrib (X i) (X 0) P P :=
  (h.ident i).comp measurable_snd

private lemma memLp_obsError_of_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)} {p : ℝ≥0∞}
    (hY : MemLp (Y 0) p P) (hX : MemLp (X 0) p P) :
    MemLp (obsError P Y X 0) p P := by
  have hinner : MemLp (fun ω => ⟪X 0 ω, projCoef P (Y 0) (X 0)⟫) p P := by
    have heq : (fun ω => ⟪X 0 ω, projCoef P (Y 0) (X 0)⟫) =
        fun ω => ∑ a : Fin k, projCoef P (Y 0) (X 0) a * X 0 ω a := by
      ext ω; simp [PiLp.inner_apply]
    rw [heq]
    exact memLp_finsetSum Finset.univ fun a _ => (hX.eval_piLp a).const_mul _
  exact hY.sub hinner

private lemma integrable_XX_of_memLp2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} {X₀ : Ω → EuclideanSpace ℝ (Fin k)} (hX : MemLp X₀ 2 P) (a b : Fin k) :
    Integrable (fun ω => X₀ ω a * X₀ ω b) P :=
  (hX.eval_piLp a).integrable_mul (hX.eval_piLp b)

private lemma integrable_XY_of_memLp2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} {Y₀ : Ω → ℝ} {X₀ : Ω → EuclideanSpace ℝ (Fin k)}
    (hY : MemLp Y₀ 2 P) (hX : MemLp X₀ 2 P) (a : Fin k) :
    Integrable (fun ω => X₀ ω a * Y₀ ω) P :=
  (hX.eval_piLp a).integrable_mul hY

private lemma popGram_isSymm {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k : ℕ}
    (X₀ : Ω → EuclideanSpace ℝ (Fin k)) : (popGram P X₀).IsSymm := by
  ext a b
  simp [popGram, mul_comm]

/-- ECON Assumption 7.1.
Population projection orthogonality `E[X e] = 0` under `MemLp Y₀ 2 P`, `MemLp X₀ 2 P`,
and `(popGram P X₀).PosDef`. -/
theorem popCross_obsError_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (hY : MemLp (Y 0) 2 P) (hX : MemLp (X 0) 2 P) (hQ : (popGram P (X 0)).PosDef) :
    popCross P (X 0) (obsError P Y X 0) = 0 := by
  set Q := popGram P (X 0)
  set qxy := popCross P (X 0) (Y 0)
  set β := projCoef P (Y 0) (X 0)
  have hQβ : Q *ᵥ β.ofLp = qxy.ofLp := by
    change Q *ᵥ (Q⁻¹ *ᵥ qxy.ofLp) = qxy.ofLp
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Q (Matrix.isUnit_iff_isUnit_det Q |>.mp hQ.isUnit),
      Matrix.one_mulVec]
  ext a
  simp only [popCross, WithLp.ofLp_toLp, PiLp.zero_apply]
  have hsub : (fun ω => X 0 ω a * obsError P Y X 0 ω) =
      fun ω => X 0 ω a * Y 0 ω - ∑ b : Fin k, β b * (X 0 ω a * X 0 ω b) := by
    ext ω
    simp [obsError, β, PiLp.inner_apply, mul_sub, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [hsub, integral_sub (integrable_XY_of_memLp2 hY hX a)
    (integrable_finsetSum Finset.univ fun b _ => (integrable_XX_of_memLp2 hX a b).const_mul _),
    integral_finsetSum Finset.univ fun b _ => (integrable_XX_of_memLp2 hX a b).const_mul _]
  have hsum_eq : (∑ b : Fin k, ∫ ω, β b * (X 0 ω a * X 0 ω b) ∂P) = (Q *ᵥ β.ofLp) a := by
    simp only [Q, popGram, Matrix.mulVec, dotProduct, Matrix.of_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [integral_const_mul, mul_comm]
  rw [hsum_eq, hQβ]
  simp [qxy, popCross]

/-! ### Section 7.2: Consistency of Least Squares (Theorem 7.1 & Result 7.2) -/

/-- ECON Theorem 7.1.
Consistency of Least Squares: under `Assumption7_1 P Y X`, `Q̂_{XX} →p Q_{XX}`,
`Q̂_{XY} →p Q_{XY}`, `Q̂_{XX}⁻¹ →p Q_{XX}⁻¹`, `Q̂_{Xe} →p 0`, and `β̂ →p β` as `n → ∞`. -/
theorem theorem_7_1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℕ} {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h : Assumption7_1 P Y X) :
    TendstoInMeasure P (sampleGram X) atTop (fun _ => popGram P (X 0)) ∧
      TendstoInMeasure P (sampleCross X Y) atTop (fun _ => popCross P (X 0) (Y 0)) ∧
      TendstoInMeasure P (fun n ω => (sampleGram X n ω)⁻¹) atTop
        (fun _ => (popGram P (X 0))⁻¹) ∧
      TendstoInMeasure P (sampleXe P Y X) atTop (fun _ => 0) ∧
      TendstoInMeasure P (olsEstimator Y X) atTop (fun _ => projCoef P (Y 0) (X 0)) := by
  -- 1. Q̂_XX →p Q_XX
  have hQXX : TendstoInMeasure P (sampleGram X) atTop (fun _ => popGram P (X 0)) := by
    rw [tendstoInMeasure_matrix_iff_entry]
    intro a b
    let g : ℝ × EuclideanSpace ℝ (Fin k) → ℝ := fun z => z.2 a * z.2 b
    have hg : Measurable g :=
      ((PiLp.continuous_apply 2 _ a).comp continuous_snd).measurable.mul
        (((PiLp.continuous_apply 2 _ b).comp continuous_snd).measurable)
    have hwlln := Hansen_PSE.Ch07.theorem_7_4
      (h.indep.comp (fun _ => g) (fun _ => hg))
      (fun i => (h.ident i).comp hg)
      (integrable_XX_of_memLp2 h.memLp_X a b)
    refine hwlln.congr (fun n => Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun _ => rfl)
    simp [g, sampleGram, Matrix.sum_apply]
  -- 2. Q̂_XY →p Q_XY
  have hQXY : TendstoInMeasure P (sampleCross X Y) atTop (fun _ => popCross P (X 0) (Y 0)) := by
    rw [tendstoInMeasure_euclideanSpace_iff_coord]
    intro a
    let g : ℝ × EuclideanSpace ℝ (Fin k) → ℝ := fun z => z.2 a * z.1
    have hg : Measurable g :=
      ((PiLp.continuous_apply 2 _ a).comp continuous_snd).measurable.mul measurable_fst
    have hwlln := Hansen_PSE.Ch07.theorem_7_4
      (h.indep.comp (fun _ => g) (fun _ => hg))
      (fun i => (h.ident i).comp hg)
      (integrable_XY_of_memLp2 h.memLp_Y h.memLp_X a)
    refine hwlln.congr (fun n => Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun _ => rfl)
    simp [g, sampleCross, PiLp.smul_apply, mul_comm]
  -- 3. Q̂_XX⁻¹ →p Q_XX⁻¹
  have hQinv : TendstoInMeasure P (fun n ω => (sampleGram X n ω)⁻¹) atTop
      (fun _ => (popGram P (X 0))⁻¹) :=
    tendstoInMeasure_comp_continuousAt_const (h := Inv.inv)
      (continuousAt_inv_of_posDef h.posDef_Q) hQXX
  -- 4. Q̂_Xe →p 0
  have hQXe : TendstoInMeasure P (sampleXe P Y X) atTop (fun _ => 0) := by
    rw [← popCross_obsError_eq_zero h.memLp_Y h.memLp_X h.posDef_Q,
      tendstoInMeasure_euclideanSpace_iff_coord]
    intro a
    set β := projCoef P (Y 0) (X 0)
    let g : ℝ × EuclideanSpace ℝ (Fin k) → ℝ := fun z => z.2 a * (z.1 - ⟪z.2, β⟫)
    have hg : Measurable g :=
      ((PiLp.continuous_apply 2 _ a).comp continuous_snd).measurable.mul
        (measurable_fst.sub (continuous_snd.inner continuous_const).measurable)
    have he_L2 : MemLp (obsError P Y X 0) 2 P := memLp_obsError_of_memLp h.memLp_Y h.memLp_X
    have hwlln := Hansen_PSE.Ch07.theorem_7_4
      (h.indep.comp (fun _ => g) (fun _ => hg))
      (fun i => (h.ident i).comp hg)
      ((h.memLp_X.eval_piLp a).integrable_mul he_L2)
    refine hwlln.congr (fun n => Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun _ => rfl)
    simp [g, sampleXe, sampleCross, obsError, β, PiLp.smul_apply, mul_comm]
  -- 5. β̂ →p β
  have hβ : TendstoInMeasure P (olsEstimator Y X) atTop (fun _ => projCoef P (Y 0) (X 0)) := by
    let mulMap : Matrix (Fin k) (Fin k) ℝ × EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) :=
      fun p => WithLp.toLp 2 (p.1 *ᵥ p.2.ofLp)
    have hmul_cont : Continuous mulMap := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin k => ℝ)).comp (continuous_pi fun a => ?_)
      simp only [Matrix.mulVec, dotProduct]
      refine continuous_finsetSum Finset.univ fun b _ => ?_
      have h1 : Continuous (fun p : Matrix (Fin k) (Fin k) ℝ × EuclideanSpace ℝ (Fin k) => p.1 a b) :=
        (continuous_apply b).comp ((continuous_apply a).comp continuous_fst)
      have h2 : Continuous (fun p : Matrix (Fin k) (Fin k) ℝ × EuclideanSpace ℝ (Fin k) => p.2 b) :=
        (PiLp.continuous_apply 2 _ b).comp continuous_snd
      exact h1.mul h2
    have hm := tendstoInMeasure_comp_continuousAt_const (h := mulMap) hmul_cont.continuousAt
      (tendstoInMeasure_prodMk_const hQinv hQXY)
    exact hm.congr (fun _ => Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)
  exact ⟨hQXX, hQXY, hQinv, hQXe, hβ⟩

/-- ECON Result (7.2 stochastic-order form of OLS consistency).
Under `Assumption7_1 P Y X`, the OLS estimation error satisfies `β̂ - β →p 0` and
`β̂ - β = o_p(1)` (`IsLittleOpF`). -/
theorem result_7_2_stochastic_order_form_ols {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h : Assumption7_1 P Y X) :
    TendstoInMeasure P (fun n ω => olsEstimator Y X n ω - projCoef P (Y 0) (X 0))
        atTop (fun _ => 0) ∧
      IsLittleOpF (fun _ => P) (fun n ω => olsEstimator Y X n ω - projCoef P (Y 0) (X 0))
        atTop 1 := by
  have hβ := (theorem_7_1 h).2.2.2.2
  have hsub : TendstoInMeasure P (fun n ω => olsEstimator Y X n ω - projCoef P (Y 0) (X 0))
      atTop (fun _ => 0) := by
    have hm := tendstoInMeasure_comp_continuousAt_const
      (h := fun b : EuclideanSpace ℝ (Fin k) => b - projCoef P (Y 0) (X 0))
      (continuous_id.sub continuous_const).continuousAt hβ
    simpa [sub_self] using hm
  refine ⟨hsub, fun ε hε => ?_⟩
  rw [tendstoInMeasure_iff_norm] at hsub
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hsub ε hε)
    (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
  simp only [Pi.one_apply, abs_one, mul_one, Set.mem_ofPred_eq, sub_zero] at hω ⊢
  exact hω.le

/-! ### Section 7.3: Asymptotic Normality and Conditional Covariance (Theorems 7.2, 7.3 & Results 7.3) -/

private lemma integrable_norm_pow_four_of_memLp4 {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {P : Measure Ω} {f : Ω → E} (hf : MemLp f 4 P) :
    Integrable (fun ω => ‖f ω‖ ^ 4) P := by
  have hr := hf.integrable_norm_rpow (by norm_num) (by norm_num)
  simpa using hr

private lemma integrable_score_sq_of_assumption7_2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h : Assumption7_2 P Y X) :
    MemLp (fun ω => obsError P Y X 0 ω • X 0 ω) 2 P ∧
      (∀ a b : Fin k, Integrable (fun ω => X 0 ω a * X 0 ω b * (obsError P Y X 0 ω) ^ 2) P) ∧
      Integrable (fun ω => ‖X 0 ω‖ ^ 3 * |obsError P Y X 0 ω|) P ∧
      Integrable (fun ω => ‖X 0 ω‖ ^ 4) P := by
  have he4 : MemLp (obsError P Y X 0) 4 P := memLp_obsError_of_memLp h.memLp_Y h.memLp_X
  have hX4_int : Integrable (fun ω => ‖X 0 ω‖ ^ 4) P := integrable_norm_pow_four_of_memLp4 h.memLp_X
  have he4_int : Integrable (fun ω => |obsError P Y X 0 ω| ^ 4) P := by
    simpa [Real.norm_eq_abs] using integrable_norm_pow_four_of_memLp4 he4
  have hscore_aem : AEStronglyMeasurable (fun ω => obsError P Y X 0 ω • X 0 ω) P :=
    he4.aestronglyMeasurable.smul h.memLp_X.aestronglyMeasurable
  have hX2e2 : Integrable (fun ω => ‖X 0 ω‖ ^ 2 * (obsError P Y X 0 ω) ^ 2) P := by
    refine (hX4_int.add he4_int).mono'
      ((h.memLp_X.aestronglyMeasurable.norm.pow 2).mul (he4.aestronglyMeasurable.pow 2))
      (ae_of_all P fun ω => ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (sq_nonneg ‖X 0 ω‖) (sq_nonneg (obsError P Y X 0 ω)))]
    have hsq : 0 ≤ (‖X 0 ω‖ ^ 2 - (obsError P Y X 0 ω) ^ 2) ^ 2 := sq_nonneg _
    have habs : |obsError P Y X 0 ω| ^ 4 = ((obsError P Y X 0 ω) ^ 2) ^ 2 := by
      calc |obsError P Y X 0 ω| ^ 4
          = (|obsError P Y X 0 ω| ^ 2) ^ 2 := by ring
        _ = ((obsError P Y X 0 ω) ^ 2) ^ 2 := by rw [sq_abs]
    have hx4 : ‖X 0 ω‖ ^ 4 = (‖X 0 ω‖ ^ 2) ^ 2 := by ring
    have hprod_nn : 0 ≤ ‖X 0 ω‖ ^ 2 * (obsError P Y X 0 ω) ^ 2 := by positivity
    nlinarith
  have hscore_L2 : MemLp (fun ω => obsError P Y X 0 ω • X 0 ω) 2 P := by
    refine (memLp_two_iff_integrable_sq_norm hscore_aem).mpr ?_
    refine hX2e2.congr (ae_of_all P fun ω => ?_)
    dsimp only
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_comm]
  have hentry : ∀ a b : Fin k,
      Integrable (fun ω => X 0 ω a * X 0 ω b * (obsError P Y X 0 ω) ^ 2) P := by
    intro a b
    exact ((hscore_L2.eval_piLp a).integrable_mul (hscore_L2.eval_piLp b)).congr
      (ae_of_all P fun ω => by simp [PiLp.smul_apply]; ring)
  have he_abs_aem : AEStronglyMeasurable (fun ω => |obsError P Y X 0 ω|) P := by
    simpa [Real.norm_eq_abs] using he4.aestronglyMeasurable.norm
  have hX3e : Integrable (fun ω => ‖X 0 ω‖ ^ 3 * |obsError P Y X 0 ω|) P := by
    refine (hX4_int.add he4_int).mono'
      ((h.memLp_X.aestronglyMeasurable.norm.pow 3).mul he_abs_aem)
      (ae_of_all P fun ω => ?_)
    dsimp only [Pi.add_apply]
    set u := ‖X 0 ω‖
    set v := |obsError P Y X 0 ω|
    have hu : 0 ≤ u := norm_nonneg _
    have hv : 0 ≤ v := abs_nonneg _
    have hu4 : 0 ≤ u ^ 4 := by positivity
    have hv4 : 0 ≤ v ^ 4 := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hyoung : 0 ≤ (u - v) ^ 2 * (2 * u ^ 2 + (u + v) ^ 2) := by positivity
    linarith
  exact ⟨hscore_L2, hentry, hX3e, hX4_int⟩

private lemma scoreCov_eq_covMatrix {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h : Assumption7_2 P Y X) :
    scoreCov P (Y 0) (X 0) = covMatrix (fun ω => obsError P Y X 0 ω • X 0 ω) P := by
  have h1 := h.toAssumption7_1
  have hmean0 : ∀ a : Fin k, ∫ ω, obsError P Y X 0 ω * X 0 ω a ∂P = 0 := by
    intro a
    have hz := congrArg (fun v => v a) (popCross_obsError_eq_zero h1.memLp_Y h1.memLp_X h1.posDef_Q)
    simpa [popCross, mul_comm] using hz
  rw [covMatrix_eq_integral_outer]
  ext a b
  simp only [scoreCov, Matrix.of_apply, PiLp.smul_apply, smul_eq_mul, hmean0 a, hmean0 b, sub_zero]
  refine integral_congr_ae (ae_of_all P fun ω => ?_)
  dsimp [obsError]
  ring

private lemma scoreCov_posSemidef {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h : Assumption7_2 P Y X) :
    (scoreCov P (Y 0) (X 0)).PosSemidef := by
  rw [scoreCov_eq_covMatrix h]
  exact covMatrix_posSemidef (integrable_score_sq_of_assumption7_2 h).1

/-- ECON Theorem 7.2.
Under `Assumption7_2 P Y X`, the score second-moment matrix `Ω = E[X X' e²]` has integrable
entries (`Ω < ∞`) and the normalized score sum `n^{-1/2} ∑_{i < n} X_i e_i` converges in
distribution to `N(0, Ω)`. -/
theorem theorem_7_2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℕ} {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h : Assumption7_2 P Y X) :
    (∀ a b : Fin k, Integrable (fun ω => X 0 ω a * X 0 ω b * (obsError P Y X 0 ω) ^ 2) P) ∧
      ∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
        {Z : Ω' → EuclideanSpace ℝ (Fin k)},
        HasLaw Z (multivariateGaussian 0 (scoreCov P (Y 0) (X 0))) P' →
        TendstoInDistribution
          (fun (n : ℕ) ω => (Real.sqrt (n : ℝ))⁻¹ •
            ∑ i ∈ Finset.range n, obsError P Y X i ω • X i ω)
          atTop Z (fun _ => P) P' := by
  obtain ⟨hscore_L2, hentry, _, _⟩ := integrable_score_sq_of_assumption7_2 h
  refine ⟨hentry, ?_⟩
  intro Ω' _ P' _ Z hZ
  set β := projCoef P (Y 0) (X 0)
  let scoreMap : ℝ × EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) :=
    fun z => (z.1 - ⟪z.2, β⟫) • z.2
  have hsm_meas : Measurable scoreMap :=
    (measurable_fst.sub (continuous_snd.inner continuous_const).measurable).smul measurable_snd
  let U : ℕ → Ω → EuclideanSpace ℝ (Fin k) := fun i ω => obsError P Y X i ω • X i ω
  have hU_indep : iIndepFun U P :=
    h.indep.comp (fun _ => scoreMap) (fun _ => hsm_meas)
  have hU_ident : ∀ i, IdentDistrib (U i) (U 0) P P :=
    fun i => (h.ident i).comp hsm_meas
  have hZ' : HasLaw Z (multivariateGaussian 0 (covMatrix (U 0) P)) P' := by
    rwa [← scoreCov_eq_covMatrix h]
  have hclt := Hansen_PSE.Ch08.theorem_8_5 hU_indep hU_ident hscore_L2 hZ'
  have hmean0 : P[U 0] = 0 := by
    have h1 := h.toAssumption7_1
    ext a
    rw [PiLp.zero_apply, eval_integral_piLp (fun b => (hscore_L2.eval_piLp b).integrable one_le_two)]
    have hz := congrArg (fun v => v a) (popCross_obsError_eq_zero h1.memLp_Y h1.memLp_X h1.posDef_Q)
    simpa [U, popCross, PiLp.smul_apply, mul_comm] using hz
  refine hclt.congr (fun n => Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun _ => rfl)
  simp [U, hmean0]

/-- ECON Theorem 7.2.
CLT for the normalized score under the minimal moments named in the Theorem 7.2 remark:
`Assumption7_1 P Y X` plus a square-integrable score `E‖X e‖² < ∞` (no fourth moments):
`n^{-1/2} ∑_{i < n} X_i e_i →d N(0, Ω)`. -/
theorem theorem_7_2_of_memLp_score {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h : Assumption7_1 P Y X)
    (hscore : MemLp (fun ω => obsError P Y X 0 ω • X 0 ω) 2 P)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → EuclideanSpace ℝ (Fin k)}
    (hZ : HasLaw Z (multivariateGaussian 0 (scoreCov P (Y 0) (X 0))) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω => (Real.sqrt (n : ℝ))⁻¹ •
        ∑ i ∈ Finset.range n, obsError P Y X i ω • X i ω)
      atTop Z (fun _ => P) P' := by
  have hcoord : ∀ a : Fin k, ∫ ω, obsError P Y X 0 ω * X 0 ω a ∂P = 0 := by
    intro a
    have hz := congrArg (fun v => v a)
      (popCross_obsError_eq_zero h.memLp_Y h.memLp_X h.posDef_Q)
    simpa [popCross, mul_comm] using hz
  have hcov : scoreCov P (Y 0) (X 0) = covMatrix (fun ω => obsError P Y X 0 ω • X 0 ω) P := by
    rw [covMatrix_eq_integral_outer]
    ext a b
    simp only [scoreCov, Matrix.of_apply, PiLp.smul_apply, smul_eq_mul, hcoord a, hcoord b,
      sub_zero]
    refine integral_congr_ae (ae_of_all P fun ω => ?_)
    dsimp [obsError]
    ring
  set β := projCoef P (Y 0) (X 0)
  let scoreMap : ℝ × EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) :=
    fun z => (z.1 - ⟪z.2, β⟫) • z.2
  have hsm_meas : Measurable scoreMap :=
    (measurable_fst.sub (continuous_snd.inner continuous_const).measurable).smul measurable_snd
  let U : ℕ → Ω → EuclideanSpace ℝ (Fin k) := fun i ω => obsError P Y X i ω • X i ω
  have hU_indep : iIndepFun U P :=
    h.indep.comp (fun _ => scoreMap) (fun _ => hsm_meas)
  have hU_ident : ∀ i, IdentDistrib (U i) (U 0) P P :=
    fun i => (h.ident i).comp hsm_meas
  have hZ' : HasLaw Z (multivariateGaussian 0 (covMatrix (U 0) P)) P' := by
    rwa [← hcov]
  have hclt := Hansen_PSE.Ch08.theorem_8_5 hU_indep hU_ident hscore hZ'
  have hmean0 : P[U 0] = 0 := by
    ext a
    rw [PiLp.zero_apply, eval_integral_piLp (fun b => (hscore.eval_piLp b).integrable one_le_two)]
    have hz := congrArg (fun v => v a)
      (popCross_obsError_eq_zero h.memLp_Y h.memLp_X h.posDef_Q)
    simpa [U, popCross, PiLp.smul_apply, mul_comm] using hz
  refine hclt.congr (fun n => Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun _ => rfl)
  simp [U, hmean0]

/-- ECON Theorem 7.3.
Asymptotic Normality of the Least Squares Estimator: under `Assumption7_2 P Y X`,
`√n (β̂ - β)` converges in distribution to `N(0, V_β)` with `V_β = Q_{XX}⁻¹ Ω Q_{XX}⁻¹`. -/
theorem theorem_7_3 {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {k : ℕ} {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h : Assumption7_2 P Y X)
    {Z : Ω' → EuclideanSpace ℝ (Fin k)}
    (hZ : HasLaw Z (multivariateGaussian 0 (asympVarBeta P (Y 0) (X 0))) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (olsEstimator Y X n ω - projCoef P (Y 0) (X 0)))
      atTop Z (fun _ => P) P' := by
  have h1 := h.toAssumption7_1
  set Q := popGram P (X 0)
  set Ω_mat := scoreCov P (Y 0) (X 0)
  set β := projCoef P (Y 0) (X 0)
  let P_sc : Measure (EuclideanSpace ℝ (Fin k)) := multivariateGaussian 0 Ω_mat
  have hW_law : HasLaw (id : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)) P_sc P_sc :=
    ⟨aemeasurable_id, Measure.map_id⟩
  let S : ℕ → Ω → EuclideanSpace ℝ (Fin k) :=
    fun n ω => (Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, obsError P Y X i ω • X i ω
  have hS_clt : TendstoInDistribution S atTop id (fun _ => P) P_sc :=
    (theorem_7_2 h).2 hW_law
  -- Flatten k × k matrices to EuclideanSpace ℝ (Fin k × Fin k) for Polish Slutsky pairing
  let matToVec : Matrix (Fin k) (Fin k) ℝ → EuclideanSpace ℝ (Fin k × Fin k) :=
    fun M => WithLp.toLp 2 fun p => M p.1 p.2
  let vecToMat : EuclideanSpace ℝ (Fin k × Fin k) → Matrix (Fin k) (Fin k) ℝ :=
    fun v => Matrix.of fun a b => v (a, b)
  have hvecToMat_cont : Continuous vecToMat :=
    continuous_pi fun a => continuous_pi fun b => PiLp.continuous_apply 2 _ (a, b)
  have hQinv_inm := (theorem_7_1 h1).2.2.1
  have hB_inm : TendstoInMeasure P (fun n ω => matToVec (sampleGram X n ω)⁻¹) atTop
      (fun _ => matToVec Q⁻¹) := by
    rw [tendstoInMeasure_euclideanSpace_iff_coord]
    intro p
    exact (tendstoInMeasure_matrix_iff_entry.mp hQinv_inm) p.1 p.2
  have hX_aem : ∀ i, AEMeasurable (X i) P :=
    fun i => (assumption7_1_ident_X h1 i).aemeasurable_fst
  have hQhat_vec_aem : ∀ n, AEMeasurable (fun ω => matToVec (sampleGram X n ω)) P := by
    intro n
    refine (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable (AEMeasurable.of_eval fun p => ?_)
    simp only [sampleGram, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul]
    refine (Finset.aemeasurable_fun_sum (Finset.range n) fun i _ => ?_).const_mul _
    exact ((PiLp.continuous_apply 2 _ p.1).measurable.comp_aemeasurable (hX_aem i)).mul
      ((PiLp.continuous_apply 2 _ p.2).measurable.comp_aemeasurable (hX_aem i))
  have hB_aem : ∀ n, AEMeasurable (fun ω => matToVec (sampleGram X n ω)⁻¹) P := by
    intro n
    let invVec : EuclideanSpace ℝ (Fin k × Fin k) → EuclideanSpace ℝ (Fin k × Fin k) :=
      fun v => matToVec (vecToMat v)⁻¹
    have hinvVec_meas : Measurable invVec := by
      refine (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun p => ?_)
      have heq : (fun v : EuclideanSpace ℝ (Fin k × Fin k) => (vecToMat v)⁻¹ p.1 p.2) =
          fun v => ((vecToMat v).det)⁻¹ * (vecToMat v).adjugate p.1 p.2 := by
        ext v; simp [Matrix.inv_def, Ring.inverse_eq_inv]
      rw [heq]
      have hdet_cont : Continuous (fun v => (vecToMat v).det) := hvecToMat_cont.matrix_det
      have hadj_cont : Continuous (fun v => (vecToMat v).adjugate p.1 p.2) :=
        (continuous_apply p.2).comp ((continuous_apply p.1).comp hvecToMat_cont.matrix_adjugate)
      exact hdet_cont.measurable.inv.mul hadj_cont.measurable
    have hcomp_eq : (fun ω => matToVec (sampleGram X n ω)⁻¹) =
        fun ω => invVec (matToVec (sampleGram X n ω)) := by
      ext ω p
      have hvm : vecToMat (matToVec (sampleGram X n ω)) = sampleGram X n ω := by
        ext a b; rfl
      dsimp [invVec]
      rw [hvm]
    rw [hcomp_eq]
    exact hinvVec_meas.comp_aemeasurable (hQhat_vec_aem n)
  let action : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k × Fin k) →
      EuclideanSpace ℝ (Fin k) :=
    fun p => WithLp.toLp 2 ((Matrix.of fun a b => p.2 (a, b)) *ᵥ p.1.ofLp)
  have hact_cont : Continuous action := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin k => ℝ)).comp (continuous_pi fun a => ?_)
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    refine continuous_finsetSum Finset.univ fun b _ => ?_
    exact ((PiLp.continuous_apply 2 _ (a, b)).comp continuous_snd).mul
      ((PiLp.continuous_apply 2 _ b).comp continuous_fst)
  have hprod_clt : TendstoInDistribution
      (fun n ω => action (S n ω, matToVec (sampleGram X n ω)⁻¹))
      atTop (fun w => action (w, matToVec Q⁻¹)) (fun _ => P) P_sc :=
    hS_clt.continuous_comp_prodMk_of_tendstoInMeasure_const hact_cont hB_inm hB_aem
  -- Remainder R_n vanishes on {det Q̂_XX > 0} for n ≥ 1
  let R_rem : ℕ → Ω → EuclideanSpace ℝ (Fin k) := fun n ω =>
    Real.sqrt (n : ℝ) • (olsEstimator Y X n ω - β) -
      action (S n ω, matToVec (sampleGram X n ω)⁻¹)
  have hdet_inm : TendstoInMeasure P (fun n ω => (sampleGram X n ω).det) atTop (fun _ => Q.det) :=
    tendstoInMeasure_comp_continuousAt_const (h := Matrix.det)
      continuous_id.matrix_det.continuousAt (theorem_7_1 h1).1
  have hQdet_pos : 0 < Q.det := h.posDef_Q.det_pos
  have hR_inm : TendstoInMeasure P R_rem atTop (fun _ => 0) := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have hdet_bad := (tendstoInMeasure_iff_norm.mp hdet_inm) (Q.det / 2) (half_pos hQdet_pos)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdet_bad
      (fun _ => zero_le) ?_
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · dsimp only
      have hempty : {ω : Ω | ε ≤ ‖R_rem 0 ω - 0‖} = ∅ := by
        ext ω
        simp [R_rem, S, action, matToVec, hε.not_ge]
      rw [hempty, measure_empty]
      exact zero_le
    · refine measure_mono fun ω hω => ?_
      by_contra hlt
      have hclose : |(sampleGram X n ω).det - Q.det| < Q.det / 2 := by
        simpa [Real.norm_eq_abs] using not_le.mp hlt
      have hdet_pos_ω : 0 < (sampleGram X n ω).det := by linarith [(abs_lt.mp hclose).1]
      have hisUnit_det : IsUnit (sampleGram X n ω).det := Ne.isUnit hdet_pos_ω.ne'
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
      -- Algebraic identity on {det Q̂_XX ≠ 0}: √n (β̂ - β) = Q̂_XX⁻¹ S_n
      have hdecomp_XY : (sampleCross X Y n ω).ofLp =
          sampleGram X n ω *ᵥ β.ofLp + (sampleXe P Y X n ω).ofLp := by
        ext a
        have hsum_coord : ∀ f : ℕ → EuclideanSpace ℝ (Fin k),
            (∑ i ∈ Finset.range n, f i).ofLp a = ∑ i ∈ Finset.range n, (f i).ofLp a :=
          fun f => euclideanSpace_sum_apply (Finset.range n) f a
        simp only [sampleCross, sampleXe, obsError, sampleGram, PiLp.smul_apply, hsum_coord,
          Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.sum_apply,
          Matrix.of_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul, PiLp.inner_apply]
        rw [Finset.sum_comm]
        have h1 : (∑ i ∈ Finset.range n, ∑ x : Fin k, (n : ℝ)⁻¹ * (X i ω a * X i ω x) * β x) +
            ∑ i ∈ Finset.range n, (n : ℝ)⁻¹ * ((Y i ω - ∑ x : Fin k, β x * X i ω x) * X i ω a) =
            ∑ i ∈ Finset.range n, (n : ℝ)⁻¹ * (Y i ω * X i ω a) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          have h2 : ∑ x : Fin k, (n : ℝ)⁻¹ * (X i ω a * X i ω x) * β x =
              (n : ℝ)⁻¹ * ((∑ x : Fin k, β x * X i ω x) * X i ω a) := by
            rw [Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun x _ => by ring
          rw [h2]; ring
        exact h1.symm
      have hdiff_β : olsEstimator Y X n ω - β =
          WithLp.toLp 2 ((sampleGram X n ω)⁻¹ *ᵥ (sampleXe P Y X n ω).ofLp) := by
        ext a
        simp only [olsEstimator, PiLp.sub_apply]
        change ((sampleGram X n ω)⁻¹ *ᵥ (sampleCross X Y n ω).ofLp) a - β a = _
        rw [hdecomp_XY, Matrix.mulVec_add, Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul _ hisUnit_det, Matrix.one_mulVec, Pi.add_apply, add_sub_cancel_left]
      have hsqrt_scale : Real.sqrt (n : ℝ) • sampleXe P Y X n ω = S n ω := by
        ext a
        have hsum_coord : ∀ f : ℕ → EuclideanSpace ℝ (Fin k),
            (∑ i ∈ Finset.range n, f i).ofLp a = ∑ i ∈ Finset.range n, (f i).ofLp a :=
          fun f => euclideanSpace_sum_apply (Finset.range n) f a
        simp only [sampleXe, sampleCross, S, PiLp.smul_apply, hsum_coord, smul_eq_mul]
        have hsq : Real.sqrt (n : ℝ) * (n : ℝ)⁻¹ = (Real.sqrt (n : ℝ))⁻¹ := by
          have hpos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)
          have hsqn : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
            Real.mul_self_sqrt (Nat.cast_nonneg n)
          field_simp [hn0, hpos.ne']
          linarith
        rw [← mul_assoc, hsq]
      have hR0 : R_rem n ω = 0 := by
        dsimp [R_rem]
        rw [hdiff_β, ← hsqrt_scale]
        ext a
        simp only [action, matToVec, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply,
          Matrix.of_apply, Matrix.mulVec, dotProduct]
        change Real.sqrt (n : ℝ) * (∑ x : Fin k, (sampleGram X n ω)⁻¹ a x * sampleXe P Y X n ω x) -
            ∑ x : Fin k, (sampleGram X n ω)⁻¹ a x * (Real.sqrt (n : ℝ) * sampleXe P Y X n ω x) = 0
        rw [Finset.mul_sum]
        have hsum_eq : (∑ x : Fin k, Real.sqrt (n : ℝ) *
            ((sampleGram X n ω)⁻¹ a x * sampleXe P Y X n ω x)) =
            ∑ x : Fin k, (sampleGram X n ω)⁻¹ a x *
              (Real.sqrt (n : ℝ) * sampleXe P Y X n ω x) :=
          Finset.sum_congr rfl fun x _ => by ring
        rw [hsum_eq, sub_self]
      simp [hR0, hε.not_ge] at hω
  have hY_aem : ∀ i, AEMeasurable (Y i) P :=
    fun i => (assumption7_1_ident_Y h1 i).aemeasurable_fst
  have hXY_aem : ∀ n, AEMeasurable (sampleCross X Y n) P := fun n =>
    (Finset.aemeasurable_fun_sum (Finset.range n) fun i _ =>
      (hY_aem i).smul (hX_aem i)).const_smul (n : ℝ)⁻¹
  have hols_aem : ∀ n, AEMeasurable (olsEstimator Y X n) P := by
    intro n
    let mulMap : EuclideanSpace ℝ (Fin k × Fin k) × EuclideanSpace ℝ (Fin k) →
        EuclideanSpace ℝ (Fin k) :=
      fun p => WithLp.toLp 2 ((Matrix.of fun a b => p.1 (a, b)) *ᵥ p.2.ofLp)
    have hmul_cont : Continuous mulMap := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin k => ℝ)).comp (continuous_pi fun a => ?_)
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
      exact continuous_finsetSum Finset.univ fun b _ =>
        ((PiLp.continuous_apply 2 _ (a, b)).comp continuous_fst).mul
          ((PiLp.continuous_apply 2 _ b).comp continuous_snd)
    exact hmul_cont.measurable.comp_aemeasurable ((hB_aem n).prodMk (hXY_aem n))
  have hR_aem : ∀ n, AEMeasurable (R_rem n) P := fun n =>
    (((hols_aem n).sub_const β).const_smul (Real.sqrt (n : ℝ))).sub
      (hprod_clt.forall_aemeasurable n)
  have hsum_clt := hprod_clt.add_of_tendstoInMeasure_const hR_inm hR_aem
  have hlhs_eq : (fun n => (fun ω => action (S n ω, matToVec (sampleGram X n ω)⁻¹)) + R_rem n) =
      fun (n : ℕ) ω => Real.sqrt (n : ℝ) • (olsEstimator Y X n ω - β) := by
    ext n ω a; simp [R_rem]
  rw [hlhs_eq] at hsum_clt
  -- Identify the Gaussian pushforward law Q⁻¹ N(0, Ω) = N(0, Q⁻¹ Ω Q⁻¹)
  let L : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    ProbabilityTheory.matrixToEuclideanCLMRect Q⁻¹
  have hlim_eq : (fun w : EuclideanSpace ℝ (Fin k) => action (w, matToVec Q⁻¹) + 0) = L := by
    ext w a
    simp only [action, matToVec, L, add_zero, ProbabilityTheory.ofLp_matrixToEuclideanCLMRect]
    rfl
  rw [hlim_eq] at hsum_clt
  have hQinv_symm : (Q⁻¹)ᵀ = Q⁻¹ := by
    have hQsymm : Qᵀ = Q := popGram_isSymm P (X 0)
    rw [Matrix.transpose_nonsing_inv, hQsymm]
  have hmap_law : P_sc.map L = P'.map Z := by
    dsimp [P_sc]
    rw [multivariateGaussian_map_clm L 0 (scoreCov_posSemidef h), map_zero,
      clmToMatrix_matrixToEuclideanCLMRect, hQinv_symm, ← asympVarBeta, hZ.map_eq]
  have : IsProbabilityMeasure (P_sc.map L) :=
    isProbabilityMeasure_map_of_aemeasurable hsum_clt.aemeasurable_limit
  have : IsProbabilityMeasure (P'.map Z) :=
    isProbabilityMeasure_map_of_aemeasurable hZ.aemeasurable
  refine ⟨hsum_clt.forall_aemeasurable, hZ.aemeasurable, ?_⟩
  have hpt : (⟨P_sc.map L, inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ (Fin k))) =
      ⟨P'.map Z, inferInstance⟩ := Subtype.ext hmap_law
  rw [← hpt]
  exact hsum_clt.tendsto

/-- ECON Result (7.3 scaled conditional covariance).
Under `Assumption7_2 P Y X` and the linear CEF condition `E[e_0 | σ(X_0)] = 0` a.s. (with Borel
measurable `X_i`), `n V_{β̂} = n (X' X)⁻¹ (X' D X) (X' X)⁻¹` with diagonal entries
`σ²(X_i) = P[e_i² | σ(X_i)]` converges in probability to `V_β = Q_{XX}⁻¹ Ω Q_{XX}⁻¹`. -/
theorem result_7_3_scaled_conditional_covariance {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ}
    {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h : Assumption7_2 P Y X)
    (hX_meas : ∀ i : ℕ, Measurable (X i))
    (_hcef : P[obsError P Y X 0 | MeasurableSpace.comap (X 0) inferInstance] =ᵐ[P] 0) :
    let mX : ℕ → MeasurableSpace Ω := fun i => MeasurableSpace.comap (X i) inferInstance
    let σ2X : ℕ → Ω → ℝ := fun i => P[fun ω => (obsError P Y X i ω) ^ 2 | mX i]
    TendstoInMeasure P
      (fun (n : ℕ) ω => (n : ℝ) •
        ((∑ i ∈ Finset.range n, Matrix.of fun a b => X i ω a * X i ω b)⁻¹ *
          (∑ i ∈ Finset.range n, σ2X i ω • Matrix.of fun a b => X i ω a * X i ω b) *
          (∑ i ∈ Finset.range n, Matrix.of fun a b => X i ω a * X i ω b)⁻¹))
      atTop (fun _ => asympVarBeta P (Y 0) (X 0)) := by
  dsimp only
  let mX : ℕ → MeasurableSpace Ω := fun i => MeasurableSpace.comap (X i) inferInstance
  have hmX_le : ∀ i, mX i ≤ ‹MeasurableSpace Ω› := fun i => (hX_meas i).comap_le
  let σ2X : ℕ → Ω → ℝ := fun i => P[fun ω => (obsError P Y X i ω) ^ 2 | mX i]
  -- Doob-Dynkin factorization at i = 0: σ2X 0 = s ∘ X 0 for a Borel-measurable s : ℝ^k → ℝ
  have hsm0 : StronglyMeasurable[mX 0] (σ2X 0) := stronglyMeasurable_condExp
  obtain ⟨s, hs_sm, hs_eq0⟩ := hsm0.exists_eq_measurable_comp
  have hs_meas : Measurable s := hs_sm.measurable
  -- Show σ2X i =ᵐ[P] s ∘ X i for every i : ℕ via ae_eq_condExp_of_forall_setIntegral_eq
  have he_L4 : MemLp (obsError P Y X 0) 4 P := memLp_obsError_of_memLp h.memLp_Y h.memLp_X
  have he_sq_int : ∀ i, Integrable (fun ω => (obsError P Y X i ω) ^ 2) P := by
    intro i
    let g_e2 : ℝ × EuclideanSpace ℝ (Fin k) → ℝ :=
      fun z => (z.1 - ⟪z.2, projCoef P (Y 0) (X 0)⟫) ^ 2
    have hg_meas : Measurable g_e2 :=
      (measurable_fst.sub (continuous_snd.inner continuous_const).measurable).pow_const 2
    have h0_int : Integrable (fun ω => g_e2 (Y 0 ω, X 0 ω)) P :=
      (he_L4.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).integrable_sq
    exact ((h.ident i).comp hg_meas).symm.integrable_snd h0_int
  have hsX0_int : Integrable (s ∘ X 0) P := by
    rw [← hs_eq0]
    exact integrable_condExp
  have hsXi_ae : ∀ i : ℕ, (s ∘ X i) =ᵐ[P] σ2X i := by
    intro i
    have hsXi_int : Integrable (s ∘ X i) P :=
      ((assumption7_1_ident_X h.toAssumption7_1 i).comp hs_meas).symm.integrable_snd hsX0_int
    have : SigmaFinite (P.trim (hmX_le i)) := by infer_instance
    refine ae_eq_condExp_of_forall_setIntegral_eq (hmX_le i) (he_sq_int i)
      (fun _ _ _ => hsXi_int.integrableOn) (fun A hA _ => ?_)
      (hs_sm.comp_measurable (Measurable.of_comap_le le_rfl)).aestronglyMeasurable
    obtain ⟨B, hB_meas, rfl⟩ := hA
    have h_lhs : ∫ ω in X i ⁻¹' B, (s ∘ X i) ω ∂P = ∫ ω in X 0 ⁻¹' B, σ2X 0 ω ∂P := by
      have hind_meas : Measurable (B.indicator s) := hs_meas.indicator hB_meas
      have h1 : ∫ ω in X i ⁻¹' B, (s ∘ X i) ω ∂P = ∫ ω, (B.indicator s) (X i ω) ∂P := by
        rw [← integral_indicator ((hX_meas i) hB_meas)]
        exact integral_congr_ae (ae_of_all P fun ω => by
          by_cases hω : X i ω ∈ B <;> simp [hω])
      have h2 : ∫ ω in X 0 ⁻¹' B, σ2X 0 ω ∂P = ∫ ω, (B.indicator s) (X 0 ω) ∂P := by
        rw [hs_eq0, ← integral_indicator ((hX_meas 0) hB_meas)]
        exact integral_congr_ae (ae_of_all P fun ω => by
          by_cases hω : X 0 ω ∈ B <;> simp [hω])
      rw [h1, h2]
      exact ((assumption7_1_ident_X h.toAssumption7_1 i).comp hind_meas).integral_eq
    have h_rhs : ∫ ω in X i ⁻¹' B, (obsError P Y X i ω) ^ 2 ∂P =
        ∫ ω in X 0 ⁻¹' B, (obsError P Y X 0 ω) ^ 2 ∂P := by
      let gB : ℝ × EuclideanSpace ℝ (Fin k) → ℝ := fun z =>
        B.indicator (fun _ => (1 : ℝ)) z.2 * (z.1 - ⟪z.2, projCoef P (Y 0) (X 0)⟫) ^ 2
      have hgB_meas : Measurable gB :=
        ((measurable_const.indicator hB_meas).comp measurable_snd).mul
          ((measurable_fst.sub (continuous_snd.inner continuous_const).measurable).pow_const 2)
      have h1 : ∀ j, ∫ ω in X j ⁻¹' B, (obsError P Y X j ω) ^ 2 ∂P =
          ∫ ω, gB (Y j ω, X j ω) ∂P := by
        intro j
        rw [← integral_indicator ((hX_meas j) hB_meas)]
        exact integral_congr_ae (ae_of_all P fun ω => by
          by_cases hω : X j ω ∈ B <;> simp [gB, obsError, hω])
      rw [h1 i, h1 0]
      exact ((h.ident i).comp hgB_meas).integral_eq
    rw [h_lhs, h_rhs]
    have hA0 : MeasurableSet[mX 0] (X 0 ⁻¹' B) := ⟨B, hB_meas, rfl⟩
    have : SigmaFinite (P.trim (hmX_le 0)) := by infer_instance
    exact setIntegral_condExp (hmX_le 0) (he_sq_int 0) hA0
  -- Tower property and WLLN for n⁻¹ ∑ s(X_i) X_i X_i' →p Ω
  let meat_s : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ := fun n ω =>
    (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
      s (X i ω) • Matrix.of fun a b => X i ω a * X i ω b
  have hmeat_s_inm : TendstoInMeasure P meat_s atTop (fun _ => scoreCov P (Y 0) (X 0)) := by
    rw [tendstoInMeasure_matrix_iff_entry]
    intro a b
    let g_ab : EuclideanSpace ℝ (Fin k) → ℝ := fun x => x a * x b * s x
    have hg_ab_meas : Measurable g_ab :=
      ((PiLp.continuous_apply 2 _ a).measurable.mul
        (PiLp.continuous_apply 2 _ b).measurable).mul hs_meas
    -- Pull-out property: P[X_0 a * X_0 b * e_0² | mX 0] =ᵐ X_0 a * X_0 b * σ2X 0
    have hf_mX : StronglyMeasurable[mX 0] (fun ω => X 0 ω a * X 0 ω b) := by
      let pairFn : EuclideanSpace ℝ (Fin k) → ℝ := fun x => x a * x b
      have hp_meas : Measurable pairFn :=
        (PiLp.continuous_apply 2 _ a).measurable.mul (PiLp.continuous_apply 2 _ b).measurable
      have hm : @Measurable Ω ℝ (mX 0) _ (pairFn ∘ X 0) :=
        hp_meas.comp (@Measurable.of_comap_le Ω (EuclideanSpace ℝ (Fin k)) (mX 0) _ (X 0) le_rfl)
      exact hm.stronglyMeasurable
    let f_ab : Ω → ℝ := fun ω => X 0 ω a * X 0 ω b
    let g_e : Ω → ℝ := fun ω => (obsError P Y X 0 ω) ^ 2
    have hfg_int : Integrable (f_ab * g_e) P :=
      (integrable_score_sq_of_assumption7_2 h).2.1 a b
    have hpull := condExp_mul_of_stronglyMeasurable_left (m := mX 0) hf_mX hfg_int (he_sq_int 0)
    have hg0_ae : (g_ab ∘ X 0) =ᵐ[P] P[f_ab * g_e | mX 0] := by
      have h1 : (g_ab ∘ X 0) =ᵐ[P] f_ab * σ2X 0 := Eventually.of_forall fun ω => by
        change g_ab (X 0 ω) = f_ab ω * σ2X 0 ω
        rw [hs_eq0]; rfl
      exact h1.trans hpull.symm
    have hg0_int : Integrable (g_ab ∘ X 0) P := integrable_condExp.congr hg0_ae.symm
    have hg0_mean : P[g_ab ∘ X 0] = scoreCov P (Y 0) (X 0) a b := by
      rw [integral_congr_ae hg0_ae, integral_condExp (hmX_le 0)]
      rfl
    have hX_indep := assumption7_1_indep_X h.toAssumption7_1
    have hX_ident := assumption7_1_ident_X h.toAssumption7_1
    have hwlln := Hansen_PSE.Ch07.theorem_7_4
      (hX_indep.comp (fun _ => g_ab) (fun _ => hg_ab_meas))
      (fun i => (hX_ident i).comp hg_ab_meas)
      hg0_int
    rw [hg0_mean] at hwlln
    refine hwlln.congr (fun n => Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun _ => rfl)
    simp only [meat_s, g_ab, Function.comp_apply, Matrix.smul_apply, Matrix.sum_apply,
      Matrix.of_apply, smul_eq_mul]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  -- Replace s(X_i) by σ2X i a.e.
  let meat_cond : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ := fun n ω =>
    (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
      σ2X i ω • Matrix.of fun a b => X i ω a * X i ω b
  have hmeat_inm : TendstoInMeasure P meat_cond atTop (fun _ => scoreCov P (Y 0) (X 0)) := by
    refine hmeat_s_inm.congr (fun n => ?_) (Eventually.of_forall fun _ => rfl)
    have hall : ∀ᵐ ω ∂P, ∀ i ∈ Finset.range n, s (X i ω) = σ2X i ω :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr fun i _ => hsXi_ae i
    filter_upwards [hall] with ω hω
    ext a b
    simp only [meat_s, meat_cond, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul]
    congr 1
    exact Finset.sum_congr rfl fun i hi => by rw [hω i hi]
  -- Sandwich with Q̂_XX⁻¹ →p Q_XX⁻¹
  have hQinv_inm := (theorem_7_1 h.toAssumption7_1).2.2.1
  let sand : Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ → Matrix (Fin k) (Fin k) ℝ :=
    fun p => p.1 * p.2 * p.1
  have hsand_cont : Continuous sand := (continuous_fst.mul continuous_snd).mul continuous_fst
  have hsand_raw := tendstoInMeasure_comp_continuousAt_const (h := sand) hsand_cont.continuousAt
    (tendstoInMeasure_prodMk_const hQinv_inm hmeat_inm)
  have hsand_inm : TendstoInMeasure P
      (fun n ω => (sampleGram X n ω)⁻¹ * meat_cond n ω * (sampleGram X n ω)⁻¹)
      atTop (fun _ => asympVarBeta P (Y 0) (X 0)) :=
    hsand_raw.congr (fun _ => Eventually.of_forall fun _ => rfl)
      (Eventually.of_forall fun _ => rfl)
  refine hsand_inm.congr' ?_ (Eventually.of_forall fun _ => rfl)
  filter_upwards [eventually_ge_atTop 1] with n hn
  refine Eventually.of_forall fun ω => ?_
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hG : (∑ i ∈ Finset.range n, Matrix.of fun a b => X i ω a * X i ω b) =
      (n : ℝ) • sampleGram X n ω := by
    simp [sampleGram, smul_smul, hn0]
  have hM : (∑ i ∈ Finset.range n, σ2X i ω • Matrix.of fun a b => X i ω a * X i ω b) =
      (n : ℝ) • meat_cond n ω := by
    simp [meat_cond, smul_smul, hn0]
  change (sampleGram X n ω)⁻¹ * meat_cond n ω * (sampleGram X n ω)⁻¹ =
    (n : ℝ) • (((∑ i ∈ Finset.range n, Matrix.of fun a b => X i ω a * X i ω b)⁻¹ *
      (∑ i ∈ Finset.range n, σ2X i ω • Matrix.of fun a b => X i ω a * X i ω b)) *
      (∑ i ∈ Finset.range n, Matrix.of fun a b => X i ω a * X i ω b)⁻¹)
  rw [hG, hM, matrix_smul_inv hn0]
  ext a b
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
  field_simp [hn0]

/-- ECON Result (7.3 scaled conditional covariance).
Version matching the remark's hypotheses, with no conditional-mean assumption: under
`Assumption7_1 P Y X`, `E‖X‖² e² < ∞` (entrywise), and Borel measurable `X_i`,
`n (X' X)⁻¹ (X' D X) (X' X)⁻¹ →p V_β` with `D = diag(σ²(X_i))`, `σ²(X_i) = P[e_i² | σ(X_i)]`.
The linear CEF condition is needed only to identify this matrix with `var[β̂ | X]`. -/
theorem result_7_3_scaled_conditional_covariance_of_score_moment {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ}
    {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h : Assumption7_1 P Y X)
    (hΩ : ∀ a b : Fin k,
      Integrable (fun ω => X 0 ω a * X 0 ω b * (obsError P Y X 0 ω) ^ 2) P)
    (hX_meas : ∀ i : ℕ, Measurable (X i)) :
    let mX : ℕ → MeasurableSpace Ω := fun i => MeasurableSpace.comap (X i) inferInstance
    let σ2X : ℕ → Ω → ℝ := fun i => P[fun ω => (obsError P Y X i ω) ^ 2 | mX i]
    TendstoInMeasure P
      (fun (n : ℕ) ω => (n : ℝ) •
        ((∑ i ∈ Finset.range n, Matrix.of fun a b => X i ω a * X i ω b)⁻¹ *
          (∑ i ∈ Finset.range n, σ2X i ω • Matrix.of fun a b => X i ω a * X i ω b) *
          (∑ i ∈ Finset.range n, Matrix.of fun a b => X i ω a * X i ω b)⁻¹))
      atTop (fun _ => asympVarBeta P (Y 0) (X 0)) := by
  dsimp only
  let mX : ℕ → MeasurableSpace Ω := fun i => MeasurableSpace.comap (X i) inferInstance
  have hmX_le : ∀ i, mX i ≤ ‹MeasurableSpace Ω› := fun i => (hX_meas i).comap_le
  let σ2X : ℕ → Ω → ℝ := fun i => P[fun ω => (obsError P Y X i ω) ^ 2 | mX i]
  have hX_ident : ∀ i : ℕ, IdentDistrib (X i) (X 0) P P := fun i => (h.ident i).comp measurable_snd
  have hX_indep : iIndepFun X P := h.indep.comp (fun _ => Prod.snd) (fun _ => measurable_snd)
  have hsm0 : StronglyMeasurable[mX 0] (σ2X 0) := stronglyMeasurable_condExp
  obtain ⟨s, hs_sm, hs_eq0⟩ := hsm0.exists_eq_measurable_comp
  have hs_meas : Measurable s := hs_sm.measurable
  have he_L2 : MemLp (obsError P Y X 0) 2 P := by
    have hinner : MemLp (fun ω => ⟪X 0 ω, projCoef P (Y 0) (X 0)⟫) 2 P := by
      have heq : (fun ω => ⟪X 0 ω, projCoef P (Y 0) (X 0)⟫) =
          fun ω => ∑ a : Fin k, projCoef P (Y 0) (X 0) a * X 0 ω a := by
        ext ω; simp [PiLp.inner_apply]
      rw [heq]
      exact memLp_finsetSum Finset.univ fun a _ => (h.memLp_X.eval_piLp a).const_mul _
    exact h.memLp_Y.sub hinner
  have he_sq_int : ∀ i, Integrable (fun ω => (obsError P Y X i ω) ^ 2) P := by
    intro i
    let g_e2 : ℝ × EuclideanSpace ℝ (Fin k) → ℝ :=
      fun z => (z.1 - ⟪z.2, projCoef P (Y 0) (X 0)⟫) ^ 2
    have hg_meas : Measurable g_e2 :=
      (measurable_fst.sub (continuous_snd.inner continuous_const).measurable).pow_const 2
    have h0_int : Integrable (fun ω => g_e2 (Y 0 ω, X 0 ω)) P := he_L2.integrable_sq
    exact ((h.ident i).comp hg_meas).symm.integrable_snd h0_int
  have hsX0_int : Integrable (s ∘ X 0) P := by
    rw [← hs_eq0]
    exact integrable_condExp
  have hsXi_ae : ∀ i : ℕ, (s ∘ X i) =ᵐ[P] σ2X i := by
    intro i
    have hsXi_int : Integrable (s ∘ X i) P :=
      ((hX_ident i).comp hs_meas).symm.integrable_snd hsX0_int
    have : SigmaFinite (P.trim (hmX_le i)) := by infer_instance
    refine ae_eq_condExp_of_forall_setIntegral_eq (hmX_le i) (he_sq_int i)
      (fun _ _ _ => hsXi_int.integrableOn) (fun A hA _ => ?_)
      (hs_sm.comp_measurable (Measurable.of_comap_le le_rfl)).aestronglyMeasurable
    obtain ⟨B, hB_meas, rfl⟩ := hA
    have h_lhs : ∫ ω in X i ⁻¹' B, (s ∘ X i) ω ∂P = ∫ ω in X 0 ⁻¹' B, σ2X 0 ω ∂P := by
      have hind_meas : Measurable (B.indicator s) := hs_meas.indicator hB_meas
      have h1 : ∫ ω in X i ⁻¹' B, (s ∘ X i) ω ∂P = ∫ ω, (B.indicator s) (X i ω) ∂P := by
        rw [← integral_indicator ((hX_meas i) hB_meas)]
        exact integral_congr_ae (ae_of_all P fun ω => by
          by_cases hω : X i ω ∈ B <;> simp [hω])
      have h2 : ∫ ω in X 0 ⁻¹' B, σ2X 0 ω ∂P = ∫ ω, (B.indicator s) (X 0 ω) ∂P := by
        rw [hs_eq0, ← integral_indicator ((hX_meas 0) hB_meas)]
        exact integral_congr_ae (ae_of_all P fun ω => by
          by_cases hω : X 0 ω ∈ B <;> simp [hω])
      rw [h1, h2]
      exact ((hX_ident i).comp hind_meas).integral_eq
    have h_rhs : ∫ ω in X i ⁻¹' B, (obsError P Y X i ω) ^ 2 ∂P =
        ∫ ω in X 0 ⁻¹' B, (obsError P Y X 0 ω) ^ 2 ∂P := by
      let gB : ℝ × EuclideanSpace ℝ (Fin k) → ℝ := fun z =>
        B.indicator (fun _ => (1 : ℝ)) z.2 * (z.1 - ⟪z.2, projCoef P (Y 0) (X 0)⟫) ^ 2
      have hgB_meas : Measurable gB :=
        ((measurable_const.indicator hB_meas).comp measurable_snd).mul
          ((measurable_fst.sub (continuous_snd.inner continuous_const).measurable).pow_const 2)
      have h1 : ∀ j, ∫ ω in X j ⁻¹' B, (obsError P Y X j ω) ^ 2 ∂P =
          ∫ ω, gB (Y j ω, X j ω) ∂P := by
        intro j
        rw [← integral_indicator ((hX_meas j) hB_meas)]
        exact integral_congr_ae (ae_of_all P fun ω => by
          by_cases hω : X j ω ∈ B <;> simp [gB, obsError, hω])
      rw [h1 i, h1 0]
      exact ((h.ident i).comp hgB_meas).integral_eq
    rw [h_lhs, h_rhs]
    have hA0 : MeasurableSet[mX 0] (X 0 ⁻¹' B) := ⟨B, hB_meas, rfl⟩
    have : SigmaFinite (P.trim (hmX_le 0)) := by infer_instance
    exact setIntegral_condExp (hmX_le 0) (he_sq_int 0) hA0
  let meat_s : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ := fun n ω =>
    (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
      s (X i ω) • Matrix.of fun a b => X i ω a * X i ω b
  have hmeat_s_inm : TendstoInMeasure P meat_s atTop (fun _ => scoreCov P (Y 0) (X 0)) := by
    rw [tendstoInMeasure_matrix_iff_entry]
    intro a b
    let g_ab : EuclideanSpace ℝ (Fin k) → ℝ := fun x => x a * x b * s x
    have hg_ab_meas : Measurable g_ab :=
      ((PiLp.continuous_apply 2 _ a).measurable.mul
        (PiLp.continuous_apply 2 _ b).measurable).mul hs_meas
    have hf_mX : StronglyMeasurable[mX 0] (fun ω => X 0 ω a * X 0 ω b) := by
      let pairFn : EuclideanSpace ℝ (Fin k) → ℝ := fun x => x a * x b
      have hp_meas : Measurable pairFn :=
        (PiLp.continuous_apply 2 _ a).measurable.mul (PiLp.continuous_apply 2 _ b).measurable
      have hm : @Measurable Ω ℝ (mX 0) _ (pairFn ∘ X 0) :=
        hp_meas.comp (@Measurable.of_comap_le Ω (EuclideanSpace ℝ (Fin k)) (mX 0) _ (X 0) le_rfl)
      exact hm.stronglyMeasurable
    let f_ab : Ω → ℝ := fun ω => X 0 ω a * X 0 ω b
    let g_e : Ω → ℝ := fun ω => (obsError P Y X 0 ω) ^ 2
    have hfg_int : Integrable (f_ab * g_e) P := hΩ a b
    have hpull := condExp_mul_of_stronglyMeasurable_left (m := mX 0) hf_mX hfg_int (he_sq_int 0)
    have hg0_ae : (g_ab ∘ X 0) =ᵐ[P] P[f_ab * g_e | mX 0] := by
      have h1 : (g_ab ∘ X 0) =ᵐ[P] f_ab * σ2X 0 := Eventually.of_forall fun ω => by
        change g_ab (X 0 ω) = f_ab ω * σ2X 0 ω
        rw [hs_eq0]; rfl
      exact h1.trans hpull.symm
    have hg0_int : Integrable (g_ab ∘ X 0) P := integrable_condExp.congr hg0_ae.symm
    have hg0_mean : P[g_ab ∘ X 0] = scoreCov P (Y 0) (X 0) a b := by
      rw [integral_congr_ae hg0_ae, integral_condExp (hmX_le 0)]
      rfl
    have hwlln := Hansen_PSE.Ch07.theorem_7_4
      (hX_indep.comp (fun _ => g_ab) (fun _ => hg_ab_meas))
      (fun i => (hX_ident i).comp hg_ab_meas)
      hg0_int
    rw [hg0_mean] at hwlln
    refine hwlln.congr (fun n => Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun _ => rfl)
    simp only [meat_s, g_ab, Function.comp_apply, Matrix.smul_apply, Matrix.sum_apply,
      Matrix.of_apply, smul_eq_mul]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  let meat_cond : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ := fun n ω =>
    (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
      σ2X i ω • Matrix.of fun a b => X i ω a * X i ω b
  have hmeat_inm : TendstoInMeasure P meat_cond atTop (fun _ => scoreCov P (Y 0) (X 0)) := by
    refine hmeat_s_inm.congr (fun n => ?_) (Eventually.of_forall fun _ => rfl)
    have hall : ∀ᵐ ω ∂P, ∀ i ∈ Finset.range n, s (X i ω) = σ2X i ω :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr fun i _ => hsXi_ae i
    filter_upwards [hall] with ω hω
    ext a b
    simp only [meat_s, meat_cond, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul]
    congr 1
    exact Finset.sum_congr rfl fun i hi => by rw [hω i hi]
  have hQinv_inm := (theorem_7_1 h).2.2.1
  let sand : Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ → Matrix (Fin k) (Fin k) ℝ :=
    fun p => p.1 * p.2 * p.1
  have hsand_cont : Continuous sand := (continuous_fst.mul continuous_snd).mul continuous_fst
  have hsand_raw := tendstoInMeasure_comp_continuousAt_const (h := sand) hsand_cont.continuousAt
    (tendstoInMeasure_prodMk_const hQinv_inm hmeat_inm)
  have hsand_inm : TendstoInMeasure P
      (fun n ω => (sampleGram X n ω)⁻¹ * meat_cond n ω * (sampleGram X n ω)⁻¹)
      atTop (fun _ => asympVarBeta P (Y 0) (X 0)) :=
    hsand_raw.congr (fun _ => Eventually.of_forall fun _ => rfl)
      (Eventually.of_forall fun _ => rfl)
  refine hsand_inm.congr' ?_ (Eventually.of_forall fun _ => rfl)
  filter_upwards [eventually_ge_atTop 1] with n hn
  refine Eventually.of_forall fun ω => ?_
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hG : (∑ i ∈ Finset.range n, Matrix.of fun a b => X i ω a * X i ω b) =
      (n : ℝ) • sampleGram X n ω := by
    simp [sampleGram, smul_smul, hn0]
  have hM : (∑ i ∈ Finset.range n, σ2X i ω • Matrix.of fun a b => X i ω a * X i ω b) =
      (n : ℝ) • meat_cond n ω := by
    simp [meat_cond, smul_smul, hn0]
  change (sampleGram X n ω)⁻¹ * meat_cond n ω * (sampleGram X n ω)⁻¹ =
    (n : ℝ) • (((∑ i ∈ Finset.range n, Matrix.of fun a b => X i ω a * X i ω b)⁻¹ *
      (∑ i ∈ Finset.range n, σ2X i ω • Matrix.of fun a b => X i ω a * X i ω b)) *
      (∑ i ∈ Finset.range n, Matrix.of fun a b => X i ω a * X i ω b)⁻¹)
  rw [hG, hM, matrix_smul_inv hn0]
  ext a b
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
  field_simp [hn0]

/-- ECON Result (7.3 covariance simplification).
Under `MemLp Y₀ 4 P`, `MemLp X₀ 4 P`, and `(popGram P X₀).PosDef`, zero covariance
`∀ a b, cov[X₀ a * X₀ b, e₀²; P] = 0` holds if and only if `Ω = σ² • Q_{XX}`, which in turn holds
if and only if `V_β = V_β⁰`. -/
theorem result_7_3_covariance_simplification {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {Y₀ : Ω → ℝ} {X₀ : Ω → EuclideanSpace ℝ (Fin k)}
    (hY : MemLp Y₀ 4 P) (hX : MemLp X₀ 4 P) (hQ : (popGram P X₀).PosDef) :
    ((∀ a b : Fin k,
        cov[fun ω => X₀ ω a * X₀ ω b,
          fun ω => (Y₀ ω - ⟪X₀ ω, projCoef P Y₀ X₀⟫) ^ 2; P] = 0) ↔
      scoreCov P Y₀ X₀ = popErrorVar P Y₀ X₀ • popGram P X₀) ∧
      (scoreCov P Y₀ X₀ = popErrorVar P Y₀ X₀ • popGram P X₀ ↔
        asympVarBeta P Y₀ X₀ = asympVarBetaHomo P Y₀ X₀) := by
  have he4 : MemLp (fun ω => Y₀ ω - ⟪X₀ ω, projCoef P Y₀ X₀⟫) 4 P := by
    have hinner : MemLp (fun ω => ⟪X₀ ω, projCoef P Y₀ X₀⟫) 4 P := by
      have heq : (fun ω => ⟪X₀ ω, projCoef P Y₀ X₀⟫) =
          fun ω => ∑ a : Fin k, projCoef P Y₀ X₀ a * X₀ ω a := by
        ext ω; simp [PiLp.inner_apply]
      rw [heq]
      exact memLp_finsetSum Finset.univ fun a _ => (hX.eval_piLp a).const_mul _
    exact hY.sub hinner
  have he2_L2 : MemLp (fun ω => (Y₀ ω - ⟪X₀ ω, projCoef P Y₀ X₀⟫) ^ 2) 2 P := by
    have hmul := (he4.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4))
    refine (memLp_two_iff_integrable_sq (hmul.aestronglyMeasurable.pow 2)).mpr ?_
    refine (integrable_norm_pow_four_of_memLp4 he4).congr (ae_of_all P fun ω => ?_)
    dsimp only [Pi.pow_apply]
    rw [Real.norm_eq_abs]
    calc |Y₀ ω - ⟪X₀ ω, projCoef P Y₀ X₀⟫| ^ 4
        = (|Y₀ ω - ⟪X₀ ω, projCoef P Y₀ X₀⟫| ^ 2) ^ 2 := by ring
      _ = ((Y₀ ω - ⟪X₀ ω, projCoef P Y₀ X₀⟫) ^ 2) ^ 2 := by rw [sq_abs]
  have hXX_L2 : ∀ a b : Fin k, MemLp (fun ω => X₀ ω a * X₀ ω b) 2 P := by
    intro a b
    have hX4_int := integrable_norm_pow_four_of_memLp4 hX
    refine (memLp_two_iff_integrable_sq
      (((hX.eval_piLp a).aestronglyMeasurable).mul ((hX.eval_piLp b).aestronglyMeasurable))).mpr ?_
    refine hX4_int.mono'
      ((((hX.eval_piLp a).aestronglyMeasurable).mul
        ((hX.eval_piLp b).aestronglyMeasurable)).pow 2)
      (ae_of_all P fun ω => ?_)
    have ha : |X₀ ω a| ≤ ‖X₀ ω‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (X₀ ω) a
    have hb : |X₀ ω b| ≤ ‖X₀ ω‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (X₀ ω) b
    dsimp only [Pi.pow_apply, Pi.mul_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow, ← sq_abs (X₀ ω a), ← sq_abs (X₀ ω b)]
    have ha2 : |X₀ ω a| ^ 2 ≤ ‖X₀ ω‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ha 2
    have hb2 : |X₀ ω b| ^ 2 ≤ ‖X₀ ω‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hb 2
    calc |X₀ ω a| ^ 2 * |X₀ ω b| ^ 2
        ≤ ‖X₀ ω‖ ^ 2 * ‖X₀ ω‖ ^ 2 := mul_le_mul ha2 hb2 (sq_nonneg _) (sq_nonneg _)
      _ = ‖X₀ ω‖ ^ 4 := by ring
  constructor
  · constructor
    · intro hcov
      ext a b
      have hc := hcov a b
      rw [covariance_eq_sub (hXX_L2 a b) he2_L2] at hc
      dsimp only [Pi.mul_apply] at hc
      simp only [scoreCov, popErrorVar, popGram, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      linarith
    · intro hΩ a b
      rw [covariance_eq_sub (hXX_L2 a b) he2_L2]
      dsimp only [Pi.mul_apply]
      have hab := congrArg (fun M => M a b) hΩ
      simp only [scoreCov, popErrorVar, popGram, Matrix.of_apply, Matrix.smul_apply,
        smul_eq_mul] at hab
      linarith
  · set Q := popGram P X₀
    have hdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ.isUnit
    constructor
    · intro hΩ
      simp only [asympVarBeta, asympVarBetaHomo, hΩ, Matrix.mul_smul, Matrix.smul_mul]
      rw [Matrix.nonsing_inv_mul Q hdet, Matrix.one_mul]
    · intro hV
      have hmul : Q * asympVarBeta P Y₀ X₀ * Q = Q * asympVarBetaHomo P Y₀ X₀ * Q := by
        rw [hV]
      dsimp [asympVarBeta, asympVarBetaHomo] at hmul
      have hl : Q * (Q⁻¹ * scoreCov P Y₀ X₀ * Q⁻¹) * Q = scoreCov P Y₀ X₀ := by
        rw [← Matrix.mul_assoc Q, ← Matrix.mul_assoc Q, Matrix.mul_nonsing_inv Q hdet,
          Matrix.one_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul Q hdet, Matrix.mul_one]
      have hr : Q * (popErrorVar P Y₀ X₀ • Q⁻¹) * Q = popErrorVar P Y₀ X₀ • Q := by
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_nonsing_inv Q hdet, Matrix.one_mul]
      rwa [hl, hr] at hmul

/-- ECON Result (7.3 covariance simplification).
Moment-free algebraic half: under `(popGram P X₀).PosDef` alone, `Ω = σ² Q_{XX}` holds if and only
if `V_β = V_β⁰`. -/
theorem result_7_3_covariance_simplification_algebraic {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {k : ℕ} {Y₀ : Ω → ℝ} {X₀ : Ω → EuclideanSpace ℝ (Fin k)}
    (hQ : (popGram P X₀).PosDef) :
    scoreCov P Y₀ X₀ = popErrorVar P Y₀ X₀ • popGram P X₀ ↔
      asympVarBeta P Y₀ X₀ = asympVarBetaHomo P Y₀ X₀ := by
  have hu : IsUnit (popGram P X₀).det := (Matrix.isUnit_iff_isUnit_det _).mp hQ.isUnit
  unfold asympVarBeta asympVarBetaHomo
  constructor
  · intro h
    rw [h, Matrix.mul_smul, Matrix.smul_mul, Matrix.nonsing_inv_mul (h := hu), Matrix.one_mul]
  · intro h
    calc scoreCov P Y₀ X₀
        = popGram P X₀ * ((popGram P X₀)⁻¹ * scoreCov P Y₀ X₀ * (popGram P X₀)⁻¹) *
            popGram P X₀ := by
          rw [Matrix.mul_assoc (popGram P X₀)⁻¹, Matrix.mul_nonsing_inv_cancel_left (h := hu),
            Matrix.nonsing_inv_mul_cancel_right (h := hu)]
      _ = popErrorVar P Y₀ X₀ • popGram P X₀ := by
          rw [h, Matrix.mul_smul, Matrix.mul_nonsing_inv (h := hu), Matrix.smul_mul,
            Matrix.one_mul]

/-- ECON Result (7.3 covariance simplification).
Second-moment version matching the remark's hypotheses: with `Y₀, X₀ ∈ L²(P)`,
`E[X_a X_b e²]` finite for all `a, b` (i.e. `E‖X‖² e² < ∞`), and `Q_{XX} > 0`, condition (7.10)
`cov(X X', e²) = 0` holds iff `Ω = σ² Q_{XX}`, iff `V_β = V_β⁰`. No fourth moments are needed. -/
theorem result_7_3_covariance_simplification_of_memLp_two {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ} {Y₀ : Ω → ℝ}
    {X₀ : Ω → EuclideanSpace ℝ (Fin k)}
    (hY : MemLp Y₀ 2 P) (hX : MemLp X₀ 2 P)
    (hΩ : ∀ a b : Fin k, Integrable
      (fun ω => X₀ ω a * X₀ ω b * (Y₀ ω - ⟪X₀ ω, projCoef P Y₀ X₀⟫) ^ 2) P)
    (hQ : (popGram P X₀).PosDef) :
    ((∀ a b : Fin k,
        cov[fun ω => X₀ ω a * X₀ ω b,
          fun ω => (Y₀ ω - ⟪X₀ ω, projCoef P Y₀ X₀⟫) ^ 2; P] = 0) ↔
      scoreCov P Y₀ X₀ = popErrorVar P Y₀ X₀ • popGram P X₀) ∧
      (scoreCov P Y₀ X₀ = popErrorVar P Y₀ X₀ • popGram P X₀ ↔
        asympVarBeta P Y₀ X₀ = asympVarBetaHomo P Y₀ X₀) := by
  refine ⟨?_, result_7_3_covariance_simplification_algebraic hQ⟩
  have he2 : MemLp (fun ω => Y₀ ω - ⟪X₀ ω, projCoef P Y₀ X₀⟫) 2 P := by
    have hinner : MemLp (fun ω => ⟪X₀ ω, projCoef P Y₀ X₀⟫) 2 P := by
      have heq : (fun ω => ⟪X₀ ω, projCoef P Y₀ X₀⟫) =
          fun ω => ∑ a : Fin k, projCoef P Y₀ X₀ a * X₀ ω a := by
        ext ω; simp [PiLp.inner_apply]
      rw [heq]
      exact memLp_finsetSum Finset.univ fun a _ => (hX.eval_piLp a).const_mul _
    exact hY.sub hinner
  have hcov_eq : ∀ {f g : Ω → ℝ}, Integrable f P → Integrable g P → Integrable (f * g) P →
      cov[f, g; P] = P[f * g] - P[f] * P[g] := by
    intro f g hf hg hfg
    simp_rw [covariance, sub_mul, mul_sub]
    repeat rw [integral_sub]
    · simp_rw [integral_mul_const, integral_const_mul, integral_const, probReal_univ, one_smul]
      simp
    · exact hg.const_mul _
    · exact integrable_const _
    · exact hfg
    · exact hf.mul_const _
    · exact hfg.sub (hf.mul_const _)
    · exact (hg.const_mul _).sub (integrable_const _)
  have hcov_ab : ∀ a b : Fin k,
      cov[fun ω => X₀ ω a * X₀ ω b, fun ω => (Y₀ ω - ⟪X₀ ω, projCoef P Y₀ X₀⟫) ^ 2; P] =
        scoreCov P Y₀ X₀ a b - popErrorVar P Y₀ X₀ * popGram P X₀ a b := by
    intro a b
    rw [hcov_eq (f := fun ω => X₀ ω a * X₀ ω b)
      (g := fun ω => (Y₀ ω - ⟪X₀ ω, projCoef P Y₀ X₀⟫) ^ 2)
      ((hX.eval_piLp a).integrable_mul (hX.eval_piLp b)) he2.integrable_sq (hΩ a b)]
    simp only [scoreCov, popGram, popErrorVar, Matrix.of_apply, Pi.mul_apply]
    ring
  constructor
  · intro h
    ext a b
    have h1 := h a b
    rw [hcov_ab] at h1
    rw [Matrix.smul_apply, smul_eq_mul]
    linarith
  · intro h a b
    rw [hcov_ab, h, Matrix.smul_apply, smul_eq_mul]
    ring

/-! ### Section 7.4: Joint Distribution & Partitioned Covariance (Results 7.4) -/

/-- ECON Result (7.4 correlation of two slope estimators).
For two standardized regressors with `Q = !![1, ρ; ρ, 1]` (`|ρ| < 1`) and `σ² > 0`, the
homoskedastic asymptotic covariance matrix satisfies
`V⁰ = (σ² / (1 - ρ²)) • !![1, -ρ; -ρ, 1]`, the asymptotic correlation is `-ρ`, and its sign is
`-Real.sign ρ`. -/
theorem result_7_4_correlation_two_slope_estimators {ρ σ2 : ℝ}
    (hρ : |ρ| < 1) (hσ2 : 0 < σ2) :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := !![1, ρ; ρ, 1]
    let V0 : Matrix (Fin 2) (Fin 2) ℝ := σ2 • Q⁻¹
    V0 = (σ2 / (1 - ρ ^ 2)) • !![1, -ρ; -ρ, 1] ∧
      V0 0 1 / (Real.sqrt (V0 0 0) * Real.sqrt (V0 1 1)) = -ρ ∧
      Real.sign (V0 0 1 / (Real.sqrt (V0 0 0) * Real.sqrt (V0 1 1))) = -Real.sign ρ := by
  dsimp only
  set Q : Matrix (Fin 2) (Fin 2) ℝ := !![1, ρ; ρ, 1]
  set V0 : Matrix (Fin 2) (Fin 2) ℝ := σ2 • Q⁻¹
  have h1ρ : 0 < 1 - ρ ^ 2 := by
    have hsq : ρ ^ 2 < 1 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg ρ]
    linarith
  have hdetQ : Q.det = 1 - ρ ^ 2 := by
    simp [Q, Matrix.det_fin_two]
    ring
  have hV0_eq : V0 = (σ2 / (1 - ρ ^ 2)) • !![1, -ρ; -ρ, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      { simp [V0, Q, Matrix.inv_def, hdetQ, Matrix.adjugate_fin_two, Ring.inverse_eq_inv,
          div_eq_mul_inv]
        try ring }
  have hdiag_pos : 0 < σ2 / (1 - ρ ^ 2) := div_pos hσ2 h1ρ
  have hcorr : V0 0 1 / (Real.sqrt (V0 0 0) * Real.sqrt (V0 1 1)) = -ρ := by
    rw [hV0_eq]
    simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul, mul_one, Real.mul_self_sqrt hdiag_pos.le]
    field_simp [hdiag_pos.ne']
  refine ⟨hV0_eq, hcorr, ?_⟩
  rw [hcorr, Real.sign_neg]

private lemma block_inverse_of_posDef
    {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {Q11 : Matrix ι₁ ι₁ ℝ} {Q12 : Matrix ι₁ ι₂ ℝ}
    {Q21 : Matrix ι₂ ι₁ ℝ} {Q22 : Matrix ι₂ ι₂ ℝ}
    (hQ : (Matrix.fromBlocks Q11 Q12 Q21 Q22).PosDef) :
    let Q := Matrix.fromBlocks Q11 Q12 Q21 Q22
    let Q11_2 := Q11 - Q12 * Q22⁻¹ * Q21
    let Q22_1 := Q22 - Q21 * Q11⁻¹ * Q12
    Q⁻¹ = Matrix.fromBlocks Q11_2⁻¹ (-(Q11_2⁻¹ * Q12 * Q22⁻¹))
            (-(Q22⁻¹ * Q21 * Q11_2⁻¹)) (Q22⁻¹ + Q22⁻¹ * Q21 * Q11_2⁻¹ * Q12 * Q22⁻¹) ∧
      Q⁻¹ = Matrix.fromBlocks (Q11⁻¹ + Q11⁻¹ * Q12 * Q22_1⁻¹ * Q21 * Q11⁻¹)
            (-(Q11⁻¹ * Q12 * Q22_1⁻¹)) (-(Q22_1⁻¹ * Q21 * Q11⁻¹)) Q22_1⁻¹ ∧
      Q⁻¹ = Matrix.fromBlocks Q11_2⁻¹ (-(Q11_2⁻¹ * Q12 * Q22⁻¹))
            (-(Q22_1⁻¹ * Q21 * Q11⁻¹)) Q22_1⁻¹ := by
  dsimp only
  set Q := Matrix.fromBlocks Q11 Q12 Q21 Q22
  have hQ11_eq : Q.submatrix Sum.inl Sum.inl = Q11 := by ext a b; simp [Q]
  have hQ22_eq : Q.submatrix Sum.inr Sum.inr = Q22 := by ext a b; simp [Q]
  have hQ11_pd : Q11.PosDef := hQ11_eq ▸ hQ.submatrix Sum.inl_injective
  have hQ22_pd : Q22.PosDef := hQ22_eq ▸ hQ.submatrix Sum.inr_injective
  let _ : Invertible Q := hQ.isUnit.invertible
  let _ : Invertible Q11 := hQ11_pd.isUnit.invertible
  let _ : Invertible Q22 := hQ22_pd.isUnit.invertible
  let _ : Invertible (Q11 - Q12 * ⅟Q22 * Q21) :=
    Matrix.invertibleOfFromBlocks₂₂Invertible Q11 Q12 Q21 Q22
  let _ : Invertible (Q22 - Q21 * ⅟Q11 * Q12) :=
    Matrix.invertibleOfFromBlocks₁₁Invertible Q11 Q12 Q21 Q22
  have hinv22 := Matrix.invOf_fromBlocks₂₂_eq Q11 Q12 Q21 Q22
  have hinv11 := Matrix.invOf_fromBlocks₁₁_eq Q11 Q12 Q21 Q22
  simp only [Matrix.invOf_eq_nonsing_inv] at hinv22 hinv11
  have hboth : Q⁻¹ = Matrix.fromBlocks (Q11 - Q12 * Q22⁻¹ * Q21)⁻¹
      (-((Q11 - Q12 * Q22⁻¹ * Q21)⁻¹ * Q12 * Q22⁻¹))
      (-((Q22 - Q21 * Q11⁻¹ * Q12)⁻¹ * Q21 * Q11⁻¹))
      (Q22 - Q21 * Q11⁻¹ * Q12)⁻¹ := by
    have h21_eq : -((Q22 - Q21 * Q11⁻¹ * Q12)⁻¹ * Q21 * Q11⁻¹) =
        -(Q22⁻¹ * Q21 * (Q11 - Q12 * Q22⁻¹ * Q21)⁻¹) := by
      have h1 := congrArg Matrix.toBlocks₂₁ (hinv11.symm.trans hinv22)
      simpa using h1
    have h22_eq : (Q22 - Q21 * Q11⁻¹ * Q12)⁻¹ =
        Q22⁻¹ + Q22⁻¹ * Q21 * (Q11 - Q12 * Q22⁻¹ * Q21)⁻¹ * Q12 * Q22⁻¹ := by
      have h1 := congrArg Matrix.toBlocks₂₂ (hinv11.symm.trans hinv22)
      simpa using h1
    rw [hinv22, h21_eq, h22_eq]
  exact ⟨hinv22, hinv11, hboth⟩

/-- ECON Result (7.4 homoskedastic block covariance).
For partitioned positive definite `Q = fromBlocks Q11 Q12 Q21 Q22` and `V⁰ = σ² Q⁻¹`, the
full inverse satisfies equation `(2.43)` and the `(1, 2)` off-diagonal block of `V⁰` equals
`-σ² Q_{11·2}⁻¹ Q12 Q22⁻¹` where `Q_{11·2} = Q11 - Q12 Q22⁻¹ Q21`. -/
theorem result_7_4_homoskedastic_block_covariance
    {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {Q11 : Matrix ι₁ ι₁ ℝ} {Q12 : Matrix ι₁ ι₂ ℝ}
    {Q21 : Matrix ι₂ ι₁ ℝ} {Q22 : Matrix ι₂ ι₂ ℝ}
    (hQ : (Matrix.fromBlocks Q11 Q12 Q21 Q22).PosDef) (σ2 : ℝ) :
    let Q := Matrix.fromBlocks Q11 Q12 Q21 Q22
    let Q11_2 := Q11 - Q12 * Q22⁻¹ * Q21
    let Q22_1 := Q22 - Q21 * Q11⁻¹ * Q12
    Q⁻¹ = Matrix.fromBlocks Q11_2⁻¹ (-(Q11_2⁻¹ * Q12 * Q22⁻¹))
            (-(Q22_1⁻¹ * Q21 * Q11⁻¹)) Q22_1⁻¹ ∧
      (σ2 • Q⁻¹).toBlocks₁₂ = -(σ2 • (Q11_2⁻¹ * Q12 * Q22⁻¹)) := by
  dsimp only
  have hb := (block_inverse_of_posDef hQ).2.2
  refine ⟨hb, ?_⟩
  rw [hb]
  ext a b
  simp [Matrix.toBlocks₁₂]

/-- ECON Result (7.4 homoskedastic block covariance).
Second form from the remark: for partitioned positive definite `Q = fromBlocks Q11 Q12 Q21 Q22`, the
`(1, 2)` block of `σ² Q⁻¹` also equals `-σ² Q11⁻¹ Q12 Q_{22·1}⁻¹` with
`Q_{22·1} = Q22 - Q21 Q11⁻¹ Q12`. -/
theorem result_7_4_homoskedastic_block_covariance_alt
    {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {Q11 : Matrix ι₁ ι₁ ℝ} {Q12 : Matrix ι₁ ι₂ ℝ}
    {Q21 : Matrix ι₂ ι₁ ℝ} {Q22 : Matrix ι₂ ι₂ ℝ}
    (hQ : (Matrix.fromBlocks Q11 Q12 Q21 Q22).PosDef) (σ2 : ℝ) :
    (σ2 • (Matrix.fromBlocks Q11 Q12 Q21 Q22)⁻¹).toBlocks₁₂ =
      -(σ2 • (Q11⁻¹ * Q12 * (Q22 - Q21 * Q11⁻¹ * Q12)⁻¹)) := by
  set Q := Matrix.fromBlocks Q11 Q12 Q21 Q22
  have hQ11_eq : Q.submatrix Sum.inl Sum.inl = Q11 := by ext a b; simp [Q]
  have hQ11_pd : Q11.PosDef := hQ11_eq ▸ hQ.submatrix Sum.inl_injective
  let _ : Invertible Q := hQ.isUnit.invertible
  let _ : Invertible Q11 := hQ11_pd.isUnit.invertible
  let _ : Invertible (Q22 - Q21 * ⅟Q11 * Q12) :=
    Matrix.invertibleOfFromBlocks₁₁Invertible Q11 Q12 Q21 Q22
  have hinv11 := Matrix.invOf_fromBlocks₁₁_eq Q11 Q12 Q21 Q22
  simp only [Matrix.invOf_eq_nonsing_inv] at hinv11
  rw [hinv11]
  ext a b
  simp [Matrix.toBlocks₁₂]

/-- ECON Result (7.4 partitioned sandwich covariance).
For partitioned positive definite `Q = fromBlocks Q11 Q12 Q21 Q22` and conformably partitioned
`Ω_mat = fromBlocks Ω11 Ω12 Ω21 Ω22`, the blocks of `V = Q⁻¹ Ω_mat Q⁻¹` are given by
equations `(7.14)`-`(7.16)` in terms of `Q_{11·2} = Q11 - Q12 Q22⁻¹ Q21` and
`Q_{22·1} = Q22 - Q21 Q11⁻¹ Q12`. -/
theorem result_7_4_partitioned_sandwich_covariance
    {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {Q11 : Matrix ι₁ ι₁ ℝ} {Q12 : Matrix ι₁ ι₂ ℝ}
    {Q21 : Matrix ι₂ ι₁ ℝ} {Q22 : Matrix ι₂ ι₂ ℝ}
    (hQ : (Matrix.fromBlocks Q11 Q12 Q21 Q22).PosDef)
    (Ω11 : Matrix ι₁ ι₁ ℝ) (Ω12 : Matrix ι₁ ι₂ ℝ)
    (Ω21 : Matrix ι₂ ι₁ ℝ) (Ω22 : Matrix ι₂ ι₂ ℝ) :
    let Q := Matrix.fromBlocks Q11 Q12 Q21 Q22
    let Ω_mat := Matrix.fromBlocks Ω11 Ω12 Ω21 Ω22
    let V := Q⁻¹ * Ω_mat * Q⁻¹
    let Q11_2 := Q11 - Q12 * Q22⁻¹ * Q21
    let Q22_1 := Q22 - Q21 * Q11⁻¹ * Q12
    V.toBlocks₁₁ =
        Q11_2⁻¹ * (Ω11 - Q12 * Q22⁻¹ * Ω21 - Ω12 * Q22⁻¹ * Q21 +
          Q12 * Q22⁻¹ * Ω22 * Q22⁻¹ * Q21) * Q11_2⁻¹ ∧
      V.toBlocks₂₁ =
        Q22_1⁻¹ * (Ω21 - Q21 * Q11⁻¹ * Ω11 - Ω22 * Q22⁻¹ * Q21 +
          Q21 * Q11⁻¹ * Ω12 * Q22⁻¹ * Q21) * Q11_2⁻¹ ∧
      V.toBlocks₂₂ =
        Q22_1⁻¹ * (Ω22 - Q21 * Q11⁻¹ * Ω12 - Ω21 * Q11⁻¹ * Q12 +
          Q21 * Q11⁻¹ * Ω11 * Q11⁻¹ * Q12) * Q22_1⁻¹ := by
  dsimp only
  obtain ⟨hinv22, hinv11, hboth⟩ := block_inverse_of_posDef hQ
  set Q := Matrix.fromBlocks Q11 Q12 Q21 Q22
  set Q11_2 := Q11 - Q12 * Q22⁻¹ * Q21
  set Q22_1 := Q22 - Q21 * Q11⁻¹ * Q12
  have h21_push : Q22_1⁻¹ * Q21 * Q11⁻¹ = Q22⁻¹ * Q21 * Q11_2⁻¹ := by
    have h1 := congrArg Matrix.toBlocks₂₁ (hinv11.symm.trans hinv22)
    simpa using neg_inj.mp h1
  have h12_push : Q11⁻¹ * Q12 * Q22_1⁻¹ = Q11_2⁻¹ * Q12 * Q22⁻¹ := by
    have h1 := congrArg Matrix.toBlocks₁₂ (hinv11.symm.trans hinv22)
    simpa using neg_inj.mp h1
  have hV : Q⁻¹ * Matrix.fromBlocks Ω11 Ω12 Ω21 Ω22 * Q⁻¹ =
      Matrix.fromBlocks Q11_2⁻¹ (-(Q11_2⁻¹ * Q12 * Q22⁻¹))
        (-(Q22_1⁻¹ * Q21 * Q11⁻¹)) Q22_1⁻¹ *
      Matrix.fromBlocks Ω11 Ω12 Ω21 Ω22 *
      Matrix.fromBlocks Q11_2⁻¹ (-(Q11⁻¹ * Q12 * Q22_1⁻¹))
        (-(Q22⁻¹ * Q21 * Q11_2⁻¹)) Q22_1⁻¹ := by
    conv_lhs => rw [hboth]
    congr 1
    rw [← h12_push, ← h21_push]
  rw [hV, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  refine ⟨?_, ?_, ?_⟩
  · simp only [Matrix.toBlocks_fromBlocks₁₁, sub_eq_add_neg, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    abel
  · simp only [Matrix.toBlocks_fromBlocks₂₁, sub_eq_add_neg, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    abel
  · simp only [Matrix.toBlocks_fromBlocks₂₂, sub_eq_add_neg, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    abel

/-! ### Sections 7.5-7.7: Error Variance & HC0 Consistency (Theorems 7.4, 7.5, 7.6) -/

private lemma olsResidual_eq_obsError_sub {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {k : ℕ} (Y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k)) (n i : ℕ) (ω : Ω) :
    olsResidual Y X n i ω =
      obsError P Y X i ω - ⟪X i ω, olsEstimator Y X n ω - projCoef P (Y 0) (X 0)⟫ := by
  simp only [olsResidual, obsError, inner_sub_right]
  ring

/-- ECON Theorem 7.4.
Consistency of Error Variance Estimators: under `Assumption7_1 P Y X`, both `σ̂² →p σ²` and
`s² →p σ²` as `n → ∞`. -/
theorem theorem_7_4 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℕ} {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h : Assumption7_1 P Y X) :
    TendstoInMeasure P (sigmaHatSq Y X) atTop (fun _ => popErrorVar P (Y 0) (X 0)) ∧
      TendstoInMeasure P (sSq Y X) atTop (fun _ => popErrorVar P (Y 0) (X 0)) := by
  set β := projCoef P (Y 0) (X 0)
  have he_L2 : MemLp (obsError P Y X 0) 2 P := memLp_obsError_of_memLp h.memLp_Y h.memLp_X
  let eSqAvg : ℕ → Ω → ℝ := fun n ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (obsError P Y X i ω) ^ 2
  have heSq_inm : TendstoInMeasure P eSqAvg atTop (fun _ => popErrorVar P (Y 0) (X 0)) := by
    let g : ℝ × EuclideanSpace ℝ (Fin k) → ℝ := fun z => (z.1 - ⟪z.2, β⟫) ^ 2
    have hg : Measurable g :=
      (measurable_fst.sub (continuous_snd.inner continuous_const).measurable).pow_const 2
    exact Hansen_PSE.Ch07.theorem_7_4
      (h.indep.comp (fun _ => g) (fun _ => hg))
      (fun i => (h.ident i).comp hg)
      he_L2.integrable_sq
  let avgXe : ℕ → Ω → ℝ := fun n ω =>
    (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, |obsError P Y X i ω| * ‖X i ω‖
  let avgX2 : ℕ → Ω → ℝ := fun n ω =>
    (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ‖X i ω‖ ^ 2
  have havgXe_inm : TendstoInMeasure P avgXe atTop
      (fun _ => P[fun ω => |obsError P Y X 0 ω| * ‖X 0 ω‖]) := by
    let g : ℝ × EuclideanSpace ℝ (Fin k) → ℝ := fun z => |z.1 - ⟪z.2, β⟫| * ‖z.2‖
    have hg : Measurable g :=
      (measurable_fst.sub (continuous_snd.inner continuous_const).measurable).abs.mul
        continuous_snd.norm.measurable
    have hint : Integrable (fun ω => |obsError P Y X 0 ω| * ‖X 0 ω‖) P :=
      (he_L2.norm.integrable_mul h.memLp_X.norm).congr
        (ae_of_all P fun ω => by simp [Real.norm_eq_abs])
    exact Hansen_PSE.Ch07.theorem_7_4
      (h.indep.comp (fun _ => g) (fun _ => hg)) (fun i => (h.ident i).comp hg) hint
  have havgX2_inm : TendstoInMeasure P avgX2 atTop (fun _ => P[fun ω => ‖X 0 ω‖ ^ 2]) := by
    let g : ℝ × EuclideanSpace ℝ (Fin k) → ℝ := fun z => ‖z.2‖ ^ 2
    have hg : Measurable g := (continuous_snd.norm.pow 2).measurable
    have hint : Integrable (fun ω => ‖X 0 ω‖ ^ 2) P :=
      (memLp_two_iff_integrable_sq_norm h.memLp_X.aestronglyMeasurable).mp h.memLp_X
    exact Hansen_PSE.Ch07.theorem_7_4
      (h.indep.comp (fun _ => g) (fun _ => hg)) (fun i => (h.ident i).comp hg) hint
  have hnormΔ_inm : TendstoInMeasure P (fun n ω => ‖olsEstimator Y X n ω - β‖) atTop
      (fun _ => (0 : ℝ)) := by
    simpa using tendstoInMeasure_comp_continuousAt_const (h := norm) continuous_norm.continuousAt
      (result_7_2_stochastic_order_form_ols h).1
  let maj : ℕ → Ω → ℝ := fun n ω =>
    2 * avgXe n ω * ‖olsEstimator Y X n ω - β‖ + avgX2 n ω * ‖olsEstimator Y X n ω - β‖ ^ 2
  have hmaj_inm : TendstoInMeasure P maj atTop (fun _ => (0 : ℝ)) := by
    let f : (ℝ × ℝ) × ℝ → ℝ := fun p => 2 * p.1.1 * p.2 + p.1.2 * p.2 ^ 2
    have hf : Continuous f :=
      ((continuous_const.mul (continuous_fst.comp continuous_fst)).mul continuous_snd).add
        ((continuous_snd.comp continuous_fst).mul (continuous_snd.pow 2))
    have hm := tendstoInMeasure_comp_continuousAt_const (h := f) hf.continuousAt
      (tendstoInMeasure_prodMk_const (tendstoInMeasure_prodMk_const havgXe_inm havgX2_inm) hnormΔ_inm)
    simpa [f] using hm
  have hdiff_inm : TendstoInMeasure P (fun n ω => sigmaHatSq Y X n ω - eSqAvg n ω)
      atTop (fun _ => (0 : ℝ)) := by
    rw [tendstoInMeasure_iff_norm] at hmaj_inm ⊢
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hmaj_inm ε hε)
      (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
    simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs] at hω ⊢
    have hle : |sigmaHatSq Y X n ω - eSqAvg n ω| ≤ maj n ω := by
      have hterm_le : ∀ (e u d : ℝ), |(e - u) ^ 2 - e ^ 2| ≤ 2 * |e| * |u| + u ^ 2 := by
        intro e u _
        have hid : (e - u) ^ 2 - e ^ 2 = -(2 * (e * u)) + u ^ 2 := by ring
        rw [hid]
        have htri := abs_add_le (-(2 * (e * u))) (u ^ 2)
        have h1 : |-(2 * (e * u))| = 2 * |e| * |u| := by
          rw [abs_neg, abs_mul, abs_mul, abs_of_pos two_pos, mul_assoc]
        have h2 : |u ^ 2| = u ^ 2 := abs_of_nonneg (sq_nonneg u)
        linarith
      have hcs_le : ∀ i, |(olsResidual Y X n i ω) ^ 2 - (obsError P Y X i ω) ^ 2| ≤
          2 * (|obsError P Y X i ω| * ‖X i ω‖) * ‖olsEstimator Y X n ω - β‖ +
            ‖X i ω‖ ^ 2 * ‖olsEstimator Y X n ω - β‖ ^ 2 := by
        intro i
        rw [olsResidual_eq_obsError_sub P Y X n i ω]
        generalize olsEstimator Y X n ω - β = δ
        have h1 := hterm_le (obsError P Y X i ω) ⟪X i ω, δ⟫ 0
        have hcs : |⟪X i ω, δ⟫| ≤ ‖X i ω‖ * ‖δ‖ := abs_real_inner_le_norm _ _
        have hcs2 : ⟪X i ω, δ⟫ ^ 2 ≤ ‖X i ω‖ ^ 2 * ‖δ‖ ^ 2 := by
          rw [← sq_abs, ← mul_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
        have hmul1 : 2 * |obsError P Y X i ω| * |⟪X i ω, δ⟫| ≤
            2 * |obsError P Y X i ω| * (‖X i ω‖ * ‖δ‖) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
        linarith
      have hsub_sum : sigmaHatSq Y X n ω - eSqAvg n ω =
          (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
            ((olsResidual Y X n i ω) ^ 2 - (obsError P Y X i ω) ^ 2) := by
        dsimp only [sigmaHatSq, eSqAvg]
        rw [← mul_sub, ← Finset.sum_sub_distrib]
      rw [hsub_sum, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
      calc (n : ℝ)⁻¹ * |∑ i ∈ Finset.range n,
              ((olsResidual Y X n i ω) ^ 2 - (obsError P Y X i ω) ^ 2)|
          ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
              |(olsResidual Y X n i ω) ^ 2 - (obsError P Y X i ω) ^ 2| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
              (inv_nonneg.mpr (Nat.cast_nonneg n))
        _ ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
              (2 * (|obsError P Y X i ω| * ‖X i ω‖) * ‖olsEstimator Y X n ω - β‖ +
                ‖X i ω‖ ^ 2 * ‖olsEstimator Y X n ω - β‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hcs_le i)
              (inv_nonneg.mpr (Nat.cast_nonneg n))
        _ = maj n ω := by
            dsimp only [maj, avgXe, avgX2]
            generalize ‖olsEstimator Y X n ω - β‖ = d
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
            simp only [← Finset.mul_sum]
            ring
    exact (hω.trans hle).trans (le_abs_self _)
  have hσ_hat : TendstoInMeasure P (sigmaHatSq Y X) atTop (fun _ => popErrorVar P (Y 0) (X 0)) := by
    have hadd := tendstoInMeasure_comp_continuousAt_const
      (h := fun p : ℝ × ℝ => p.1 + p.2) (continuous_fst.add continuous_snd).continuousAt
      (tendstoInMeasure_prodMk_const heSq_inm hdiff_inm)
    exact hadd.congr (fun _ => Eventually.of_forall fun _ => by simp)
      (Eventually.of_forall fun _ => by simp)
  -- s² = (n / (n - k)) * σ̂² for n > k, and n / (n - k) → 1
  have hratio_lim : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) - (k : ℝ))) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ => (1 - (k : ℝ) / (n : ℝ))⁻¹) atTop (𝓝 ((1 - 0)⁻¹)) := by
      refine Tendsto.inv₀ ?_ (by norm_num)
      exact tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [sub_zero, inv_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop k] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnk : (n : ℝ) - (k : ℝ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hn.ne')
    field_simp [hn0, hnk]
  have hratio_inm : TendstoInMeasure P
      (fun (n : ℕ) (_ω : Ω) => (n : ℝ) / ((n : ℝ) - (k : ℝ))) atTop (fun _ => (1 : ℝ)) := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have hev : ∀ᶠ n : ℕ in atTop, |(n : ℝ) / ((n : ℝ) - (k : ℝ)) - 1| < ε := by
      simpa [Real.dist_eq] using hratio_lim.eventually (Metric.ball_mem_nhds 1 hε)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with n hn
    have hempty : {ω : Ω | ε ≤ ‖(n : ℝ) / ((n : ℝ) - (k : ℝ)) - 1‖} = ∅ := by
      ext ω
      simp [Real.norm_eq_abs, not_le.mpr hn]
    rw [hempty, measure_empty]
  have hmul_inm := tendstoInMeasure_comp_continuousAt_const
    (h := fun p : ℝ × ℝ => p.1 * p.2) (continuous_fst.mul continuous_snd).continuousAt
    (tendstoInMeasure_prodMk_const hratio_inm hσ_hat)
  have hs2 : TendstoInMeasure P (sSq Y X) atTop (fun _ => popErrorVar P (Y 0) (X 0)) := by
    refine hmul_inm.congr' ?_ (Eventually.of_forall fun _ => one_mul _)
    filter_upwards [eventually_gt_atTop k] with n hn
    refine Eventually.of_forall fun ω => ?_
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnk : (n : ℝ) - (k : ℝ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hn.ne')
    dsimp only [sigmaHatSq, sSq]
    generalize ∑ i ∈ Finset.range n, (olsResidual Y X n i ω) ^ 2 = S
    field_simp [hn0, hnk]
  exact ⟨hσ_hat, hs2⟩

/-- ECON Theorem 7.5.
Under `Assumption7_1 P Y X`, the homoskedastic plug-in covariance estimator satisfies
`V̂_β⁰ = s² Q̂_{XX}⁻¹ →p σ² Q_{XX}⁻¹ = V_β⁰`. -/
theorem theorem_7_5 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℕ} {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h : Assumption7_1 P Y X) :
    TendstoInMeasure P (varHatHomo Y X) atTop (fun _ => asympVarBetaHomo P (Y 0) (X 0)) := by
  have hs2 := (theorem_7_4 h).2
  have hQinv := (theorem_7_1 h).2.2.1
  have hm := tendstoInMeasure_comp_continuousAt_const
    (h := fun p : ℝ × Matrix (Fin k) (Fin k) ℝ => p.1 • p.2)
    (continuous_fst.smul continuous_snd).continuousAt
    (tendstoInMeasure_prodMk_const hs2 hQinv)
  exact hm.congr (fun _ => Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)

/-- ECON Theorem 7.6.
Under `Assumption7_2 P Y X`, the HC0 score covariance estimator and sandwich estimator satisfy
`Ω̂ →p Ω` and `V̂_β^{HC0} →p V_β` as `n → ∞`. -/
theorem theorem_7_6 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℕ} {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h : Assumption7_2 P Y X) :
    TendstoInMeasure P (omegaHat Y X) atTop (fun _ => scoreCov P (Y 0) (X 0)) ∧
      TendstoInMeasure P (varHatHC0 Y X) atTop (fun _ => asympVarBeta P (Y 0) (X 0)) := by
  obtain ⟨_, hentry, hX3e, hX4⟩ := integrable_score_sq_of_assumption7_2 h
  set β := projCoef P (Y 0) (X 0)
  let omegaInfeas : ℕ → Ω → Matrix (Fin k) (Fin k) ℝ := fun n ω =>
    (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
      (obsError P Y X i ω) ^ 2 • Matrix.of fun a b => X i ω a * X i ω b
  have hinfeas_inm : TendstoInMeasure P omegaInfeas atTop (fun _ => scoreCov P (Y 0) (X 0)) := by
    rw [tendstoInMeasure_matrix_iff_entry]
    intro a b
    let g : ℝ × EuclideanSpace ℝ (Fin k) → ℝ :=
      fun z => z.2 a * z.2 b * (z.1 - ⟪z.2, β⟫) ^ 2
    have hg : Measurable g :=
      (((PiLp.continuous_apply 2 _ a).comp continuous_snd).measurable.mul
        (((PiLp.continuous_apply 2 _ b).comp continuous_snd).measurable)).mul
        ((measurable_fst.sub (continuous_snd.inner continuous_const).measurable).pow_const 2)
    have hwlln := Hansen_PSE.Ch07.theorem_7_4
      (h.indep.comp (fun _ => g) (fun _ => hg))
      (fun i => (h.ident i).comp hg)
      (hentry a b)
    refine hwlln.congr (fun n => Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun _ => rfl)
    simp only [omegaInfeas, g, obsError, β, Function.comp_apply, Matrix.smul_apply,
      Matrix.sum_apply, Matrix.of_apply, smul_eq_mul]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  let avgX3e : ℕ → Ω → ℝ := fun n ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ‖X i ω‖ ^ 3 * |obsError P Y X i ω|
  let avgX4 : ℕ → Ω → ℝ := fun n ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ‖X i ω‖ ^ 4
  have havgX3e_inm : TendstoInMeasure P avgX3e atTop
      (fun _ => P[fun ω => ‖X 0 ω‖ ^ 3 * |obsError P Y X 0 ω|]) := by
    let g : ℝ × EuclideanSpace ℝ (Fin k) → ℝ := fun z => ‖z.2‖ ^ 3 * |z.1 - ⟪z.2, β⟫|
    have hg : Measurable g :=
      (continuous_snd.norm.pow 3).measurable.mul
        (measurable_fst.sub (continuous_snd.inner continuous_const).measurable).abs
    exact Hansen_PSE.Ch07.theorem_7_4
      (h.indep.comp (fun _ => g) (fun _ => hg)) (fun i => (h.ident i).comp hg) hX3e
  have havgX4_inm : TendstoInMeasure P avgX4 atTop (fun _ => P[fun ω => ‖X 0 ω‖ ^ 4]) := by
    let g : ℝ × EuclideanSpace ℝ (Fin k) → ℝ := fun z => ‖z.2‖ ^ 4
    have hg : Measurable g := (continuous_snd.norm.pow 4).measurable
    exact Hansen_PSE.Ch07.theorem_7_4
      (h.indep.comp (fun _ => g) (fun _ => hg)) (fun i => (h.ident i).comp hg) hX4
  have hnormΔ_inm : TendstoInMeasure P (fun n ω => ‖olsEstimator Y X n ω - β‖) atTop (fun _ => (0 : ℝ)) := by
    simpa using tendstoInMeasure_comp_continuousAt_const (h := norm) continuous_norm.continuousAt
      (result_7_2_stochastic_order_form_ols h.toAssumption7_1).1
  let maj : ℕ → Ω → ℝ := fun n ω =>
    2 * avgX3e n ω * ‖olsEstimator Y X n ω - β‖ + avgX4 n ω * ‖olsEstimator Y X n ω - β‖ ^ 2
  have hmaj_inm : TendstoInMeasure P maj atTop (fun _ => (0 : ℝ)) := by
    let f : (ℝ × ℝ) × ℝ → ℝ := fun p => 2 * p.1.1 * p.2 + p.1.2 * p.2 ^ 2
    have hf : Continuous f :=
      ((continuous_const.mul (continuous_fst.comp continuous_fst)).mul continuous_snd).add
        ((continuous_snd.comp continuous_fst).mul (continuous_snd.pow 2))
    have hm := tendstoInMeasure_comp_continuousAt_const (h := f) hf.continuousAt
      (tendstoInMeasure_prodMk_const (tendstoInMeasure_prodMk_const havgX3e_inm havgX4_inm) hnormΔ_inm)
    simpa [f] using hm
  have hdiff_inm : TendstoInMeasure P (fun n ω => omegaHat Y X n ω - omegaInfeas n ω)
      atTop (fun _ => 0) := by
    rw [tendstoInMeasure_iff_norm] at hmaj_inm ⊢
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hmaj_inm ε hε)
      (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
    simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs] at hω ⊢
    have hbound : ‖omegaHat Y X n ω - omegaInfeas n ω‖ ≤ maj n ω := by
      set Δ := olsEstimator Y X n ω - β
      have hsub_eq : omegaHat Y X n ω - omegaInfeas n ω =
          (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
            ((olsResidual Y X n i ω) ^ 2 - (obsError P Y X i ω) ^ 2) •
              Matrix.of fun a b => X i ω a * X i ω b := by
        ext a b
        simp only [omegaHat, omegaInfeas, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply,
          Matrix.of_apply, smul_eq_mul]
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hsub_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
      calc (n : ℝ)⁻¹ * ‖∑ i ∈ Finset.range n,
              ((olsResidual Y X n i ω) ^ 2 - (obsError P Y X i ω) ^ 2) •
                Matrix.of fun a b => X i ω a * X i ω b‖
          ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
              ‖((olsResidual Y X n i ω) ^ 2 - (obsError P Y X i ω) ^ 2) •
                Matrix.of fun a b => X i ω a * X i ω b‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg n))
        _ = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
              |(olsResidual Y X n i ω) ^ 2 - (obsError P Y X i ω) ^ 2| * ‖X i ω‖ ^ 2 := by
            congr 1
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [norm_smul, Real.norm_eq_abs, frobenius_norm_outer_self]
        _ ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
              (2 * |obsError P Y X i ω| * ‖X i ω‖ * ‖Δ‖ + ‖X i ω‖ ^ 2 * ‖Δ‖ ^ 2) * ‖X i ω‖ ^ 2 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_)
              (inv_nonneg.mpr (Nat.cast_nonneg n))
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            have hid : (olsResidual Y X n i ω) ^ 2 - (obsError P Y X i ω) ^ 2 =
                -2 * (obsError P Y X i ω * ⟪X i ω, Δ⟫) + ⟪X i ω, Δ⟫ ^ 2 := by
              rw [olsResidual_eq_obsError_sub P Y X n i ω]; ring
            have hcs : |⟪X i ω, Δ⟫| ≤ ‖X i ω‖ * ‖Δ‖ := abs_real_inner_le_norm _ _
            have hcs2 : ⟪X i ω, Δ⟫ ^ 2 ≤ ‖X i ω‖ ^ 2 * ‖Δ‖ ^ 2 := by
              rw [← sq_abs, ← mul_pow]
              exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
            have htri : |-2 * (obsError P Y X i ω * ⟪X i ω, Δ⟫) + ⟪X i ω, Δ⟫ ^ 2| ≤
                |-2 * (obsError P Y X i ω * ⟪X i ω, Δ⟫)| + |⟪X i ω, Δ⟫ ^ 2| := abs_add_le _ _
            rw [hid]
            have h1 : |-2 * (obsError P Y X i ω * ⟪X i ω, Δ⟫)| =
                2 * |obsError P Y X i ω| * |⟪X i ω, Δ⟫| := by
              rw [abs_mul, abs_mul, abs_neg, abs_of_pos two_pos]; ring
            have h2 : |⟪X i ω, Δ⟫ ^ 2| = ⟪X i ω, Δ⟫ ^ 2 := abs_of_nonneg (sq_nonneg _)
            have h3 : 2 * |obsError P Y X i ω| * |⟪X i ω, Δ⟫| ≤
                2 * |obsError P Y X i ω| * (‖X i ω‖ * ‖Δ‖) :=
              mul_le_mul_of_nonneg_left hcs (by positivity)
            linarith
        _ = maj n ω := by
            dsimp [maj, avgX3e, avgX4]
            have hsum_eq : (∑ i ∈ Finset.range n,
                (2 * |obsError P Y X i ω| * ‖X i ω‖ * ‖Δ‖ + ‖X i ω‖ ^ 2 * ‖Δ‖ ^ 2) * ‖X i ω‖ ^ 2) =
                (∑ i ∈ Finset.range n, ‖X i ω‖ ^ 3 * |obsError P Y X i ω|) * (2 * ‖Δ‖) +
                  (∑ i ∈ Finset.range n, ‖X i ω‖ ^ 4) * ‖Δ‖ ^ 2 := by
              rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun i _ => by ring
            rw [hsum_eq]
            ring
    exact (hω.trans hbound).trans (le_abs_self _)
  have homega : TendstoInMeasure P (omegaHat Y X) atTop (fun _ => scoreCov P (Y 0) (X 0)) := by
    have hadd := tendstoInMeasure_comp_continuousAt_const
      (h := fun p : Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ => p.1 + p.2)
      (continuous_fst.add continuous_snd).continuousAt
      (tendstoInMeasure_prodMk_const hinfeas_inm hdiff_inm)
    exact hadd.congr (fun n => Eventually.of_forall fun ω => by simp)
      (Eventually.of_forall fun _ => by simp)
  have hQinv := (theorem_7_1 h.toAssumption7_1).2.2.1
  have hHC0_raw := tendstoInMeasure_comp_continuousAt_const
    (h := fun p : Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ => p.1 * p.2 * p.1)
    ((continuous_fst.mul continuous_snd).mul continuous_fst).continuousAt
    (tendstoInMeasure_prodMk_const hQinv homega)
  have hHC0 : TendstoInMeasure P (varHatHC0 Y X) atTop (fun _ => asympVarBeta P (Y 0) (X 0)) :=
    hHC0_raw.congr (fun _ => Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)
  exact ⟨homega, hHC0⟩

/-! ### Sections 7.21 & 7.9: Asymptotic Leverage and HC1-HC3 Consistency (Theorems 7.17 & 7.7) -/

/-- ECON Theorem 7.17.
Sample-maximum rate for identically distributed `L^r` random vectors (`r > 0`):
`n^{-1/r} max_{i < n} ‖X_i‖ →p 0`. -/
theorem tendstoInMeasure_max_norm_rpow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (hident : ∀ i : ℕ, IdentDistrib (X i) (X 0) P P)
    {r : ℝ} (hr : 0 < r) (hXr : MemLp (X 0) (ENNReal.ofReal r) P) :
    TendstoInMeasure P
      (fun (n : ℕ) ω => (n : ℝ) ^ (-(1 / r)) *
        ((Finset.sup (Finset.range n) fun i => ‖X i ω‖₊ : ℝ≥0) : ℝ))
      atTop (fun _ => (0 : ℝ)) := by
  let N : ℕ → Ω → ℝ := fun i ω => ‖X i ω‖
  have hNr_ident : ∀ i : ℕ, IdentDistrib (fun ω => |N i ω| ^ r) (fun ω => |N 0 ω| ^ r) P P := by
    intro i
    let g : EuclideanSpace ℝ (Fin k) → ℝ := fun x => |‖x‖| ^ r
    have hg : Measurable g := (continuous_norm.abs.rpow_const fun _ => Or.inr hr.le).measurable
    exact (hident i).comp hg
  have hN0_int : Integrable (fun ω => |N 0 ω| ^ r) P := by
    have hint := hXr.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hr.le] at hint
    exact hint.congr (ae_of_all P fun ω => by simp [N])
  have hUI : UniformIntegrable (fun i ω => |N i ω| ^ r) 1 P :=
    Hansen_PSE.Ch09.result_9_5_weak_law_uniform_integrability_part1 hN0_int hNr_ident
  have hmax := Hansen_PSE.Ch09.theorem_9_7 hr hUI
  refine hmax.congr (fun n => Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun _ => rfl)
  have hsup : (Finset.sup (Finset.range n) fun i => ‖N i ω‖₊) =
      Finset.sup (Finset.range n) fun i => ‖X i ω‖₊ :=
    Finset.sup_congr rfl fun i _ => by simp [N]
  rw [hsup]

private lemma quadForm_le_frobenius_mul_norm_sq {k : ℕ}
    (M : Matrix (Fin k) (Fin k) ℝ) (x : EuclideanSpace ℝ (Fin k)) :
    |x.ofLp ⬝ᵥ (M *ᵥ x.ofLp)| ≤ ‖M‖ * ‖x‖ ^ 2 := by
  have hsum : x.ofLp ⬝ᵥ (M *ᵥ x.ofLp) = ∑ a : Fin k, x a * ∑ b : Fin k, M a b * x b := by
    simp [dotProduct, Matrix.mulVec]
  rw [hsum]
  have htri : |∑ a : Fin k, x a * ∑ b : Fin k, M a b * x b| ≤
      ∑ a : Fin k, |x a| * |∑ b : Fin k, M a b * x b| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [abs_mul]
  have hrow : ∀ a : Fin k, |∑ b : Fin k, M a b * x b| ≤
      Real.sqrt (∑ b : Fin k, (M a b) ^ 2) * ‖x‖ := by
    intro a
    let r_vec : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 fun b => M a b
    have hin : ∑ b : Fin k, M a b * x b = ⟪x, r_vec⟫ := by
      simp [r_vec, PiLp.inner_apply]
    rw [hin]
    have hcs := abs_real_inner_le_norm x r_vec
    have hr_norm : ‖r_vec‖ = Real.sqrt (∑ b : Fin k, (M a b) ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg r_vec), PiLp.norm_sq_eq_of_L2]
      simp [r_vec, Real.norm_eq_abs, sq_abs]
    rw [hr_norm, mul_comm] at hcs
    exact hcs
  have hcol : ∑ a : Fin k, |x a| * Real.sqrt (∑ b : Fin k, (M a b) ^ 2) ≤ ‖M‖ * ‖x‖ := by
    let u_vec : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 fun a => |x a|
    let v_vec : EuclideanSpace ℝ (Fin k) :=
      WithLp.toLp 2 fun a => Real.sqrt (∑ b : Fin k, (M a b) ^ 2)
    have hin : ∑ a : Fin k, |x a| * Real.sqrt (∑ b : Fin k, (M a b) ^ 2) = ⟪v_vec, u_vec⟫ := by
      simp [u_vec, v_vec, PiLp.inner_apply]
    rw [hin]
    have hcs := (le_abs_self _).trans (abs_real_inner_le_norm v_vec u_vec)
    have hu_norm : ‖u_vec‖ = ‖x‖ := by
      rw [← Real.sqrt_sq (norm_nonneg u_vec), ← Real.sqrt_sq (norm_nonneg x),
        PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      simp [u_vec, Real.norm_eq_abs, sq_abs]
    have hv_norm : ‖v_vec‖ = ‖M‖ := by
      rw [← Real.sqrt_sq (norm_nonneg v_vec), PiLp.norm_sq_eq_of_L2, Matrix.frobenius_norm_def,
        Real.sqrt_eq_rpow]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [v_vec, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    rwa [hu_norm, hv_norm] at hcs
  calc |∑ a : Fin k, x a * ∑ b : Fin k, M a b * x b|
      ≤ ∑ a : Fin k, |x a| * |∑ b : Fin k, M a b * x b| := htri
    _ ≤ ∑ a : Fin k, |x a| * (Real.sqrt (∑ b : Fin k, (M a b) ^ 2) * ‖x‖) :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hrow a) (abs_nonneg _)
    _ = (∑ a : Fin k, |x a| * Real.sqrt (∑ b : Fin k, (M a b) ^ 2)) * ‖x‖ := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ => by ring
    _ ≤ (‖M‖ * ‖x‖) * ‖x‖ := mul_le_mul_of_nonneg_right hcol (norm_nonneg x)
    _ = ‖M‖ * ‖x‖ ^ 2 := by ring

/-- ECON Theorem 7.17.
Asymptotic Leverage: if `X_i` are i.i.d. with `(popGram P (X 0)).PosDef` and
`MemLp (X 0) (ENNReal.ofReal r) P` for some `r ≥ 2`, then
`n^{1 - 2/r} max_{i < n} h_{ii} →p 0` and `max_{i < n} h_{ii} = o_p(n^{2/r - 1})`. -/
theorem theorem_7_17 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (hindep : iIndepFun X P)
    (hident : ∀ i : ℕ, IdentDistrib (X i) (X 0) P P)
    (hQ : (popGram P (X 0)).PosDef)
    {r : ℝ} (hr : 2 ≤ r)
    (hXr : MemLp (X 0) (ENNReal.ofReal r) P) :
    TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ) ^ (1 - 2 / r) * maxLeverage X n ω)
        atTop (fun _ => (0 : ℝ)) ∧
      IsLittleOpF (fun _ => P) (maxLeverage X) atTop (fun n => (n : ℝ) ^ (2 / r - 1)) := by
  have hr_pos : 0 < r := by linarith
  have hX2 : MemLp (X 0) 2 P := by
    have hle : (2 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
      rw [← ENNReal.ofReal_ofNat 2]
      exact ENNReal.ofReal_le_ofReal hr
    exact hXr.mono_exponent hle
  have hQXX : TendstoInMeasure P (sampleGram X) atTop (fun _ => popGram P (X 0)) := by
    rw [tendstoInMeasure_matrix_iff_entry]
    intro a b
    let g : EuclideanSpace ℝ (Fin k) → ℝ := fun x => x a * x b
    have hg : Measurable g :=
      (PiLp.continuous_apply 2 _ a).measurable.mul (PiLp.continuous_apply 2 _ b).measurable
    have hwlln := Hansen_PSE.Ch07.theorem_7_4
      (hindep.comp (fun _ => g) (fun _ => hg))
      (fun i => (hident i).comp hg)
      (integrable_XX_of_memLp2 hX2 a b)
    refine hwlln.congr (fun n => Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun _ => rfl)
    simp [g, sampleGram, Matrix.sum_apply]
  have hnormQinv : TendstoInMeasure P (fun n ω => ‖(sampleGram X n ω)⁻¹‖) atTop
      (fun _ => ‖(popGram P (X 0))⁻¹‖) :=
    tendstoInMeasure_comp_continuousAt_const (h := norm) continuous_norm.continuousAt
      (tendstoInMeasure_comp_continuousAt_const (h := Inv.inv)
        (continuousAt_inv_of_posDef hQ) hQXX)
  have hmaxX := tendstoInMeasure_max_norm_rpow hident hr_pos hXr
  have hsq_maxX : TendstoInMeasure P
      (fun (n : ℕ) ω => ((n : ℝ) ^ (-(1 / r)) *
        ((Finset.sup (Finset.range n) fun i => ‖X i ω‖₊ : ℝ≥0) : ℝ)) ^ 2)
      atTop (fun _ => (0 : ℝ)) := by
    simpa using tendstoInMeasure_comp_continuousAt_const
      (h := fun u : ℝ => u ^ 2) (continuous_pow 2).continuousAt hmaxX
  have hprod_inm : TendstoInMeasure P
      (fun (n : ℕ) ω => ‖(sampleGram X n ω)⁻¹‖ *
        ((n : ℝ) ^ (-(1 / r)) *
          ((Finset.sup (Finset.range n) fun i => ‖X i ω‖₊ : ℝ≥0) : ℝ)) ^ 2)
      atTop (fun _ => (0 : ℝ)) := by
    have hm := tendstoInMeasure_comp_continuousAt_const
      (h := fun p : ℝ × ℝ => p.1 * p.2) (continuous_fst.mul continuous_snd).continuousAt
      (tendstoInMeasure_prodMk_const hnormQinv hsq_maxX)
    simpa using hm
  have hmain : TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ) ^ (1 - 2 / r) * maxLeverage X n ω)
      atTop (fun _ => (0 : ℝ)) := by
    rw [tendstoInMeasure_iff_norm] at hprod_inm ⊢
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hprod_inm ε hε)
      (fun _ => zero_le) ?_
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · dsimp only
      have hempty : {ω : Ω | ε ≤ ‖((0 : ℕ) : ℝ) ^ (1 - 2 / r) * maxLeverage X 0 ω - 0‖} = ∅ := by
        ext ω; simp [maxLeverage, hε.not_ge]
      rw [hempty, measure_empty]
      exact zero_le
    · refine measure_mono fun ω hω => ?_
      simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs] at hω ⊢
      have hn1 : 1 ≤ n := hn_pos
      have hn_rpos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn_pos
      set MX : ℝ := ((Finset.sup (Finset.range n) fun i => ‖X i ω‖₊ : ℝ≥0) : ℝ)
      have hlev_le : maxLeverage X n ω ≤ (n : ℝ)⁻¹ * ‖(sampleGram X n ω)⁻¹‖ * MX ^ 2 := by
        have hsup_nn : Finset.sup (Finset.range n) (fun i => ‖leverage X n i ω‖₊) ≤
            Real.toNNReal ((n : ℝ)⁻¹ * ‖(sampleGram X n ω)⁻¹‖ * MX ^ 2) := by
          refine Finset.sup_le fun i hi => ?_
          rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg (leverage_nonneg X n i ω),
            Real.coe_toNNReal _ (by positivity)]
          rw [leverage_eq_inv_mul_sampleGram X hn1 i ω]
          have hq := (le_abs_self _).trans (quadForm_le_frobenius_mul_norm_sq (sampleGram X n ω)⁻¹ (X i ω))
          have hi_MX : ‖X i ω‖ ≤ MX := by
            exact_mod_cast Finset.le_sup (f := fun j => ‖X j ω‖₊) hi
          have hi_sq : ‖X i ω‖ ^ 2 ≤ MX ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hi_MX 2
          calc (n : ℝ)⁻¹ * ((X i ω).ofLp ⬝ᵥ ((sampleGram X n ω)⁻¹ *ᵥ (X i ω).ofLp))
              ≤ (n : ℝ)⁻¹ * (‖(sampleGram X n ω)⁻¹‖ * ‖X i ω‖ ^ 2) :=
                mul_le_mul_of_nonneg_left hq (inv_nonneg.mpr hn_rpos.le)
            _ ≤ (n : ℝ)⁻¹ * (‖(sampleGram X n ω)⁻¹‖ * MX ^ 2) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hi_sq (norm_nonneg _))
                  (inv_nonneg.mpr hn_rpos.le)
            _ = (n : ℝ)⁻¹ * ‖(sampleGram X n ω)⁻¹‖ * MX ^ 2 := by ring
        exact (NNReal.coe_le_coe.mpr hsup_nn).trans_eq (Real.coe_toNNReal _ (by positivity))
      have hmax_nn : 0 ≤ maxLeverage X n ω := NNReal.coe_nonneg _
      rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hn_rpos.le _) hmax_nn)] at hω
      have hexp : (n : ℝ) ^ (1 - 2 / r) * (n : ℝ)⁻¹ = ((n : ℝ) ^ (-(1 / r))) ^ 2 := by
        rw [← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_rpos,
          ← Real.rpow_natCast ((n : ℝ) ^ (-(1 / r))) 2, ← Real.rpow_mul hn_rpos.le]
        congr 1; ring
      have hrhs_eq : (n : ℝ) ^ (1 - 2 / r) * ((n : ℝ)⁻¹ * ‖(sampleGram X n ω)⁻¹‖ * MX ^ 2) =
          ‖(sampleGram X n ω)⁻¹‖ * ((n : ℝ) ^ (-(1 / r)) * MX) ^ 2 := by
        rw [mul_pow, ← hexp]; ring
      have hle_rhs : (n : ℝ) ^ (1 - 2 / r) * maxLeverage X n ω ≤
          ‖(sampleGram X n ω)⁻¹‖ * ((n : ℝ) ^ (-(1 / r)) * MX) ^ 2 := by
        calc (n : ℝ) ^ (1 - 2 / r) * maxLeverage X n ω
            ≤ (n : ℝ) ^ (1 - 2 / r) * ((n : ℝ)⁻¹ * ‖(sampleGram X n ω)⁻¹‖ * MX ^ 2) :=
              mul_le_mul_of_nonneg_left hlev_le (Real.rpow_nonneg hn_rpos.le _)
          _ = ‖(sampleGram X n ω)⁻¹‖ * ((n : ℝ) ^ (-(1 / r)) * MX) ^ 2 := hrhs_eq
      exact (hω.trans hle_rhs).trans (le_abs_self _)
  refine ⟨hmain, fun ε hε => ?_⟩
  have h1 := (tendstoInMeasure_iff_norm.mp hmain) ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
    (fun _ => zero_le) ?_
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · dsimp only
    have h0_le : ∀ ω : Ω, ¬ (ε * |((0 : ℕ) : ℝ) ^ (2 / r - 1)| < ‖maxLeverage X 0 ω‖) := by
      intro ω
      have hm0 : maxLeverage X 0 ω = 0 := by simp [maxLeverage]
      rw [hm0, norm_zero, not_lt]
      exact mul_nonneg hε.le (abs_nonneg _)
    have hempty : {ω : Ω | ε * |((0 : ℕ) : ℝ) ^ (2 / r - 1)| < ‖maxLeverage X 0 ω‖} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact h0_le ω
    rw [hempty, measure_empty]
    exact zero_le
  · refine measure_mono fun ω hω => ?_
    have hn_rpos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hmax_nn : 0 ≤ maxLeverage X n ω := NNReal.coe_nonneg _
    simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs, abs_of_nonneg hmax_nn,
      abs_of_pos (Real.rpow_pos_of_pos hn_rpos _)] at hω ⊢
    rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hn_rpos.le _) hmax_nn)]
    have hmul := mul_lt_mul_of_pos_left hω (Real.rpow_pos_of_pos hn_rpos (1 - 2 / r))
    have hexp0 : (n : ℝ) ^ (1 - 2 / r) * (ε * (n : ℝ) ^ (2 / r - 1)) = ε := by
      rw [mul_left_comm, ← Real.rpow_add hn_rpos]
      have hz : (1 - 2 / r) + (2 / r - 1) = 0 := by ring
      rw [hz, Real.rpow_zero, mul_one]
    linarith

/-- ECON Theorem 7.7.
Under `Assumption7_2 P Y X`, the leverage-adjusted score covariance estimators and HC1, HC2, HC3
sandwich estimators satisfy `Ω̃ →p Ω`, `Ω̄ →p Ω`, `V̂_β^{HC1} →p V_β`, `V̂_β^{HC2} →p V_β`,
and `V̂_β^{HC3} →p V_β` as `n → ∞`. -/
theorem theorem_7_7 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℕ} {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h : Assumption7_2 P Y X) :
    TendstoInMeasure P (omegaTilde Y X) atTop (fun _ => scoreCov P (Y 0) (X 0)) ∧
      TendstoInMeasure P (omegaBar Y X) atTop (fun _ => scoreCov P (Y 0) (X 0)) ∧
      TendstoInMeasure P (varHatHC1 Y X) atTop (fun _ => asympVarBeta P (Y 0) (X 0)) ∧
      TendstoInMeasure P (varHatHC2 Y X) atTop (fun _ => asympVarBeta P (Y 0) (X 0)) ∧
      TendstoInMeasure P (varHatHC3 Y X) atTop (fun _ => asympVarBeta P (Y 0) (X 0)) := by
  obtain ⟨homega, hHC0⟩ := theorem_7_6 h
  have hQinv := (theorem_7_1 h.toAssumption7_1).2.2.1
  -- HC1: (n / (n - k)) • V̂^{HC0} →p V_β
  have hratio_lim : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) - (k : ℝ))) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ => (1 - (k : ℝ) / (n : ℝ))⁻¹) atTop (𝓝 ((1 - 0)⁻¹)) := by
      refine Tendsto.inv₀ ?_ (by norm_num)
      exact tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [sub_zero, inv_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop k] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnk : (n : ℝ) - (k : ℝ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hn.ne')
    field_simp [hn0, hnk]
  have hratio_inm : TendstoInMeasure P
      (fun (n : ℕ) (_ω : Ω) => (n : ℝ) / ((n : ℝ) - (k : ℝ))) atTop (fun _ => (1 : ℝ)) := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have hev : ∀ᶠ n : ℕ in atTop, |(n : ℝ) / ((n : ℝ) - (k : ℝ)) - 1| < ε := by
      simpa [Real.dist_eq] using hratio_lim.eventually (Metric.ball_mem_nhds 1 hε)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with n hn
    have hempty : {ω : Ω | ε ≤ ‖(n : ℝ) / ((n : ℝ) - (k : ℝ)) - 1‖} = ∅ := by
      ext ω; simp [Real.norm_eq_abs, not_le.mpr hn]
    rw [hempty, measure_empty]
  have hHC1 : TendstoInMeasure P (varHatHC1 Y X) atTop (fun _ => asympVarBeta P (Y 0) (X 0)) := by
    have hm := tendstoInMeasure_comp_continuousAt_const
      (h := fun p : ℝ × Matrix (Fin k) (Fin k) ℝ => p.1 • p.2)
      (continuous_fst.smul continuous_snd).continuousAt
      (tendstoInMeasure_prodMk_const hratio_inm hHC0)
    exact hm.congr (fun _ => Eventually.of_forall fun _ => rfl)
      (Eventually.of_forall fun _ => one_smul _ _)
  -- maxLeverage X →p 0 via Theorem 7.17 at r = 2
  have hX2 : MemLp (X 0) (ENNReal.ofReal 2) P := by
    simpa using h.toAssumption7_1.memLp_X
  have hlev_inm : TendstoInMeasure P (maxLeverage X) atTop (fun _ => (0 : ℝ)) := by
    have h17 := (theorem_7_17 (assumption7_1_indep_X h.toAssumption7_1)
      (assumption7_1_ident_X h.toAssumption7_1) h.posDef_Q le_rfl hX2).1
    have h1 : (1 : ℝ) - 2 / 2 = 0 := by norm_num
    simpa [h1] using h17
  -- Trace of Ω̂ equals n⁻¹ ∑ ‖X_i‖² ê_i² and converges in probability to tr(Ω)
  have htr_cont : Continuous (Matrix.trace : Matrix (Fin k) (Fin k) ℝ → ℝ) :=
    continuous_finsetSum Finset.univ fun a _ => (continuous_apply a).comp (continuous_apply a)
  have htr_inm : TendstoInMeasure P (fun n ω => (omegaHat Y X n ω).trace) atTop
      (fun _ => (scoreCov P (Y 0) (X 0)).trace) :=
    tendstoInMeasure_comp_continuousAt_const (h := Matrix.trace) htr_cont.continuousAt homega
  have htr_eq : ∀ n ω, (omegaHat Y X n ω).trace =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (olsResidual Y X n i ω) ^ 2 * ‖X i ω‖ ^ 2 := by
    intro n ω
    simp only [Matrix.trace, Matrix.diag, omegaHat, Matrix.smul_apply, Matrix.sum_apply,
      Matrix.of_apply, smul_eq_mul, PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
  have hprod_tr_lev : TendstoInMeasure P
      (fun n ω => (omegaHat Y X n ω).trace * maxLeverage X n ω) atTop (fun _ => (0 : ℝ)) := by
    have hm := tendstoInMeasure_comp_continuousAt_const
      (h := fun p : ℝ × ℝ => p.1 * p.2) (continuous_fst.mul continuous_snd).continuousAt
      (tendstoInMeasure_prodMk_const htr_inm hlev_inm)
    simpa using hm
  have hbar_diff : TendstoInMeasure P (fun n ω => omegaBar Y X n ω - omegaHat Y X n ω)
      atTop (fun _ => 0) := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have hbad1 := (tendstoInMeasure_iff_norm.mp hlev_inm) (1 / 2) (by norm_num)
    have hbad2 := (tendstoInMeasure_iff_norm.mp hprod_tr_lev) (ε / 2) (half_pos hε)
    have hsum_bad : Tendsto (fun n => P {ω | (1 / 2 : ℝ) ≤ ‖maxLeverage X n ω - 0‖} +
        P {ω | ε / 2 ≤ ‖(omegaHat Y X n ω).trace * maxLeverage X n ω - 0‖}) atTop (𝓝 0) := by
      simpa using hbad1.add hbad2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_bad
      (fun _ => zero_le) fun n => ?_
    refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
    rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
    by_contra hnot
    rcases not_or.mp hnot with ⟨h1, h2⟩
    have hmax_nn : 0 ≤ maxLeverage X n ω := NNReal.coe_nonneg _
    have hlev_half : maxLeverage X n ω < 1 / 2 := by
      simpa [Real.norm_eq_abs, abs_of_nonneg hmax_nn] using not_le.mp h1
    have hprod_lt : (omegaHat Y X n ω).trace * maxLeverage X n ω < ε / 2 := by
      have htr_nn : 0 ≤ (omegaHat Y X n ω).trace := by
        rw [htr_eq]
        exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
          (Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      have hlt2 := not_le.mp h2
      rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg htr_nn hmax_nn)] at hlt2
      exact hlt2
    have hdiff_eq : omegaBar Y X n ω - omegaHat Y X n ω =
        (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
          (((1 - leverage X n i ω)⁻¹ - 1) * (olsResidual Y X n i ω) ^ 2) •
            Matrix.of fun a b => X i ω a * X i ω b := by
      ext a b
      simp only [omegaBar, omegaHat, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply,
        Matrix.of_apply, smul_eq_mul]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    have hnorm_le : ‖omegaBar Y X n ω - omegaHat Y X n ω‖ ≤
        2 * ((omegaHat Y X n ω).trace * maxLeverage X n ω) := by
      rw [hdiff_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
      calc (n : ℝ)⁻¹ * ‖∑ i ∈ Finset.range n,
              (((1 - leverage X n i ω)⁻¹ - 1) * (olsResidual Y X n i ω) ^ 2) •
                Matrix.of fun a b => X i ω a * X i ω b‖
          ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
              |((1 - leverage X n i ω)⁻¹ - 1) * (olsResidual Y X n i ω) ^ 2| * ‖X i ω‖ ^ 2 := by
            refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_))
              (inv_nonneg.mpr (Nat.cast_nonneg n))
            rw [norm_smul, Real.norm_eq_abs, frobenius_norm_outer_self]
        _ ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
              (2 * maxLeverage X n ω * (olsResidual Y X n i ω) ^ 2) * ‖X i ω‖ ^ 2 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_)
              (inv_nonneg.mpr (Nat.cast_nonneg n))
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            rw [abs_mul, abs_of_nonneg (sq_nonneg (olsResidual Y X n i ω))]
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            have hi_nn : 0 ≤ leverage X n i ω := leverage_nonneg X n i ω
            have hi_le : leverage X n i ω ≤ maxLeverage X n ω := by
              have hle_nn := Finset.le_sup (f := fun j => ‖leverage X n j ω‖₊) hi
              have hc := NNReal.coe_le_coe.mpr hle_nn
              rwa [coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg hi_nn] at hc
            have h1h : 1 / 2 < 1 - leverage X n i ω := by linarith
            have hid : (1 - leverage X n i ω)⁻¹ - 1 = leverage X n i ω / (1 - leverage X n i ω) := by
              field_simp [(by linarith : 1 - leverage X n i ω ≠ 0)]; ring
            rw [hid, abs_of_nonneg (div_nonneg hi_nn (by linarith)), div_le_iff₀ (by linarith)]
            nlinarith
        _ = 2 * ((omegaHat Y X n ω).trace * maxLeverage X n ω) := by
            rw [htr_eq]
            have hsum_eq : (∑ i ∈ Finset.range n,
                (2 * maxLeverage X n ω * (olsResidual Y X n i ω) ^ 2) * ‖X i ω‖ ^ 2) =
                2 * maxLeverage X n ω *
                  ∑ i ∈ Finset.range n, (olsResidual Y X n i ω) ^ 2 * ‖X i ω‖ ^ 2 := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ => by ring
            rw [hsum_eq]; ring
    simp only [Set.mem_ofPred_eq, sub_zero] at hω
    linarith
  have htilde_diff : TendstoInMeasure P (fun n ω => omegaTilde Y X n ω - omegaHat Y X n ω)
      atTop (fun _ => 0) := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have hbad1 := (tendstoInMeasure_iff_norm.mp hlev_inm) (1 / 2) (by norm_num)
    have hbad2 := (tendstoInMeasure_iff_norm.mp hprod_tr_lev) (ε / 8) (by positivity)
    have hsum_bad : Tendsto (fun n => P {ω | (1 / 2 : ℝ) ≤ ‖maxLeverage X n ω - 0‖} +
        P {ω | ε / 8 ≤ ‖(omegaHat Y X n ω).trace * maxLeverage X n ω - 0‖}) atTop (𝓝 0) := by
      simpa using hbad1.add hbad2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_bad
      (fun _ => zero_le) fun n => ?_
    refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
    rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
    by_contra hnot
    rcases not_or.mp hnot with ⟨h1, h2⟩
    have hmax_nn : 0 ≤ maxLeverage X n ω := NNReal.coe_nonneg _
    have hlev_half : maxLeverage X n ω < 1 / 2 := by
      simpa [Real.norm_eq_abs, abs_of_nonneg hmax_nn] using not_le.mp h1
    have hprod_lt : (omegaHat Y X n ω).trace * maxLeverage X n ω < ε / 8 := by
      have htr_nn : 0 ≤ (omegaHat Y X n ω).trace := by
        rw [htr_eq]
        exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
          (Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      have hlt2 := not_le.mp h2
      rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg htr_nn hmax_nn)] at hlt2
      exact hlt2
    have hdiff_eq : omegaTilde Y X n ω - omegaHat Y X n ω =
        (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
          ((((1 - leverage X n i ω) ^ 2)⁻¹ - 1) * (olsResidual Y X n i ω) ^ 2) •
            Matrix.of fun a b => X i ω a * X i ω b := by
      ext a b
      simp only [omegaTilde, omegaHat, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply,
        Matrix.of_apply, smul_eq_mul]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    have hnorm_le : ‖omegaTilde Y X n ω - omegaHat Y X n ω‖ ≤
        8 * ((omegaHat Y X n ω).trace * maxLeverage X n ω) := by
      rw [hdiff_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
      calc (n : ℝ)⁻¹ * ‖∑ i ∈ Finset.range n,
              ((((1 - leverage X n i ω) ^ 2)⁻¹ - 1) * (olsResidual Y X n i ω) ^ 2) •
                Matrix.of fun a b => X i ω a * X i ω b‖
          ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
              |(((1 - leverage X n i ω) ^ 2)⁻¹ - 1) * (olsResidual Y X n i ω) ^ 2| * ‖X i ω‖ ^ 2 := by
            refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_))
              (inv_nonneg.mpr (Nat.cast_nonneg n))
            rw [norm_smul, Real.norm_eq_abs, frobenius_norm_outer_self]
        _ ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
              (8 * maxLeverage X n ω * (olsResidual Y X n i ω) ^ 2) * ‖X i ω‖ ^ 2 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_)
              (inv_nonneg.mpr (Nat.cast_nonneg n))
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            rw [abs_mul, abs_of_nonneg (sq_nonneg (olsResidual Y X n i ω))]
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            have hi_nn : 0 ≤ leverage X n i ω := leverage_nonneg X n i ω
            have hi_le : leverage X n i ω ≤ maxLeverage X n ω := by
              have hle_nn := Finset.le_sup (f := fun j => ‖leverage X n j ω‖₊) hi
              have hc := NNReal.coe_le_coe.mpr hle_nn
              rwa [coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg hi_nn] at hc
            have h1h : 1 / 2 < 1 - leverage X n i ω := by linarith
            have h1h_sq : 1 / 4 < (1 - leverage X n i ω) ^ 2 := by nlinarith
            have hid : ((1 - leverage X n i ω) ^ 2)⁻¹ - 1 =
                leverage X n i ω * (2 - leverage X n i ω) / (1 - leverage X n i ω) ^ 2 := by
              field_simp [(by positivity : (1 - leverage X n i ω) ^ 2 ≠ 0)]; ring
            rw [hid, abs_of_nonneg (div_nonneg (by nlinarith) (by positivity)),
              div_le_iff₀ (by positivity)]
            nlinarith
        _ = 8 * ((omegaHat Y X n ω).trace * maxLeverage X n ω) := by
            rw [htr_eq]
            have hsum_eq : (∑ i ∈ Finset.range n,
                (8 * maxLeverage X n ω * (olsResidual Y X n i ω) ^ 2) * ‖X i ω‖ ^ 2) =
                8 * maxLeverage X n ω *
                  ∑ i ∈ Finset.range n, (olsResidual Y X n i ω) ^ 2 * ‖X i ω‖ ^ 2 := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ => by ring
            rw [hsum_eq]; ring
    simp only [Set.mem_ofPred_eq, sub_zero] at hω
    linarith
  have homegaBar : TendstoInMeasure P (omegaBar Y X) atTop (fun _ => scoreCov P (Y 0) (X 0)) := by
    have hadd := tendstoInMeasure_comp_continuousAt_const
      (h := fun p : Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ => p.1 + p.2)
      (continuous_fst.add continuous_snd).continuousAt
      (tendstoInMeasure_prodMk_const homega hbar_diff)
    exact hadd.congr (fun _ => Eventually.of_forall fun _ => by simp)
      (Eventually.of_forall fun _ => by simp)
  have homegaTilde : TendstoInMeasure P (omegaTilde Y X) atTop (fun _ => scoreCov P (Y 0) (X 0)) := by
    have hadd := tendstoInMeasure_comp_continuousAt_const
      (h := fun p : Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ => p.1 + p.2)
      (continuous_fst.add continuous_snd).continuousAt
      (tendstoInMeasure_prodMk_const homega htilde_diff)
    exact hadd.congr (fun _ => Eventually.of_forall fun _ => by simp)
      (Eventually.of_forall fun _ => by simp)
  have hHC2_raw := tendstoInMeasure_comp_continuousAt_const
    (h := fun p : Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ => p.1 * p.2 * p.1)
    ((continuous_fst.mul continuous_snd).mul continuous_fst).continuousAt
    (tendstoInMeasure_prodMk_const hQinv homegaBar)
  have hHC2 : TendstoInMeasure P (varHatHC2 Y X) atTop (fun _ => asympVarBeta P (Y 0) (X 0)) :=
    hHC2_raw.congr (fun _ => Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)
  have hHC3_raw := tendstoInMeasure_comp_continuousAt_const
    (h := fun p : Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ => p.1 * p.2 * p.1)
    ((continuous_fst.mul continuous_snd).mul continuous_fst).continuousAt
    (tendstoInMeasure_prodMk_const hQinv homegaTilde)
  have hHC3 : TendstoInMeasure P (varHatHC3 Y X) atTop (fun _ => asympVarBeta P (Y 0) (X 0)) :=
    hHC3_raw.congr (fun _ => Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)
  exact ⟨homegaTilde, homegaBar, hHC1, hHC2, hHC3⟩

/-- ECON Theorem 7.7.
Unified consistency of `varHatHC hc` for all four estimators `hc ∈ {hc0, hc1, hc2, hc3}`. -/
theorem tendstoInMeasure_varHatHC {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h : Assumption7_2 P Y X) (hc : HCEstimator) :
    TendstoInMeasure P (varHatHC hc Y X) atTop (fun _ => asympVarBeta P (Y 0) (X 0)) := by
  cases hc with
  | hc0 => exact (theorem_7_6 h).2
  | hc1 => exact (theorem_7_7 h).2.2.1
  | hc2 => exact (theorem_7_7 h).2.2.2.1
  | hc3 => exact (theorem_7_7 h).2.2.2.2

end Hansen_METRICS.Ch07
