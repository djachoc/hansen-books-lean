import Hansen_METRICS.Ch07.ConsistencyAndCLT
import Hansen_PSE.Ch05.QuadraticFormsAndRatios
import Hansen_PSE.Ch08.DeltaMethodAndPlugin
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.CDF
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
ECON Chapter 7, Part 2: Delta Method, Studentized t-Ratios, Confidence Intervals, Forecast Variance, Wald Statistics, Coverage Errors, and Uniform Residual Rates.

Formalizes Sections 7.10-7.20 of Bruce E. Hansen (2022), *Econometrics* (excluding `Theorem 7.15`,
the two-term multivariate smooth-function Edgeworth expansion, which is proved in
`Hansen_METRICS.Ch07.EdgeworthHC0Expansion`):
* `gradTransposed`, `asympVarTheta`, `varHatTheta`, `varHatThetaHomo`, `stdError`, `tStatistic`,
  `asympConfInterval`, `waldStatistic`, `waldStatisticHomo`, `waldConfRegion`, `maxResidualError`.
* `theorem_7_8`, `Assumption7_3`, `theorem_7_9`, `result_7_10_coefficient_subvectors`,
  `theorem_7_10`.
* `Assumption7_4`, `result_7_12_distribution_absolute_standard_normal`, `theorem_7_11`,
  `theorem_7_12`, `result_7_14_pointwise_regression_interval`,
  `result_7_15_conditional_forecast_error_variance`.
* `theorem_7_13`, `theorem_7_14`, `result_7_18_coverage_wald_confidence_region`,
  `result_7_19_one_sided_two_sided`, `theorem_7_16`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Matrix Real
open scoped ENNReal NNReal Topology RealInnerProductSpace Matrix.Norms.Frobenius Asymptotics

namespace Hansen_METRICS.Ch07

open Hansen_PSE.Common

/-! ### Smooth Parameter Transformations, Test Statistics, and Confidence Sets -/

/-- ECON Definition (7.10 plug-in derivative matrix).
Transposed Jacobian matrix `R(b) = (D r(b))ᵀ : Matrix (Fin k) (Fin q) ℝ` matching Hansen's
`R = ∂r(β)' / ∂β`. -/
def gradTransposed {k q : ℕ}
    (r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q))
    (b : EuclideanSpace ℝ (Fin k)) : Matrix (Fin k) (Fin q) ℝ :=
  (clmToMatrix (fderiv ℝ r b))ᵀ

/-- ECON Theorem 7.9.
Population asymptotic covariance matrix `V_θ = R' V_β R` of `√n (r(β̂) - r(β))`. -/
def asympVarTheta {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k q : ℕ}
    (Y₀ : Ω → ℝ) (X₀ : Ω → EuclideanSpace ℝ (Fin k))
    (r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q)) : Matrix (Fin q) (Fin q) ℝ :=
  (gradTransposed r (projCoef P Y₀ X₀))ᵀ * asympVarBeta P Y₀ X₀ *
    gradTransposed r (projCoef P Y₀ X₀)

/-- ECON Definition (7.10 asymptotic covariance matrix estimator).
Plug-in robust asymptotic covariance matrix estimator `V̂_θ = R̂' V̂_β R̂` for `hc ∈ {HC0..HC3}`. -/
def varHatTheta {Ω : Type*} {k q : ℕ} (hc : HCEstimator)
    (Y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q)) (n : ℕ) (ω : Ω) :
    Matrix (Fin q) (Fin q) ℝ :=
  (gradTransposed r (olsEstimator Y X n ω))ᵀ * varHatHC hc Y X n ω *
    gradTransposed r (olsEstimator Y X n ω)

/-- ECON Definition (7.10 asymptotic covariance matrix estimator).
Homoskedastic plug-in asymptotic covariance matrix estimator `V̂_θ⁰ = R̂' V̂_β⁰ R̂`. -/
def varHatThetaHomo {Ω : Type*} {k q : ℕ}
    (Y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q)) (n : ℕ) (ω : Ω) :
    Matrix (Fin q) (Fin q) ℝ :=
  (gradTransposed r (olsEstimator Y X n ω))ᵀ * varHatHomo Y X n ω *
    gradTransposed r (olsEstimator Y X n ω)

/-- ECON Definition (7.11 asymptotic standard error).
Asymptotic standard error `s(θ̂) = √(n⁻¹ V̂_θ)` for a scalar transformation `r : ℝ^k → ℝ^1`. -/
def stdError {Ω : Type*} {k : ℕ} (hc : HCEstimator)
    (Y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin 1)) (n : ℕ) (ω : Ω) : ℝ :=
  Real.sqrt ((n : ℝ)⁻¹ * varHatTheta hc Y X r n ω 0 0)

/-- ECON Definition (7.12 t-statistic).
Studentized t-statistic `T(θ₀) = (θ̂ - θ₀) / s(θ̂)` using total division (`x / 0 = 0`). -/
def tStatistic {Ω : Type*} {k : ℕ} (hc : HCEstimator)
    (Y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin 1)) (θ₀ : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (r (olsEstimator Y X n ω) 0 - θ₀) / stdError hc Y X r n ω

/-- ECON Definition (7.13 conventional asymptotic confidence interval).
Conventional symmetric asymptotic confidence interval `[θ̂ - c s(θ̂), θ̂ + c s(θ̂)]`. -/
def asympConfInterval {Ω : Type*} {k : ℕ} (hc : HCEstimator)
    (Y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin 1)) (c : ℝ) (n : ℕ) (ω : Ω) :
    Set ℝ :=
  Set.Icc (r (olsEstimator Y X n ω) 0 - c * stdError hc Y X r n ω)
    (r (olsEstimator Y X n ω) 0 + c * stdError hc Y X r n ω)

/-- ECON Definition (7.16 Wald statistic).
Heteroskedasticity-robust Wald statistic `W(θ₀) = n (θ̂ - θ₀)' V̂_θ⁻¹ (θ̂ - θ₀)`. -/
def waldStatistic {Ω : Type*} {k q : ℕ} (hc : HCEstimator)
    (Y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q))
    (θ₀ : EuclideanSpace ℝ (Fin q)) (n : ℕ) (ω : Ω) : ℝ :=
  (n : ℝ) * ((r (olsEstimator Y X n ω) - θ₀).ofLp ⬝ᵥ
    ((varHatTheta hc Y X r n ω)⁻¹ *ᵥ (r (olsEstimator Y X n ω) - θ₀).ofLp))

/-- ECON Definition (7.17 homoskedastic Wald statistic).
Homoskedastic Wald statistic `W⁰(θ₀) = n (θ̂ - θ₀)' (V̂_θ⁰)⁻¹ (θ̂ - θ₀)`. -/
def waldStatisticHomo {Ω : Type*} {k q : ℕ}
    (Y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q))
    (θ₀ : EuclideanSpace ℝ (Fin q)) (n : ℕ) (ω : Ω) : ℝ :=
  (n : ℝ) * ((r (olsEstimator Y X n ω) - θ₀).ofLp ⬝ᵥ
    ((varHatThetaHomo Y X r n ω)⁻¹ *ᵥ (r (olsEstimator Y X n ω) - θ₀).ofLp))

/-- ECON Definition (7.18 confidence region).
Wald confidence region `{θ₀ ∈ ℝ^q | W(θ₀) ≤ c}`. -/
def waldConfRegion {Ω : Type*} {k q : ℕ} (hc : HCEstimator)
    (Y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q)) (c : ℝ) (n : ℕ) (ω : Ω) :
    Set (EuclideanSpace ℝ (Fin q)) :=
  {θ₀ | waldStatistic hc Y X r θ₀ n ω ≤ c}

/-- ECON Theorem 7.16.
Sample maximum residual-error discrepancy `max_{i < n} |ê_i - e_i|` (`0` when `n = 0`). -/
def maxResidualError {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k : ℕ}
    (Y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin k)) (n : ℕ) (ω : Ω) : ℝ :=
  ((Finset.sup (Finset.range n) fun i =>
    ‖olsResidual Y X n i ω - obsError P Y X i ω‖₊ : ℝ≥0) : ℝ)

/-! ### Assumptions 7.3 and 7.4 -/

/-- ECON Assumption 7.3.
Continuous Fréchet differentiability of `r : ℝ^k → ℝ^q` at `β` with full column rank
`(gradTransposed r β).rank = q`. -/
structure Assumption7_3 {k q : ℕ}
    (r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q))
    (β : EuclideanSpace ℝ (Fin k)) : Prop where
  differentiableAt : DifferentiableAt ℝ r β
  continuousAt_fderiv : ContinuousAt (fderiv ℝ r) β
  rank_eq : (gradTransposed r β).rank = q

/-- ECON Assumption 7.4.
Positive definiteness of the transformed asymptotic covariance matrix `V_θ = R' V_β R`. -/
structure Assumption7_4 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k q : ℕ}
    (Y₀ : Ω → ℝ) (X₀ : Ω → EuclideanSpace ℝ (Fin k))
    (r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q)) : Prop where
  posDef_Vθ : (asympVarTheta P Y₀ X₀ r).PosDef

/-- ECON Assumption 7.3.
Full column rank `R.rank = q` of a `k × q` real matrix `R` holds if and only if `R.mulVec`
is injective. -/
theorem matrix_rank_eq_iff_injective_mulVec {k q : ℕ} (R : Matrix (Fin k) (Fin q) ℝ) :
    R.rank = q ↔ Function.Injective R.mulVec := by
  have hdim : Module.finrank ℝ (LinearMap.range R.mulVecLin) +
      Module.finrank ℝ (LinearMap.ker R.mulVecLin) = q := by
    have h := LinearMap.finrank_range_add_finrank_ker R.mulVecLin
    simpa [Module.finrank_fin_fun] using h
  change Module.finrank ℝ (LinearMap.range R.mulVecLin) = q ↔ _
  have hker_iff : Module.finrank ℝ (LinearMap.ker R.mulVecLin) = 0 ↔
      Function.Injective R.mulVec := by
    rw [Submodule.finrank_eq_zero, LinearMap.ker_eq_bot]
    rfl
  constructor
  · intro hr
    exact hker_iff.mp (by omega)
  · intro hinj
    have hk0 := hker_iff.mpr hinj
    omega

/-! ### Section 7.10: Plug-In Consistency, Delta Method & Covariance Consistency -/

/-- ECON Theorem 7.8.
Consistency of Smooth Plug-In Transformations: under `Assumption7_1 P Y X`, if `r` is continuous
at the true projection coefficient `β`, then `r(β̂) →p r(β)` as `n → ∞`. -/
theorem theorem_7_8 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k q : ℕ} {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h : Assumption7_1 P Y X)
    {r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q)}
    (hr : ContinuousAt r (projCoef P (Y 0) (X 0))) :
    TendstoInMeasure P (fun n ω => r (olsEstimator Y X n ω)) atTop
      (fun _ => r (projCoef P (Y 0) (X 0))) :=
  tendstoInMeasure_comp_continuousAt_const (h := r) hr (theorem_7_1 h).2.2.2.2

private lemma asympVarBeta_posSemidef {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h : Assumption7_2 P Y X) :
    (asympVarBeta P (Y 0) (X 0)).PosSemidef := by
  -- Use Theorem 7.2's covMatrix representation of scoreCov
  set Q := popGram P (X 0)
  have hQsymm : (Q⁻¹)ᵀ = Q⁻¹ := by
    have hs : Qᵀ = Q := by ext a b; simp [Q, popGram, mul_comm]
    rw [Matrix.transpose_nonsing_inv, hs]
  have hΩ_psd : (scoreCov P (Y 0) (X 0)).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v => ?_⟩
    · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
      ext a b
      simp only [scoreCov, Matrix.transpose_apply, Matrix.of_apply]
      exact integral_congr_ae (ae_of_all P fun ω => by ring)
    · simp only [star_trivial]
      have hentry := (theorem_7_2.{_, 0} h).1
      have hsum_int : ∀ a b : Fin k,
          Integrable (fun ω => v a * (X 0 ω a * X 0 ω b * (obsError P Y X 0 ω) ^ 2 * v b)) P :=
        fun a b => ((hentry a b).mul_const (v b)).const_mul (v a)
      have heq : v ⬝ᵥ (scoreCov P (Y 0) (X 0) *ᵥ v) =
          ∫ ω, (∑ a : Fin k, v a * X 0 ω a) ^ 2 * (obsError P Y X 0 ω) ^ 2 ∂P := by
        simp only [scoreCov, dotProduct, Matrix.mulVec, Matrix.of_apply]
        change (∑ a : Fin k, v a * ∑ b : Fin k,
            (∫ ω, X 0 ω a * X 0 ω b * (obsError P Y X 0 ω) ^ 2 ∂P) * v b) = _
        have h1 : (∑ a : Fin k, v a * ∑ b : Fin k,
            (∫ ω, X 0 ω a * X 0 ω b * (obsError P Y X 0 ω) ^ 2 ∂P) * v b) =
            ∑ a : Fin k, ∑ b : Fin k,
              ∫ ω, v a * (X 0 ω a * X 0 ω b * (obsError P Y X 0 ω) ^ 2 * v b) ∂P := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [← integral_mul_const, ← integral_const_mul]
        rw [h1]
        have h2 : (∑ a : Fin k, ∑ b : Fin k,
            ∫ ω, v a * (X 0 ω a * X 0 ω b * (obsError P Y X 0 ω) ^ 2 * v b) ∂P) =
            ∫ ω, ∑ a : Fin k, ∑ b : Fin k,
              v a * (X 0 ω a * X 0 ω b * (obsError P Y X 0 ω) ^ 2 * v b) ∂P := by
          calc ∑ a : Fin k, ∑ b : Fin k,
                ∫ ω, v a * (X 0 ω a * X 0 ω b * (obsError P Y X 0 ω) ^ 2 * v b) ∂P
              = ∑ a : Fin k, ∫ ω, ∑ b : Fin k,
                  v a * (X 0 ω a * X 0 ω b * (obsError P Y X 0 ω) ^ 2 * v b) ∂P :=
                Finset.sum_congr rfl fun a _ =>
                  (integral_finsetSum Finset.univ fun b _ => hsum_int a b).symm
            _ = ∫ ω, ∑ a : Fin k, ∑ b : Fin k,
                  v a * (X 0 ω a * X 0 ω b * (obsError P Y X 0 ω) ^ 2 * v b) ∂P :=
                (integral_finsetSum Finset.univ fun a _ =>
                  integrable_finsetSum Finset.univ fun b _ => hsum_int a b).symm
        rw [h2]
        refine integral_congr_ae (ae_of_all P fun ω => ?_)
        simp only [sq, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [heq]
      exact integral_nonneg fun ω => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have h1 := hΩ_psd.mul_mul_conjTranspose_same Q⁻¹
  rwa [conjTranspose_eq_transpose_of_trivial, hQsymm] at h1

private lemma aemeasurable_olsEstimator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h : Assumption7_2 P Y X) (n : ℕ) :
    AEMeasurable (olsEstimator Y X n) P := by
  let P_lim : Measure (EuclideanSpace ℝ (Fin k)) :=
    multivariateGaussian 0 (asympVarBeta P (Y 0) (X 0))
  have hlaw : HasLaw (id : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)) P_lim P_lim :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hclt := theorem_7_3 h hlaw
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hconst : olsEstimator Y X 0 = fun _ => 0 := by
      ext ω a
      simp [olsEstimator, sampleCross]
    rw [hconst]
    exact aemeasurable_const
  · have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)).ne'
    have hscaled := hclt.forall_aemeasurable n
    have hrec : olsEstimator Y X n = fun ω =>
        (Real.sqrt (n : ℝ))⁻¹ • (Real.sqrt (n : ℝ) •
          (olsEstimator Y X n ω - projCoef P (Y 0) (X 0))) +
          projCoef P (Y 0) (X 0) := by
      ext ω a
      simp [smul_smul, inv_mul_cancel₀ hsn]
    rw [hrec]
    exact (hscaled.const_smul (Real.sqrt (n : ℝ))⁻¹).add_const (projCoef P (Y 0) (X 0))

/-- ECON Theorem 7.9.
Asymptotic Distribution of Functions of Parameters (Delta Method): under `Assumption7_2 P Y X`
and Fréchet differentiability `HasFDerivAt r Dr β` (for measurable `r : ℝ^k → ℝ^q`),
`√n (r(β̂) - r(β))` converges in distribution to `N(0, R' V_β R)` where `R = (clmToMatrix Dr)ᵀ`. -/
theorem theorem_7_9 {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {k q : ℕ} {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h : Assumption7_2 P Y X)
    {r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q)} (hr_meas : Measurable r)
    {Dr : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin q)}
    (hr_deriv : HasFDerivAt r Dr (projCoef P (Y 0) (X 0)))
    {Z : Ω' → EuclideanSpace ℝ (Fin q)}
    (hZ : HasLaw Z
      (multivariateGaussian 0
        (clmToMatrix Dr * asympVarBeta P (Y 0) (X 0) * (clmToMatrix Dr)ᵀ)) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω =>
        Real.sqrt (n : ℝ) • (r (olsEstimator Y X n ω) - r (projCoef P (Y 0) (X 0))))
      atTop Z (fun _ => P) P' := by
  let P_β : Measure (EuclideanSpace ℝ (Fin k)) :=
    multivariateGaussian 0 (asympVarBeta P (Y 0) (X 0))
  have hξ_law : HasLaw (id : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)) P_β P_β :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hconv_β := theorem_7_3 h hξ_law
  exact Hansen_PSE.Ch08.theorem_8_8_part2
    (aemeasurable_olsEstimator h) hr_meas hr_deriv (asympVarBeta_posSemidef h) hξ_law hZ hconv_β

/-- ECON Result (7.10 coefficient subvectors).
Under `Assumption7_2 P Y X` on `ℝ^{k₁ + k₂}`, the first `k₁` OLS coordinates
`β̂₁ = fun i => β̂ (Fin.castAdd k₂ i)` satisfy `√n (β̂₁ - β₁) →d N(0, V₁₁)` where `V₁₁` is the
upper-left `k₁ × k₁` submatrix of `V_β`. -/
theorem result_7_10_coefficient_subvectors {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {k₁ k₂ : ℕ} {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin (k₁ + k₂))}
    (h : Assumption7_2 P Y X)
    {Z : Ω' → EuclideanSpace ℝ (Fin k₁)}
    (hZ : HasLaw Z
      (multivariateGaussian 0
        ((asympVarBeta P (Y 0) (X 0)).submatrix (Fin.castAdd k₂) (Fin.castAdd k₂))) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω =>
        Real.sqrt (n : ℝ) •
          (WithLp.toLp 2 (fun i : Fin k₁ => olsEstimator Y X n ω (Fin.castAdd k₂ i)) -
            WithLp.toLp 2 (fun i : Fin k₁ => projCoef P (Y 0) (X 0) (Fin.castAdd k₂ i))))
      atTop Z (fun _ => P) P' := by
  let A_sel : Matrix (Fin k₁) (Fin (k₁ + k₂)) ℝ :=
    Matrix.of fun i j => if Fin.castAdd k₂ i = j then 1 else 0
  let L_sel : EuclideanSpace ℝ (Fin (k₁ + k₂)) →L[ℝ] EuclideanSpace ℝ (Fin k₁) :=
    ProbabilityTheory.matrixToEuclideanCLMRect A_sel
  have hL_apply : ∀ v : EuclideanSpace ℝ (Fin (k₁ + k₂)),
      L_sel v = WithLp.toLp 2 (fun i : Fin k₁ => v (Fin.castAdd k₂ i)) := by
    intro v
    ext i
    simp [L_sel, A_sel, ProbabilityTheory.ofLp_matrixToEuclideanCLMRect, Matrix.mulVec, dotProduct]
  have hsub_eq : clmToMatrix L_sel * asympVarBeta P (Y 0) (X 0) * (clmToMatrix L_sel)ᵀ =
      (asympVarBeta P (Y 0) (X 0)).submatrix (Fin.castAdd k₂) (Fin.castAdd k₂) := by
    rw [clmToMatrix_matrixToEuclideanCLMRect]
    ext i j
    simp [A_sel, Matrix.mul_apply]
  have hZ' : HasLaw Z
      (multivariateGaussian 0
        (clmToMatrix L_sel * asympVarBeta P (Y 0) (X 0) * (clmToMatrix L_sel)ᵀ)) P' := by
    rwa [hsub_eq]
  have hdm := theorem_7_9 h L_sel.continuous.measurable L_sel.hasFDerivAt hZ'
  refine hdm.congr (fun n => Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun _ => rfl)
  rw [hL_apply, hL_apply]

/-- ECON Theorem 7.10.
Consistency of the Plug-In Asymptotic Covariance Matrix Estimator: under `Assumption7_2 P Y X`
and `Assumption7_3 r β`, for any `hc ∈ {hc0, hc1, hc2, hc3}`, `V̂_θ = R̂' V̂_β R̂ →p R' V_β R = V_θ`. -/
theorem theorem_7_10 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k q : ℕ} {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h : Assumption7_2 P Y X)
    {r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q)}
    (hr : Assumption7_3 r (projCoef P (Y 0) (X 0)))
    (hc : HCEstimator) :
    TendstoInMeasure P (varHatTheta hc Y X r) atTop
      (fun _ => asympVarTheta P (Y 0) (X 0) r) := by
  set β := projCoef P (Y 0) (X 0)
  have hβ_inm := (theorem_7_1 h.toAssumption7_1).2.2.2.2
  have hR_inm : TendstoInMeasure P (fun n ω => gradTransposed r (olsEstimator Y X n ω)) atTop
      (fun _ => gradTransposed r β) := by
    rw [tendstoInMeasure_matrix_iff_entry]
    intro a j
    have hcont : ContinuousAt (fun b => clmToMatrix (fderiv ℝ r b) j a) β :=
      (continuous_clmToMatrix_apply j a).continuousAt.comp hr.continuousAt_fderiv
    exact tendstoInMeasure_comp_continuousAt_const
      (h := fun b => clmToMatrix (fderiv ℝ r b) j a) hcont hβ_inm
  have hV_inm := tendstoInMeasure_varHatHC h hc
  let congMap : Matrix (Fin k) (Fin q) ℝ × Matrix (Fin k) (Fin k) ℝ → Matrix (Fin q) (Fin q) ℝ :=
    fun p => p.1ᵀ * p.2 * p.1
  have hcong_cont : Continuous congMap := by
    let PType := Matrix (Fin k) (Fin q) ℝ × Matrix (Fin k) (Fin k) ℝ
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [congMap, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    refine continuous_finsetSum Finset.univ fun a _ =>
      continuous_finsetSum Finset.univ fun b _ => ?_
    have h1 : Continuous (fun p : PType => p.1 b i) :=
      (continuous_apply i).comp ((continuous_apply b).comp continuous_fst)
    have h2 : Continuous (fun p : PType => p.2 b a) :=
      (continuous_apply a).comp ((continuous_apply b).comp continuous_snd)
    have h3 : Continuous (fun p : PType => p.1 a j) :=
      (continuous_apply j).comp ((continuous_apply a).comp continuous_fst)
    exact (h1.mul h2).mul h3
  have hm := tendstoInMeasure_comp_continuousAt_const (h := congMap) hcong_cont.continuousAt
    (tendstoInMeasure_prodMk_const hR_inm hV_inm)
  exact hm.congr (fun _ => Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)

/-- ECON Theorem 7.10.
Plug-in covariance consistency without the rank and differentiability parts of
`Assumption7_3`: under `Assumption7_2 P Y X` and continuity of `fderiv ℝ r` at `β` alone, for any
`hc ∈ {HC0..HC3}`, `V̂_θ = R̂' V̂_β R̂ →p R' V_β R = V_θ` (rank `q` is needed only when `V_θ`
is inverted). -/
theorem theorem_7_10_of_continuousAt_fderiv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {k q : ℕ} {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h : Assumption7_2 P Y X)
    {r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q)}
    (hr : ContinuousAt (fderiv ℝ r) (projCoef P (Y 0) (X 0)))
    (hc : HCEstimator) :
    TendstoInMeasure P (varHatTheta hc Y X r) atTop
      (fun _ => asympVarTheta P (Y 0) (X 0) r) := by
  set β := projCoef P (Y 0) (X 0)
  have hβ_inm := (theorem_7_1 h.toAssumption7_1).2.2.2.2
  have hR_inm : TendstoInMeasure P (fun n ω => gradTransposed r (olsEstimator Y X n ω)) atTop
      (fun _ => gradTransposed r β) := by
    rw [tendstoInMeasure_matrix_iff_entry]
    intro a j
    have hcont : ContinuousAt (fun b => clmToMatrix (fderiv ℝ r b) j a) β :=
      (continuous_clmToMatrix_apply j a).continuousAt.comp hr
    exact tendstoInMeasure_comp_continuousAt_const
      (h := fun b => clmToMatrix (fderiv ℝ r b) j a) hcont hβ_inm
  have hV_inm := tendstoInMeasure_varHatHC h hc
  let congMap : Matrix (Fin k) (Fin q) ℝ × Matrix (Fin k) (Fin k) ℝ → Matrix (Fin q) (Fin q) ℝ :=
    fun p => p.1ᵀ * p.2 * p.1
  have hcong_cont : Continuous congMap := by
    let PType := Matrix (Fin k) (Fin q) ℝ × Matrix (Fin k) (Fin k) ℝ
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [congMap, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    refine continuous_finsetSum Finset.univ fun a _ =>
      continuous_finsetSum Finset.univ fun b _ => ?_
    have h1 : Continuous (fun p : PType => p.1 b i) :=
      (continuous_apply i).comp ((continuous_apply b).comp continuous_fst)
    have h2 : Continuous (fun p : PType => p.2 b a) :=
      (continuous_apply a).comp ((continuous_apply b).comp continuous_snd)
    have h3 : Continuous (fun p : PType => p.1 a j) :=
      (continuous_apply j).comp ((continuous_apply a).comp continuous_fst)
    exact (h1.mul h2).mul h3
  have hm := tendstoInMeasure_comp_continuousAt_const (h := congMap) hcong_cont.continuousAt
    (tendstoInMeasure_prodMk_const hR_inm hV_inm)
  exact hm.congr (fun _ => Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)

/-- ECON Theorem 7.10.
Homoskedastic plug-in covariance consistency (the form in the remark to Theorem 7.10): under
`Assumption7_1 P Y X` and continuity of `fderiv ℝ r` at `β`,
`V̂_θ⁰ = R̂' V̂_β⁰ R̂ = R̂' Q̂_{XX}⁻¹ R̂ s² →p R' V_β⁰ R = σ² R' Q_{XX}⁻¹ R`. -/
theorem theorem_7_10_homo {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {k q : ℕ} {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h : Assumption7_1 P Y X)
    {r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q)}
    (hr : ContinuousAt (fderiv ℝ r) (projCoef P (Y 0) (X 0))) :
    TendstoInMeasure P (varHatThetaHomo Y X r) atTop
      (fun _ => (gradTransposed r (projCoef P (Y 0) (X 0)))ᵀ * asympVarBetaHomo P (Y 0) (X 0) *
        gradTransposed r (projCoef P (Y 0) (X 0))) := by
  set β := projCoef P (Y 0) (X 0)
  have hβ_inm := (theorem_7_1 h).2.2.2.2
  have hR_inm : TendstoInMeasure P (fun n ω => gradTransposed r (olsEstimator Y X n ω)) atTop
      (fun _ => gradTransposed r β) := by
    rw [tendstoInMeasure_matrix_iff_entry]
    intro a j
    have hcont : ContinuousAt (fun b => clmToMatrix (fderiv ℝ r b) j a) β :=
      (continuous_clmToMatrix_apply j a).continuousAt.comp hr
    exact tendstoInMeasure_comp_continuousAt_const
      (h := fun b => clmToMatrix (fderiv ℝ r b) j a) hcont hβ_inm
  have hV_inm := theorem_7_5 h
  let congMap : Matrix (Fin k) (Fin q) ℝ × Matrix (Fin k) (Fin k) ℝ → Matrix (Fin q) (Fin q) ℝ :=
    fun p => p.1ᵀ * p.2 * p.1
  have hcong_cont : Continuous congMap := by
    let PType := Matrix (Fin k) (Fin q) ℝ × Matrix (Fin k) (Fin k) ℝ
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [congMap, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    refine continuous_finsetSum Finset.univ fun a _ =>
      continuous_finsetSum Finset.univ fun b _ => ?_
    have h1 : Continuous (fun p : PType => p.1 b i) :=
      (continuous_apply i).comp ((continuous_apply b).comp continuous_fst)
    have h2 : Continuous (fun p : PType => p.2 b a) :=
      (continuous_apply a).comp ((continuous_apply b).comp continuous_snd)
    have h3 : Continuous (fun p : PType => p.1 a j) :=
      (continuous_apply j).comp ((continuous_apply a).comp continuous_fst)
    exact (h1.mul h2).mul h3
  have hm := tendstoInMeasure_comp_continuousAt_const (h := congMap) hcong_cont.continuousAt
    (tendstoInMeasure_prodMk_const hR_inm hV_inm)
  exact hm.congr (fun _ => Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)

/-! ### Sections 7.12-7.14: t-Statistics, Normal Intervals & Regression Intervals -/

private lemma posDef_fin_one_iff (M : Matrix (Fin 1) (Fin 1) ℝ) :
    M.PosDef ↔ 0 < M 0 0 := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · intro h
    have hv : (fun _ : Fin 1 => (1 : ℝ)) ≠ 0 := fun hc => one_ne_zero (congrFun hc 0)
    have hp := h.2 hv
    simpa [dotProduct, Matrix.mulVec] using hp
  · intro hpos
    refine ⟨?_, fun v hv => ?_⟩
    · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
      ext i j; fin_cases i; fin_cases j; rfl
    · have hv0 : v 0 ≠ 0 := fun h0 => hv (funext fun i => by fin_cases i; exact h0)
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_one]
      have hsq : 0 < v 0 * v 0 := mul_self_pos.mpr hv0
      nlinarith

/-- ECON Assumption 7.4.
Sufficient condition for `Assumption7_4`: if `Assumption7_2 P Y X`, `Assumption7_3 r β`, and
`(scoreCov P (Y 0) (X 0)).PosDef`, then `Assumption7_4 P (Y 0) (X 0) r` holds. -/
theorem assumption7_4_of_posDef_scoreCov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k q : ℕ} {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h2 : Assumption7_2 P Y X)
    {r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q)}
    (h3 : Assumption7_3 r (projCoef P (Y 0) (X 0)))
    (hΩ : (scoreCov P (Y 0) (X 0)).PosDef) :
    Assumption7_4 P (Y 0) (X 0) r := by
  set Q := popGram P (X 0)
  have hQsymm : (Q⁻¹)ᵀ = Q⁻¹ := by
    have hs : Qᵀ = Q := by ext a b; simp [Q, popGram, mul_comm]
    rw [Matrix.transpose_nonsing_inv, hs]
  have hVβ_pd : (asympVarBeta P (Y 0) (X 0)).PosDef := by
    have hinjQ : Function.Injective (Q⁻¹).mulVec :=
      Matrix.mulVec_injective_of_isUnit h2.posDef_Q.inv.isUnit
    have hc := hΩ.conjTranspose_mul_mul_same hinjQ
    rwa [conjTranspose_eq_transpose_of_trivial, hQsymm] at hc
  have hinjR : Function.Injective (gradTransposed r (projCoef P (Y 0) (X 0))).mulVec :=
    (matrix_rank_eq_iff_injective_mulVec _).mp h3.rank_eq
  have hc := hVβ_pd.conjTranspose_mul_mul_same hinjR
  rw [conjTranspose_eq_transpose_of_trivial] at hc
  exact ⟨hc⟩

/-- ECON Result (7.12 distribution of the absolute standard normal).
For `Z ~ N(0, 1)` (`HasLaw Z (gaussianReal 0 1) P`) and `u ≥ 0`,
`P.real {ω | |Z ω| ≤ u} = 2 * cdf (gaussianReal 0 1) u - 1`. -/
theorem result_7_12_distribution_absolute_standard_normal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) P) {u : ℝ} (hu : 0 ≤ u) :
    P.real {ω | |Z ω| ≤ u} = 2 * ProbabilityTheory.cdf (gaussianReal 0 1) u - 1 := by
  set γ : Measure ℝ := gaussianReal 0 1
  have : NullSingletonClass γ := ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero
  have hmap : P.real {ω | |Z ω| ≤ u} = γ.real (Icc (-u) u) := by
    have hset : {ω | |Z ω| ≤ u} = Z ⁻¹' Icc (-u) u := by
      ext ω; simp [abs_le]
    rw [hset, measureReal_def, ← Measure.map_apply_of_aemeasurable hZ.aemeasurable measurableSet_Icc,
      hZ.map_eq, ← measureReal_def]
  rw [hmap]
  -- Partition Iic u = Iio (-u) ∪ Icc (-u) u
  have hunion : Iio (-u) ∪ Icc (-u) u = Iic u := by
    ext x
    simp only [mem_union, mem_Iio, mem_Icc, mem_Iic]
    constructor
    · rintro (h | ⟨_, h2⟩)
      · linarith
      · exact h2
    · intro h
      by_cases hx : x < -u
      · exact Or.inl hx
      · exact Or.inr ⟨not_lt.mp hx, h⟩
  have hdisj : Disjoint (Iio (-u)) (Icc (-u) u) :=
    disjoint_left.mpr fun x hx1 hx2 => (not_le_of_gt (mem_Iio.mp hx1)) hx2.1
  have hadd : γ.real (Iio (-u)) + γ.real (Icc (-u) u) = γ.real (Iic u) := by
    rw [← measureReal_union hdisj measurableSet_Icc, hunion]
  -- γ.real (Iio (-u)) = 1 - cdf γ u via symmetry γ.map neg = γ and NullSingletonClass γ
  have hsym : γ.map (fun x : ℝ => -x) = γ := by
    simpa [γ] using ProbabilityTheory.gaussianReal_map_neg (μ := 0) (v := 1)
  have hneg_tail : γ.real (Iio (-u)) = γ.real (Ioi u) := by
    have hm : γ (Iio (-u)) = γ (Ioi u) := by
      conv_lhs => rw [← hsym]
      rw [Measure.map_apply measurable_neg measurableSet_Iio]
      congr 1; ext x; simp
    simp [measureReal_def, hm]
  have hcompl : γ.real (Ioi u) = 1 - γ.real (Iic u) := by
    rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
  have hcdf : ProbabilityTheory.cdf γ u = γ.real (Iic u) :=
    ProbabilityTheory.cdf_eq_real γ u
  linarith

private lemma aemeasurable_matrix_inv_entry {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} {M : Ω → Matrix (Fin k) (Fin k) ℝ}
    (hM : ∀ r s : Fin k, AEMeasurable (fun ω => M ω r s) P) (r s : Fin k) :
    AEMeasurable (fun ω => (M ω)⁻¹ r s) P := by
  let vecToMat : EuclideanSpace ℝ (Fin k × Fin k) → Matrix (Fin k) (Fin k) ℝ :=
    fun v => Matrix.of fun a b => v (a, b)
  have hvm_cont : Continuous vecToMat :=
    continuous_pi fun a => continuous_pi fun b => PiLp.continuous_apply 2 _ (a, b)
  have hinv_meas : Measurable (fun v : EuclideanSpace ℝ (Fin k × Fin k) => (vecToMat v)⁻¹ r s) := by
    have heq : (fun v : EuclideanSpace ℝ (Fin k × Fin k) => (vecToMat v)⁻¹ r s) =
        fun v => ((vecToMat v).det)⁻¹ * (vecToMat v).adjugate r s := by
      ext v; simp [Matrix.inv_def, Ring.inverse_eq_inv]
    rw [heq]
    exact hvm_cont.matrix_det.measurable.inv.mul
      (((continuous_apply s).comp ((continuous_apply r).comp hvm_cont.matrix_adjugate)).measurable)
  let M_vec : Ω → EuclideanSpace ℝ (Fin k × Fin k) :=
    fun ω => WithLp.toLp 2 fun p => M ω p.1 p.2
  have hM_vec_aem : AEMeasurable M_vec P :=
    (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable
      (AEMeasurable.of_eval fun p => hM p.1 p.2)
  have hcomp_eq : (fun ω => (M ω)⁻¹ r s) =
      (fun v => (vecToMat v)⁻¹ r s) ∘ M_vec := by
    ext ω
    dsimp only [Function.comp_apply]
    have hvm : vecToMat (M_vec ω) = M ω := by ext a b; rfl
    rw [hvm]
  rw [hcomp_eq]
  exact hinv_meas.comp_aemeasurable hM_vec_aem

private lemma aemeasurable_varHatHC_entry {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h : Assumption7_2 P Y X) (hc : HCEstimator) (n : ℕ) (a b : Fin k) :
    AEMeasurable (fun ω => varHatHC hc Y X n ω a b) P := by
  have hY_aem : ∀ i, AEMeasurable (Y i) P :=
    fun i => ((h.ident i).comp measurable_fst).aemeasurable_fst
  have hX_aem : ∀ i, AEMeasurable (X i) P :=
    fun i => ((h.ident i).comp measurable_snd).aemeasurable_fst
  have hols_aem := aemeasurable_olsEstimator h n
  have hres_aem : ∀ i, AEMeasurable (olsResidual Y X n i) P := fun i =>
    (hY_aem i).sub <| Finset.aemeasurable_fun_sum Finset.univ fun c _ =>
      ((PiLp.continuous_apply 2 _ c).measurable.comp_aemeasurable hols_aem).mul
        ((PiLp.continuous_apply 2 _ c).measurable.comp_aemeasurable (hX_aem i))
  have hGsum_entry_aem : ∀ r s : Fin k, AEMeasurable
      (fun ω => (∑ j ∈ Finset.range n, Matrix.of fun u v => X j ω u * X j ω v) r s) P := by
    intro r s
    simp only [Matrix.sum_apply, Matrix.of_apply]
    exact Finset.aemeasurable_fun_sum (Finset.range n) fun j _ =>
      ((PiLp.continuous_apply 2 _ r).measurable.comp_aemeasurable (hX_aem j)).mul
        ((PiLp.continuous_apply 2 _ s).measurable.comp_aemeasurable (hX_aem j))
  have hQhat_entry_aem : ∀ r s : Fin k, AEMeasurable (fun ω => sampleGram X n ω r s) P :=
    fun r s => (hGsum_entry_aem r s).const_mul (n : ℝ)⁻¹
  have hQinv_aem : ∀ r s : Fin k, AEMeasurable (fun ω => (sampleGram X n ω)⁻¹ r s) P :=
    fun r s => aemeasurable_matrix_inv_entry hQhat_entry_aem r s
  have hlev_aem : ∀ i, AEMeasurable (leverage X n i) P := by
    intro i
    change AEMeasurable
      (fun ω => ∑ r : Fin k, X i ω r *
        ∑ s : Fin k, (∑ j ∈ Finset.range n, Matrix.of fun u v => X j ω u * X j ω v)⁻¹ r s *
          X i ω s) P
    refine Finset.aemeasurable_fun_sum Finset.univ fun r _ => ?_
    refine ((PiLp.continuous_apply 2 _ r).measurable.comp_aemeasurable (hX_aem i)).mul ?_
    refine Finset.aemeasurable_fun_sum Finset.univ fun s _ => ?_
    exact (aemeasurable_matrix_inv_entry hGsum_entry_aem r s).mul
      ((PiLp.continuous_apply 2 _ s).measurable.comp_aemeasurable (hX_aem i))
  have hsand_aem : ∀ M : Ω → Matrix (Fin k) (Fin k) ℝ,
      (∀ r s, AEMeasurable (fun ω => M ω r s) P) →
      AEMeasurable (fun ω => ((sampleGram X n ω)⁻¹ * M ω * (sampleGram X n ω)⁻¹) a b) P := by
    intro M hM
    simp only [Matrix.mul_apply]
    exact Finset.aemeasurable_fun_sum Finset.univ fun s _ =>
      (Finset.aemeasurable_fun_sum Finset.univ fun r _ =>
        (hQinv_aem a r).mul (hM r s)).mul (hQinv_aem s b)
  have homegaHat_aem : ∀ r s, AEMeasurable (fun ω => omegaHat Y X n ω r s) P := by
    intro r s
    simp only [omegaHat, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul]
    exact (Finset.aemeasurable_fun_sum (Finset.range n) fun i _ =>
      ((hres_aem i).pow_const 2).mul
        (((PiLp.continuous_apply 2 _ r).measurable.comp_aemeasurable (hX_aem i)).mul
          ((PiLp.continuous_apply 2 _ s).measurable.comp_aemeasurable (hX_aem i)))).const_mul _
  have homegaBar_aem : ∀ r s, AEMeasurable (fun ω => omegaBar Y X n ω r s) P := by
    intro r s
    simp only [omegaBar, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul]
    exact (Finset.aemeasurable_fun_sum (Finset.range n) fun i _ =>
      (((aemeasurable_const.sub (hlev_aem i)).inv).mul ((hres_aem i).pow_const 2)).mul
        (((PiLp.continuous_apply 2 _ r).measurable.comp_aemeasurable (hX_aem i)).mul
          ((PiLp.continuous_apply 2 _ s).measurable.comp_aemeasurable (hX_aem i)))).const_mul _
  have homegaTilde_aem : ∀ r s, AEMeasurable (fun ω => omegaTilde Y X n ω r s) P := by
    intro r s
    simp only [omegaTilde, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul]
    exact (Finset.aemeasurable_fun_sum (Finset.range n) fun i _ =>
      ((((aemeasurable_const.sub (hlev_aem i)).pow_const 2).inv).mul ((hres_aem i).pow_const 2)).mul
        (((PiLp.continuous_apply 2 _ r).measurable.comp_aemeasurable (hX_aem i)).mul
          ((PiLp.continuous_apply 2 _ s).measurable.comp_aemeasurable (hX_aem i)))).const_mul _
  cases hc with
  | hc0 => exact hsand_aem _ homegaHat_aem
  | hc1 => exact (hsand_aem _ homegaHat_aem).const_mul _
  | hc2 => exact hsand_aem _ homegaBar_aem
  | hc3 => exact hsand_aem _ homegaTilde_aem

private lemma aemeasurable_varHatTheta_entry {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k q : ℕ} {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h : Assumption7_2 P Y X) (hc : HCEstimator)
    (r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q)) (n : ℕ) (i j : Fin q) :
    AEMeasurable (fun ω => varHatTheta hc Y X r n ω i j) P := by
  have hols_aem := aemeasurable_olsEstimator h n
  have hR_aem : ∀ (a : Fin k) (c : Fin q),
      AEMeasurable (fun ω => gradTransposed r (olsEstimator Y X n ω) a c) P := fun a c =>
    (measurable_clmToMatrix_fderiv_apply r c a).comp_aemeasurable hols_aem
  simp only [varHatTheta, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.aemeasurable_fun_sum Finset.univ fun b _ =>
    (Finset.aemeasurable_fun_sum Finset.univ fun a _ =>
      (hR_aem a i).mul (aemeasurable_varHatHC_entry h hc n a b)).mul (hR_aem b j)

/-- ECON Theorem 7.11.
Asymptotic Standard Normality of the t-Statistic: under `Assumption7_2 P Y X`, measurable `r`,
`Assumption7_3 r β`, and `Assumption7_4 P (Y 0) (X 0) r` (`q = 1`), for any `hc ∈ {HC0..HC3}` and
`Z ~ N(0, 1)`, `T(θ) →d Z` and `|T(θ)| →d |Z|` where `θ = r(β) 0`. -/
theorem theorem_7_11 {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {k : ℕ} {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h2 : Assumption7_2 P Y X)
    {r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin 1)} (hr_meas : Measurable r)
    (h3 : Assumption7_3 r (projCoef P (Y 0) (X 0)))
    (h4 : Assumption7_4 P (Y 0) (X 0) r)
    (hc : HCEstimator)
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    let θ := r (projCoef P (Y 0) (X 0)) 0
    TendstoInDistribution (tStatistic hc Y X r θ) atTop Z (fun _ => P) P' ∧
      TendstoInDistribution (fun n ω => |tStatistic hc Y X r θ n ω|) atTop
        (fun ω' => |Z ω'|) (fun _ => P) P' := by
  dsimp only
  set β := projCoef P (Y 0) (X 0)
  set θ := r β 0
  set Vθ_mat := asympVarTheta P (Y 0) (X 0) r
  set Vθ : ℝ := Vθ_mat 0 0
  have hVθ_pos : 0 < Vθ := (posDef_fin_one_iff Vθ_mat).mp h4.posDef_Vθ
  have hsVθ_pos : 0 < Real.sqrt Vθ := Real.sqrt_pos.mpr hVθ_pos
  -- Numerator √n * (θ̂ - θ) →d N(0, Vθ)
  let P_mv : Measure (EuclideanSpace ℝ (Fin 1)) := multivariateGaussian 0 Vθ_mat
  have hY_law : HasLaw (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) P_mv P_mv :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hVθ_eq : clmToMatrix (fderiv ℝ r β) * asympVarBeta P (Y 0) (X 0) *
      (clmToMatrix (fderiv ℝ r β))ᵀ = Vθ_mat := by
    simp [Vθ_mat, asympVarTheta, gradTransposed, β]
  have hY_law' : HasLaw (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (multivariateGaussian 0
        (clmToMatrix (fderiv ℝ r β) * asympVarBeta P (Y 0) (X 0) *
          (clmToMatrix (fderiv ℝ r β))ᵀ)) P_mv := by
    rwa [hVθ_eq]
  have hvec := theorem_7_9 h2 hr_meas h3.differentiableAt.hasFDerivAt hY_law'
  have hnum : TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt (n : ℝ) * (r (olsEstimator Y X n ω) 0 - θ))
      atTop (fun y : EuclideanSpace ℝ (Fin 1) => y 0) (fun _ => P) P_mv :=
    hvec.continuous_comp (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0)
  have hy0_law : HasLaw (fun y : EuclideanSpace ℝ (Fin 1) => y 0)
      (gaussianReal 0 Vθ.toNNReal) P_mv := by
    have hmp := measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin 1)))
      h4.posDef_Vθ.posSemidef (i := (0 : Fin 1))
    exact ⟨hmp.measurable.aemeasurable, by simpa using hmp.map_eq⟩
  -- Denominator √(varHatTheta 0 0) →p √Vθ > 0
  have hVhat_inm : TendstoInMeasure P (fun n ω => varHatTheta hc Y X r n ω 0 0) atTop
      (fun _ => Vθ) :=
    (tendstoInMeasure_matrix_iff_entry.mp (theorem_7_10 h2 h3 hc)) 0 0
  have hsqrt_inm : TendstoInMeasure P (fun n ω => Real.sqrt (varHatTheta hc Y X r n ω 0 0)) atTop
      (fun _ => Real.sqrt Vθ) :=
    tendstoInMeasure_comp_continuousAt_const (h := Real.sqrt)
      Real.continuous_sqrt.continuousAt hVhat_inm
  have hsqrt_aem : ∀ n, AEMeasurable (fun ω => Real.sqrt (varHatTheta hc Y X r n ω 0 0)) P :=
    fun n => (aemeasurable_varHatTheta_entry h2 hc r n 0 0).sqrt
  have hquot := Hansen_PSE.Ch08.theorem_8_7_part3 hnum hsqrt_inm hsqrt_aem hsVθ_pos.ne'
  -- For n ≥ 1, (θ̂ - θ) / √(n⁻¹ V̂_θ) = √n (θ̂ - θ) / √V̂_θ identically!
  have hT_eq : ∀ᶠ n : ℕ in atTop,
      tStatistic hc Y X r θ n =
        fun ω => (Real.sqrt (n : ℝ) * (r (olsEstimator Y X n ω) 0 - θ)) /
          Real.sqrt (varHatTheta hc Y X r n ω 0 0) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    ext ω
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    dsimp [tStatistic, stdError]
    rw [Real.sqrt_mul (inv_nonneg.mpr hn_pos.le), Real.sqrt_inv]
    by_cases h0 : Real.sqrt (varHatTheta hc Y X r n ω 0 0) = 0
    · simp [h0]
    · field_simp [hsn_pos.ne', h0]
  have hT_aem : ∀ n, AEMeasurable (tStatistic hc Y X r θ n) P := by
    intro n
    exact (((PiLp.continuous_apply 2 _ 0).measurable.comp
      hr_meas).comp_aemeasurable (aemeasurable_olsEstimator h2 n) |>.sub_const θ).div
      (((aemeasurable_varHatTheta_entry h2 hc r n 0 0).const_mul _).sqrt)
  -- Identify limit law y 0 / √Vθ ~ N(0, 1)
  have hstd_law : P_mv.map (fun y : EuclideanSpace ℝ (Fin 1) => y 0 / Real.sqrt Vθ) =
      P'.map Z := by
    have hg_div := gaussianReal_div_const hy0_law (Real.sqrt Vθ)
    have hm0 : (0 : ℝ) / Real.sqrt Vθ = 0 := zero_div _
    have hv1 : Vθ.toNNReal / NNReal.mk (Real.sqrt Vθ ^ 2) (sq_nonneg _) = 1 := by
      apply NNReal.eq
      simp only [NNReal.coe_div, Real.coe_toNNReal _ hVθ_pos.le, NNReal.coe_mk, NNReal.coe_one,
        Real.sq_sqrt hVθ_pos.le, div_self hVθ_pos.ne']
    rw [hm0, hv1] at hg_div
    exact hg_div.map_eq.trans hZ.map_eq.symm
  have : IsProbabilityMeasure
      (P_mv.map (fun y : EuclideanSpace ℝ (Fin 1) => y 0 / Real.sqrt Vθ)) :=
    isProbabilityMeasure_map_of_aemeasurable hquot.aemeasurable_limit
  have : IsProbabilityMeasure (P'.map Z) :=
    isProbabilityMeasure_map_of_aemeasurable hZ.aemeasurable
  have ht_lim : TendstoInDistribution (tStatistic hc Y X r θ) atTop Z (fun _ => P) P' := by
    refine ⟨hT_aem, hZ.aemeasurable, ?_⟩
    have hpt : (⟨P_mv.map (fun y : EuclideanSpace ℝ (Fin 1) => y 0 / Real.sqrt Vθ),
        inferInstance⟩ : ProbabilityMeasure ℝ) = ⟨P'.map Z, inferInstance⟩ := Subtype.ext hstd_law
    rw [← hpt]
    refine hquot.tendsto.congr' ?_
    filter_upwards [hT_eq] with n hn
    ext B
    simp [hn]
  exact ⟨ht_lim, ht_lim.continuous_comp continuous_abs⟩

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

/-- ECON Theorem 7.12.
Asymptotic Coverage of the Normal-Quantile Confidence Interval: under `Assumption7_2 P Y X`,
measurable `r`, `Assumption7_3 r β`, and `Assumption7_4 P (Y 0) (X 0) r` (`q = 1`), if `c ≥ 0`
satisfies `cdf (gaussianReal 0 1) c = 1 - α / 2`, then for any `hc ∈ {HC0..HC3}`,
`P.real {ω | θ ∈ [θ̂ ± c s(θ̂)]} → 1 - α`. -/
theorem theorem_7_12 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℕ} {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h2 : Assumption7_2 P Y X)
    {r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin 1)} (hr_meas : Measurable r)
    (h3 : Assumption7_3 r (projCoef P (Y 0) (X 0)))
    (h4 : Assumption7_4 P (Y 0) (X 0) r)
    (hc_est : HCEstimator)
    {α c : ℝ} (hc_nonneg : 0 ≤ c)
    (hc_cdf : ProbabilityTheory.cdf (gaussianReal 0 1) c = 1 - α / 2) :
    let θ := r (projCoef P (Y 0) (X 0)) 0
    Tendsto (fun n => P.real {ω | θ ∈ asympConfInterval hc_est Y X r c n ω})
      atTop (𝓝 (1 - α)) := by
  dsimp only
  set β := projCoef P (Y 0) (X 0)
  set θ := r β 0
  set γ : Measure ℝ := gaussianReal 0 1
  have : NullSingletonClass γ := ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero
  have hZ_law : HasLaw (id : ℝ → ℝ) γ γ := ⟨aemeasurable_id, Measure.map_id⟩
  have habs_clt := (theorem_7_11 h2 hr_meas h3 h4 hc_est hZ_law).2
  -- Show (γ.map abs) {c} = 0
  have hnull_c : (γ.map (fun x : ℝ => |x|)) {c} = 0 := by
    rw [Measure.map_apply continuous_abs.measurable (measurableSet_singleton c)]
    refine measure_mono_null (t := {c} ∪ {-c}) (fun x hx => ?_)
      (measure_union_null (measure_singleton (μ := γ) c) (measure_singleton (μ := γ) (-c)))
    rcases eq_or_eq_neg_of_abs_eq hx with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hT_lim := tendsto_probReal_Iic_of_tendstoInDistribution habs_clt hnull_c
  dsimp only [id] at hT_lim
  have hlim_val : (γ.map (fun x : ℝ => |x|)).real (Iic c) = 1 - α := by
    have hm : (γ.map (fun x : ℝ => |x|)).real (Iic c) = γ.real {x : ℝ | |x| ≤ c} := by
      rw [measureReal_def, Measure.map_apply continuous_abs.measurable measurableSet_Iic,
        ← measureReal_def]
      rfl
    have hdist := result_7_12_distribution_absolute_standard_normal hZ_law hc_nonneg
    dsimp only [id] at hdist
    rw [hm, hdist, hc_cdf]
    ring
  rw [hlim_val] at hT_lim
  -- Compare {θ ∈ asympConfInterval} with {|T(θ)| ≤ c} outside {s(θ̂) ≤ 0}
  set Vθ := asympVarTheta P (Y 0) (X 0) r 0 0
  have hVθ_pos : 0 < Vθ := (posDef_fin_one_iff _).mp h4.posDef_Vθ
  have hVhat_inm : TendstoInMeasure P (fun n ω => varHatTheta hc_est Y X r n ω 0 0) atTop
      (fun _ => Vθ) :=
    (tendstoInMeasure_matrix_iff_entry.mp (theorem_7_10 h2 h3 hc_est)) 0 0
  have hbad_enn : Tendsto (fun n : ℕ => P {ω | ¬ 0 < stdError hc_est Y X r n ω}) atTop (𝓝 0) := by
    have hv_bad := (tendstoInMeasure_iff_norm.mp hVhat_inm) (Vθ / 2) (half_pos hVθ_pos)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hv_bad
      (fun _ => zero_le) ?_
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | _
    · refine measure_mono fun ω _ => ?_
      have h0 : varHatTheta hc_est Y X r 0 ω 0 0 = 0 := by
        cases hc_est <;>
          simp [varHatTheta, varHatHC, varHatHC0, varHatHC1, varHatHC2, varHatHC3,
            omegaHat, omegaBar, omegaTilde]
      change Vθ / 2 ≤ ‖varHatTheta hc_est Y X r 0 ω 0 0 - Vθ‖
      rw [h0, zero_sub, norm_neg, Real.norm_eq_abs, abs_of_pos hVθ_pos]
      linarith
    · refine measure_mono fun ω hω => ?_
      by_contra hlt
      have hclose : |varHatTheta hc_est Y X r n ω 0 0 - Vθ| < Vθ / 2 := by
        simpa [Real.norm_eq_abs] using not_le.mp hlt
      have hv_pos : 0 < varHatTheta hc_est Y X r n ω 0 0 := by linarith [(abs_lt.mp hclose).1]
      have hn_pos : 0 < (n : ℝ) := by positivity
      have hs_pos : 0 < stdError hc_est Y X r n ω :=
        Real.sqrt_pos.mpr (mul_pos (inv_pos.mpr hn_pos) hv_pos)
      exact hω hs_pos
  have hbad_real : Tendsto (fun n : ℕ => P.real {ω | ¬ 0 < stdError hc_est Y X r n ω})
      atTop (𝓝 0) :=
    ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hbad_enn).congr fun _ => rfl
  have hdiff_zero : Tendsto (fun n : ℕ =>
      P.real {ω | θ ∈ asympConfInterval hc_est Y X r c n ω} -
        P.real {ω | |tStatistic hc_est Y X r θ n ω| ≤ c}) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) hbad_real
    set A : Set Ω := {ω | θ ∈ asympConfInterval hc_est Y X r c n ω}
    set B : Set Ω := {ω | |tStatistic hc_est Y X r θ n ω| ≤ c}
    set Gc : Set Ω := {ω | ¬ 0 < stdError hc_est Y X r n ω}
    have hAB : A ⊆ B ∪ Gc := by
      intro ω hω
      by_cases hs : 0 < stdError hc_est Y X r n ω
      · left
        simp only [A, asympConfInterval, mem_Icc, Set.mem_ofPred_eq] at hω
        simp only [B, tStatistic, Set.mem_ofPred_eq, abs_div, abs_of_pos hs, div_le_iff₀ hs]
        rw [abs_le]
        exact ⟨by linarith, by linarith⟩
      · exact Or.inr hs
    have hBA : B ⊆ A ∪ Gc := by
      intro ω hω
      by_cases hs : 0 < stdError hc_est Y X r n ω
      · left
        simp only [B, tStatistic, Set.mem_ofPred_eq, abs_div, abs_of_pos hs, div_le_iff₀ hs,
          abs_le] at hω
        simp only [A, asympConfInterval, mem_Icc, Set.mem_ofPred_eq]
        exact ⟨by linarith, by linarith⟩
      · exact Or.inr hs
    have hle1 : P.real A ≤ P.real B + P.real Gc :=
      (measureReal_mono hAB).trans (measureReal_union_le B Gc)
    have hle2 : P.real B ≤ P.real A + P.real Gc :=
      (measureReal_mono hBA).trans (measureReal_union_le A Gc)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith, by linarith⟩
  have hsum := hT_lim.add hdiff_zero
  rw [add_zero] at hsum
  exact hsum.congr fun n => by ring

/-- ECON Result (7.14 pointwise regression interval).
Under `Assumption7_2 P Y X`, for any fixed regressor evaluation point `x : ℝ^k` with
`0 < x' V_β x` and `c ≥ 0` satisfying `cdf (gaussianReal 0 1) c = 1 - α / 2`, the pointwise
regression interval `[⟪x, β̂⟫ ± c √(n⁻¹ x' V̂_β x)]` has limiting coverage `1 - α`. -/
theorem result_7_14_pointwise_regression_interval {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ}
    {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h2 : Assumption7_2 P Y X)
    (x : EuclideanSpace ℝ (Fin k))
    (hxV : 0 < x.ofLp ⬝ᵥ (asympVarBeta P (Y 0) (X 0) *ᵥ x.ofLp))
    (hc_est : HCEstimator)
    {α c : ℝ} (hc_nonneg : 0 ≤ c)
    (hc_cdf : ProbabilityTheory.cdf (gaussianReal 0 1) c = 1 - α / 2) :
    Tendsto (fun n => P.real {ω |
      ⟪x, projCoef P (Y 0) (X 0)⟫ ∈
        Set.Icc
          (⟪x, olsEstimator Y X n ω⟫ -
            c * Real.sqrt ((n : ℝ)⁻¹ * (x.ofLp ⬝ᵥ (varHatHC hc_est Y X n ω *ᵥ x.ofLp))))
          (⟪x, olsEstimator Y X n ω⟫ +
            c * Real.sqrt ((n : ℝ)⁻¹ * (x.ofLp ⬝ᵥ (varHatHC hc_est Y X n ω *ᵥ x.ofLp))))})
      atTop (𝓝 (1 - α)) := by
  let L_x : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ProbabilityTheory.matrixToEuclideanCLMRect (Matrix.of fun (_ : Fin 1) (a : Fin k) => x a)
  have hL_apply : ∀ b : EuclideanSpace ℝ (Fin k), L_x b 0 = ⟪x, b⟫ := by
    intro b
    simp [L_x, ProbabilityTheory.ofLp_matrixToEuclideanCLMRect, Matrix.mulVec, dotProduct,
      PiLp.inner_apply, mul_comm]
  have hgrad_eq : ∀ b : EuclideanSpace ℝ (Fin k),
      gradTransposed L_x b = Matrix.of fun (a : Fin k) (_ : Fin 1) => x a := by
    intro b
    rw [gradTransposed, L_x.hasFDerivAt.fderiv, clmToMatrix_matrixToEuclideanCLMRect]
    ext a j; fin_cases j; rfl
  have hx_ne : x ≠ 0 := by
    intro hx0
    rw [hx0] at hxV
    simp at hxV
  have h3 : Assumption7_3 L_x (projCoef P (Y 0) (X 0)) := by
    have hcont_c : Continuous (fun _ : EuclideanSpace ℝ (Fin k) => L_x) := continuous_const
    refine ⟨L_x.differentiableAt, hcont_c.continuousAt.congr ?_, ?_⟩
    · exact Eventually.of_forall fun b => L_x.hasFDerivAt.fderiv.symm
    · rw [matrix_rank_eq_iff_injective_mulVec, hgrad_eq]
      intro u v huv
      ext j; fin_cases j
      obtain ⟨a, ha⟩ : ∃ a : Fin k, x a ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hx_ne (by ext a; exact hall a)
      have ha_eq := congrFun huv a
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_one] at ha_eq
      exact mul_left_cancel₀ ha ha_eq
  have hquad_mat : ∀ M : Matrix (Fin k) (Fin k) ℝ,
      ((Matrix.of fun (a : Fin k) (_ : Fin 1) => x a)ᵀ * M *
        Matrix.of fun (a : Fin k) (_ : Fin 1) => x a) 0 0 =
        x.ofLp ⬝ᵥ (M *ᵥ x.ofLp) := by
    intro M
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, dotProduct,
      Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hVθ_eq : asympVarTheta P (Y 0) (X 0) L_x 0 0 =
      x.ofLp ⬝ᵥ (asympVarBeta P (Y 0) (X 0) *ᵥ x.ofLp) := by
    rw [asympVarTheta, hgrad_eq]
    exact hquad_mat _
  have h4 : Assumption7_4 P (Y 0) (X 0) L_x :=
    ⟨(posDef_fin_one_iff _).mpr (by rw [hVθ_eq]; exact hxV)⟩
  have h12 := theorem_7_12 h2 L_x.continuous.measurable h3 h4 hc_est hc_nonneg hc_cdf
  dsimp only at h12
  refine h12.congr fun n => congrArg P.real (Set.ext fun ω => ?_)
  have hse_eq : stdError hc_est Y X L_x n ω =
      Real.sqrt ((n : ℝ)⁻¹ * (x.ofLp ⬝ᵥ (varHatHC hc_est Y X n ω *ᵥ x.ofLp))) := by
    rw [stdError, varHatTheta, hgrad_eq, hquad_mat]
  simp only [asympConfInterval, Set.mem_ofPred_eq, hL_apply, hse_eq]

/-! ### Section 7.15: Conditional Forecast Error Variance (Result 7.15) -/

private lemma indep_mono {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m₁ m₂ m₁' m₂' : MeasurableSpace Ω}
    (h : ProbabilityTheory.Indep m₁ m₂ P) (h₁ : m₁' ≤ m₁) (h₂ : m₂' ≤ m₂) :
    ProbabilityTheory.Indep m₁' m₂' P :=
  ProbabilityTheory.indep_of_indep_of_le_right
    (ProbabilityTheory.indep_of_indep_of_le_left h h₁) h₂

private lemma condExp_mul_of_indep {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {m₁ m₂ : Unit → MeasurableSpace Ω} (hm₁ : m₁ () ≤ m₀) (hm₂ : m₂ () ≤ m₀)
    {f g : Ω → ℝ}
    (hf_int : Integrable f P) (hg_int : Integrable g P) (hfg_int : Integrable (f * g) P)
    (_hf_meas : Measurable f) (_hg_meas : Measurable g)
    (hindep : ProbabilityTheory.Indep
      (m₁ () ⊔ MeasurableSpace.comap f inferInstance)
      (m₂ () ⊔ MeasurableSpace.comap g inferInstance) P) :
    P[f * g | m₁ () ⊔ m₂ ()] =ᵐ[P] P[f | m₁ ()] * P[g | m₂ ()] := by
  have hm12 : m₁ () ⊔ m₂ () ≤ m₀ := sup_le hm₁ hm₂
  have : SigmaFinite (P.trim hm₁) := by infer_instance
  have : SigmaFinite (P.trim hm₂) := by infer_instance
  have : SigmaFinite (P.trim hm12) := by infer_instance
  have hindep_m : ProbabilityTheory.Indep (m₁ ()) (m₂ ()) P :=
    indep_mono hindep le_sup_left le_sup_left
  have hcf_sm : StronglyMeasurable[m₁ ()] (P[f | m₁ ()]) := stronglyMeasurable_condExp
  have hcg_sm : StronglyMeasurable[m₂ ()] (P[g | m₂ ()]) := stronglyMeasurable_condExp
  have hcf_int : Integrable (P[f | m₁ ()]) P := integrable_condExp
  have hcg_int : Integrable (P[g | m₂ ()]) P := integrable_condExp
  have hindep_cf_cg : IndepFun (P[f | m₁ ()]) (P[g | m₂ ()]) P := by
    rw [IndepFun]
    exact indep_mono hindep_m hcf_sm.measurable.comap_le hcg_sm.measurable.comap_le
  have hprod_int : Integrable (P[f | m₁ ()] * P[g | m₂ ()]) P :=
    hindep_cf_cg.integrable_mul hcf_int hcg_int
  have hprod_sm : StronglyMeasurable[m₁ () ⊔ m₂ ()] (P[f | m₁ ()] * P[g | m₂ ()]) :=
    (hcf_sm.mono le_sup_left).mul (hcg_sm.mono le_sup_right)
  -- π-λ induction on rectangles A ∩ B
  let C : Set (Set Ω) :=
    {S | ∃ A B, MeasurableSet[m₁ ()] A ∧ MeasurableSet[m₂ ()] B ∧ S = A ∩ B}
  have hpi : IsPiSystem C := by
    rintro S₁ ⟨A₁, B₁, hA₁, hB₁, rfl⟩ S₂ ⟨A₂, B₂, hA₂, hB₂, rfl⟩ _
    exact ⟨A₁ ∩ A₂, B₁ ∩ B₂, hA₁.inter hA₂, hB₁.inter hB₂, by ext ω; simp; tauto⟩
  have hgen : m₁ () ⊔ m₂ () = MeasurableSpace.generateFrom C := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · refine sup_le (fun A hA => MeasurableSpace.measurableSet_generateFrom ?_)
        (fun B hB => MeasurableSpace.measurableSet_generateFrom ?_)
      · exact ⟨A, Set.univ, hA, MeasurableSet.univ, (Set.inter_univ A).symm⟩
      · exact ⟨Set.univ, B, MeasurableSet.univ, hB, (Set.univ_inter B).symm⟩
    · rintro S ⟨A, B, hA, hB, rfl⟩
      exact ((le_sup_left : m₁ () ≤ m₁ () ⊔ m₂ ()) A hA).inter
        ((le_sup_right : m₂ () ≤ m₁ () ⊔ m₂ ()) B hB)
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm12 hfg_int
    (fun _ _ _ => hprod_int.integrableOn) (fun S hS _ => ?_) hprod_sm.aestronglyMeasurable
  -- Show ∫_S P[f | m₁] * P[g | m₂] = ∫_S f * g for all S ∈ m₁ ⊔ m₂
  refine @MeasurableSpace.induction_on_inter Ω (m₁ () ⊔ m₂ ())
    (fun T _ => ∫ ω in T, (P[f | m₁ ()] * P[g | m₂ ()]) ω ∂P = ∫ ω in T, (f * g) ω ∂P)
    C hgen hpi ?_ ?_ ?_ ?_ S hS
  · simp
  · rintro _ ⟨A, B, hA, hB, rfl⟩
    have hA0 : MeasurableSet A := hm₁ A hA
    have hB0 : MeasurableSet B := hm₂ B hB
    -- Factor ∫_{A ∩ B} (f * g) = (∫_A f) * (∫_B g)
    have hind_fg : IndepFun (A.indicator f) (B.indicator g) P := by
      rw [IndepFun]
      have hmA : @Measurable Ω ℝ (m₁ () ⊔ MeasurableSpace.comap f inferInstance) _ (A.indicator f) :=
        (@Measurable.of_comap_le Ω ℝ _ _ f le_rfl |>.mono le_sup_right le_rfl).indicator
          ((le_sup_left : m₁ () ≤ m₁ () ⊔ MeasurableSpace.comap f inferInstance) A hA)
      have hmB : @Measurable Ω ℝ (m₂ () ⊔ MeasurableSpace.comap g inferInstance) _ (B.indicator g) :=
        (@Measurable.of_comap_le Ω ℝ _ _ g le_rfl |>.mono le_sup_right le_rfl).indicator
          ((le_sup_left : m₂ () ≤ m₂ () ⊔ MeasurableSpace.comap g inferInstance) B hB)
      exact indep_mono hindep hmA.comap_le hmB.comap_le
    have hind_cc : IndepFun (A.indicator P[f | m₁ ()]) (B.indicator P[g | m₂ ()]) P := by
      rw [IndepFun]
      have hmA : @Measurable Ω ℝ (m₁ ()) _ (A.indicator P[f | m₁ ()]) :=
        hcf_sm.measurable.indicator hA
      have hmB : @Measurable Ω ℝ (m₂ ()) _ (B.indicator P[g | m₂ ()]) :=
        hcg_sm.measurable.indicator hB
      exact indep_mono hindep_m hmA.comap_le hmB.comap_le
    have hset_prod : ∀ u v : Ω → ℝ, Integrable (u * v) P →
        ∫ ω in A ∩ B, (u * v) ω ∂P = ∫ ω, (A.indicator u * B.indicator v) ω ∂P := by
      intro u v _
      rw [← integral_indicator (hA0.inter hB0)]
      refine integral_congr_ae (ae_of_all P fun ω => ?_)
      by_cases ha : ω ∈ A <;> by_cases hb : ω ∈ B <;> simp [ha, hb]
    rw [hset_prod _ _ hprod_int, hset_prod _ _ hfg_int,
      hind_cc.integral_mul_eq_mul_integral
        (hcf_int.indicator hA0).aestronglyMeasurable (hcg_int.indicator hB0).aestronglyMeasurable,
      hind_fg.integral_mul_eq_mul_integral
        (hf_int.indicator hA0).aestronglyMeasurable (hg_int.indicator hB0).aestronglyMeasurable,
      integral_indicator hA0, integral_indicator hB0,
      integral_indicator hA0, integral_indicator hB0,
      setIntegral_condExp hm₁ hf_int hA, setIntegral_condExp hm₂ hg_int hB]
  · intro T hT ih
    have hT0 : MeasurableSet T := hm12 T hT
    have h1 := integral_add_compl hT0 hprod_int
    have h2 := integral_add_compl hT0 hfg_int
    have hall_eq : ∫ ω, (P[f | m₁ ()] * P[g | m₂ ()]) ω ∂P = ∫ ω, (f * g) ω ∂P := by
      have hind_fg0 : IndepFun f g P := by
        rw [IndepFun]
        exact indep_mono hindep le_sup_right le_sup_right
      rw [hindep_cf_cg.integral_mul_eq_mul_integral hcf_int.aestronglyMeasurable
        hcg_int.aestronglyMeasurable,
        hind_fg0.integral_mul_eq_mul_integral hf_int.aestronglyMeasurable
          hg_int.aestronglyMeasurable,
        integral_condExp hm₁, integral_condExp hm₂]
    linarith
  · intro f_seq hdisj hmeas ih
    have hmeas0 : ∀ i, MeasurableSet (f_seq i) := fun i => hm12 (f_seq i) (hmeas i)
    rw [integral_iUnion hmeas0 hdisj hprod_int.integrableOn,
      integral_iUnion hmeas0 hdisj hfg_int.integrableOn]
    exact tsum_congr ih

/-- ECON Result (7.15 conditional forecast error variance).
Finite-sample conditional variance decomposition for an out-of-sample forecast: when
`{(Y_i, X_i)}_{i < n}` are mutually independent with linear CEF `E[e_i | σ(X_i)] = 0` a.s. and
`det(X' X)` invertible a.s., and `(Y_{n+1}, X_{n+1})` is independent of the in-sample observations
with `E[e_{n+1} | σ(X_{n+1})] = 0` a.s., the OLS estimator `β̂` satisfies `E[β̂ - β | X] = 0` a.s.,
its conditional covariance `V_{β̂} = var[β̂ | X]` equals `(X' X)⁻¹ (X' D X) (X' X)⁻¹` a.s., and for
any regressor value `x ∈ ℝ^k` the squared forecast error `ê_{n+1}(x) = e_{n+1} - ⟪x, β̂ - β⟫`
satisfies `E[ê_{n+1}(x)² | X, X_{n+1}] = σ²(X_{n+1}) + x' V_{β̂} x` a.s. -/
theorem result_7_15_conditional_forecast_error_variance {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n k : ℕ}
    (β : EuclideanSpace ℝ (Fin k))
    (Y_in : Fin n → Ω → ℝ) (X_in : Fin n → Ω → EuclideanSpace ℝ (Fin k))
    (Y_out : Ω → ℝ) (X_out : Ω → EuclideanSpace ℝ (Fin k))
    (hY_in_meas : ∀ i, Measurable (Y_in i))
    (hX_in_meas : ∀ i, Measurable (X_in i))
    (hY_out_meas : Measurable Y_out)
    (hX_out_meas : Measurable X_out)
    (hindep_in : iIndepFun (fun i ω => (Y_in i ω, X_in i ω)) P)
    (hindep_out : IndepFun (fun ω (i : Fin n) => (Y_in i ω, X_in i ω))
      (fun ω => (Y_out ω, X_out ω)) P)
    (hcef_in : ∀ i : Fin n,
      P[fun ω => Y_in i ω - ⟪X_in i ω, β⟫ | MeasurableSpace.comap (X_in i) inferInstance] =ᵐ[P] 0)
    (hcef_out :
      P[fun ω => Y_out ω - ⟪X_out ω, β⟫ | MeasurableSpace.comap X_out inferInstance] =ᵐ[P] 0)
    (hrank : ∀ᵐ ω ∂P,
      IsUnit (∑ i : Fin n, Matrix.of fun a b => X_in i ω a * X_in i ω b).det)
    (he_in_L2 : ∀ i : Fin n, MemLp (fun ω => Y_in i ω - ⟪X_in i ω, β⟫) 2 P)
    (he_out_L2 : MemLp (fun ω => Y_out ω - ⟪X_out ω, β⟫) 2 P)
    (hw_L2 : ∀ (i : Fin n) (a : Fin k),
      MemLp (fun ω =>
        (((∑ j : Fin n, Matrix.of fun r s => X_in j ω r * X_in j ω s)⁻¹ *ᵥ
          (X_in i ω).ofLp) a) * (Y_in i ω - ⟪X_in i ω, β⟫)) 2 P)
    (x : EuclideanSpace ℝ (Fin k)) :
    let e_in : Fin n → Ω → ℝ := fun i ω => Y_in i ω - ⟪X_in i ω, β⟫
    let e_out : Ω → ℝ := fun ω => Y_out ω - ⟪X_out ω, β⟫
    let G : Ω → Matrix (Fin k) (Fin k) ℝ :=
      fun ω => ∑ i : Fin n, Matrix.of fun a b => X_in i ω a * X_in i ω b
    let β_hat : Ω → EuclideanSpace ℝ (Fin k) :=
      fun ω => WithLp.toLp 2 ((G ω)⁻¹ *ᵥ ∑ i : Fin n, Y_in i ω • (X_in i ω).ofLp)
    let mXin : MeasurableSpace Ω :=
      MeasurableSpace.comap (fun ω (i : Fin n) => X_in i ω) inferInstance
    let mXout : MeasurableSpace Ω := MeasurableSpace.comap X_out inferInstance
    let σ2_in : Fin n → Ω → ℝ :=
      fun i => P[fun ω => (e_in i ω) ^ 2 | MeasurableSpace.comap (X_in i) inferInstance]
    let σ2_out : Ω → ℝ := P[fun ω => (e_out ω) ^ 2 | mXout]
    let V_betahat : Ω → Matrix (Fin k) (Fin k) ℝ := fun ω =>
      Matrix.of fun a b => P[fun ω' => (β_hat ω' a - β a) * (β_hat ω' b - β b) | mXin] ω
    (∀ a : Fin k, P[fun ω => β_hat ω a - β a | mXin] =ᵐ[P] 0) ∧
      (∀ a b : Fin k,
        (fun ω => V_betahat ω a b) =ᵐ[P]
          fun ω => ((G ω)⁻¹ *
            (∑ i : Fin n, σ2_in i ω • Matrix.of fun r s => X_in i ω r * X_in i ω s) *
            (G ω)⁻¹) a b) ∧
      P[fun ω => (e_out ω - ⟪x, β_hat ω - β⟫) ^ 2 | mXin ⊔ mXout] =ᵐ[P]
        fun ω => σ2_out ω + x.ofLp ⬝ᵥ (V_betahat ω *ᵥ x.ofLp) := by
  dsimp only
  let e_in : Fin n → Ω → ℝ := fun i ω => Y_in i ω - ⟪X_in i ω, β⟫
  let e_out : Ω → ℝ := fun ω => Y_out ω - ⟪X_out ω, β⟫
  let G : Ω → Matrix (Fin k) (Fin k) ℝ :=
    fun ω => ∑ i : Fin n, Matrix.of fun a b => X_in i ω a * X_in i ω b
  let β_hat : Ω → EuclideanSpace ℝ (Fin k) :=
    fun ω => WithLp.toLp 2 ((G ω)⁻¹ *ᵥ ∑ i : Fin n, Y_in i ω • (X_in i ω).ofLp)
  -- Wrap sub-sigma-algebras in Unit → MeasurableSpace Ω so local typeclass search keeps mΩ!
  let mXin : Unit → MeasurableSpace Ω :=
    fun _ => MeasurableSpace.comap (fun ω (i : Fin n) => X_in i ω) inferInstance
  let mXout : Unit → MeasurableSpace Ω := fun _ => MeasurableSpace.comap X_out inferInstance
  let σ2_in : Fin n → Ω → ℝ :=
    fun i => P[fun ω => (e_in i ω) ^ 2 | MeasurableSpace.comap (X_in i) inferInstance]
  let σ2_out : Ω → ℝ := P[fun ω => (e_out ω) ^ 2 | mXout ()]
  let V_betahat : Ω → Matrix (Fin k) (Fin k) ℝ := fun ω =>
    Matrix.of fun a b => P[fun ω' => (β_hat ω' a - β a) * (β_hat ω' b - β b) | mXin ()] ω
  have hmXin_le : mXin () ≤ mΩ :=
    (measurable_pi_iff.mpr hX_in_meas).comap_le
  have hmXout_le : mXout () ≤ mΩ := hX_out_meas.comap_le
  have he_in_meas : ∀ i, Measurable (e_in i) := fun i =>
    (hY_in_meas i).sub ((continuous_id.inner continuous_const).measurable.comp (hX_in_meas i))
  have he_out_meas : Measurable e_out :=
    hY_out_meas.sub ((continuous_id.inner continuous_const).measurable.comp hX_out_meas)
  -- Weight vectors w_i(ω) = (G ω)⁻¹ *ᵥ X_in i ω are mXin-strongly-measurable
  let w : Fin n → Ω → Fin k → ℝ := fun i ω => (G ω)⁻¹ *ᵥ (X_in i ω).ofLp
  have hw_mXin : ∀ (i : Fin n) (a : Fin k), StronglyMeasurable[mXin ()] (fun ω => w i ω a) := by
    intro i a
    -- Factor w i · a through X_tuple : Ω → (Fin n → EuclideanSpace ℝ (Fin k))
    let X_tup : Ω → Fin n → EuclideanSpace ℝ (Fin k) := fun ω j => X_in j ω
    let vecToMat : EuclideanSpace ℝ (Fin k × Fin k) → Matrix (Fin k) (Fin k) ℝ :=
      fun v => Matrix.of fun r s => v (r, s)
    have hvm_cont : Continuous vecToMat :=
      continuous_pi fun r => continuous_pi fun s => PiLp.continuous_apply 2 _ (r, s)
    let g_vec : (Fin n → EuclideanSpace ℝ (Fin k)) → EuclideanSpace ℝ (Fin k × Fin k) :=
      fun tup => WithLp.toLp 2 fun p => ∑ j : Fin n, tup j p.1 * tup j p.2
    have hg_cont : Continuous g_vec := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p =>
        continuous_finsetSum Finset.univ fun j _ => ?_)
      have hj : Continuous (fun tup : Fin n → EuclideanSpace ℝ (Fin k) => tup j) :=
        continuous_apply j
      exact ((PiLp.continuous_apply 2 _ p.1).comp hj).mul
        ((PiLp.continuous_apply 2 _ p.2).comp hj)
    let w_fn : (Fin n → EuclideanSpace ℝ (Fin k)) → ℝ := fun tup =>
      ∑ b : Fin k, (vecToMat (g_vec tup))⁻¹ a b * tup i b
    have hw_fn_meas : Measurable w_fn := by
      refine Finset.measurable_sum Finset.univ fun b _ => ?_
      have hinv_meas : Measurable (fun tup : Fin n → EuclideanSpace ℝ (Fin k) =>
          (vecToMat (g_vec tup))⁻¹ a b) := by
        have heq : (fun tup : Fin n → EuclideanSpace ℝ (Fin k) =>
            (vecToMat (g_vec tup))⁻¹ a b) =
            fun tup => ((vecToMat (g_vec tup)).det)⁻¹ *
              (vecToMat (g_vec tup)).adjugate a b := by
          ext tup; simp [Matrix.inv_def, Ring.inverse_eq_inv]
        rw [heq]
        exact (hvm_cont.comp hg_cont).matrix_det.measurable.inv.mul
          (((continuous_apply b).comp ((continuous_apply a).comp
            (hvm_cont.comp hg_cont).matrix_adjugate)).measurable)
      exact hinv_meas.mul
        ((PiLp.continuous_apply 2 (fun _ : Fin k => ℝ) b).measurable.comp (measurable_pi_apply i))
    have hcomp : (fun ω => w i ω a) = w_fn ∘ X_tup := by
      ext ω
      simp only [w, w_fn, Function.comp_apply, Matrix.mulVec, dotProduct]
      congr 1; ext b; congr 1
      have hvm_eq : vecToMat (g_vec (X_tup ω)) = G ω := by
        ext r s; simp [vecToMat, g_vec, X_tup, G, Matrix.sum_apply]
      rw [hvm_eq]
    rw [hcomp]
    exact (hw_fn_meas.comp (@Measurable.of_comap_le Ω _ (mXin ()) _ X_tup le_rfl)).stronglyMeasurable
  -- Almost-sure representation β_hat ω a - β a = ∑_i w_i(ω)_a e_in i ω
  have hβ_decomp : ∀ᵐ ω ∂P, ∀ a : Fin k, β_hat ω a - β a = ∑ i : Fin n, w i ω a * e_in i ω := by
    filter_upwards [hrank] with ω hdet a
    have hY_sum : (∑ i : Fin n, Y_in i ω • (X_in i ω).ofLp) =
        G ω *ᵥ β.ofLp + ∑ i : Fin n, e_in i ω • (X_in i ω).ofLp := by
      ext r
      simp only [G, e_in, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.of_apply, Finset.sum_mul,
        PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : ∑ s : Fin k, X_in i ω r * X_in i ω s * β s =
          (∑ s : Fin k, β s * X_in i ω s) * X_in i ω r := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun s _ => by ring
      rw [h1]; ring
    change ((G ω)⁻¹ *ᵥ ∑ i : Fin n, Y_in i ω • (X_in i ω).ofLp) a - β a = _
    rw [hY_sum, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
      Matrix.one_mulVec, Pi.add_apply, add_sub_cancel_left]
    dsimp only [w]
    generalize (G ω)⁻¹ = M_inv
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => by ring
  -- Independence splitting of mXin into mXi i ⊔ mOther_of i for each i : Fin n
  let mXi : Fin n → MeasurableSpace Ω := fun i => MeasurableSpace.comap (X_in i) inferInstance
  have hmXi_le : ∀ i, mXi i ≤ mΩ := fun i => (hX_in_meas i).comap_le
  let mOther_of : Fin n → MeasurableSpace Ω := fun i =>
    MeasurableSpace.comap (fun ω (j : ({i}ᶜ : Finset (Fin n))) => X_in j.1 ω) inferInstance
  have hmOther_le : ∀ i, mOther_of i ≤ mΩ := fun i =>
    (measurable_pi_iff.mpr fun (j : ({i}ᶜ : Finset (Fin n))) => hX_in_meas j.1).comap_le
  have hmXin_split : ∀ i : Fin n, mXin () = mXi i ⊔ mOther_of i := by
    intro i
    refine le_antisymm ?_ (sup_le ?_ ?_)
    · rw [show mXin () = MeasurableSpace.comap (fun ω j => X_in j ω) MeasurableSpace.pi from rfl,
        MeasurableSpace.pi, MeasurableSpace.comap_iSup]
      refine iSup_le fun j => ?_
      rw [MeasurableSpace.comap_comp]
      by_cases hj : j = i
      · subst hj
        exact le_sup_left
      · let j' : ({i}ᶜ : Finset (Fin n)) := ⟨j, by simp [hj]⟩
        have hfactor : ((fun x : Fin n → EuclideanSpace ℝ (Fin k) => x j) ∘ fun ω l => X_in l ω) =
            (fun tup : ({i}ᶜ : Finset (Fin n)) → EuclideanSpace ℝ (Fin k) => tup j') ∘
              (fun ω (l : ({i}ᶜ : Finset (Fin n))) => X_in l.1 ω) := rfl
        rw [hfactor, ← MeasurableSpace.comap_comp]
        exact (MeasurableSpace.comap_mono (measurable_pi_apply j').comap_le).trans le_sup_right
    · have hproj : X_in i = (fun tup : Fin n → EuclideanSpace ℝ (Fin k) => tup i) ∘
          (fun ω j => X_in j ω) := rfl
      rw [show mXi i = MeasurableSpace.comap (X_in i) inferInstance from rfl,
        hproj, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_pi_apply i).comap_le
    · have hproj : (fun ω (j : ({i}ᶜ : Finset (Fin n))) => X_in j.1 ω) =
          (fun (tup : Fin n → EuclideanSpace ℝ (Fin k)) (j : ({i}ᶜ : Finset (Fin n))) => tup j.1) ∘
            (fun ω j => X_in j ω) := rfl
      rw [show mOther_of i = MeasurableSpace.comap
            (fun ω (j : ({i}ᶜ : Finset (Fin n))) => X_in j.1 ω) inferInstance from rfl,
        hproj, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono
        (measurable_pi_iff.mpr fun j => measurable_pi_apply j.1).comap_le
  have hcond_ei : ∀ i : Fin n, P[e_in i | mXin ()] =ᵐ[P] 0 := by
    intro i
    let S₁ : Finset (Fin n) := {i}
    let S₂ : Finset (Fin n) := {i}ᶜ
    let i₁ : S₁ := ⟨i, Finset.mem_singleton_self i⟩
    have hdisj : Disjoint S₁ S₂ := disjoint_compl_right
    have hind12 := hindep_in.indepFun_finset S₁ S₂ hdisj
      (fun j => (hY_in_meas j).prodMk (hX_in_meas j))
    have hind_sub : ProbabilityTheory.Indep
        (mXi i ⊔ MeasurableSpace.comap (e_in i) inferInstance)
        (mOther_of i ⊔ MeasurableSpace.comap (fun _ : Ω => (1 : ℝ)) inferInstance) P := by
      rw [IndepFun] at hind12
      refine indep_mono hind12 (sup_le ?_ ?_) (sup_le ?_ ?_)
      · have hp : X_in i = (fun f : S₁ → ℝ × EuclideanSpace ℝ (Fin k) => (f i₁).2) ∘
            (fun ω (j : S₁) => (Y_in j.1 ω, X_in j.1 ω)) := rfl
        rw [show mXi i = MeasurableSpace.comap (X_in i) inferInstance from rfl,
          hp, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono
          (measurable_snd.comp (measurable_pi_apply i₁)).comap_le
      · have hp : e_in i = (fun f : S₁ → ℝ × EuclideanSpace ℝ (Fin k) =>
            (f i₁).1 - ⟪(f i₁).2, β⟫) ∘
            (fun ω (j : S₁) => (Y_in j.1 ω, X_in j.1 ω)) := rfl
        rw [hp, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono
          ((measurable_fst.sub (continuous_snd.inner continuous_const).measurable).comp
            (measurable_pi_apply i₁)).comap_le
      · have hp : (fun ω (j : S₂) => X_in j.1 ω) =
            (fun (f : S₂ → ℝ × EuclideanSpace ℝ (Fin k)) (j : S₂) => (f j).2) ∘
              (fun ω (j : S₂) => (Y_in j.1 ω, X_in j.1 ω)) := rfl
        rw [show mOther_of i = MeasurableSpace.comap (fun ω (j : S₂) => X_in j.1 ω) inferInstance from rfl,
          hp, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono
          (measurable_pi_iff.mpr fun j => measurable_snd.comp (measurable_pi_apply j)).comap_le
      · exact measurable_const.comap_le.trans bot_le
    have hmul1 : e_in i * (fun _ => (1 : ℝ)) = e_in i := by ext ω; simp
    have hc := condExp_mul_of_indep (m₁ := fun _ => mXi i) (m₂ := fun _ => mOther_of i)
      (hmXi_le i) (hmOther_le i)
      ((he_in_L2 i).integrable one_le_two) (integrable_const 1)
      (by rw [hmul1]; exact (he_in_L2 i).integrable one_le_two)
      (he_in_meas i) measurable_const hind_sub
    rw [hmul1, ← hmXin_split i] at hc
    refine hc.trans ?_
    rw [condExp_const (hmOther_le i) (1 : ℝ)]
    filter_upwards [hcef_in i] with ω h1
    change P[e_in i | MeasurableSpace.comap (X_in i) inferInstance] ω * 1 = 0
    rw [h1]; simp
  -- Similarly P[e_in i * e_in j | mXin]: equals 0 for i ≠ j and σ2_in i for i = j
  have hcond_eiej : ∀ i j : Fin n,
      P[e_in i * e_in j | mXin ()] =ᵐ[P] if i = j then σ2_in i else 0 := by
    intro i j
    let S₁ : Finset (Fin n) := {i}
    let S₂ : Finset (Fin n) := {i}ᶜ
    let i₁ : S₁ := ⟨i, Finset.mem_singleton_self i⟩
    have hdisj : Disjoint S₁ S₂ := disjoint_compl_right
    have hind12 := hindep_in.indepFun_finset S₁ S₂ hdisj
      (fun l => (hY_in_meas l).prodMk (hX_in_meas l))
    by_cases hij : i = j
    · subst hij
      simp only [ite_true]
      have hind_sub : ProbabilityTheory.Indep
          (mXi i ⊔ MeasurableSpace.comap (fun ω => (e_in i ω) ^ 2) inferInstance)
          (mOther_of i ⊔ MeasurableSpace.comap (fun _ : Ω => (1 : ℝ)) inferInstance) P := by
        rw [IndepFun] at hind12
        refine indep_mono hind12 (sup_le ?_ ?_) (sup_le ?_ ?_)
        · have hp : X_in i = (fun f : S₁ → ℝ × EuclideanSpace ℝ (Fin k) => (f i₁).2) ∘
              (fun ω (l : S₁) => (Y_in l.1 ω, X_in l.1 ω)) := rfl
          rw [show mXi i = MeasurableSpace.comap (X_in i) inferInstance from rfl,
            hp, ← MeasurableSpace.comap_comp]
          exact MeasurableSpace.comap_mono
            (measurable_snd.comp (measurable_pi_apply i₁)).comap_le
        · have hp : (fun ω => (e_in i ω) ^ 2) = (fun f : S₁ → ℝ × EuclideanSpace ℝ (Fin k) =>
              ((f i₁).1 - ⟪(f i₁).2, β⟫) ^ 2) ∘
              (fun ω (l : S₁) => (Y_in l.1 ω, X_in l.1 ω)) := rfl
          rw [hp, ← MeasurableSpace.comap_comp]
          exact MeasurableSpace.comap_mono
            (((measurable_fst.sub (continuous_snd.inner continuous_const).measurable).pow_const 2).comp
              (measurable_pi_apply i₁)).comap_le
        · have hp : (fun ω (l : S₂) => X_in l.1 ω) =
              (fun (f : S₂ → ℝ × EuclideanSpace ℝ (Fin k)) (l : S₂) => (f l).2) ∘
                (fun ω (l : S₂) => (Y_in l.1 ω, X_in l.1 ω)) := rfl
          rw [show mOther_of i = MeasurableSpace.comap (fun ω (l : S₂) => X_in l.1 ω) inferInstance from rfl,
            hp, ← MeasurableSpace.comap_comp]
          exact MeasurableSpace.comap_mono
            (measurable_pi_iff.mpr fun l => measurable_snd.comp (measurable_pi_apply l)).comap_le
        · exact measurable_const.comap_le.trans bot_le
      have hsq_eq : e_in i * e_in i = fun ω => (e_in i ω) ^ 2 := by ext ω; simp [sq]
      have hmul1 : (fun ω => (e_in i ω) ^ 2) * (fun _ => (1 : ℝ)) = fun ω => (e_in i ω) ^ 2 := by
        ext ω; simp
      have hc := condExp_mul_of_indep (m₁ := fun _ => mXi i) (m₂ := fun _ => mOther_of i)
        (hmXi_le i) (hmOther_le i)
        (he_in_L2 i).integrable_sq (integrable_const 1)
        (by rw [hmul1]; exact (he_in_L2 i).integrable_sq)
        ((he_in_meas i).pow_const 2) measurable_const hind_sub
      rw [hmul1, ← hmXin_split i, condExp_const (hmOther_le i) (1 : ℝ)] at hc
      rw [hsq_eq]
      exact hc.trans (Eventually.of_forall fun ω => by
        dsimp only [Pi.mul_apply, σ2_in, mXi]
        exact mul_one _)
    · simp only [hij, ite_false]
      have hj_mem : j ∈ S₂ := by simp [S₂, Ne.symm hij]
      let j₂ : S₂ := ⟨j, hj_mem⟩
      have hind_sub : ProbabilityTheory.Indep
          (mXi i ⊔ MeasurableSpace.comap (e_in i) inferInstance)
          (mOther_of i ⊔ MeasurableSpace.comap (e_in j) inferInstance) P := by
        rw [IndepFun] at hind12
        refine indep_mono hind12 (sup_le ?_ ?_) (sup_le ?_ ?_)
        · have hp : X_in i = (fun f : S₁ → ℝ × EuclideanSpace ℝ (Fin k) => (f i₁).2) ∘
              (fun ω (l : S₁) => (Y_in l.1 ω, X_in l.1 ω)) := rfl
          rw [show mXi i = MeasurableSpace.comap (X_in i) inferInstance from rfl,
            hp, ← MeasurableSpace.comap_comp]
          exact MeasurableSpace.comap_mono
            (measurable_snd.comp (measurable_pi_apply i₁)).comap_le
        · have hp : e_in i = (fun f : S₁ → ℝ × EuclideanSpace ℝ (Fin k) =>
              (f i₁).1 - ⟪(f i₁).2, β⟫) ∘
              (fun ω (l : S₁) => (Y_in l.1 ω, X_in l.1 ω)) := rfl
          rw [hp, ← MeasurableSpace.comap_comp]
          exact MeasurableSpace.comap_mono
            ((measurable_fst.sub (continuous_snd.inner continuous_const).measurable).comp
              (measurable_pi_apply i₁)).comap_le
        · have hp : (fun ω (l : S₂) => X_in l.1 ω) =
              (fun (f : S₂ → ℝ × EuclideanSpace ℝ (Fin k)) (l : S₂) => (f l).2) ∘
                (fun ω (l : S₂) => (Y_in l.1 ω, X_in l.1 ω)) := rfl
          rw [show mOther_of i = MeasurableSpace.comap (fun ω (l : S₂) => X_in l.1 ω) inferInstance from rfl,
            hp, ← MeasurableSpace.comap_comp]
          exact MeasurableSpace.comap_mono
            (measurable_pi_iff.mpr fun l => measurable_snd.comp (measurable_pi_apply l)).comap_le
        · have hp : e_in j = (fun f : S₂ → ℝ × EuclideanSpace ℝ (Fin k) =>
              (f j₂).1 - ⟪(f j₂).2, β⟫) ∘
              (fun ω (l : S₂) => (Y_in l.1 ω, X_in l.1 ω)) := rfl
          rw [hp, ← MeasurableSpace.comap_comp]
          exact MeasurableSpace.comap_mono
            ((measurable_fst.sub (continuous_snd.inner continuous_const).measurable).comp
              (measurable_pi_apply j₂)).comap_le
      have hc := condExp_mul_of_indep (m₁ := fun _ => mXi i) (m₂ := fun _ => mOther_of i)
        (hmXi_le i) (hmOther_le i)
        ((he_in_L2 i).integrable one_le_two) ((he_in_L2 j).integrable one_le_two)
        ((he_in_L2 i).integrable_mul (he_in_L2 j))
        (he_in_meas i) (he_in_meas j) hind_sub
      rw [← hmXin_split i] at hc
      refine hc.trans ?_
      filter_upwards [hcef_in i] with ω h0
      change P[e_in i | MeasurableSpace.comap (X_in i) inferInstance] ω * P[e_in j | mOther_of i] ω = 0
      rw [h0]; simp
  -- Part 1: P[β_hat a - β a | mXin] =ᵐ[P] 0
  have hβ_L2 : ∀ a : Fin k, MemLp (fun ω => β_hat ω a - β a) 2 P := by
    intro a
    have hsum : MemLp (fun ω => ∑ i : Fin n, w i ω a * e_in i ω) 2 P :=
      memLp_finsetSum Finset.univ fun i _ => hw_L2 i a
    exact hsum.ae_eq (hβ_decomp.mono fun ω hω => (hω a).symm)
  have hpart1 : ∀ a : Fin k, P[fun ω => β_hat ω a - β a | mXin ()] =ᵐ[P] 0 := by
    intro a
    have hcongr : P[fun ω => β_hat ω a - β a | mXin ()] =ᵐ[P]
        P[∑ i : Fin n, (fun ω => w i ω a) * e_in i | mXin ()] := by
      refine condExp_congr_ae (hβ_decomp.mono fun ω hω => ?_)
      dsimp only
      rw [hω a]
      simp [Finset.sum_apply, Pi.mul_apply]
    have hsum_ce := condExp_finsetSum
      (s := Finset.univ)
      (f := fun (i : Fin n) => (fun ω => w i ω a) * e_in i)
      (fun i _ => (hw_L2 i a).integrable one_le_two) (mXin ())
    refine hcongr.trans (hsum_ce.trans ?_)
    have hterm0 : ∀ i : Fin n, P[(fun ω => w i ω a) * e_in i | mXin ()] =ᵐ[P] 0 := by
      intro i
      have hp := condExp_mul_of_stronglyMeasurable_left (hw_mXin i a)
        ((hw_L2 i a).integrable one_le_two) ((he_in_L2 i).integrable one_le_two)
      refine hp.trans ?_
      filter_upwards [hcond_ei i] with ω h0
      change w i ω a * P[e_in i | mXin ()] ω = 0
      rw [h0]; simp
    have hall : ∀ᵐ ω ∂P, ∀ i : Fin n, P[(fun ω => w i ω a) * e_in i | mXin ()] ω = 0 :=
      ae_all_iff.mpr hterm0
    filter_upwards [hall] with ω hω
    simp [Finset.sum_apply, hω]
  -- Part 2: V_betahat a b =ᵐ ((G ω)⁻¹ * (∑_i σ2_in i • X_i X_i') * (G ω)⁻¹) a b
  have hpart2 : ∀ a b : Fin k,
      (fun ω => V_betahat ω a b) =ᵐ[P]
        fun ω => ((G ω)⁻¹ *
          (∑ i : Fin n, σ2_in i ω • Matrix.of fun r s => X_in i ω r * X_in i ω s) *
          (G ω)⁻¹) a b := by
    intro a b
    let prodFn : Fin n × Fin n → Ω → ℝ :=
      fun p ω => (w p.1 ω a * w p.2 ω b) * (e_in p.1 ω * e_in p.2 ω)
    have hprod_int : ∀ p : Fin n × Fin n, Integrable (prodFn p) P := by
      intro p
      exact ((hw_L2 p.1 a).integrable_mul (hw_L2 p.2 b)).congr
        (ae_of_all P fun ω => by dsimp [prodFn]; ring)
    have hexpand : (fun ω => (β_hat ω a - β a) * (β_hat ω b - β b)) =ᵐ[P]
        ∑ p : Fin n × Fin n, prodFn p := by
      filter_upwards [hβ_decomp] with ω hω
      rw [hω a, hω b, Finset.sum_mul, Finset.sum_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by dsimp [prodFn]; ring
    have hce_sum := (condExp_congr_ae hexpand).trans
      (condExp_finsetSum (s := Finset.univ) (f := prodFn) (fun p _ => hprod_int p) (mXin ()))
    have hterm : ∀ p : Fin n × Fin n,
        P[prodFn p | mXin ()] =ᵐ[P]
          fun ω => if p.1 = p.2 then w p.1 ω a * w p.1 ω b * σ2_in p.1 ω else 0 := by
      intro p
      by_cases hp_eq : p.1 = p.2
      · rcases p with ⟨i, j⟩
        dsimp at hp_eq; subst hp_eq
        have hw_sm : StronglyMeasurable[mXin ()] (fun ω => w i ω a * w i ω b) :=
          (hw_mXin i a).mul (hw_mXin i b)
        have hpull := condExp_mul_of_stronglyMeasurable_left hw_sm (hprod_int (i, i))
          ((he_in_L2 i).integrable_mul (he_in_L2 i))
        refine hpull.trans ?_
        filter_upwards [hcond_eiej i i] with ω hii
        change (w i ω a * w i ω b) * P[e_in i * e_in i | mXin ()] ω =
          if i = i then w i ω a * w i ω b * σ2_in i ω else 0
        rw [hii]; simp
      · rcases p with ⟨i, j⟩
        dsimp at hp_eq
        have hw_sm : StronglyMeasurable[mXin ()] (fun ω => w i ω a * w j ω b) :=
          (hw_mXin i a).mul (hw_mXin j b)
        have hpull := condExp_mul_of_stronglyMeasurable_left hw_sm (hprod_int (i, j))
          ((he_in_L2 i).integrable_mul (he_in_L2 j))
        refine hpull.trans ?_
        filter_upwards [hcond_eiej i j] with ω hij
        change (w i ω a * w j ω b) * P[e_in i * e_in j | mXin ()] ω =
          if i = j then w i ω a * w i ω b * σ2_in i ω else 0
        rw [hij]; simp [hp_eq]
    have hall : ∀ᵐ ω ∂P, ∀ p : Fin n × Fin n,
        P[prodFn p | mXin ()] ω =
          if p.1 = p.2 then w p.1 ω a * w p.1 ω b * σ2_in p.1 ω else 0 :=
      ae_all_iff.mpr hterm
    refine hce_sum.trans ?_
    filter_upwards [hall, hrank] with ω hω _
    have hinv_ba : ∀ s b' : Fin k, (G ω)⁻¹ s b' = (G ω)⁻¹ b' s := by
      intro s b'
      have hs : (G ω)ᵀ = G ω := by ext r s; simp [G, Matrix.sum_apply, mul_comm]
      have hGsymm : ((G ω)⁻¹)ᵀ = (G ω)⁻¹ := by rw [Matrix.transpose_nonsing_inv, hs]
      conv_lhs => rw [← hGsymm]
      rfl
    rw [Finset.sum_apply]
    simp_rw [hω]
    rw [Fintype.sum_prod_type]
    have hdiag : (∑ i : Fin n, ∑ j : Fin n,
        if i = j then w i ω a * w i ω b * σ2_in i ω else 0) =
        ∑ i : Fin n, w i ω a * w i ω b * σ2_in i ω := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp
    rw [hdiag]
    dsimp only [w]
    generalize (G ω)⁻¹ = M_inv at hinv_ba ⊢
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.sum_apply,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    simp_rw [hinv_ba _ b]
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Finset.sum_congr rfl fun s _ => by ring
  -- Part 3: Forecast error conditional variance given mXin ⊔ mXout
  have hpart3 : P[fun ω => (e_out ω - ⟪x, β_hat ω - β⟫) ^ 2 | mXin () ⊔ mXout ()] =ᵐ[P]
      fun ω => σ2_out ω + x.ofLp ⬝ᵥ (V_betahat ω *ᵥ x.ofLp) := by
    -- Measurability of β_hat a - β a wrt comap of in-sample data (Y_in, X_in)
    let mInFull : Unit → MeasurableSpace Ω :=
      fun _ => MeasurableSpace.comap (fun ω (i : Fin n) => (Y_in i ω, X_in i ω)) inferInstance
    let mOutFull : Unit → MeasurableSpace Ω :=
      fun _ => MeasurableSpace.comap (fun ω => (Y_out ω, X_out ω)) inferInstance
    have hind_full : ProbabilityTheory.Indep (mInFull ()) (mOutFull ()) P := hindep_out
    have hmXin_sub : mXin () ≤ mInFull () := by
      have hp : (fun ω (i : Fin n) => X_in i ω) =
          (fun (f : Fin n → ℝ × EuclideanSpace ℝ (Fin k)) (i : Fin n) => (f i).2) ∘
            (fun ω (i : Fin n) => (Y_in i ω, X_in i ω)) := rfl
      rw [show mXin () = MeasurableSpace.comap (fun ω (i : Fin n) => X_in i ω) inferInstance from rfl,
        hp, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono
        (measurable_pi_iff.mpr fun i => measurable_snd.comp (measurable_pi_apply i)).comap_le
    have hmXout_sub : mXout () ≤ mOutFull () := by
      have hp : X_out = Prod.snd ∘ fun ω => (Y_out ω, X_out ω) := rfl
      rw [show mXout () = MeasurableSpace.comap X_out inferInstance from rfl,
        hp, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono measurable_snd.comap_le
    have he_out_sub : MeasurableSpace.comap e_out inferInstance ≤ mOutFull () := by
      have hp : e_out = (fun z : ℝ × EuclideanSpace ℝ (Fin k) => z.1 - ⟪z.2, β⟫) ∘
          fun ω => (Y_out ω, X_out ω) := rfl
      rw [hp, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono
        (measurable_fst.sub (continuous_snd.inner continuous_const).measurable).comap_le
    have hβ_in_meas : ∀ a : Fin k,
        MeasurableSpace.comap (fun ω => β_hat ω a - β a) inferInstance ≤ mInFull () ∧
          Measurable (fun ω => β_hat ω a - β a) := by
      intro a
      let vecToMat : EuclideanSpace ℝ (Fin k × Fin k) → Matrix (Fin k) (Fin k) ℝ :=
        fun v => Matrix.of fun r s => v (r, s)
      have hvm_cont : Continuous vecToMat :=
        continuous_pi fun r => continuous_pi fun s => PiLp.continuous_apply 2 _ (r, s)
      let g_vec : (Fin n → ℝ × EuclideanSpace ℝ (Fin k)) → EuclideanSpace ℝ (Fin k × Fin k) :=
        fun f => WithLp.toLp 2 fun p => ∑ i : Fin n, (f i).2 p.1 * (f i).2 p.2
      have hg_cont : Continuous g_vec := by
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p =>
          continuous_finsetSum Finset.univ fun i _ => ?_)
        have hi2 : Continuous (fun f : Fin n → ℝ × EuclideanSpace ℝ (Fin k) => (f i).2) :=
          continuous_snd.comp (continuous_apply i)
        exact ((PiLp.continuous_apply 2 _ p.1).comp hi2).mul
          ((PiLp.continuous_apply 2 _ p.2).comp hi2)
      let b_fn : (Fin n → ℝ × EuclideanSpace ℝ (Fin k)) → ℝ := fun f =>
        (∑ r : Fin k, (vecToMat (g_vec f))⁻¹ a r * ∑ i : Fin n, (f i).1 * (f i).2 r) - β a
      have hb_meas : Measurable b_fn := by
        refine (Finset.measurable_sum Finset.univ fun r _ => ?_).sub_const (β a)
        have hinv_m : Measurable (fun f : Fin n → ℝ × EuclideanSpace ℝ (Fin k) =>
            (vecToMat (g_vec f))⁻¹ a r) := by
          have heq : (fun f : Fin n → ℝ × EuclideanSpace ℝ (Fin k) =>
              (vecToMat (g_vec f))⁻¹ a r) =
              fun f => ((vecToMat (g_vec f)).det)⁻¹ * (vecToMat (g_vec f)).adjugate a r := by
            ext f; simp [Matrix.inv_def, Ring.inverse_eq_inv]
          rw [heq]
          exact (hvm_cont.comp hg_cont).matrix_det.measurable.inv.mul
            (((continuous_apply r).comp ((continuous_apply a).comp
              (hvm_cont.comp hg_cont).matrix_adjugate)).measurable)
        exact hinv_m.mul (Finset.measurable_sum Finset.univ fun i _ =>
          (measurable_fst.comp (measurable_pi_apply i)).mul
            ((PiLp.continuous_apply 2 (fun _ : Fin k => ℝ) r).measurable.comp
              (measurable_snd.comp (measurable_pi_apply i))))
      have hcomp : (fun ω => β_hat ω a - β a) =
          b_fn ∘ fun ω (i : Fin n) => (Y_in i ω, X_in i ω) := by
        ext ω
        simp only [β_hat, b_fn, Function.comp_apply]
        congr 1
        change ((G ω)⁻¹ *ᵥ ∑ i : Fin n, Y_in i ω • (X_in i ω).ofLp) a = _
        simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        congr 1
        have hvm_eq : vecToMat (g_vec (fun i => (Y_in i ω, X_in i ω))) = G ω := by
          ext u v; simp [vecToMat, g_vec, G, Matrix.sum_apply]
        rw [hvm_eq]
      refine ⟨?_, ?_⟩
      · rw [hcomp, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono hb_meas.comap_le
      · rw [hcomp]
        exact hb_meas.comp (measurable_pi_iff.mpr fun i => (hY_in_meas i).prodMk (hX_in_meas i))
    let Δx : Ω → ℝ := fun ω => ⟪x, β_hat ω - β⟫
    have hΔx_eq : Δx = fun ω => ∑ a : Fin k, x a * (β_hat ω a - β a) := by
      ext ω; simp [Δx, PiLp.inner_apply, mul_comm]
    have hΔx_L2 : MemLp Δx 2 P := by
      rw [hΔx_eq]
      exact memLp_finsetSum Finset.univ fun a _ => (hβ_L2 a).const_mul (x a)
    have hΔx_meas : Measurable Δx := by
      rw [hΔx_eq]
      exact Finset.measurable_sum Finset.univ fun a _ =>
        measurable_const.mul (hβ_in_meas a).2
    have hΔx_sub : MeasurableSpace.comap Δx inferInstance ≤ mInFull () := by
      rw [hΔx_eq]
      exact (Finset.measurable_sum Finset.univ fun a _ =>
        measurable_const.mul
          (@Measurable.of_comap_le Ω ℝ _ _ (fun ω => β_hat ω a - β a) le_rfl |>.mono
            (hβ_in_meas a).1 le_rfl)).comap_le
    -- Apply condExp_mul_of_indep to each of the 3 terms in (e_out - Δx)² = e_out² - 2 Δx e_out + Δx²
    have h1_ce : P[fun ω => (e_out ω) ^ 2 | mXin () ⊔ mXout ()] =ᵐ[P] σ2_out := by
      have hmul1 : (fun _ : Ω => (1 : ℝ)) * (fun ω => (e_out ω) ^ 2) =
          fun ω => (e_out ω) ^ 2 := by ext ω; simp
      have hind1 : ProbabilityTheory.Indep
          (mXin () ⊔ MeasurableSpace.comap (fun _ : Ω => (1 : ℝ)) inferInstance)
          (mXout () ⊔ MeasurableSpace.comap (fun ω => (e_out ω) ^ 2) inferInstance) P := by
        refine indep_mono hind_full
          (sup_le hmXin_sub (measurable_const.comap_le.trans bot_le))
          (sup_le hmXout_sub ?_)
        have hp : (fun ω => (e_out ω) ^ 2) = (fun u : ℝ => u ^ 2) ∘ e_out := rfl
        rw [hp, ← MeasurableSpace.comap_comp]
        exact (MeasurableSpace.comap_mono (measurable_id.pow_const 2).comap_le).trans he_out_sub
      have hc := condExp_mul_of_indep (m₁ := mXin) (m₂ := mXout) hmXin_le hmXout_le
        (integrable_const 1) he_out_L2.integrable_sq
        (by rw [hmul1]; exact he_out_L2.integrable_sq)
        measurable_const (he_out_meas.pow_const 2) hind1
      rw [hmul1, condExp_const hmXin_le (1 : ℝ)] at hc
      exact hc.trans (Eventually.of_forall fun ω => by
        dsimp only [Pi.mul_apply, σ2_out, e_out]
        exact one_mul _)
    have h2_ce : P[Δx * e_out | mXin () ⊔ mXout ()] =ᵐ[P] 0 := by
      have hind2 : ProbabilityTheory.Indep
          (mXin () ⊔ MeasurableSpace.comap Δx inferInstance)
          (mXout () ⊔ MeasurableSpace.comap e_out inferInstance) P :=
        indep_mono hind_full
          (sup_le hmXin_sub hΔx_sub) (sup_le hmXout_sub he_out_sub)
      have hind_fn : IndepFun Δx e_out P := by
        rw [IndepFun]; exact indep_mono hind_full hΔx_sub he_out_sub
      have hc := condExp_mul_of_indep (m₁ := mXin) (m₂ := mXout) hmXin_le hmXout_le
        (hΔx_L2.integrable one_le_two) (he_out_L2.integrable one_le_two)
        (hind_fn.integrable_mul (hΔx_L2.integrable one_le_two) (he_out_L2.integrable one_le_two))
        hΔx_meas he_out_meas hind2
      refine hc.trans ?_
      filter_upwards [hcef_out] with ω h0
      change P[Δx | mXin ()] ω * P[fun ω => Y_out ω - ⟪X_out ω, β⟫ | MeasurableSpace.comap X_out inferInstance] ω = 0
      rw [h0]; simp
    have h3_ce : P[fun ω => (Δx ω) ^ 2 | mXin () ⊔ mXout ()] =ᵐ[P]
        fun ω => x.ofLp ⬝ᵥ (V_betahat ω *ᵥ x.ofLp) := by
      -- First reduce mXin ⊔ mXout to mXin via condExp_mul_of_indep with g = 1
      have hmul1 : (fun ω => (Δx ω) ^ 2) * (fun _ : Ω => (1 : ℝ)) =
          fun ω => (Δx ω) ^ 2 := by ext ω; simp
      have hind3 : ProbabilityTheory.Indep
          (mXin () ⊔ MeasurableSpace.comap (fun ω => (Δx ω) ^ 2) inferInstance)
          (mXout () ⊔ MeasurableSpace.comap (fun _ : Ω => (1 : ℝ)) inferInstance) P := by
        refine indep_mono hind_full (sup_le hmXin_sub ?_)
          (sup_le hmXout_sub (measurable_const.comap_le.trans bot_le))
        have hp : (fun ω => (Δx ω) ^ 2) = (fun u : ℝ => u ^ 2) ∘ Δx := rfl
        rw [hp, ← MeasurableSpace.comap_comp]
        exact (MeasurableSpace.comap_mono (measurable_id.pow_const 2).comap_le).trans hΔx_sub
      have hc := condExp_mul_of_indep (m₁ := mXin) (m₂ := mXout) hmXin_le hmXout_le
        hΔx_L2.integrable_sq (integrable_const 1)
        (by rw [hmul1]; exact hΔx_L2.integrable_sq)
        (hΔx_meas.pow_const 2) measurable_const hind3
      rw [hmul1, condExp_const hmXout_le (1 : ℝ)] at hc
      have hc_mXin : P[fun ω => (Δx ω) ^ 2 | mXin () ⊔ mXout ()] =ᵐ[P]
          P[fun ω => (Δx ω) ^ 2 | mXin ()] :=
        hc.trans (Eventually.of_forall fun ω => by simp [Pi.mul_apply])
      -- Expand (Δx)² = ∑_{a, b} (x a * x b) * ((β_hat a - β a) * (β_hat b - β b))
      let pairTerm : Fin k × Fin k → Ω → ℝ :=
        fun p ω => (x p.1 * x p.2) * ((β_hat ω p.1 - β p.1) * (β_hat ω p.2 - β p.2))
      have hpair_int : ∀ p : Fin k × Fin k, Integrable (pairTerm p) P :=
        fun p => ((hβ_L2 p.1).integrable_mul (hβ_L2 p.2)).const_mul (x p.1 * x p.2)
      have hsq_expand : (fun ω => (Δx ω) ^ 2) = ∑ p : Fin k × Fin k, pairTerm p := by
        ext ω
        rw [hΔx_eq, sq, Finset.sum_mul, Finset.sum_apply, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by dsimp [pairTerm]; ring
      have hlin_ce := (condExp_congr_ae (Eventually.of_forall (congrFun hsq_expand))).trans
        (condExp_finsetSum (s := Finset.univ) (f := pairTerm) (fun p _ => hpair_int p) (mXin ()))
      have hsmul_ce : ∀ p : Fin k × Fin k,
          P[pairTerm p | mXin ()] =ᵐ[P] fun ω => (x p.1 * x p.2) * V_betahat ω p.1 p.2 := by
        intro p
        exact condExp_smul (x p.1 * x p.2)
          (fun ω => (β_hat ω p.1 - β p.1) * (β_hat ω p.2 - β p.2)) (mXin ())
      have hall_p : ∀ᵐ ω ∂P, ∀ p : Fin k × Fin k,
          P[pairTerm p | mXin ()] ω = (x p.1 * x p.2) * V_betahat ω p.1 p.2 :=
        ae_all_iff.mpr hsmul_ce
      refine hc_mXin.trans (hlin_ce.trans ?_)
      filter_upwards [hall_p] with ω hω
      rw [Finset.sum_apply]
      simp_rw [hω]
      rw [Fintype.sum_prod_type]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    -- Combine the 3 terms linearly
    have hind_fn : IndepFun Δx e_out P := by
      rw [IndepFun]; exact indep_mono hind_full hΔx_sub he_out_sub
    have hcross_int : Integrable (Δx * e_out) P :=
      hind_fn.integrable_mul (hΔx_L2.integrable one_le_two) (he_out_L2.integrable one_le_two)
    have hsq_id : (fun ω => (e_out ω - Δx ω) ^ 2) =
        ((fun ω => (e_out ω) ^ 2) - (2 : ℝ) • (Δx * e_out)) + (fun ω => (Δx ω) ^ 2) := by
      ext ω
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
      ring
    rw [hsq_id]
    have hadd1 := condExp_add
      (he_out_L2.integrable_sq.sub (hcross_int.smul (2 : ℝ))) hΔx_L2.integrable_sq (mXin () ⊔ mXout ())
    have hsub1 := condExp_sub he_out_L2.integrable_sq (hcross_int.smul (2 : ℝ)) (mXin () ⊔ mXout ())
    have hsmul2 : P[(2 : ℝ) • (Δx * e_out) | mXin () ⊔ mXout ()] =ᵐ[P]
        (2 : ℝ) • P[Δx * e_out | mXin () ⊔ mXout ()] :=
      condExp_smul (2 : ℝ) (Δx * e_out) (mXin () ⊔ mXout ())
    filter_upwards [hadd1, hsub1, hsmul2, h1_ce, h2_ce, h3_ce] with ω ha hs hm h1 h2 h3
    dsimp only [e_out] at ha hs hm h1 h2 ⊢
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at ha hs hm h2
    linarith
  exact ⟨hpart1, hpart2, hpart3⟩

/-- Conditional forecast-error variance at the observed out-of-sample regressor.
The conditional second moments are taken given the joint in-sample and out-of-sample design. -/
theorem result_7_15_conditional_forecast_error_variance_random
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m : MeasurableSpace Ω} {k : ℕ}
    (e : Ω → ℝ) (d Xout : Ω → EuclideanSpace ℝ (Fin k))
    (v : Ω → ℝ) (V : Ω → Matrix (Fin k) (Fin k) ℝ)
    (hX : Measurable[m] Xout)
    (he2 : Integrable (fun ω => e ω ^ 2) P)
    (hcross : ∀ i, Integrable (fun ω => e ω * d ω i) P)
    (hdd : ∀ i j, Integrable (fun ω => d ω i * d ω j) P)
    (hcrossWeighted : ∀ i, Integrable (fun ω => Xout ω i * (e ω * d ω i)) P)
    (hddWeighted : ∀ i j,
      Integrable (fun ω => (Xout ω i * Xout ω j) * (d ω i * d ω j)) P)
    (hV₀ : P[fun ω => e ω ^ 2 | m] =ᵐ[P] v)
    (hV₁ : ∀ i, P[fun ω => e ω * d ω i | m] =ᵐ[P] 0)
    (hV₂ : ∀ i j, P[fun ω => d ω i * d ω j | m] =ᵐ[P] fun ω => V ω i j) :
    P[fun ω => (e ω - ⟪Xout ω, d ω⟫) ^ 2 | m] =ᵐ[P]
      fun ω => v ω + (Xout ω).ofLp ⬝ᵥ (V ω *ᵥ (Xout ω).ofLp) := by
  let F := fun i ω => Xout ω i * (e ω * d ω i)
  let G := fun (p : Fin k × Fin k) ω => (Xout ω p.1 * Xout ω p.2) * (d ω p.1 * d ω p.2)
  have hXi (i : Fin k) : Measurable[m] (fun ω => Xout ω i) :=
    (PiLp.continuous_apply 2 _ i).measurable.comp hX
  have hF (i : Fin k) : P[F i | m] =ᵐ[P] 0 := by
    have hp := condExp_mul_of_stronglyMeasurable_left (hXi i).stronglyMeasurable
      (hcrossWeighted i) (hcross i)
    filter_upwards [hp, hV₁ i] with ω hpω hω
    change P[F i | m] ω = Xout ω i * P[fun ζ => e ζ * d ζ i | m] ω at hpω
    rw [hpω, hω, Pi.zero_apply, mul_zero]
  have hG (p : Fin k × Fin k) : P[G p | m] =ᵐ[P]
      fun ω => (Xout ω p.1 * Xout ω p.2) * V ω p.1 p.2 := by
    have hp := condExp_mul_of_stronglyMeasurable_left
      ((hXi p.1).mul (hXi p.2)).stronglyMeasurable (hddWeighted p.1 p.2) (hdd p.1 p.2)
    filter_upwards [hp, hV₂ p.1 p.2] with ω hpω hω
    change P[G p | m] ω =
      (Xout ω p.1 * Xout ω p.2) * P[fun ζ => d ζ p.1 * d ζ p.2 | m] ω at hpω
    rw [hpω, hω]
  have hFsum : P[fun ω => ∑ i, F i ω | m] =ᵐ[P] 0 := by
    rw [show (fun ω => ∑ i, F i ω) = ∑ i, F i from funext fun ω => (Finset.sum_apply ω _ F).symm]
    refine (condExp_finsetSum (s := Finset.univ) (f := F) (fun i _ => hcrossWeighted i) m).trans ?_
    filter_upwards [ae_all_iff.mpr hF] with ω hω
    simp [Finset.sum_apply, hω]
  have hGsum : P[fun ω => ∑ p, G p ω | m] =ᵐ[P]
      fun ω => (Xout ω).ofLp ⬝ᵥ (V ω *ᵥ (Xout ω).ofLp) := by
    rw [show (fun ω => ∑ p, G p ω) = ∑ p, G p from funext fun ω => (Finset.sum_apply ω _ G).symm]
    refine (condExp_finsetSum (s := Finset.univ) (f := G)
      (fun p _ => hddWeighted p.1 p.2) m).trans ?_
    filter_upwards [ae_all_iff.mpr hG] with ω hω
    simp only [Finset.sum_apply, hω, Fintype.sum_prod_type, dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hEq : (fun ω => (e ω - ⟪Xout ω, d ω⟫) ^ 2) =
      ((fun ω => e ω ^ 2) - (2 : ℝ) • (fun ω => ∑ i, F i ω)) + (fun ω => ∑ p, G p ω) := by
    funext ω
    have hInner : ⟪Xout ω, d ω⟫ = ∑ i : Fin k, Xout ω i * d ω i := by
      simp [PiLp.inner_apply, mul_comm]
    rw [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hInner]
    simp only [Fintype.sum_prod_type, F, G]
    have hcrossEq : ∑ i, Xout ω i * (e ω * d ω i) = e ω * ∑ i, Xout ω i * d ω i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hquadEq : ∑ i, ∑ j, Xout ω i * Xout ω j * (d ω i * d ω j) =
        (∑ i, Xout ω i * d ω i)^2 := by
      rw [pow_two, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hcrossEq, hquadEq]
    ring
  rw [hEq]
  have hFi : Integrable (fun ω => ∑ i, F i ω) P :=
    integrable_finsetSum _ fun i _ => hcrossWeighted i
  have hGi : Integrable (fun ω => ∑ p, G p ω) P :=
    integrable_finsetSum _ fun p _ => hddWeighted p.1 p.2
  have ha := condExp_add (he2.sub (hFi.smul (2 : ℝ))) hGi m
  have hs := condExp_sub he2 (hFi.smul (2 : ℝ)) m
  have hm := condExp_smul (μ := P) (2 : ℝ) (fun ω => ∑ i, F i ω) m
  filter_upwards [ha, hs, hm, hV₀, hFsum, hGsum] with ω haω hsω hmω hv hFω hGω
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at *
  linarith

/-- The forecast-error variance at the observed regressor under independence
of the estimation sample and the new observation. The in-sample coefficient
error is measurable in the estimation sample, and the new innovation has
conditional mean zero given the new regressor. -/
theorem result_7_15_conditional_forecast_error_variance_independent
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℕ} (e : Ω → ℝ) (d Xout : Ω → EuclideanSpace ℝ (Fin k))
    (mIn mOut dataIn dataOut : Unit → MeasurableSpace Ω)
    (hIn : mIn () ≤ dataIn ()) (hOut : mOut () ≤ dataOut ())
    (hInLe : dataIn () ≤ mΩ) (hOutLe : dataOut () ≤ mΩ)
    (hInd : ProbabilityTheory.Indep (dataIn ()) (dataOut ()) P)
    (hd : Measurable[dataIn ()] d) (he : Measurable[dataOut ()] e)
    (hX : Measurable[mOut ()] Xout)
    (hd₂ : MemLp d 2 P) (he₂ : MemLp e 2 P)
    (hExog : P[e | mOut ()] =ᵐ[P] 0)
    (hcrossWeighted : ∀ i, Integrable (fun ω => Xout ω i * (e ω * d ω i)) P)
    (hddWeighted : ∀ i j,
      Integrable (fun ω => (Xout ω i * Xout ω j) * (d ω i * d ω j)) P) :
    let V := fun ω => Matrix.of fun i j => P[fun ω' => d ω' i * d ω' j | mIn ()] ω
    P[fun ω => (e ω - ⟪Xout ω, d ω⟫) ^ 2 | mIn () ⊔ mOut ()] =ᵐ[P]
      fun ω => P[fun ω' => e ω' ^ 2 | mOut ()] ω + (Xout ω).ofLp ⬝ᵥ (V ω *ᵥ (Xout ω).ofLp) := by
  intro V
  have hdM (i : Fin k) : Measurable[dataIn ()] (fun ω => d ω i) :=
    (PiLp.continuous_apply 2 _ i).measurable.comp hd
  have factor {f g : Ω → ℝ} (hf : Measurable[dataIn ()] f) (hg : Measurable[dataOut ()] g)
      (hfInt : Integrable f P) (hgInt : Integrable g P) (hfg : Integrable (f * g) P) :
      P[f * g | mIn () ⊔ mOut ()] =ᵐ[P] P[f | mIn ()] * P[g | mOut ()] :=
    condExp_mul_of_indep (hIn.trans hInLe) (hOut.trans hOutLe) hfInt hgInt hfg
      (hf.mono hInLe le_rfl) (hg.mono hOutLe le_rfl)
      (indep_mono hInd (sup_le hIn hf.comap_le) (sup_le hOut hg.comap_le))
  have hcross (i : Fin k) : Integrable (fun ω => e ω * d ω i) P :=
    he₂.integrable_mul (hd₂.eval_piLp i)
  have hdd (i j : Fin k) : Integrable (fun ω => d ω i * d ω j) P :=
    (hd₂.eval_piLp i).integrable_mul (hd₂.eval_piLp j)
  apply result_7_15_conditional_forecast_error_variance_random (m := mIn () ⊔ mOut ()) e d Xout _ V
    (hX.mono le_sup_right le_rfl) he₂.integrable_sq hcross hdd hcrossWeighted hddWeighted
  · have h := factor (f := 1) (g := fun ω => e ω ^ 2) measurable_const (he.pow_const 2)
      (integrable_const _) he₂.integrable_sq (by simpa using he₂.integrable_sq)
    have hOne : P[(1 : Ω → ℝ) | mIn ()] = 1 := condExp_const (hIn.trans hInLe) (1 : ℝ)
    rw [one_mul, hOne, one_mul] at h
    exact h
  · intro i
    have h := factor (hdM i) he ((hd₂.eval_piLp i).integrable one_le_two)
      (he₂.integrable one_le_two) ((hd₂.eval_piLp i).integrable_mul he₂)
    filter_upwards [h, hExog] with ω hω hex
    change P[(fun ζ => d ζ i) * e | mIn () ⊔ mOut ()] ω =
      P[fun ζ => d ζ i | mIn ()] ω * P[e | mOut ()] ω at hω
    rw [hex, Pi.zero_apply, mul_zero] at hω
    rw [show (fun ζ => e ζ * d ζ i) = (fun ζ => d ζ i) * e from funext fun _ => mul_comm _ _]
    exact hω
  · intro i j
    have h := factor (f := fun ω => d ω i * d ω j) (g := 1) ((hdM i).mul (hdM j))
      measurable_const (hdd i j) (integrable_const _) (by simpa using hdd i j)
    have hOne : P[(1 : Ω → ℝ) | mOut ()] = 1 := condExp_const (hOut.trans hOutLe) (1 : ℝ)
    rw [mul_one, hOne, mul_one] at h
    exact h

/-! ### Sections 7.16-7.18: Wald Statistics & Confidence Regions (Theorems 7.13, 7.14 & Result 7.18) -/

/-- ECON Theorem 7.13.
Asymptotic Chi-Square Distribution of the Wald Statistic: under `0 < q`, `Assumption7_2 P Y X`,
measurable `r`, `Assumption7_3 r β`, and `Assumption7_4 P (Y 0) (X 0) r`, for any
`hc ∈ {HC0..HC3}` and `Q_lim ~ χ²_q` (`StatLean.MultipleTesting.chiSquared q`),
`W(θ) →d Q_lim` where `θ = r(β)`. -/
theorem theorem_7_13 {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {k q : ℕ} (hq : 0 < q)
    {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h2 : Assumption7_2 P Y X)
    {r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q)} (hr_meas : Measurable r)
    (h3 : Assumption7_3 r (projCoef P (Y 0) (X 0)))
    (h4 : Assumption7_4 P (Y 0) (X 0) r)
    (hc : HCEstimator)
    {Q_lim : Ω' → ℝ} (hQ_lim : HasLaw Q_lim (StatLean.MultipleTesting.chiSquared q) P') :
    TendstoInDistribution (waldStatistic hc Y X r (r (projCoef P (Y 0) (X 0))))
      atTop Q_lim (fun _ => P) P' := by
  set β := projCoef P (Y 0) (X 0)
  set θ := r β
  set Vθ := asympVarTheta P (Y 0) (X 0) r
  let P_mv : Measure (EuclideanSpace ℝ (Fin q)) := multivariateGaussian 0 Vθ
  have hZ_law : HasLaw (id : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q)) P_mv P_mv :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hVθ_eq : clmToMatrix (fderiv ℝ r β) * asympVarBeta P (Y 0) (X 0) *
      (clmToMatrix (fderiv ℝ r β))ᵀ = Vθ := by
    simp [Vθ, asympVarTheta, gradTransposed, β]
  have hZ_law' : HasLaw (id : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q))
      (multivariateGaussian 0
        (clmToMatrix (fderiv ℝ r β) * asympVarBeta P (Y 0) (X 0) *
          (clmToMatrix (fderiv ℝ r β))ᵀ)) P_mv := by
    rwa [hVθ_eq]
  let Zn : ℕ → Ω → EuclideanSpace ℝ (Fin q) :=
    fun n ω => Real.sqrt (n : ℝ) • (r (olsEstimator Y X n ω) - θ)
  have hZn_clt : TendstoInDistribution Zn atTop id (fun _ => P) P_mv :=
    theorem_7_9 h2 hr_meas h3.differentiableAt.hasFDerivAt hZ_law'
  -- V̂_θ⁻¹ →p V_θ⁻¹ flattened into EuclideanSpace ℝ (Fin q × Fin q)
  have hVhat_inv_inm : TendstoInMeasure P (fun n ω => (varHatTheta hc Y X r n ω)⁻¹) atTop
      (fun _ => Vθ⁻¹) :=
    tendstoInMeasure_comp_continuousAt_const (h := Inv.inv)
      (continuousAt_inv_of_posDef h4.posDef_Vθ) (theorem_7_10 h2 h3 hc)
  let matToVec : Matrix (Fin q) (Fin q) ℝ → EuclideanSpace ℝ (Fin q × Fin q) :=
    fun M => WithLp.toLp 2 fun p => M p.1 p.2
  let vecToMat : EuclideanSpace ℝ (Fin q × Fin q) → Matrix (Fin q) (Fin q) ℝ :=
    fun v => Matrix.of fun i j => v (i, j)
  have hvm_cont : Continuous vecToMat :=
    continuous_pi fun i => continuous_pi fun j => PiLp.continuous_apply 2 _ (i, j)
  have hB_inm : TendstoInMeasure P (fun n ω => matToVec (varHatTheta hc Y X r n ω)⁻¹) atTop
      (fun _ => matToVec Vθ⁻¹) := by
    rw [tendstoInMeasure_euclideanSpace_iff_coord]
    intro p
    exact (tendstoInMeasure_matrix_iff_entry.mp hVhat_inv_inm) p.1 p.2
  have hB_aem : ∀ n, AEMeasurable (fun ω => matToVec (varHatTheta hc Y X r n ω)⁻¹) P := by
    intro n
    have hVvec_aem : AEMeasurable (fun ω => matToVec (varHatTheta hc Y X r n ω)) P :=
      (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable
        (AEMeasurable.of_eval fun p => aemeasurable_varHatTheta_entry h2 hc r n p.1 p.2)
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
    have hcomp_eq : (fun ω => matToVec (varHatTheta hc Y X r n ω)⁻¹) =
        fun ω => invVec (matToVec (varHatTheta hc Y X r n ω)) := by
      ext ω p
      have hvm : vecToMat (matToVec (varHatTheta hc Y X r n ω)) = varHatTheta hc Y X r n ω := by
        ext i j; rfl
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
  -- Note qform (Zn n ω, matToVec V̂_θ⁻¹) = waldStatistic hc Y X r θ n ω for ALL n : ℕ (including n = 0)!
  have hW_eq : (fun n ω => qform (Zn n ω, matToVec (varHatTheta hc Y X r n ω)⁻¹)) =
      waldStatistic hc Y X r θ := by
    ext n ω
    simp only [qform, Zn, matToVec, vecToMat, waldStatistic, dotProduct, Matrix.mulVec,
      Matrix.of_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg n)
    calc (Real.sqrt (n : ℝ) * (r (olsEstimator Y X n ω) - θ) i) *
            ((varHatTheta hc Y X r n ω)⁻¹ i j *
              (Real.sqrt (n : ℝ) * (r (olsEstimator Y X n ω) - θ) j))
        = (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) *
            ((r (olsEstimator Y X n ω) - θ) i *
              ((varHatTheta hc Y X r n ω)⁻¹ i j * (r (olsEstimator Y X n ω) - θ) j)) := by ring
      _ = (n : ℝ) * ((r (olsEstimator Y X n ω) - θ) i *
            ((varHatTheta hc Y X r n ω)⁻¹ i j * (r (olsEstimator Y X n ω) - θ) j)) := by rw [hsq]
  rw [hW_eq] at hqf_clt
  dsimp only [id] at hqf_clt
  -- Identify limit z ⬝ᵥ V_θ⁻¹ *ᵥ z = ⟪z, Matrix.toEuclideanCLM V_θ⁻¹ z⟫ ~ χ²_q
  have hlim_fn : (fun z : EuclideanSpace ℝ (Fin q) => qform (z, matToVec Vθ⁻¹)) =
      fun z => ⟪z, Matrix.toEuclideanCLM (𝕜 := ℝ) Vθ⁻¹ z⟫ := by
    ext z
    rw [Matrix.inner_toEuclideanCLM]
    dsimp only [qform, matToVec, vecToMat]
    rfl
  rw [hlim_fn] at hqf_clt
  have hchi_law := Hansen_PSE.Ch05.theorem_5_19_hasLaw hq h4.posDef_Vθ hZ_law
  dsimp only [id] at hchi_law
  have hmap_eq : P_mv.map (fun z => ⟪z, Matrix.toEuclideanCLM (𝕜 := ℝ) Vθ⁻¹ z⟫) =
      P'.map Q_lim := by
    have hdef : Hansen_PSE.Common.chiSquared q = StatLean.MultipleTesting.chiSquared q := rfl
    change P_mv.map (fun z =>
        ⟪z, Matrix.toEuclideanCLM (𝕜 := ℝ) (asympVarTheta P (Y 0) (X 0) r)⁻¹ z⟫) = P'.map Q_lim
    rw [hchi_law.map_eq, hdef, hQ_lim.map_eq]
  have : IsProbabilityMeasure
      (P_mv.map (fun z => ⟪z, Matrix.toEuclideanCLM (𝕜 := ℝ) Vθ⁻¹ z⟫)) :=
    isProbabilityMeasure_map_of_aemeasurable hqf_clt.aemeasurable_limit
  have : IsProbabilityMeasure (P'.map Q_lim) :=
    isProbabilityMeasure_map_of_aemeasurable hQ_lim.aemeasurable
  refine ⟨hqf_clt.forall_aemeasurable, hQ_lim.aemeasurable, ?_⟩
  have hpt : (⟨P_mv.map (fun z => ⟪z, Matrix.toEuclideanCLM (𝕜 := ℝ) Vθ⁻¹ z⟫),
      inferInstance⟩ : ProbabilityMeasure ℝ) = ⟨P'.map Q_lim, inferInstance⟩ := Subtype.ext hmap_eq
  rw [← hpt]
  exact hqf_clt.tendsto

/-- ECON Theorem 7.14.
Asymptotic Chi-Square Distribution of the Homoskedastic Wald Statistic: under `0 < q`,
`Assumption7_2 P Y X`, measurable `X 0` and `r`, `Assumption7_3 r β`, and conditional
homoskedasticity `P[e_0² | σ(X_0)] =ᵐ[P] σ²` with `σ² > 0`, `W⁰(θ) →d Q_lim ~ χ²_q`. -/
theorem theorem_7_14 {Ω Ω' : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {k q : ℕ} (hq : 0 < q)
    {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h2 : Assumption7_2 P Y X)
    (hX0_meas : Measurable (X 0))
    {r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q)} (hr_meas : Measurable r)
    (h3 : Assumption7_3 r (projCoef P (Y 0) (X 0)))
    {σ2 : ℝ} (hσ2_pos : 0 < σ2)
    (hhomo : P[fun ω => (obsError P Y X 0 ω) ^ 2 |
      MeasurableSpace.comap (X 0) inferInstance] =ᵐ[P] fun _ => σ2)
    {Q_lim : Ω' → ℝ} (hQ_lim : HasLaw Q_lim (StatLean.MultipleTesting.chiSquared q) P') :
    TendstoInDistribution (waldStatisticHomo Y X r (r (projCoef P (Y 0) (X 0))))
      atTop Q_lim (fun _ => P) P' := by
  let mX0 : Unit → MeasurableSpace Ω := fun _ => MeasurableSpace.comap (X 0) inferInstance
  have hmX0_le : mX0 () ≤ mΩ := hX0_meas.comap_le
  -- Deduce popErrorVar = σ2 and scoreCov = σ2 • popGram via tower property
  have he2_int : Integrable (fun ω => (obsError P Y X 0 ω) ^ 2) P := by
    have he2 : MemLp (obsError P Y X 0) 2 P := by
      have h1 := h2.toAssumption7_1
      have hinner : MemLp (fun ω => ⟪X 0 ω, projCoef P (Y 0) (X 0)⟫) 2 P := by
        have heq : (fun ω => ⟪X 0 ω, projCoef P (Y 0) (X 0)⟫) =
            fun ω => ∑ a : Fin k, projCoef P (Y 0) (X 0) a * X 0 ω a := by
          ext ω; simp [PiLp.inner_apply]
        rw [heq]
        exact memLp_finsetSum Finset.univ fun a _ => (h1.memLp_X.eval_piLp a).const_mul _
      exact h1.memLp_Y.sub hinner
    exact he2.integrable_sq
  have hpop_var : popErrorVar P (Y 0) (X 0) = σ2 := by
    change ∫ ω, (obsError P Y X 0 ω) ^ 2 ∂P = σ2
    rw [← integral_condExp hmX0_le, integral_congr_ae hhomo, integral_const,
      probReal_univ, smul_eq_mul, one_mul]
  have hscore_eq : scoreCov P (Y 0) (X 0) = σ2 • popGram P (X 0) := by
    ext a b
    have hf_mX : StronglyMeasurable[mX0 ()] (fun ω => X 0 ω a * X 0 ω b) := by
      let pairFn : EuclideanSpace ℝ (Fin k) → ℝ := fun v => v a * v b
      have hp_meas : Measurable pairFn :=
        (PiLp.continuous_apply 2 _ a).measurable.mul (PiLp.continuous_apply 2 _ b).measurable
      exact (hp_meas.comp (@Measurable.of_comap_le Ω _ (mX0 ()) _ (X 0) le_rfl)).stronglyMeasurable
    let f_ab : Ω → ℝ := fun ω => X 0 ω a * X 0 ω b
    let g_e : Ω → ℝ := fun ω => (obsError P Y X 0 ω) ^ 2
    have hpull := condExp_mul_of_stronglyMeasurable_left (m := mX0 ()) hf_mX
      ((theorem_7_2.{_, 0} h2).1 a b) he2_int
    have hae : P[f_ab * g_e | mX0 ()] =ᵐ[P] fun ω => σ2 * (X 0 ω a * X 0 ω b) := by
      refine hpull.trans ?_
      filter_upwards [hhomo] with ω hω
      change f_ab ω * P[fun ω => (obsError P Y X 0 ω) ^ 2 |
        MeasurableSpace.comap (X 0) inferInstance] ω = σ2 * (X 0 ω a * X 0 ω b)
      rw [hω]
      dsimp only [f_ab]
      ring
    change ∫ ω, (f_ab * g_e) ω ∂P = σ2 * ∫ ω, X 0 ω a * X 0 ω b ∂P
    rw [← integral_condExp hmX0_le, integral_congr_ae hae, integral_const_mul]
  have hVβ_eq : asympVarBeta P (Y 0) (X 0) = asympVarBetaHomo P (Y 0) (X 0) :=
    (result_7_3_covariance_simplification h2.memLp_Y h2.memLp_X h2.posDef_Q).2.mp
      (by rw [hscore_eq, hpop_var])
  have hΩ_pd : (scoreCov P (Y 0) (X 0)).PosDef := by
    rw [hscore_eq]
    exact h2.posDef_Q.smul hσ2_pos
  have h4 : Assumption7_4 P (Y 0) (X 0) r := assumption7_4_of_posDef_scoreCov h2 h3 hΩ_pd
  -- Show varHatThetaHomo →p V_θ
  set β := projCoef P (Y 0) (X 0)
  set θ := r β
  set Vθ := asympVarTheta P (Y 0) (X 0) r
  have hβ_inm := (theorem_7_1 h2.toAssumption7_1).2.2.2.2
  have hR_inm : TendstoInMeasure P (fun n ω => gradTransposed r (olsEstimator Y X n ω)) atTop
      (fun _ => gradTransposed r β) := by
    rw [tendstoInMeasure_matrix_iff_entry]
    intro a j
    have hcont : ContinuousAt (fun b => clmToMatrix (fderiv ℝ r b) j a) β :=
      (continuous_clmToMatrix_apply j a).continuousAt.comp h3.continuousAt_fderiv
    exact tendstoInMeasure_comp_continuousAt_const
      (h := fun b => clmToMatrix (fderiv ℝ r b) j a) hcont hβ_inm
  have hVhomo_inm : TendstoInMeasure P (varHatHomo Y X) atTop
      (fun _ => asympVarBeta P (Y 0) (X 0)) := by
    rw [hVβ_eq]
    exact theorem_7_5 h2.toAssumption7_1
  let congMap : Matrix (Fin k) (Fin q) ℝ × Matrix (Fin k) (Fin k) ℝ → Matrix (Fin q) (Fin q) ℝ :=
    fun p => p.1ᵀ * p.2 * p.1
  have hcong_cont : Continuous congMap := by
    let PType := Matrix (Fin k) (Fin q) ℝ × Matrix (Fin k) (Fin k) ℝ
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [congMap, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    refine continuous_finsetSum Finset.univ fun a _ =>
      continuous_finsetSum Finset.univ fun b _ => ?_
    have h1 : Continuous (fun p : PType => p.1 b i) :=
      (continuous_apply i).comp ((continuous_apply b).comp continuous_fst)
    have h2 : Continuous (fun p : PType => p.2 b a) :=
      (continuous_apply a).comp ((continuous_apply b).comp continuous_snd)
    have h3 : Continuous (fun p : PType => p.1 a j) :=
      (continuous_apply j).comp ((continuous_apply a).comp continuous_fst)
    exact (h1.mul h2).mul h3
  have hVθ0_raw := tendstoInMeasure_comp_continuousAt_const (h := congMap) hcong_cont.continuousAt
    (tendstoInMeasure_prodMk_const hR_inm hVhomo_inm)
  have hVθ0_inm : TendstoInMeasure P (varHatThetaHomo Y X r) atTop (fun _ => Vθ) :=
    hVθ0_raw.congr (fun _ => Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)
  have hVθ0_inv_inm : TendstoInMeasure P (fun n ω => (varHatThetaHomo Y X r n ω)⁻¹) atTop
      (fun _ => Vθ⁻¹) :=
    tendstoInMeasure_comp_continuousAt_const (h := Inv.inv)
      (continuousAt_inv_of_posDef h4.posDef_Vθ) hVθ0_inm
  -- Measurability of varHatThetaHomo entries
  have hY_aem : ∀ i, AEMeasurable (Y i) P :=
    fun i => ((h2.ident i).comp measurable_fst).aemeasurable_fst
  have hX_aem : ∀ i, AEMeasurable (X i) P :=
    fun i => ((h2.ident i).comp measurable_snd).aemeasurable_fst
  have hVθ0_entry_aem : ∀ (n : ℕ) (i j : Fin q),
      AEMeasurable (fun ω => varHatThetaHomo Y X r n ω i j) P := by
    intro n i j
    have hols_aem := aemeasurable_olsEstimator h2 n
    have hres_aem : ∀ m, AEMeasurable (olsResidual Y X n m) P := fun m =>
      (hY_aem m).sub <| Finset.aemeasurable_fun_sum Finset.univ fun c _ =>
        ((PiLp.continuous_apply 2 _ c).measurable.comp_aemeasurable hols_aem).mul
          ((PiLp.continuous_apply 2 _ c).measurable.comp_aemeasurable (hX_aem m))
    have hsSq_aem : AEMeasurable (sSq Y X n) P :=
      (Finset.aemeasurable_fun_sum (Finset.range n) fun m _ =>
        (hres_aem m).pow_const 2).const_mul _
    have hQhat_entry_aem : ∀ a b : Fin k, AEMeasurable (fun ω => sampleGram X n ω a b) P := by
      intro a b
      simp only [sampleGram, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul]
      exact (Finset.aemeasurable_fun_sum (Finset.range n) fun m _ =>
        ((PiLp.continuous_apply 2 _ a).measurable.comp_aemeasurable (hX_aem m)).mul
          ((PiLp.continuous_apply 2 _ b).measurable.comp_aemeasurable (hX_aem m))).const_mul _
    have hQinv_aem : ∀ a b : Fin k, AEMeasurable (fun ω => (sampleGram X n ω)⁻¹ a b) P :=
      fun a b => aemeasurable_matrix_inv_entry hQhat_entry_aem a b
    have hR_aem : ∀ (a : Fin k) (c : Fin q),
        AEMeasurable (fun ω => gradTransposed r (olsEstimator Y X n ω) a c) P := fun a c =>
      (measurable_clmToMatrix_fderiv_apply r c a).comp_aemeasurable hols_aem
    simp only [varHatThetaHomo, varHatHomo, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.smul_apply, smul_eq_mul]
    exact Finset.aemeasurable_fun_sum Finset.univ fun b _ =>
      (Finset.aemeasurable_fun_sum Finset.univ fun a _ =>
        (hR_aem a i).mul (hsSq_aem.mul (hQinv_aem a b))).mul (hR_aem b j)
  -- Quadratic-form Slutsky identical to Theorem 7.13
  let P_mv : Measure (EuclideanSpace ℝ (Fin q)) := multivariateGaussian 0 Vθ
  have hZ_law : HasLaw (id : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q)) P_mv P_mv :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hVθ_eq : clmToMatrix (fderiv ℝ r β) * asympVarBeta P (Y 0) (X 0) *
      (clmToMatrix (fderiv ℝ r β))ᵀ = Vθ := by
    simp [Vθ, asympVarTheta, gradTransposed, β]
  have hZ_law' : HasLaw (id : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q))
      (multivariateGaussian 0
        (clmToMatrix (fderiv ℝ r β) * asympVarBeta P (Y 0) (X 0) *
          (clmToMatrix (fderiv ℝ r β))ᵀ)) P_mv := by
    rwa [hVθ_eq]
  let Zn : ℕ → Ω → EuclideanSpace ℝ (Fin q) :=
    fun n ω => Real.sqrt (n : ℝ) • (r (olsEstimator Y X n ω) - θ)
  have hZn_clt : TendstoInDistribution Zn atTop id (fun _ => P) P_mv :=
    theorem_7_9 h2 hr_meas h3.differentiableAt.hasFDerivAt hZ_law'
  let matToVec : Matrix (Fin q) (Fin q) ℝ → EuclideanSpace ℝ (Fin q × Fin q) :=
    fun M => WithLp.toLp 2 fun p => M p.1 p.2
  let vecToMat : EuclideanSpace ℝ (Fin q × Fin q) → Matrix (Fin q) (Fin q) ℝ :=
    fun v => Matrix.of fun i j => v (i, j)
  have hvm_cont : Continuous vecToMat :=
    continuous_pi fun i => continuous_pi fun j => PiLp.continuous_apply 2 _ (i, j)
  have hB_inm : TendstoInMeasure P (fun n ω => matToVec (varHatThetaHomo Y X r n ω)⁻¹) atTop
      (fun _ => matToVec Vθ⁻¹) := by
    rw [tendstoInMeasure_euclideanSpace_iff_coord]
    intro p
    exact (tendstoInMeasure_matrix_iff_entry.mp hVθ0_inv_inm) p.1 p.2
  have hB_aem : ∀ n, AEMeasurable (fun ω => matToVec (varHatThetaHomo Y X r n ω)⁻¹) P := by
    intro n
    have hVvec_aem : AEMeasurable (fun ω => matToVec (varHatThetaHomo Y X r n ω)) P :=
      (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable
        (AEMeasurable.of_eval fun p => hVθ0_entry_aem n p.1 p.2)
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
    have hcomp_eq : (fun ω => matToVec (varHatThetaHomo Y X r n ω)⁻¹) =
        fun ω => invVec (matToVec (varHatThetaHomo Y X r n ω)) := by
      ext ω p
      have hvm : vecToMat (matToVec (varHatThetaHomo Y X r n ω)) = varHatThetaHomo Y X r n ω := by
        ext i j; rfl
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
  have hW_eq : (fun n ω => qform (Zn n ω, matToVec (varHatThetaHomo Y X r n ω)⁻¹)) =
      waldStatisticHomo Y X r θ := by
    ext n ω
    simp only [qform, Zn, matToVec, vecToMat, waldStatisticHomo, dotProduct, Matrix.mulVec,
      Matrix.of_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg n)
    calc (Real.sqrt (n : ℝ) * (r (olsEstimator Y X n ω) - θ) i) *
            ((varHatThetaHomo Y X r n ω)⁻¹ i j *
              (Real.sqrt (n : ℝ) * (r (olsEstimator Y X n ω) - θ) j))
        = (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) *
            ((r (olsEstimator Y X n ω) - θ) i *
              ((varHatThetaHomo Y X r n ω)⁻¹ i j * (r (olsEstimator Y X n ω) - θ) j)) := by ring
      _ = (n : ℝ) * ((r (olsEstimator Y X n ω) - θ) i *
            ((varHatThetaHomo Y X r n ω)⁻¹ i j * (r (olsEstimator Y X n ω) - θ) j)) := by rw [hsq]
  rw [hW_eq] at hqf_clt
  dsimp only [id] at hqf_clt
  have hlim_fn : (fun z : EuclideanSpace ℝ (Fin q) => qform (z, matToVec Vθ⁻¹)) =
      fun z => ⟪z, Matrix.toEuclideanCLM (𝕜 := ℝ) Vθ⁻¹ z⟫ := by
    ext z
    rw [Matrix.inner_toEuclideanCLM]
    dsimp only [qform, matToVec, vecToMat]
    rfl
  rw [hlim_fn] at hqf_clt
  have hchi_law := Hansen_PSE.Ch05.theorem_5_19_hasLaw hq h4.posDef_Vθ hZ_law
  dsimp only [id] at hchi_law
  have hmap_eq : P_mv.map (fun z => ⟪z, Matrix.toEuclideanCLM (𝕜 := ℝ) Vθ⁻¹ z⟫) =
      P'.map Q_lim := by
    have hdef : Hansen_PSE.Common.chiSquared q = StatLean.MultipleTesting.chiSquared q := rfl
    change P_mv.map (fun z =>
        ⟪z, Matrix.toEuclideanCLM (𝕜 := ℝ) (asympVarTheta P (Y 0) (X 0) r)⁻¹ z⟫) = P'.map Q_lim
    rw [hchi_law.map_eq, hdef, hQ_lim.map_eq]
  have : IsProbabilityMeasure
      (P_mv.map (fun z => ⟪z, Matrix.toEuclideanCLM (𝕜 := ℝ) Vθ⁻¹ z⟫)) :=
    isProbabilityMeasure_map_of_aemeasurable hqf_clt.aemeasurable_limit
  have : IsProbabilityMeasure (P'.map Q_lim) :=
    isProbabilityMeasure_map_of_aemeasurable hQ_lim.aemeasurable
  refine ⟨hqf_clt.forall_aemeasurable, hQ_lim.aemeasurable, ?_⟩
  have hpt : (⟨P_mv.map (fun z => ⟪z, Matrix.toEuclideanCLM (𝕜 := ℝ) Vθ⁻¹ z⟫),
      inferInstance⟩ : ProbabilityMeasure ℝ) = ⟨P'.map Q_lim, inferInstance⟩ := Subtype.ext hmap_eq
  rw [← hpt]
  exact hqf_clt.tendsto

/-- ECON Theorem 7.14.
Homoskedastic Wald statistic under the weaker moment condition (7.10) (the form in the remark to
Theorem 7.14): under `0 < q`, `Assumption7_2 P Y X`, measurable `r`, `Assumption7_3 r β`, and
`Ω = σ² Q_{XX}` with `σ² = E[e²] > 0` (equivalently `cov(X X', e²) = 0`, Result 7.3 covariance
simplification), `W⁰(θ) →d Q_lim ~ χ²_q`. Conditional homoskedasticity is not needed. -/
theorem theorem_7_14_of_scoreCov_eq {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {k q : ℕ} (hq : 0 < q)
    {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h2 : Assumption7_2 P Y X)
    {r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q)} (hr_meas : Measurable r)
    (h3 : Assumption7_3 r (projCoef P (Y 0) (X 0)))
    (hσ2_pos : 0 < popErrorVar P (Y 0) (X 0))
    (hscore_eq : scoreCov P (Y 0) (X 0) = popErrorVar P (Y 0) (X 0) • popGram P (X 0))
    {Q_lim : Ω' → ℝ} (hQ_lim : HasLaw Q_lim (StatLean.MultipleTesting.chiSquared q) P') :
    TendstoInDistribution (waldStatisticHomo Y X r (r (projCoef P (Y 0) (X 0))))
      atTop Q_lim (fun _ => P) P' := by
  have hVβ_eq : asympVarBeta P (Y 0) (X 0) = asympVarBetaHomo P (Y 0) (X 0) :=
    (result_7_3_covariance_simplification h2.memLp_Y h2.memLp_X h2.posDef_Q).2.mp hscore_eq
  have hΩ_pd : (scoreCov P (Y 0) (X 0)).PosDef := by
    rw [hscore_eq]
    exact h2.posDef_Q.smul hσ2_pos
  have h4 : Assumption7_4 P (Y 0) (X 0) r := assumption7_4_of_posDef_scoreCov h2 h3 hΩ_pd
  have hVθ0_inm : TendstoInMeasure P (varHatThetaHomo Y X r) atTop
      (fun _ => asympVarTheta P (Y 0) (X 0) r) := by
    have hh := theorem_7_10_homo h2.toAssumption7_1 h3.continuousAt_fderiv
    rw [asympVarTheta, hVβ_eq]
    exact hh
  set β := projCoef P (Y 0) (X 0)
  set θ := r β
  set Vθ := asympVarTheta P (Y 0) (X 0) r
  have hVθ0_inv_inm : TendstoInMeasure P (fun n ω => (varHatThetaHomo Y X r n ω)⁻¹) atTop
      (fun _ => Vθ⁻¹) :=
    tendstoInMeasure_comp_continuousAt_const (h := Inv.inv)
      (continuousAt_inv_of_posDef h4.posDef_Vθ) hVθ0_inm
  -- Measurability of varHatThetaHomo entries
  have hY_aem : ∀ i, AEMeasurable (Y i) P :=
    fun i => ((h2.ident i).comp measurable_fst).aemeasurable_fst
  have hX_aem : ∀ i, AEMeasurable (X i) P :=
    fun i => ((h2.ident i).comp measurable_snd).aemeasurable_fst
  have hVθ0_entry_aem : ∀ (n : ℕ) (i j : Fin q),
      AEMeasurable (fun ω => varHatThetaHomo Y X r n ω i j) P := by
    intro n i j
    have hols_aem := aemeasurable_olsEstimator h2 n
    have hres_aem : ∀ m, AEMeasurable (olsResidual Y X n m) P := fun m =>
      (hY_aem m).sub <| Finset.aemeasurable_fun_sum Finset.univ fun c _ =>
        ((PiLp.continuous_apply 2 _ c).measurable.comp_aemeasurable hols_aem).mul
          ((PiLp.continuous_apply 2 _ c).measurable.comp_aemeasurable (hX_aem m))
    have hsSq_aem : AEMeasurable (sSq Y X n) P :=
      (Finset.aemeasurable_fun_sum (Finset.range n) fun m _ =>
        (hres_aem m).pow_const 2).const_mul _
    have hQhat_entry_aem : ∀ a b : Fin k, AEMeasurable (fun ω => sampleGram X n ω a b) P := by
      intro a b
      simp only [sampleGram, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul]
      exact (Finset.aemeasurable_fun_sum (Finset.range n) fun m _ =>
        ((PiLp.continuous_apply 2 _ a).measurable.comp_aemeasurable (hX_aem m)).mul
          ((PiLp.continuous_apply 2 _ b).measurable.comp_aemeasurable (hX_aem m))).const_mul _
    have hQinv_aem : ∀ a b : Fin k, AEMeasurable (fun ω => (sampleGram X n ω)⁻¹ a b) P :=
      fun a b => aemeasurable_matrix_inv_entry hQhat_entry_aem a b
    have hR_aem : ∀ (a : Fin k) (c : Fin q),
        AEMeasurable (fun ω => gradTransposed r (olsEstimator Y X n ω) a c) P := fun a c =>
      (measurable_clmToMatrix_fderiv_apply r c a).comp_aemeasurable hols_aem
    simp only [varHatThetaHomo, varHatHomo, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.smul_apply, smul_eq_mul]
    exact Finset.aemeasurable_fun_sum Finset.univ fun b _ =>
      (Finset.aemeasurable_fun_sum Finset.univ fun a _ =>
        (hR_aem a i).mul (hsSq_aem.mul (hQinv_aem a b))).mul (hR_aem b j)
  -- Quadratic-form Slutsky identical to Theorem 7.13
  let P_mv : Measure (EuclideanSpace ℝ (Fin q)) := multivariateGaussian 0 Vθ
  have hZ_law : HasLaw (id : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q)) P_mv P_mv :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hVθ_eq : clmToMatrix (fderiv ℝ r β) * asympVarBeta P (Y 0) (X 0) *
      (clmToMatrix (fderiv ℝ r β))ᵀ = Vθ := by
    simp [Vθ, asympVarTheta, gradTransposed, β]
  have hZ_law' : HasLaw (id : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q))
      (multivariateGaussian 0
        (clmToMatrix (fderiv ℝ r β) * asympVarBeta P (Y 0) (X 0) *
          (clmToMatrix (fderiv ℝ r β))ᵀ)) P_mv := by
    rwa [hVθ_eq]
  let Zn : ℕ → Ω → EuclideanSpace ℝ (Fin q) :=
    fun n ω => Real.sqrt (n : ℝ) • (r (olsEstimator Y X n ω) - θ)
  have hZn_clt : TendstoInDistribution Zn atTop id (fun _ => P) P_mv :=
    theorem_7_9 h2 hr_meas h3.differentiableAt.hasFDerivAt hZ_law'
  let matToVec : Matrix (Fin q) (Fin q) ℝ → EuclideanSpace ℝ (Fin q × Fin q) :=
    fun M => WithLp.toLp 2 fun p => M p.1 p.2
  let vecToMat : EuclideanSpace ℝ (Fin q × Fin q) → Matrix (Fin q) (Fin q) ℝ :=
    fun v => Matrix.of fun i j => v (i, j)
  have hvm_cont : Continuous vecToMat :=
    continuous_pi fun i => continuous_pi fun j => PiLp.continuous_apply 2 _ (i, j)
  have hB_inm : TendstoInMeasure P (fun n ω => matToVec (varHatThetaHomo Y X r n ω)⁻¹) atTop
      (fun _ => matToVec Vθ⁻¹) := by
    rw [tendstoInMeasure_euclideanSpace_iff_coord]
    intro p
    exact (tendstoInMeasure_matrix_iff_entry.mp hVθ0_inv_inm) p.1 p.2
  have hB_aem : ∀ n, AEMeasurable (fun ω => matToVec (varHatThetaHomo Y X r n ω)⁻¹) P := by
    intro n
    have hVvec_aem : AEMeasurable (fun ω => matToVec (varHatThetaHomo Y X r n ω)) P :=
      (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable
        (AEMeasurable.of_eval fun p => hVθ0_entry_aem n p.1 p.2)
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
    have hcomp_eq : (fun ω => matToVec (varHatThetaHomo Y X r n ω)⁻¹) =
        fun ω => invVec (matToVec (varHatThetaHomo Y X r n ω)) := by
      ext ω p
      have hvm : vecToMat (matToVec (varHatThetaHomo Y X r n ω)) = varHatThetaHomo Y X r n ω := by
        ext i j; rfl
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
  have hW_eq : (fun n ω => qform (Zn n ω, matToVec (varHatThetaHomo Y X r n ω)⁻¹)) =
      waldStatisticHomo Y X r θ := by
    ext n ω
    simp only [qform, Zn, matToVec, vecToMat, waldStatisticHomo, dotProduct, Matrix.mulVec,
      Matrix.of_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg n)
    calc (Real.sqrt (n : ℝ) * (r (olsEstimator Y X n ω) - θ) i) *
            ((varHatThetaHomo Y X r n ω)⁻¹ i j *
              (Real.sqrt (n : ℝ) * (r (olsEstimator Y X n ω) - θ) j))
        = (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) *
            ((r (olsEstimator Y X n ω) - θ) i *
              ((varHatThetaHomo Y X r n ω)⁻¹ i j * (r (olsEstimator Y X n ω) - θ) j)) := by ring
      _ = (n : ℝ) * ((r (olsEstimator Y X n ω) - θ) i *
            ((varHatThetaHomo Y X r n ω)⁻¹ i j * (r (olsEstimator Y X n ω) - θ) j)) := by rw [hsq]
  rw [hW_eq] at hqf_clt
  dsimp only [id] at hqf_clt
  have hlim_fn : (fun z : EuclideanSpace ℝ (Fin q) => qform (z, matToVec Vθ⁻¹)) =
      fun z => ⟪z, Matrix.toEuclideanCLM (𝕜 := ℝ) Vθ⁻¹ z⟫ := by
    ext z
    rw [Matrix.inner_toEuclideanCLM]
    dsimp only [qform, matToVec, vecToMat]
    rfl
  rw [hlim_fn] at hqf_clt
  have hchi_law := Hansen_PSE.Ch05.theorem_5_19_hasLaw hq h4.posDef_Vθ hZ_law
  dsimp only [id] at hchi_law
  have hmap_eq : P_mv.map (fun z => ⟪z, Matrix.toEuclideanCLM (𝕜 := ℝ) Vθ⁻¹ z⟫) =
      P'.map Q_lim := by
    have hdef : Hansen_PSE.Common.chiSquared q = StatLean.MultipleTesting.chiSquared q := rfl
    change P_mv.map (fun z =>
        ⟪z, Matrix.toEuclideanCLM (𝕜 := ℝ) (asympVarTheta P (Y 0) (X 0) r)⁻¹ z⟫) = P'.map Q_lim
    rw [hchi_law.map_eq, hdef, hQ_lim.map_eq]
  have : IsProbabilityMeasure
      (P_mv.map (fun z => ⟪z, Matrix.toEuclideanCLM (𝕜 := ℝ) Vθ⁻¹ z⟫)) :=
    isProbabilityMeasure_map_of_aemeasurable hqf_clt.aemeasurable_limit
  have : IsProbabilityMeasure (P'.map Q_lim) :=
    isProbabilityMeasure_map_of_aemeasurable hQ_lim.aemeasurable
  refine ⟨hqf_clt.forall_aemeasurable, hQ_lim.aemeasurable, ?_⟩
  have hpt : (⟨P_mv.map (fun z => ⟪z, Matrix.toEuclideanCLM (𝕜 := ℝ) Vθ⁻¹ z⟫),
      inferInstance⟩ : ProbabilityMeasure ℝ) = ⟨P'.map Q_lim, inferInstance⟩ := Subtype.ext hmap_eq
  rw [← hpt]
  exact hqf_clt.tendsto

/-- ECON Result (7.18 coverage of the Wald confidence region).
Under `0 < q`, `Assumption7_2 P Y X`, measurable `r`, `Assumption7_3 r β`, and
`Assumption7_4 P (Y 0) (X 0) r`, if `c : ℝ` satisfies
`cdf (StatLean.MultipleTesting.chiSquared q) c = 1 - α`, then for any `hc ∈ {HC0..HC3}`,
`P.real {ω | θ ∈ waldConfRegion hc Y X r c n ω} → 1 - α`. -/
theorem result_7_18_coverage_wald_confidence_region {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k q : ℕ} (hq : 0 < q)
    {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h2 : Assumption7_2 P Y X)
    {r : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin q)} (hr_meas : Measurable r)
    (h3 : Assumption7_3 r (projCoef P (Y 0) (X 0)))
    (h4 : Assumption7_4 P (Y 0) (X 0) r)
    (hc : HCEstimator)
    {α c : ℝ} (hc_cdf : ProbabilityTheory.cdf (StatLean.MultipleTesting.chiSquared q) c = 1 - α) :
    Tendsto
      (fun n => P.real {ω | r (projCoef P (Y 0) (X 0)) ∈ waldConfRegion hc Y X r c n ω})
      atTop (𝓝 (1 - α)) := by
  have : NeZero q := ⟨hq.ne'⟩
  set χ : Measure ℝ := StatLean.MultipleTesting.chiSquared q
  have hQ_law : HasLaw (id : ℝ → ℝ) χ χ := ⟨aemeasurable_id, Measure.map_id⟩
  have hW_clt := theorem_7_13 hq h2 hr_meas h3 h4 hc hQ_law
  -- Show χ {c} = 0 because χ = volume.withDensity (gammaPDF (q/2) (1/2))
  have hnull_c : (χ.map (id : ℝ → ℝ)) {c} = 0 := by
    rw [Measure.map_id]
    change (gammaMeasure ((q : ℝ) / 2) (1 / 2)) {c} = 0
    rw [gammaMeasure, withDensity_apply _ (measurableSet_singleton c),
      Measure.restrict_eq_zero.mpr (measure_singleton c)]
    simp
  have ht := tendsto_probReal_Iic_of_tendstoInDistribution hW_clt hnull_c
  rw [Measure.map_id, ← ProbabilityTheory.cdf_eq_real χ c, hc_cdf] at ht
  exact ht

/-! ### Section 7.19: One-Sided & Two-Sided Coverage Errors from Edgeworth Expansion (Result 7.19) -/

private lemma abs_pow_mul_gaussianPDFReal_le (m : ℕ) (x : ℝ) :
    |x| ^ m * gaussianPDFReal 0 1 x ≤
      (Real.sqrt (2 * Real.pi))⁻¹ * (1 + (2 * ((m : ℝ) + 1)) ^ (m + 1)) := by
  rw [gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  have hpref_nn : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
  -- Bound |x| ^ m ≤ 1 + (x ^ 2) ^ (m + 1)
  have hpow_le : |x| ^ m ≤ 1 + (x ^ 2) ^ (m + 1) := by
    by_cases hx : |x| ≤ 1
    · have h1 : |x| ^ m ≤ 1 := pow_le_one₀ (abs_nonneg x) hx
      have h2 : 0 ≤ (x ^ 2) ^ (m + 1) := by positivity
      linarith
    · have hx1 : 1 ≤ |x| := le_of_not_ge hx
      have hx2 : |x| ≤ x ^ 2 := by
        rw [← sq_abs]
        nlinarith
      have hm1 : |x| ^ m ≤ (x ^ 2) ^ m := pow_le_pow_left₀ (abs_nonneg x) hx2 m
      have hx2_ge1 : 1 ≤ x ^ 2 := by nlinarith [sq_abs x]
      have hm2 : (x ^ 2) ^ m ≤ (x ^ 2) ^ (m + 1) :=
        pow_le_pow_right₀ hx2_ge1 (Nat.le_succ m)
      linarith
  -- Bound (x ^ 2) ^ (m + 1) * exp(-x ^ 2 / 2) ≤ (2 * (m + 1)) ^ (m + 1) via add_one_le_exp
  have hexp_bound : (x ^ 2) ^ (m + 1) * Real.exp (-x ^ 2 / 2) ≤
      (2 * ((m : ℝ) + 1)) ^ (m + 1) := by
    set v : ℝ := x ^ 2 / (2 * ((m : ℝ) + 1))
    have hv_nn : 0 ≤ v := by positivity
    have h1 : v ≤ Real.exp v := (by linarith : v ≤ v + 1).trans (Real.add_one_le_exp v)
    have h2 : v ^ (m + 1) ≤ (Real.exp v) ^ (m + 1) := pow_le_pow_left₀ hv_nn h1 (m + 1)
    rw [← Real.exp_nat_mul] at h2
    have hmv : ((m + 1 : ℕ) : ℝ) * v = x ^ 2 / 2 := by
      dsimp [v]
      push_cast
      have hm_ne : 2 * ((m : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hm_ne]
    rw [hmv, div_pow] at h2
    have hden_pos : 0 < (2 * ((m : ℝ) + 1)) ^ (m + 1) := by positivity
    have h3 : (x ^ 2) ^ (m + 1) ≤ (2 * ((m : ℝ) + 1)) ^ (m + 1) * Real.exp (x ^ 2 / 2) := by
      rwa [div_le_iff₀ hden_pos, mul_comm] at h2
    calc (x ^ 2) ^ (m + 1) * Real.exp (-x ^ 2 / 2)
        ≤ ((2 * ((m : ℝ) + 1)) ^ (m + 1) * Real.exp (x ^ 2 / 2)) * Real.exp (-x ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
      _ = (2 * ((m : ℝ) + 1)) ^ (m + 1) * Real.exp (x ^ 2 / 2 + -x ^ 2 / 2) := by
          rw [mul_assoc, ← Real.exp_add]
      _ = (2 * ((m : ℝ) + 1)) ^ (m + 1) := by
          have hz : x ^ 2 / 2 + -x ^ 2 / 2 = 0 := by ring
          rw [hz, Real.exp_zero, mul_one]
  have hexp_le1 : Real.exp (-x ^ 2 / 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [sq_nonneg x]
  calc |x| ^ m * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2))
      = (Real.sqrt (2 * Real.pi))⁻¹ * (|x| ^ m * Real.exp (-x ^ 2 / 2)) := by ring
    _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ *
          ((1 + (x ^ 2) ^ (m + 1)) * Real.exp (-x ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le) hpref_nn
    _ = (Real.sqrt (2 * Real.pi))⁻¹ *
          (Real.exp (-x ^ 2 / 2) + (x ^ 2) ^ (m + 1) * Real.exp (-x ^ 2 / 2)) := by ring
    _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (1 + (2 * ((m : ℝ) + 1)) ^ (m + 1)) :=
        mul_le_mul_of_nonneg_left (add_le_add hexp_le1 hexp_bound) hpref_nn

private lemma poly_mul_gaussianPDFReal_bdd (p : Polynomial ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, |p.eval x * gaussianPDFReal 0 1 x| ≤ B := by
  let B : ℝ := ∑ i ∈ Finset.range (p.natDegree + 1),
    |p.coeff i| * ((Real.sqrt (2 * Real.pi))⁻¹ * (1 + (2 * ((i : ℝ) + 1)) ^ (i + 1)))
  refine ⟨B, Finset.sum_nonneg fun i _ => by positivity, fun x => ?_⟩
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hpdf_nn : 0 ≤ gaussianPDFReal 0 1 x := gaussianPDFReal_nonneg 0 1 x
  rw [mul_assoc, abs_mul, abs_mul, abs_pow, abs_of_nonneg hpdf_nn]
  exact mul_le_mul_of_nonneg_left (abs_pow_mul_gaussianPDFReal_le i x) (abs_nonneg _)

/-- ECON Result (7.19 one-sided and two-sided coverage errors).
Suppose `T_n = (θ̂_n - θ) / s_n` (`s_n ≥ 0` everywhere, e.g. `s_n = stdError ...`) admits a uniform
two-term Edgeworth expansion with `p₁` even and `p₂` odd:
`sup_x |P[T_n ≤ x] - (Φ(x) + n^{-1/2} p₁(x) φ(x) + n⁻¹ p₂(x) φ(x))| = o(n⁻¹)`.
Then:
1. For a one-sided quantile `z₁` with `Φ(z₁) = 1 - α`, both `P[T_n ≤ z₁] - (1 - α)` and the
   one-sided interval error `P[θ ∈ [θ̂_n - z₁ s_n, ∞)] - (1 - α)` are `O(n^{-1/2})`.
2. For a two-sided quantile `z₂ ≥ 0` with `Φ(z₂) = 1 - α / 2`, the `n^{-1/2}` even-polynomial
   terms cancel across the two tails (`p₁(-z₂) φ(-z₂) = p₁(z₂) φ(z₂)`), so both
   `P[|T_n| ≤ z₂] - (1 - α)` and the symmetric two-sided interval error
   `P[θ ∈ [θ̂_n - z₂ s_n, θ̂_n + z₂ s_n]] - (1 - α)` are `O(n⁻¹)`. -/
theorem result_7_19_one_sided_two_sided {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {θ_hat s : ℕ → Ω → ℝ} {θ : ℝ}
    (hθ_meas : ∀ n, Measurable (θ_hat n))
    (hs_meas : ∀ n, Measurable (s n))
    (hs_nonneg : ∀ n ω, 0 ≤ s n ω)
    {p₁ p₂ : Polynomial ℝ}
    (hp₁_even : ∀ x : ℝ, p₁.eval (-x) = p₁.eval x)
    (hp₂_odd : ∀ x : ℝ, p₂.eval (-x) = -p₂.eval x)
    (hEdge :
      (fun n : ℕ =>
        ⨆ x : ℝ,
          |P.real {ω | (θ_hat n ω - θ) / s n ω ≤ x} -
            (ProbabilityTheory.cdf (gaussianReal 0 1) x +
              (Real.sqrt (n : ℝ))⁻¹ * p₁.eval x * gaussianPDFReal 0 1 x +
              (n : ℝ)⁻¹ * p₂.eval x * gaussianPDFReal 0 1 x)|)
        =o[atTop] (fun n : ℕ => (n : ℝ)⁻¹))
    {α z₁ z₂ : ℝ} (hz₂_nonneg : 0 ≤ z₂)
    (hz₁ : ProbabilityTheory.cdf (gaussianReal 0 1) z₁ = 1 - α)
    (hz₂ : ProbabilityTheory.cdf (gaussianReal 0 1) z₂ = 1 - α / 2) :
    let T : ℕ → Ω → ℝ := fun n ω => (θ_hat n ω - θ) / s n ω
    ((fun n : ℕ => P.real {ω | T n ω ≤ z₁} - (1 - α))
        =O[atTop] (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹)) ∧
      ((fun n : ℕ => P.real {ω | θ ∈ Set.Ici (θ_hat n ω - z₁ * s n ω)} - (1 - α))
        =O[atTop] (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹)) ∧
      ((fun n : ℕ => P.real {ω | |T n ω| ≤ z₂} - (1 - α))
        =O[atTop] (fun n : ℕ => (n : ℝ)⁻¹)) ∧
      ((fun n : ℕ =>
          P.real {ω | θ ∈ Set.Icc (θ_hat n ω - z₂ * s n ω) (θ_hat n ω + z₂ * s n ω)} -
            (1 - α))
        =O[atTop] (fun n : ℕ => (n : ℝ)⁻¹)) := by
  dsimp only
  let T : ℕ → Ω → ℝ := fun n ω => (θ_hat n ω - θ) / s n ω
  have hT_meas : ∀ n, Measurable (T n) := fun n => ((hθ_meas n).sub_const θ).div (hs_meas n)
  let F_Edge : ℕ → ℝ → ℝ := fun n x =>
    ProbabilityTheory.cdf (gaussianReal 0 1) x +
      (Real.sqrt (n : ℝ))⁻¹ * p₁.eval x * gaussianPDFReal 0 1 x +
      (n : ℝ)⁻¹ * p₂.eval x * gaussianPDFReal 0 1 x
  let E_sup : ℕ → ℝ := fun n =>
    ⨆ x : ℝ, |P.real {ω | T n ω ≤ x} - F_Edge n x|
  -- Uniform boundedness of x ↦ |P.real {T n ≤ x} - F_Edge n x| for every n : ℕ
  obtain ⟨B₁, _, hB₁⟩ := poly_mul_gaussianPDFReal_bdd p₁
  obtain ⟨B₂, _, hB₂⟩ := poly_mul_gaussianPDFReal_bdd p₂
  have hbdd : ∀ n : ℕ, BddAbove (Set.range fun x : ℝ => |P.real {ω | T n ω ≤ x} - F_Edge n x|) := by
    intro n
    refine ⟨1 + (1 + (Real.sqrt (n : ℝ))⁻¹ * B₁ + (n : ℝ)⁻¹ * B₂), ?_⟩
    rintro _ ⟨x, rfl⟩
    have hP_le : |P.real {ω | T n ω ≤ x}| ≤ 1 := by
      rw [abs_of_nonneg measureReal_nonneg, ← probReal_univ (μ := P)]
      exact measureReal_mono (Set.subset_univ _)
    have hΦ_le : |ProbabilityTheory.cdf (gaussianReal 0 1) x| ≤ 1 := by
      rw [abs_of_nonneg (ProbabilityTheory.cdf_nonneg _ x)]
      exact ProbabilityTheory.cdf_le_one _ x
    have hp1_le : |(Real.sqrt (n : ℝ))⁻¹ * p₁.eval x * gaussianPDFReal 0 1 x| ≤
        (Real.sqrt (n : ℝ))⁻¹ * B₁ := by
      rw [mul_assoc, abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hB₁ x) (by positivity)
    have hp2_le : |(n : ℝ)⁻¹ * p₂.eval x * gaussianPDFReal 0 1 x| ≤ (n : ℝ)⁻¹ * B₂ := by
      rw [mul_assoc, abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hB₂ x) (by positivity)
    have htri1 : |P.real {ω | T n ω ≤ x} - F_Edge n x| ≤
        |P.real {ω | T n ω ≤ x}| + |F_Edge n x| := abs_sub _ _
    have htri2 : |F_Edge n x| ≤
        |ProbabilityTheory.cdf (gaussianReal 0 1) x| +
          |(Real.sqrt (n : ℝ))⁻¹ * p₁.eval x * gaussianPDFReal 0 1 x| +
          |(n : ℝ)⁻¹ * p₂.eval x * gaussianPDFReal 0 1 x| := by
      dsimp [F_Edge]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    linarith
  have hpt_le : ∀ (n : ℕ) (x : ℝ), |P.real {ω | T n ω ≤ x} - F_Edge n x| ≤ E_sup n :=
    fun n x => le_ciSup (hbdd n) x
  -- Continuity of F_Edge n on ℝ, yielding P.real {T n = x₀} ≤ 2 * E_sup n for every n, x₀!
  have hcdf_cont : Continuous (ProbabilityTheory.cdf (gaussianReal 0 1)) := by
    have : NullSingletonClass (gaussianReal 0 1) :=
      ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero
    rw [continuous_iff_continuousAt]
    intro x₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    -- Use outer/inner regularity or monotone continuity of Iic / Ioi:
    -- Even simpler: gaussianReal 0 1 = volume.withDensity (gaussianPDF 0 1), and gaussianPDFReal 0 1 ≤ 1!
    refine ⟨ε, hε, fun x hx => ?_⟩
    rw [Real.dist_eq] at hx ⊢
    have hdiff_le : ∀ a b : ℝ, a ≤ b →
        ProbabilityTheory.cdf (gaussianReal 0 1) b -
          ProbabilityTheory.cdf (gaussianReal 0 1) a ≤ b - a := by
      intro a b hab
      rw [ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_eq_real]
      have hunion : Iic a ∪ Ioc a b = Iic b := Iic_union_Ioc_eq_Iic hab
      have hdisj : Disjoint (Iic a) (Ioc a b) := Iic_disjoint_Ioc le_rfl
      have hsub : (gaussianReal 0 1).real (Iic b) - (gaussianReal 0 1).real (Iic a) =
          (gaussianReal 0 1).real (Ioc a b) := by
        rw [← hunion, measureReal_union hdisj measurableSet_Ioc]
        ring
      rw [hsub, measureReal_def, gaussianReal_of_var_ne_zero 0 one_ne_zero,
        withDensity_apply _ measurableSet_Ioc]
      have hpdf_le1 : ∀ t : ℝ, gaussianPDF 0 1 t ≤ 1 := by
        intro t
        rw [gaussianPDF]
        refine ENNReal.ofReal_le_one.mpr ?_
        rw [gaussianPDFReal_def]
        simp only [NNReal.coe_one, mul_one, sub_zero]
        have hexp1 : Real.exp (-t ^ 2 / 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
        have h2pi : 1 ≤ Real.sqrt (2 * Real.pi) := by
          rw [← Real.sqrt_one]
          exact Real.sqrt_le_sqrt (by linarith [Real.two_le_pi])
        have hinv1 : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h2pi
        calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2)
            ≤ 1 * 1 := mul_le_mul hinv1 hexp1 (Real.exp_pos _).le zero_le_one
          _ = 1 := one_mul 1
      have hlint : ∫⁻ t in Ioc a b, gaussianPDF 0 1 t ∂volume ≤ volume (Ioc a b) := by
        calc ∫⁻ t in Ioc a b, gaussianPDF 0 1 t ∂volume
            ≤ ∫⁻ _t in Ioc a b, (1 : ℝ≥0∞) ∂volume := lintegral_mono hpdf_le1
          _ = volume (Ioc a b) := by simp
      rw [Real.volume_Ioc] at hlint
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint).trans_eq
        (ENNReal.toReal_ofReal (sub_nonneg.mpr hab))
    rcases le_total x x₀ with hle | hle
    · have hmono : ProbabilityTheory.cdf (gaussianReal 0 1) x ≤
          ProbabilityTheory.cdf (gaussianReal 0 1) x₀ :=
        (ProbabilityTheory.monotone_cdf _) hle
      rw [abs_of_nonpos (sub_nonpos.mpr hmono), neg_sub]
      exact (hdiff_le x x₀ hle).trans_lt (by linarith [(abs_lt.mp hx).1])
    · have hmono : ProbabilityTheory.cdf (gaussianReal 0 1) x₀ ≤
          ProbabilityTheory.cdf (gaussianReal 0 1) x :=
        (ProbabilityTheory.monotone_cdf _) hle
      rw [abs_of_nonneg (sub_nonneg.mpr hmono)]
      exact (hdiff_le x₀ x hle).trans_lt (by linarith [(abs_lt.mp hx).2])
  have hF_cont : ∀ n : ℕ, Continuous (F_Edge n) := by
    intro n
    have hpdf_cont : Continuous (gaussianPDFReal 0 1) := by
      unfold gaussianPDFReal
      fun_prop
    exact (hcdf_cont.add ((continuous_const.mul p₁.continuous).mul hpdf_cont)).add
      ((continuous_const.mul p₂.continuous).mul hpdf_cont)
  have hatom_le : ∀ (n : ℕ) (x₀ : ℝ), P.real {ω | T n ω = x₀} ≤ 2 * E_sup n := by
    intro n x₀
    refine le_of_forall_pos_lt_add fun δ hδ => ?_
    obtain ⟨r, hr_pos, hr_ball⟩ :=
      Metric.continuousAt_iff.mp ((hF_cont n).continuousAt (x := x₀)) δ hδ
    set η := r / 2
    have hη_pos : 0 < η := half_pos hr_pos
    have hsub : {ω : Ω | T n ω = x₀} ⊆
        {ω : Ω | T n ω ≤ x₀} \ {ω : Ω | T n ω ≤ x₀ - η} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, not_le] at hω ⊢
      exact ⟨hω.le, by linarith⟩
    have hmono_set : {ω : Ω | T n ω ≤ x₀ - η} ⊆ {ω : Ω | T n ω ≤ x₀} := fun ω hω => by
      simp only [Set.mem_ofPred_eq] at hω ⊢
      linarith
    have hm_sub : MeasurableSet {ω : Ω | T n ω ≤ x₀ - η} :=
      measurableSet_le (hT_meas n) measurable_const
    have hmeas_le : P.real {ω | T n ω = x₀} ≤
        P.real {ω | T n ω ≤ x₀} - P.real {ω | T n ω ≤ x₀ - η} := by
      calc P.real {ω | T n ω = x₀}
          ≤ P.real ({ω | T n ω ≤ x₀} \ {ω | T n ω ≤ x₀ - η}) := measureReal_mono hsub
        _ = P.real {ω | T n ω ≤ x₀} - P.real {ω | T n ω ≤ x₀ - η} :=
            measureReal_sdiff hmono_set hm_sub
    have hF_diff : |F_Edge n (x₀ - η) - F_Edge n x₀| < δ := by
      apply hr_ball
      rw [Real.dist_eq]
      have : |(x₀ - η) - x₀| = r / 2 := by
        rw [show (x₀ - η) - x₀ = -η from by ring, abs_neg, abs_of_pos hη_pos]
      linarith
    have he1 := (abs_le.mp (hpt_le n x₀)).2
    have he2 := (abs_le.mp (hpt_le n (x₀ - η))).1
    have hf_lt := (abs_lt.mp hF_diff).1
    linarith
  -- In particular P.real {¬ 0 < s n ω} = P.real {s n ω = 0} ≤ P.real {T n ω = 0} ≤ 2 * E_sup n
  have hs0_le : ∀ n : ℕ, P.real {ω | ¬ 0 < s n ω} ≤ 2 * E_sup n := by
    intro n
    refine (measureReal_mono fun ω hω => ?_).trans (hatom_le n 0)
    have hs0 : s n ω = 0 := le_antisymm (not_lt.mp hω) (hs_nonneg n ω)
    simp [T, hs0]
  -- Helper: E_sup = o(n⁻¹) implies E_sup = O(n⁻¹) and O((√n)⁻¹)
  have hE_O_inv : E_sup =O[atTop] (fun n : ℕ => (n : ℝ)⁻¹) := hEdge.isBigO
  have hinv_O_sqrt : (fun n : ℕ => (n : ℝ)⁻¹) =O[atTop] (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsn_ge1 : 1 ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn_pos),
      abs_of_pos (inv_pos.mpr (lt_of_lt_of_le zero_lt_one hsn_ge1))]
    have hsq : (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
      (Real.mul_self_sqrt hn_pos.le).symm
    have hle : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by nlinarith
    exact inv_anti₀ (lt_of_lt_of_le zero_lt_one hsn_ge1) hle
  -- 1. One-sided T-coverage = 1 - α + O((√n)⁻¹)
  have hone_T : (fun n : ℕ => P.real {ω | T n ω ≤ z₁} - (1 - α)) =O[atTop]
      (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹) := by
    have hsplit : (fun n : ℕ => P.real {ω | T n ω ≤ z₁} - (1 - α)) =
        (fun n : ℕ => P.real {ω | T n ω ≤ z₁} - F_Edge n z₁) +
        (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹ * (p₁.eval z₁ * gaussianPDFReal 0 1 z₁)) +
        (fun n : ℕ => (n : ℝ)⁻¹ * (p₂.eval z₁ * gaussianPDFReal 0 1 z₁)) := by
      ext n
      dsimp [F_Edge]
      rw [hz₁]; ring
    rw [hsplit]
    have hrem1 : (fun n : ℕ => P.real {ω | T n ω ≤ z₁} - F_Edge n z₁) =O[atTop]
        (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹) := by
      refine (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_)).trans
        (hE_O_inv.trans hinv_O_sqrt)
      have h0 : 0 ≤ E_sup n := (abs_nonneg _).trans (hpt_le n z₁)
      rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0]
      exact hpt_le n z₁
    have hterm1 : (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹ * (p₁.eval z₁ * gaussianPDFReal 0 1 z₁))
        =O[atTop] (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹) := by
      simpa [mul_comm] using (Asymptotics.isBigO_refl (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹) atTop).const_mul_left
        (p₁.eval z₁ * gaussianPDFReal 0 1 z₁)
    have hterm2 : (fun n : ℕ => (n : ℝ)⁻¹ * (p₂.eval z₁ * gaussianPDFReal 0 1 z₁))
        =O[atTop] (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹) := by
      have h2O : (fun n : ℕ => (n : ℝ)⁻¹ * (p₂.eval z₁ * gaussianPDFReal 0 1 z₁))
          =O[atTop] (fun n : ℕ => (n : ℝ)⁻¹) := by
        simpa [mul_comm] using (Asymptotics.isBigO_refl (fun n : ℕ => (n : ℝ)⁻¹) atTop).const_mul_left
          (p₂.eval z₁ * gaussianPDFReal 0 1 z₁)
      exact h2O.trans hinv_O_sqrt
    exact (hrem1.add hterm1).add hterm2
  -- 2. One-sided interval coverage = 1 - α + O((√n)⁻¹)
  have hone_CI : (fun n : ℕ => P.real {ω | θ ∈ Set.Ici (θ_hat n ω - z₁ * s n ω)} - (1 - α))
      =O[atTop] (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹) := by
    have hdiff_O : (fun n : ℕ =>
        P.real {ω | θ ∈ Set.Ici (θ_hat n ω - z₁ * s n ω)} - P.real {ω | T n ω ≤ z₁})
        =O[atTop] (fun n : ℕ => (n : ℝ)⁻¹) := by
      refine (Asymptotics.IsBigO.of_bound 2 (Eventually.of_forall fun n => ?_)).trans hE_O_inv
      set A : Set Ω := {ω | θ ∈ Set.Ici (θ_hat n ω - z₁ * s n ω)}
      set B : Set Ω := {ω | T n ω ≤ z₁}
      set Gc : Set Ω := {ω | ¬ 0 < s n ω}
      have hAB : A ⊆ B ∪ Gc := fun ω hω => by
        by_cases hs : 0 < s n ω
        · left
          simp only [A, mem_Ici, Set.mem_ofPred_eq] at hω
          simp only [B, T, Set.mem_ofPred_eq, div_le_iff₀ hs]
          linarith
        · exact Or.inr hs
      have hBA : B ⊆ A ∪ Gc := fun ω hω => by
        by_cases hs : 0 < s n ω
        · left
          simp only [B, T, Set.mem_ofPred_eq, div_le_iff₀ hs] at hω
          simp only [A, mem_Ici, Set.mem_ofPred_eq]
          linarith
        · exact Or.inr hs
      have hle1 : P.real A ≤ P.real B + P.real Gc :=
        (measureReal_mono hAB).trans (measureReal_union_le B Gc)
      have hle2 : P.real B ≤ P.real A + P.real Gc :=
        (measureReal_mono hBA).trans (measureReal_union_le A Gc)
      have h0 : 0 ≤ E_sup n := (abs_nonneg _).trans (hpt_le n 0)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0, abs_le]
      have hs0 := hs0_le n
      exact ⟨by linarith, by linarith⟩
    have hsum := hone_T.add (hdiff_O.trans hinv_O_sqrt)
    refine hsum.congr' (Eventually.of_forall fun n => by ring) (Eventually.of_forall fun _ => rfl)
  -- 3. Two-sided |T|-coverage = 1 - α + O(n⁻¹) via parity cancellation of p₁!
  have htwo_T : (fun n : ℕ => P.real {ω | |T n ω| ≤ z₂} - (1 - α))
      =O[atTop] (fun n : ℕ => (n : ℝ)⁻¹) := by
    -- Decompose P[|T n| ≤ z₂] = P[T n ≤ z₂] - P[T n ≤ -z₂] + P[T n = -z₂]
    have hprob_decomp : ∀ n : ℕ,
        P.real {ω | |T n ω| ≤ z₂} =
          P.real {ω | T n ω ≤ z₂} - P.real {ω | T n ω ≤ -z₂} + P.real {ω | T n ω = -z₂} := by
      intro n
      have hm_le_neg : MeasurableSet {ω : Ω | T n ω ≤ -z₂} :=
        measurableSet_le (hT_meas n) measurable_const
      have hm_lt_neg : MeasurableSet {ω : Ω | T n ω < -z₂} :=
        measurableSet_lt (hT_meas n) measurable_const
      have hm_abs : MeasurableSet {ω : Ω | |T n ω| ≤ z₂} :=
        measurableSet_le (hT_meas n).abs measurable_const
      -- {T n ≤ z₂} = {T n < -z₂} ⊔ {|T n| ≤ z₂}
      have hunion1 : {ω : Ω | T n ω < -z₂} ∪ {ω : Ω | |T n ω| ≤ z₂} = {ω : Ω | T n ω ≤ z₂} := by
        ext ω
        simp only [mem_union, Set.mem_ofPred_eq, abs_le]
        constructor
        · rintro (h | ⟨_, h2⟩)
          · linarith
          · exact h2
        · intro h
          by_cases hlt : T n ω < -z₂
          · exact Or.inl hlt
          · exact Or.inr ⟨not_lt.mp hlt, h⟩
      have hdisj1 : Disjoint {ω : Ω | T n ω < -z₂} {ω : Ω | |T n ω| ≤ z₂} :=
        disjoint_left.mpr fun ω h1 h2 => by
          simp only [Set.mem_ofPred_eq, abs_le] at h1 h2
          linarith
      have hsum1 : P.real {ω | T n ω < -z₂} + P.real {ω | |T n ω| ≤ z₂} =
          P.real {ω | T n ω ≤ z₂} := by
        rw [← measureReal_union hdisj1 hm_abs, hunion1]
      -- {T n ≤ -z₂} = {T n < -z₂} ⊔ {T n = -z₂}
      have hunion2 : {ω : Ω | T n ω < -z₂} ∪ {ω : Ω | T n ω = -z₂} = {ω : Ω | T n ω ≤ -z₂} := by
        ext ω
        simp only [mem_union, Set.mem_ofPred_eq, le_iff_lt_or_eq]
      have hdisj2 : Disjoint {ω : Ω | T n ω < -z₂} {ω : Ω | T n ω = -z₂} :=
        disjoint_left.mpr fun ω h1 h2 => by
          simp only [Set.mem_ofPred_eq] at h1 h2
          exact ne_of_lt h1 h2
      have hm_eq_neg : MeasurableSet {ω : Ω | T n ω = -z₂} :=
        measurableSet_eq_fun (hT_meas n) measurable_const
      have hsum2 : P.real {ω | T n ω < -z₂} + P.real {ω | T n ω = -z₂} =
          P.real {ω | T n ω ≤ -z₂} := by
        rw [← measureReal_union hdisj2 hm_eq_neg, hunion2]
      have _ := hm_le_neg; have _ := hm_lt_neg
      linarith
    -- Parity of F_Edge n: F_Edge n z₂ - F_Edge n (-z₂) = 1 - α + 2 n⁻¹ p₂(z₂) φ(z₂)!
    have hpdf_even : gaussianPDFReal 0 1 (-z₂) = gaussianPDFReal 0 1 z₂ := by
      simp [gaussianPDFReal_def]
    have hcdf_diff : ProbabilityTheory.cdf (gaussianReal 0 1) z₂ -
        ProbabilityTheory.cdf (gaussianReal 0 1) (-z₂) = 1 - α := by
      have hZ_law : HasLaw (id : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1) :=
        ⟨aemeasurable_id, Measure.map_id⟩
      have habs := result_7_12_distribution_absolute_standard_normal hZ_law hz₂_nonneg
      -- Also compute (gaussianReal 0 1).real {|z| ≤ z₂} = cdf z₂ - cdf (-z₂) directly:
      have : NullSingletonClass (gaussianReal 0 1) :=
        ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero
      have hsym : (gaussianReal 0 1).map (fun x : ℝ => -x) = gaussianReal 0 1 := by
        simpa using ProbabilityTheory.gaussianReal_map_neg (μ := 0) (v := 1)
      have hneg_cdf : ProbabilityTheory.cdf (gaussianReal 0 1) (-z₂) =
          1 - ProbabilityTheory.cdf (gaussianReal 0 1) z₂ := by
        rw [ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_eq_real]
        have hIic_Iio : (gaussianReal 0 1).real (Iic (-z₂)) =
            (gaussianReal 0 1).real (Iio (-z₂)) := by
          simp [measureReal_def, measure_congr Iio_ae_eq_Iic.symm]
        have hIio_Ioi : (gaussianReal 0 1).real (Iio (-z₂)) =
            (gaussianReal 0 1).real (Ioi z₂) := by
          have hm : (gaussianReal 0 1) (Iio (-z₂)) = (gaussianReal 0 1) (Ioi z₂) := by
            conv_lhs => rw [← hsym]
            rw [Measure.map_apply measurable_neg measurableSet_Iio]
            congr 1; ext x; simp
          simp [measureReal_def, hm]
        rw [hIic_Iio, hIio_Ioi, ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
      have _ := habs
      rw [hneg_cdf, hz₂]
      ring
    have hF_parity : ∀ n : ℕ,
        F_Edge n z₂ - F_Edge n (-z₂) =
          (1 - α) + (n : ℝ)⁻¹ * (2 * p₂.eval z₂ * gaussianPDFReal 0 1 z₂) := by
      intro n
      dsimp [F_Edge]
      rw [hp₁_even z₂, hp₂_odd z₂, hpdf_even]
      linarith [hcdf_diff]
    have hsplit : (fun n : ℕ => P.real {ω | |T n ω| ≤ z₂} - (1 - α)) =
        (fun n : ℕ => (P.real {ω | T n ω ≤ z₂} - F_Edge n z₂) -
          (P.real {ω | T n ω ≤ -z₂} - F_Edge n (-z₂)) +
          P.real {ω | T n ω = -z₂}) +
        (fun n : ℕ => (n : ℝ)⁻¹ * (2 * p₂.eval z₂ * gaussianPDFReal 0 1 z₂)) := by
      ext n
      simp only [Pi.add_apply]
      rw [hprob_decomp n]
      linarith [hF_parity n]
    rw [hsplit]
    have hrem : (fun n : ℕ => (P.real {ω | T n ω ≤ z₂} - F_Edge n z₂) -
        (P.real {ω | T n ω ≤ -z₂} - F_Edge n (-z₂)) +
        P.real {ω | T n ω = -z₂}) =O[atTop] (fun n : ℕ => (n : ℝ)⁻¹) := by
      refine (Asymptotics.IsBigO.of_bound 4 (Eventually.of_forall fun n => ?_)).trans hE_O_inv
      have h1 := hpt_le n z₂
      have h2 := hpt_le n (-z₂)
      have h3 := hatom_le n (-z₂)
      have h3_nn : 0 ≤ P.real {ω | T n ω = -z₂} := measureReal_nonneg
      have h0 : 0 ≤ E_sup n := (abs_nonneg _).trans h1
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0]
      have htri : |(P.real {ω | T n ω ≤ z₂} - F_Edge n z₂) -
          (P.real {ω | T n ω ≤ -z₂} - F_Edge n (-z₂)) + P.real {ω | T n ω = -z₂}| ≤
          |P.real {ω | T n ω ≤ z₂} - F_Edge n z₂| +
            |P.real {ω | T n ω ≤ -z₂} - F_Edge n (-z₂)| +
            |P.real {ω | T n ω = -z₂}| :=
        (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      rw [abs_of_nonneg h3_nn] at htri
      linarith
    have hlead : (fun n : ℕ => (n : ℝ)⁻¹ * (2 * p₂.eval z₂ * gaussianPDFReal 0 1 z₂))
        =O[atTop] (fun n : ℕ => (n : ℝ)⁻¹) := by
      simpa [mul_comm] using (Asymptotics.isBigO_refl (fun n : ℕ => (n : ℝ)⁻¹) atTop).const_mul_left
        (2 * p₂.eval z₂ * gaussianPDFReal 0 1 z₂)
    exact hrem.add hlead
  -- 4. Two-sided interval coverage = 1 - α + O(n⁻¹)
  have htwo_CI : (fun n : ℕ =>
      P.real {ω | θ ∈ Set.Icc (θ_hat n ω - z₂ * s n ω) (θ_hat n ω + z₂ * s n ω)} - (1 - α))
      =O[atTop] (fun n : ℕ => (n : ℝ)⁻¹) := by
    have hdiff_O : (fun n : ℕ =>
        P.real {ω | θ ∈ Set.Icc (θ_hat n ω - z₂ * s n ω) (θ_hat n ω + z₂ * s n ω)} -
          P.real {ω | |T n ω| ≤ z₂}) =O[atTop] (fun n : ℕ => (n : ℝ)⁻¹) := by
      refine (Asymptotics.IsBigO.of_bound 2 (Eventually.of_forall fun n => ?_)).trans hE_O_inv
      set A : Set Ω := {ω | θ ∈ Set.Icc (θ_hat n ω - z₂ * s n ω) (θ_hat n ω + z₂ * s n ω)}
      set B : Set Ω := {ω | |T n ω| ≤ z₂}
      set Gc : Set Ω := {ω | ¬ 0 < s n ω}
      have hAB : A ⊆ B ∪ Gc := fun ω hω => by
        by_cases hs : 0 < s n ω
        · left
          simp only [A, mem_Icc, Set.mem_ofPred_eq] at hω
          simp only [B, T, Set.mem_ofPred_eq, abs_div, abs_of_pos hs, div_le_iff₀ hs, abs_le]
          exact ⟨by linarith, by linarith⟩
        · exact Or.inr hs
      have hBA : B ⊆ A ∪ Gc := fun ω hω => by
        by_cases hs : 0 < s n ω
        · left
          simp only [B, T, Set.mem_ofPred_eq, abs_div, abs_of_pos hs, div_le_iff₀ hs, abs_le] at hω
          simp only [A, mem_Icc, Set.mem_ofPred_eq]
          exact ⟨by linarith, by linarith⟩
        · exact Or.inr hs
      have hle1 : P.real A ≤ P.real B + P.real Gc :=
        (measureReal_mono hAB).trans (measureReal_union_le B Gc)
      have hle2 : P.real B ≤ P.real A + P.real Gc :=
        (measureReal_mono hBA).trans (measureReal_union_le A Gc)
      have h0 : 0 ≤ E_sup n := (abs_nonneg _).trans (hpt_le n 0)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0, abs_le]
      have hs0 := hs0_le n
      exact ⟨by linarith, by linarith⟩
    have hsum := htwo_T.add hdiff_O
    refine hsum.congr' (Eventually.of_forall fun n => by ring) (Eventually.of_forall fun _ => rfl)
  exact ⟨hone_T, hone_CI, htwo_T, htwo_CI⟩

/-! ### Section 7.20: Uniformly Consistent Residuals (Theorem 7.16) -/

/-- ECON Theorem 7.16.
Uniform Residual Consistency Rate: under `Assumption7_2 P Y X` and
`MemLp (X 0) (ENNReal.ofReal r) P` with `r > 0`,
`n^{1/2 - 1/r} max_{i < n} |ê_i - e_i| →p 0` and
`max_{i < n} |ê_i - e_i| = o_p(n^{-1/2 + 1/r})`. -/
theorem theorem_7_16 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℕ} {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (h2 : Assumption7_2 P Y X)
    {r : ℝ} (hr : 0 < r)
    (hXr : MemLp (X 0) (ENNReal.ofReal r) P) :
    TendstoInMeasure P
      (fun (n : ℕ) ω => (n : ℝ) ^ (1 / 2 - 1 / r) * maxResidualError P Y X n ω)
      atTop (fun _ => (0 : ℝ)) ∧
      IsLittleOpF (fun _ => P) (maxResidualError P Y X) atTop
        (fun n => (n : ℝ) ^ (-(1 / 2) + 1 / r)) := by
  -- 1. n^{-1/r} max_{i<n} ‖X_i‖ = o_p(1) via tendstoInMeasure_max_norm_rpow
  have hident_X : ∀ i : ℕ, IdentDistrib (X i) (X 0) P P :=
    fun i => (h2.ident i).comp measurable_snd
  let maxNormX : ℕ → Ω → ℝ := fun n ω =>
    (n : ℝ) ^ (-(1 / r)) * ((Finset.sup (Finset.range n) fun i => ‖X i ω‖₊ : ℝ≥0) : ℝ)
  have hmaxX_inm := tendstoInMeasure_max_norm_rpow hident_X hr hXr
  have hmaxX_op : IsLittleOpF (fun _ => P) maxNormX atTop 1 := by
    intro ε hε
    have h1 := (tendstoInMeasure_iff_norm.mp hmaxX_inm) ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
      (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
    simp only [Pi.one_apply, abs_one, mul_one, Set.mem_ofPred_eq, sub_zero] at hω ⊢
    exact hω.le
  -- 2. ‖√n • (β̂ - β)‖ = O_p(1) via Theorem 7.3 + tendstoInDistribution_boundedInProbability
  let P_β : Measure (EuclideanSpace ℝ (Fin k)) :=
    multivariateGaussian 0 (asympVarBeta P (Y 0) (X 0))
  have hlaw : HasLaw (id : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)) P_β P_β :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hclt := theorem_7_3 h2 hlaw
  have hβ_Op_vec := tendstoInDistribution_boundedInProbability hclt
  let normScaledβ : ℕ → Ω → ℝ :=
    fun n ω => ‖Real.sqrt (n : ℝ) • (olsEstimator Y X n ω - projCoef P (Y 0) (X 0))‖
  have hβ_Op : BoundedInProbability (fun _ => P) normScaledβ atTop 1 := by
    intro ε hε
    obtain ⟨M, hM0, hM⟩ := hβ_Op_vec ε hε
    refine ⟨M, hM0, ?_⟩
    simpa [normScaledβ] using hM
  -- 3. Product maxNormX * normScaledβ = o_p(1)
  have hprod_op : IsLittleOpF (fun _ => P) (fun n ω => maxNormX n ω * normScaledβ n ω) atTop 1 :=
    (hmaxX_op.mul_boundedInProbability hβ_Op).congr_rate (Eventually.of_forall fun _ => by simp)
  -- Pointwise bound: n^{1/2 - 1/r} * maxResidualError ≤ maxNormX * normScaledβ
  have hmain_inm : TendstoInMeasure P
      (fun (n : ℕ) ω => (n : ℝ) ^ (1 / 2 - 1 / r) * maxResidualError P Y X n ω)
      atTop (fun _ => (0 : ℝ)) := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have hp := hprod_op (ε / 2) (half_pos hε)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hp
      (fun _ => zero_le) ?_
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · dsimp only
      have hempty : {ω : Ω | ε ≤ ‖((0 : ℕ) : ℝ) ^ (1 / 2 - 1 / r) *
          maxResidualError P Y X 0 ω - 0‖} = ∅ := by
        ext ω; simp [maxResidualError, hε.not_ge]
      rw [hempty, measure_empty]
      exact zero_le
    · refine measure_mono fun ω hω => ?_
      have hn_rpos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn_pos
      have hm_nn : 0 ≤ maxResidualError P Y X n ω := NNReal.coe_nonneg _
      simp only [Set.mem_ofPred_eq, sub_zero, Pi.one_apply, abs_one, mul_one,
        Real.norm_eq_abs] at hω ⊢
      rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hn_rpos.le _) hm_nn)] at hω
      -- Bound maxResidualError ≤ sup ‖X_i‖ * ‖β̂ - β‖
      set Δ := olsEstimator Y X n ω - projCoef P (Y 0) (X 0)
      set MX : ℝ := ((Finset.sup (Finset.range n) fun i => ‖X i ω‖₊ : ℝ≥0) : ℝ)
      have hres_le : maxResidualError P Y X n ω ≤ MX * ‖Δ‖ := by
        have hsup_nn : Finset.sup (Finset.range n)
            (fun i => ‖olsResidual Y X n i ω - obsError P Y X i ω‖₊) ≤
            Real.toNNReal (MX * ‖Δ‖) := by
          refine Finset.sup_le fun i hi => ?_
          have hMX_nn : 0 ≤ MX := NNReal.coe_nonneg _
          rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs,
            Real.coe_toNNReal _ (mul_nonneg hMX_nn (norm_nonneg Δ))]
          have hid : olsResidual Y X n i ω - obsError P Y X i ω = -⟪X i ω, Δ⟫ := by
            dsimp only [olsResidual, obsError, Δ]
            rw [inner_sub_right]
            ring
          rw [hid, abs_neg]
          have hi_MX : ‖X i ω‖ ≤ MX := by
            exact_mod_cast Finset.le_sup (f := fun j => ‖X j ω‖₊) hi
          exact (abs_real_inner_le_norm (X i ω) Δ).trans
            (mul_le_mul_of_nonneg_right hi_MX (norm_nonneg Δ))
        have hMX_nn : 0 ≤ MX := NNReal.coe_nonneg _
        exact (NNReal.coe_le_coe.mpr hsup_nn).trans_eq
          (Real.coe_toNNReal _ (mul_nonneg hMX_nn (norm_nonneg Δ)))
      have hexp : (n : ℝ) ^ (1 / 2 - 1 / r) =
          (n : ℝ) ^ (-(1 / r)) * Real.sqrt (n : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn_rpos]
        congr 1; ring
      have hprod_eq : (n : ℝ) ^ (1 / 2 - 1 / r) * (MX * ‖Δ‖) =
          maxNormX n ω * normScaledβ n ω := by
        dsimp [maxNormX, normScaledβ]
        rw [hexp, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr hn_rpos)]
        ring
      have hle_prod : (n : ℝ) ^ (1 / 2 - 1 / r) * maxResidualError P Y X n ω ≤
          |maxNormX n ω * normScaledβ n ω| := by
        calc (n : ℝ) ^ (1 / 2 - 1 / r) * maxResidualError P Y X n ω
            ≤ (n : ℝ) ^ (1 / 2 - 1 / r) * (MX * ‖Δ‖) :=
              mul_le_mul_of_nonneg_left hres_le (Real.rpow_nonneg hn_rpos.le _)
          _ = maxNormX n ω * normScaledβ n ω := hprod_eq
          _ ≤ |maxNormX n ω * normScaledβ n ω| := le_abs_self _
      linarith
  refine ⟨hmain_inm, fun ε hε => ?_⟩
  have h1 := (tendstoInMeasure_iff_norm.mp hmain_inm) ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
    (fun _ => zero_le) ?_
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · dsimp only
    have hempty : {ω : Ω | ε * |((0 : ℕ) : ℝ) ^ (-(1 / 2) + 1 / r)| <
        ‖maxResidualError P Y X 0 ω‖} = ∅ := by
      ext ω
      have hm0 : maxResidualError P Y X 0 ω = 0 := by simp [maxResidualError]
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, hm0, norm_zero, not_lt]
      exact mul_nonneg hε.le (abs_nonneg _)
    rw [hempty, measure_empty]
    exact zero_le
  · refine measure_mono fun ω hω => ?_
    have hn_rpos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hm_nn : 0 ≤ maxResidualError P Y X n ω := NNReal.coe_nonneg _
    simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs, abs_of_nonneg hm_nn,
      abs_of_pos (Real.rpow_pos_of_pos hn_rpos _)] at hω ⊢
    rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hn_rpos.le _) hm_nn)]
    have hmul := mul_lt_mul_of_pos_left hω (Real.rpow_pos_of_pos hn_rpos (1 / 2 - 1 / r))
    have hexp0 : (n : ℝ) ^ (1 / 2 - 1 / r) * (ε * (n : ℝ) ^ (-(1 / 2) + 1 / r)) = ε := by
      rw [mul_left_comm, ← Real.rpow_add hn_rpos]
      have hz : (1 / 2 - 1 / r) + (-(1 / 2) + 1 / r) = 0 := by ring
      rw [hz, Real.rpow_zero, mul_one]
    linarith

end Hansen_METRICS.Ch07
