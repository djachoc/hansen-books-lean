import Hansen_PSE.Common.MultivariateGaussian
import Mathlib.Probability.Distributions.Gamma
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Probability.Moments.Covariance

/-!
PSE Chapter 15, Part 1: Shrinkage Definitions, Bias-Variance, and Fixed-Weight Shrinkage.

Formalizes Sections 15.1-15.4 shared definitions and initial results of Hansen (2022):
(1) shared definitions `quadForm`, `wloss`, `mse`, `stein`, `js`, `jsPlus`, `noncentrality`,
  `invQuadMoment`, `poissonWeight`, `ncChiSqDensity`,
(2) `Assumption15_1` (+ `Assumption15_1.of_hasLaw_multivariateGaussian`),
(3) `result_15_2_weighted_bias_variance` (+ `result_15_2_weighted_bias_variance_weight`),
(4) `theorem_15_1`,
(5) `result_15_3_fixed_weight_shrinkage_risk`,
(6) `theorem_15_2` (`_part1`, `_part2`, `_part3`).
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Real Matrix
open Hansen_PSE.Common
open scoped ENNReal NNReal Topology Nat RealInnerProductSpace

namespace Hansen_PSE.Ch15

/-! ### Shared Definitions for Chapter 15 -/

/-- PSE Result (15.2 weighted bias-variance decomposition).
Inverse-covariance quadratic form `Q(x) = x' V⁻¹ x = ⟪x, V⁻¹ x⟫` on `EuclideanSpace ℝ (Fin K)`. -/
def quadForm {K : ℕ} (V : Matrix (Fin K) (Fin K) ℝ) (x : EuclideanSpace ℝ (Fin K)) : ℝ :=
  ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) V⁻¹ x⟫

/-- PSE Result (15.2 weighted bias-variance decomposition).
Inverse-covariance weighted quadratic loss `(y - θ)' V⁻¹ (y - θ)` (Definition 15.2). -/
def wloss {K : ℕ} (V : Matrix (Fin K) (Fin K) ℝ)
    (θ y : EuclideanSpace ℝ (Fin K)) : ℝ :=
  quadForm V (y - θ)

/-- PSE Result (15.2 weighted bias-variance decomposition).
Inverse-covariance weighted mean squared error `𝔼[(t(ω) - θ)' V⁻¹ (t(ω) - θ)]` (Definition 15.2). -/
def mse {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {K : ℕ}
    (V : Matrix (Fin K) (Fin K) ℝ) (θ : EuclideanSpace ℝ (Fin K))
    (t : Ω → EuclideanSpace ℝ (Fin K)) : ℝ :=
  ∫ ω, wloss V θ (t ω) ∂μ

/-- PSE Theorem 15.3.
Stein-rule shrinkage estimator `(1 - c / Q(x)) • x` (Definition 15.3, equation (15.5)). At
`x = 0`, `c / 0 = 0` gives `stein V c 0 = 0`. -/
def stein {K : ℕ} (V : Matrix (Fin K) (Fin K) ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin K)) : EuclideanSpace ℝ (Fin K) :=
  (1 - c / quadForm V x) • x

/-- PSE Theorem 15.3.
James-Stein shrinkage estimator `stein V (K - 2)` (Definition 15.4, equation (15.6)). -/
def js {K : ℕ} (V : Matrix (Fin K) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin K)) : EuclideanSpace ℝ (Fin K) :=
  stein V ((K : ℝ) - 2) x

/-- PSE Theorem 15.6.
Positive-part James-Stein estimator `max (1 - (K - 2) / Q(x)) 0 • x` (Definition 15.7). -/
def jsPlus {K : ℕ} (V : Matrix (Fin K) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin K)) : EuclideanSpace ℝ (Fin K) :=
  max (1 - ((K : ℝ) - 2) / quadForm V x) 0 • x

/-- PSE Result (15.3 fixed-weight shrinkage risk).
Noncentrality parameter `λ = θ' V⁻¹ θ` of the initial estimator's quadratic form. -/
def noncentrality {K : ℕ} (V : Matrix (Fin K) (Fin K) ℝ)
    (θ : EuclideanSpace ℝ (Fin K)) : ℝ :=
  quadForm V θ

/-- PSE Theorem 15.3.
Expected reciprocal quadratic form `J_K = ∫ (Q x)⁻¹ ∂N(θ, V)`. -/
def invQuadMoment {K : ℕ} (V : Matrix (Fin K) (Fin K) ℝ)
    (θ : EuclideanSpace ℝ (Fin K)) : ℝ :=
  ∫ x, (quadForm V x)⁻¹ ∂(multivariateGaussian θ V)

/-- PSE Theorem 15.5.
Poisson(`λ / 2`) mixture weight `w_i(λ) = exp(-λ / 2) * (λ / 2)^i / i!`. -/
def poissonWeight (lam : ℝ) (i : ℕ) : ℝ :=
  Real.exp (-lam / 2) * (lam / 2) ^ i / (i ! : ℝ)

/-- PSE Result (15.9 noncentral chi-square density recurrence).
Series representation (3.4) of the noncentral chi-square density:
`f_K(x, λ) = ∑' i, w_i(λ) * gammaPDFReal ((K + 2 * i) / 2) (1 / 2) x`. -/
def ncChiSqDensity (K : ℕ) (lam : ℝ) (x : ℝ) : ℝ :=
  ∑' i : ℕ, poissonWeight lam i * gammaPDFReal (((K : ℝ) + 2 * (i : ℝ)) / 2) (1 / 2) x

/-! ### Basic Quadratic Form Lemmas -/

/-- PSE Result (15.2 weighted bias-variance decomposition).
Dot-product representation `quadForm V x = x.ofLp ⬝ᵥ V⁻¹ *ᵥ x.ofLp`. -/
theorem quadForm_eq_dotProduct {K : ℕ} (V : Matrix (Fin K) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin K)) :
    quadForm V x = x.ofLp ⬝ᵥ V⁻¹ *ᵥ x.ofLp := by
  rw [quadForm, Matrix.inner_toEuclideanCLM]

/-- PSE Result (15.2 weighted bias-variance decomposition).
Nonnegativity `0 ≤ quadForm V x` when `V.PosDef`. -/
theorem quadForm_nonneg {K : ℕ} {V : Matrix (Fin K) (Fin K) ℝ} (hV : V.PosDef)
    (x : EuclideanSpace ℝ (Fin K)) :
    0 ≤ quadForm V x := by
  rw [quadForm_eq_dotProduct]
  exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hV.inv.posSemidef).2 x.ofLp

/-- PSE Result (15.2 weighted bias-variance decomposition).
Strict positivity `0 < quadForm V x` for `x ≠ 0` when `V.PosDef`. -/
theorem quadForm_pos {K : ℕ} {V : Matrix (Fin K) (Fin K) ℝ} (hV : V.PosDef)
    {x : EuclideanSpace ℝ (Fin K)} (hx : x ≠ 0) :
    0 < quadForm V x := by
  rw [quadForm_eq_dotProduct]
  have hx' : x.ofLp ≠ 0 := fun h => hx ((WithLp.ofLp_eq_zero 2).mp h)
  simpa using hV.inv.dotProduct_mulVec_pos hx'

/-- PSE Result (15.3 fixed-weight shrinkage risk).
Nonnegativity `0 ≤ noncentrality V θ` when `V.PosDef`. -/
theorem noncentrality_nonneg {K : ℕ} {V : Matrix (Fin K) (Fin K) ℝ} (hV : V.PosDef)
    (θ : EuclideanSpace ℝ (Fin K)) :
    0 ≤ noncentrality V θ :=
  quadForm_nonneg hV θ

/-- PSE Result (15.2 weighted bias-variance decomposition).
`quadForm V 0 = 0`. -/
@[simp]
theorem quadForm_zero {K : ℕ} (V : Matrix (Fin K) (Fin K) ℝ) :
    quadForm V 0 = 0 := by
  simp [quadForm]

/-- PSE Result (15.3 fixed-weight shrinkage risk).
Homogeneity `quadForm V (a • x) = a ^ 2 * quadForm V x`. -/
theorem quadForm_smul {K : ℕ} (V : Matrix (Fin K) (Fin K) ℝ) (a : ℝ)
    (x : EuclideanSpace ℝ (Fin K)) :
    quadForm V (a • x) = a ^ 2 * quadForm V x := by
  unfold quadForm
  rw [map_smul, real_inner_smul_left, real_inner_smul_right]
  ring

/-! ### Assumption 15.1 -/

/-- PSE Assumption (15.1 initial estimator).
Bundles an initial estimator `θhat : Ω → EuclideanSpace ℝ (Fin K)` with finite second moment
(`MemLp θhat 2 μ`), exact unbiasedness (`∫ ω, θhat ω ∂μ = θ`), covariance matrix `V`
(`V i j = cov[θhat · i, θhat · j; μ]`), and positive definiteness `V.PosDef`. -/
structure Assumption15_1 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {K : ℕ}
    (θ : EuclideanSpace ℝ (Fin K)) (V : Matrix (Fin K) (Fin K) ℝ)
    (θhat : Ω → EuclideanSpace ℝ (Fin K)) : Prop where
  memLp : MemLp θhat 2 μ
  unbiased : ∫ ω, θhat ω ∂μ = θ
  cov_eq : ∀ i j : Fin K, V i j = cov[fun ω => θhat ω i, fun ω => θhat ω j; μ]
  posDef : V.PosDef

/-- PSE Assumption (15.1 initial estimator).
Any Gaussian initial estimator `HasLaw θhat (multivariateGaussian θ V) μ` with `V.PosDef`
satisfies `Assumption15_1 μ θ V θhat`. -/
theorem Assumption15_1.of_hasLaw_multivariateGaussian
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {K : ℕ}
    {θ : EuclideanSpace ℝ (Fin K)} {V : Matrix (Fin K) (Fin K) ℝ} (hV : V.PosDef)
    {θhat : Ω → EuclideanSpace ℝ (Fin K)}
    (hlaw : HasLaw θhat (multivariateGaussian θ V) μ) :
    Assumption15_1 μ θ V θhat where
  memLp := hlaw.memLp IsGaussian.memLp_two_id
  unbiased := hlaw.integral_eq.trans integral_id_multivariateGaussian
  cov_eq := fun i j => by
    have hi : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin K) => x i) (μ.map θhat) :=
      (PiLp.continuous_apply 2 _ i).aestronglyMeasurable
    have hj : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin K) => x j) (μ.map θhat) :=
      (PiLp.continuous_apply 2 _ j).aestronglyMeasurable
    have hcov_map := covariance_map hi hj hlaw.aemeasurable
    rw [hlaw.map_eq, covariance_eval_multivariateGaussian hV.posSemidef i j] at hcov_map
    exact hcov_map
  posDef := hV

/-! ### Result 15.2 (Weighted Bias-Variance Decomposition) -/

/-- PSE Result (15.2 weighted bias-variance decomposition).
General weight-matrix form: for any `K × K` matrix `W` and any `L²` estimator `θt`,
`ω ↦ ⟪θt ω - θ, W (θt ω - θ)⟫` is integrable and its expectation equals
`⟪b, W b⟫ + Matrix.trace (W * covMatrix θt μ)` where `b = (∫ ω, θt ω ∂μ) - θ`. -/
theorem result_15_2_weighted_bias_variance_weight
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {K : ℕ}
    (W : Matrix (Fin K) (Fin K) ℝ) (θ : EuclideanSpace ℝ (Fin K))
    {θt : Ω → EuclideanSpace ℝ (Fin K)} (hθt : MemLp θt 2 μ) :
    let b : EuclideanSpace ℝ (Fin K) := (∫ ω, θt ω ∂μ) - θ
    Integrable (fun ω => ⟪θt ω - θ, Matrix.toEuclideanCLM (𝕜 := ℝ) W (θt ω - θ)⟫) μ ∧
      (∫ ω, ⟪θt ω - θ, Matrix.toEuclideanCLM (𝕜 := ℝ) W (θt ω - θ)⟫ ∂μ) =
        ⟪b, Matrix.toEuclideanCLM (𝕜 := ℝ) W b⟫ + Matrix.trace (W * covMatrix θt μ) := by
  intro b
  set m : EuclideanSpace ℝ (Fin K) := ∫ ω, θt ω ∂μ
  have hcoord : ∀ i : Fin K, MemLp (fun ω => θt ω i) 2 μ := hθt.eval_piLp
  have hm_coord : ∀ i : Fin K, m i = ∫ ω, θt ω i ∂μ := fun i => by
    let proj_i : EuclideanSpace ℝ (Fin K) →L[ℝ] ℝ := EuclideanSpace.proj i
    have hclm := proj_i.integral_comp_comm (hθt.integrable one_le_two)
    simpa [m, proj_i] using hclm.symm
  have hdiff_L2 : ∀ i : Fin K, MemLp (fun ω => θt ω i - θ i) 2 μ :=
    fun i => (hcoord i).sub (memLp_const (θ i))
  have hprod_int : ∀ i j : Fin K,
      Integrable (fun ω => W i j * ((θt ω i - θ i) * (θt ω j - θ j))) μ :=
    fun i j => ((hdiff_L2 i).integrable_mul (hdiff_L2 j)).const_mul (W i j)
  have hexpand : ∀ y : EuclideanSpace ℝ (Fin K),
      ⟪y, Matrix.toEuclideanCLM (𝕜 := ℝ) W y⟫ =
        ∑ i : Fin K, ∑ j : Fin K, W i j * (y i * y j) := by
    intro y
    rw [Matrix.inner_toEuclideanCLM]
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hfun_eq : (fun ω => ⟪θt ω - θ, Matrix.toEuclideanCLM (𝕜 := ℝ) W (θt ω - θ)⟫) =
      fun ω => ∑ i : Fin K, ∑ j : Fin K, W i j * ((θt ω i - θ i) * (θt ω j - θ j)) := by
    ext ω
    exact hexpand (θt ω - θ)
  have hint : Integrable (fun ω => ⟪θt ω - θ, Matrix.toEuclideanCLM (𝕜 := ℝ) W (θt ω - θ)⟫) μ := by
    rw [hfun_eq]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hprod_int i j
  refine ⟨hint, ?_⟩
  rw [hfun_eq, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hprod_int i j]
  have hterm : ∀ i j : Fin K,
      ∫ ω, W i j * ((θt ω i - θ i) * (θt ω j - θ j)) ∂μ =
        W i j * (b i * b j) + W i j * cov[fun ω => θt ω i, fun ω => θt ω j; μ] := by
    intro i j
    have hcen_i : Integrable (fun ω => θt ω i - m i) μ :=
      ((hcoord i).integrable one_le_two).sub (integrable_const (m i))
    have hcen_j : Integrable (fun ω => θt ω j - m j) μ :=
      ((hcoord j).integrable one_le_two).sub (integrable_const (m j))
    have hcov_int : Integrable (fun ω => (θt ω i - m i) * (θt ω j - m j)) μ :=
      ((hcoord i).sub (memLp_const (m i))).integrable_mul ((hcoord j).sub (memLp_const (m j)))
    have hzero_i : ∫ ω, (θt ω i - m i) ∂μ = 0 := by
      rw [integral_sub ((hcoord i).integrable one_le_two) (integrable_const (m i)),
        integral_const, probReal_univ, one_smul, hm_coord i, sub_self]
    have hzero_j : ∫ ω, (θt ω j - m j) ∂μ = 0 := by
      rw [integral_sub ((hcoord j).integrable one_le_two) (integrable_const (m j)),
        integral_const, probReal_univ, one_smul, hm_coord j, sub_self]
    have hinter_ij : ∫ ω, (θt ω i - θ i) * (θt ω j - θ j) ∂μ =
        b i * b j + cov[fun ω => θt ω i, fun ω => θt ω j; μ] := by
      have hsplit : (fun ω => (θt ω i - θ i) * (θt ω j - θ j)) =
          fun ω => ((θt ω i - m i) * (θt ω j - m j) + b j * (θt ω i - m i)) +
            (b i * (θt ω j - m j) + b i * b j) := by
        ext ω
        have hbi : b i = m i - θ i := rfl
        have hbj : b j = m j - θ j := rfl
        rw [hbi, hbj]
        ring
      rw [hsplit, integral_add (hcov_int.fun_add (hcen_i.const_mul (b j)))
          ((hcen_j.const_mul (b i)).fun_add (integrable_const (b i * b j))),
        integral_add hcov_int (hcen_i.const_mul (b j)),
        integral_add (hcen_j.const_mul (b i)) (integrable_const (b i * b j)),
        integral_const_mul, integral_const_mul, hzero_i, hzero_j,
        integral_const, probReal_univ, one_smul]
      have hcov_def : cov[fun ω => θt ω i, fun ω => θt ω j; μ] =
          ∫ ω, (θt ω i - m i) * (θt ω j - m j) ∂μ := by
        rw [covariance, hm_coord i, hm_coord j]
      rw [← hcov_def]
      ring
    rw [integral_const_mul, hinter_ij]
    ring
  simp_rw [integral_finsetSum _ fun j _ => hprod_int _ j, hterm, Finset.sum_add_distrib]
  congr 1
  · exact (hexpand b).symm
  · rw [Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [covMatrix, Matrix.of_apply, covariance_comm]

/-- PSE Result (15.2 weighted bias-variance decomposition).
For any `L²` vector estimator `θt` and positive-definite `V`, the `V⁻¹`-weighted loss is
integrable and `mse μ V θ θt = ⟪b, V⁻¹ b⟫ + Matrix.trace (V⁻¹ * C)`, where `b = μ[θt] - θ`
and `C i j = cov[θt · i, θt · j; μ]`. -/
theorem result_15_2_weighted_bias_variance
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {K : ℕ}
    {V : Matrix (Fin K) (Fin K) ℝ} (_hV : V.PosDef) (θ : EuclideanSpace ℝ (Fin K))
    {θt : Ω → EuclideanSpace ℝ (Fin K)} (hθt : MemLp θt 2 μ) :
    let b : EuclideanSpace ℝ (Fin K) := (∫ ω, θt ω ∂μ) - θ
    let C : Matrix (Fin K) (Fin K) ℝ :=
      Matrix.of fun i j => cov[fun ω => θt ω i, fun ω => θt ω j; μ]
    Integrable (fun ω => wloss V θ (θt ω)) μ ∧
      mse μ V θ θt =
        ⟪b, Matrix.toEuclideanCLM (𝕜 := ℝ) V⁻¹ b⟫ + Matrix.trace (V⁻¹ * C) :=
  result_15_2_weighted_bias_variance_weight V⁻¹ θ hθt

/-! ### Theorem 15.1 -/

/-- PSE Theorem 15.1.
Under `Assumption15_1`, the `V⁻¹`-weighted MSE of the initial estimator `θhat` equals `K`. -/
theorem theorem_15_1
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {K : ℕ}
    {θ : EuclideanSpace ℝ (Fin K)} {V : Matrix (Fin K) (Fin K) ℝ}
    {θhat : Ω → EuclideanSpace ℝ (Fin K)} (hA : Assumption15_1 μ θ V θhat) :
    mse μ V θ θhat = (K : ℝ) := by
  have hdecomp := (result_15_2_weighted_bias_variance hA.posDef θ hA.memLp).2
  have hC : (Matrix.of fun i j => cov[fun ω => θhat ω i, fun ω => θhat ω j; μ]) = V := by
    ext i j
    exact (hA.cov_eq i j).symm
  have hb : (∫ ω, θhat ω ∂μ) - θ = 0 := sub_eq_zero.mpr hA.unbiased
  have hdet : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp hA.posDef.isUnit
  rw [hdecomp, hb, hC, map_zero, inner_zero_left, zero_add,
    Matrix.nonsing_inv_mul V hdet, Matrix.trace_one, Fintype.card_fin]

/-! ### Result 15.3 (Fixed-Weight Shrinkage Risk) -/

/-- PSE Result (15.3 fixed-weight shrinkage risk).
Under `Assumption15_1`, for every deterministic weight `w : ℝ`, the fixed-weight shrinkage
estimator `ω ↦ (1 - w) • θhat ω` has `V⁻¹`-weighted MSE `w² * λ + (1 - w)² * K`, where
`λ = noncentrality V θ = θ' V⁻¹ θ`. -/
theorem result_15_3_fixed_weight_shrinkage_risk
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {K : ℕ}
    {θ : EuclideanSpace ℝ (Fin K)} {V : Matrix (Fin K) (Fin K) ℝ}
    {θhat : Ω → EuclideanSpace ℝ (Fin K)} (hA : Assumption15_1 μ θ V θhat) (w : ℝ) :
    mse μ V θ (fun ω => (1 - w) • θhat ω) =
      w ^ 2 * noncentrality V θ + (1 - w) ^ 2 * (K : ℝ) := by
  have hmem : MemLp (fun ω => (1 - w) • θhat ω) 2 μ := hA.memLp.const_smul (1 - w)
  have hdecomp := (result_15_2_weighted_bias_variance hA.posDef θ hmem).2
  have hbias : (∫ ω, (1 - w) • θhat ω ∂μ) - θ = (-w) • θ := by
    rw [integral_smul, hA.unbiased]
    ext i
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hcov : (Matrix.of fun i j =>
      cov[fun ω => ((1 - w) • θhat ω) i, fun ω => ((1 - w) • θhat ω) j; μ]) =
      (1 - w) ^ 2 • V := by
    ext i j
    simp only [of_apply, PiLp.smul_apply, smul_eq_mul, Matrix.smul_apply]
    rw [covariance_const_mul_left, covariance_const_mul_right, ← hA.cov_eq i j]
    ring
  have hdet : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp hA.posDef.isUnit
  rw [hdecomp, hbias, hcov]
  change quadForm V ((-w) • θ) + Matrix.trace (V⁻¹ * ((1 - w) ^ 2 • V)) =
    w ^ 2 * noncentrality V θ + (1 - w) ^ 2 * (K : ℝ)
  rw [quadForm_smul, Matrix.mul_smul, Matrix.nonsing_inv_mul V hdet, Matrix.trace_smul,
    Matrix.trace_one, Fintype.card_fin]
  unfold noncentrality
  simp only [smul_eq_mul]
  ring

/-! ### Theorem 15.2 (Optimal Fixed Weight) -/

/-- PSE Theorem 15.2.
Part 1: under `Assumption15_1` and `0 < K`, if `0 < w` and `w < 2 * K / (K + λ)`, then
`mse μ V θ (fun ω => (1 - w) • θhat ω) < mse μ V θ θhat` (`= K`). -/
theorem theorem_15_2_part1
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {K : ℕ}
    (hK : 0 < K) {θ : EuclideanSpace ℝ (Fin K)} {V : Matrix (Fin K) (Fin K) ℝ}
    {θhat : Ω → EuclideanSpace ℝ (Fin K)} (hA : Assumption15_1 μ θ V θhat)
    {w : ℝ} (hw0 : 0 < w) (hw1 : w < 2 * (K : ℝ) / ((K : ℝ) + noncentrality V θ)) :
    mse μ V θ (fun ω => (1 - w) • θhat ω) < mse μ V θ θhat := by
  rw [result_15_3_fixed_weight_shrinkage_risk hA w, theorem_15_1 hA]
  set lam := noncentrality V θ
  have hlam : 0 ≤ lam := noncentrality_nonneg hA.posDef θ
  have hKr : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hden : 0 < (K : ℝ) + lam := by linarith
  have hw_mul : w * ((K : ℝ) + lam) < 2 * (K : ℝ) := (lt_div_iff₀ hden).mp hw1
  nlinarith [mul_pos hw0 (sub_pos.mpr hw_mul)]

/-- PSE Theorem 15.2.
Part 2: under `Assumption15_1` and `0 < K`, the shrinkage weight `w₀ = K / (K + λ)` globally
minimizes `mse μ V θ (fun ω => (1 - w) • θhat ω)` over all `w : ℝ`. -/
theorem theorem_15_2_part2
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {K : ℕ}
    (hK : 0 < K) {θ : EuclideanSpace ℝ (Fin K)} {V : Matrix (Fin K) (Fin K) ℝ}
    {θhat : Ω → EuclideanSpace ℝ (Fin K)} (hA : Assumption15_1 μ θ V θhat) (w : ℝ) :
    let w₀ : ℝ := (K : ℝ) / ((K : ℝ) + noncentrality V θ)
    mse μ V θ (fun ω => (1 - w₀) • θhat ω) ≤ mse μ V θ (fun ω => (1 - w) • θhat ω) := by
  intro w₀
  rw [result_15_3_fixed_weight_shrinkage_risk hA w₀,
    result_15_3_fixed_weight_shrinkage_risk hA w]
  have hlam : 0 ≤ noncentrality V θ := noncentrality_nonneg hA.posDef θ
  have hKr : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hden : 0 < (K : ℝ) + noncentrality V θ := by linarith
  have hsq : w ^ 2 * noncentrality V θ + (1 - w) ^ 2 * (K : ℝ) -
      (w₀ ^ 2 * noncentrality V θ + (1 - w₀) ^ 2 * (K : ℝ)) =
      ((K : ℝ) + noncentrality V θ) * (w - w₀) ^ 2 := by
    dsimp only [w₀]
    field_simp [hden.ne']
    ring
  nlinarith [sq_nonneg (w - w₀)]

/-- PSE Theorem 15.2.
Part 3: under `Assumption15_1` and `0 < K`, at `w₀ = K / (K + λ)` the minimized MSE equals
`K * λ / (K + λ)`. -/
theorem theorem_15_2_part3
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {K : ℕ}
    (hK : 0 < K) {θ : EuclideanSpace ℝ (Fin K)} {V : Matrix (Fin K) (Fin K) ℝ}
    {θhat : Ω → EuclideanSpace ℝ (Fin K)} (hA : Assumption15_1 μ θ V θhat) :
    let w₀ : ℝ := (K : ℝ) / ((K : ℝ) + noncentrality V θ)
    mse μ V θ (fun ω => (1 - w₀) • θhat ω) =
      (K : ℝ) * noncentrality V θ / ((K : ℝ) + noncentrality V θ) := by
  intro w₀
  rw [result_15_3_fixed_weight_shrinkage_risk hA w₀]
  have hlam : 0 ≤ noncentrality V θ := noncentrality_nonneg hA.posDef θ
  have hKr : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hden : 0 < (K : ℝ) + noncentrality V θ := by linarith
  dsimp only [w₀]
  field_simp [hden.ne']
  ring

/-- PSE Theorem 15.2.
Combined statement of Theorem 15.2 under `Assumption15_1` and `0 < K`:
(1) strict improvement over `θhat` for `0 < w < 2 * K / (K + λ)`,
(2) global minimization by `w₀ = K / (K + λ)` over `w : ℝ`, and
(3) minimized MSE `K * λ / (K + λ)`. -/
theorem theorem_15_2
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {K : ℕ}
    (hK : 0 < K) {θ : EuclideanSpace ℝ (Fin K)} {V : Matrix (Fin K) (Fin K) ℝ}
    {θhat : Ω → EuclideanSpace ℝ (Fin K)} (hA : Assumption15_1 μ θ V θhat) :
    let lam : ℝ := noncentrality V θ
    let w₀ : ℝ := (K : ℝ) / ((K : ℝ) + lam)
    (∀ w : ℝ, 0 < w → w < 2 * (K : ℝ) / ((K : ℝ) + lam) →
      mse μ V θ (fun ω => (1 - w) • θhat ω) < mse μ V θ θhat) ∧
    (∀ w : ℝ, mse μ V θ (fun ω => (1 - w₀) • θhat ω) ≤
      mse μ V θ (fun ω => (1 - w) • θhat ω)) ∧
    mse μ V θ (fun ω => (1 - w₀) • θhat ω) = (K : ℝ) * lam / ((K : ℝ) + lam) :=
  ⟨fun _ hw0 hw1 => theorem_15_2_part1 hK hA hw0 hw1,
   theorem_15_2_part2 hK hA,
   theorem_15_2_part3 hK hA⟩

/-- PSE Theorem 15.2.
Part 1 as an equivalence: under `Assumption15_1` and `0 < K`, the fixed-weight shrinkage
estimator `(1 - w) • θhat` has strictly smaller weighted MSE than `θhat` if and only if
`0 < w < 2 * K / (K + λ)`. -/
theorem theorem_15_2_part1_iff
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {K : ℕ}
    (hK : 0 < K) {θ : EuclideanSpace ℝ (Fin K)} {V : Matrix (Fin K) (Fin K) ℝ}
    {θhat : Ω → EuclideanSpace ℝ (Fin K)} (hA : Assumption15_1 μ θ V θhat) (w : ℝ) :
    mse μ V θ (fun ω => (1 - w) • θhat ω) < mse μ V θ θhat ↔
      0 < w ∧ w < 2 * (K : ℝ) / ((K : ℝ) + noncentrality V θ) := by
  rw [result_15_3_fixed_weight_shrinkage_risk hA w, theorem_15_1 hA]
  have hlam : 0 ≤ noncentrality V θ := noncentrality_nonneg hA.posDef θ
  have hKr : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hden : 0 < (K : ℝ) + noncentrality V θ := by linarith
  rw [lt_div_iff₀ hden]
  have key : w ^ 2 * noncentrality V θ + (1 - w) ^ 2 * (K : ℝ) - K =
      w * (w * ((K : ℝ) + noncentrality V θ) - 2 * K) := by ring
  constructor
  · intro h
    have hneg : w * (w * ((K : ℝ) + noncentrality V θ) - 2 * K) < 0 := by linarith
    rcases lt_trichotomy w 0 with hw | hw | hw
    · exfalso
      have h1 : w * ((K : ℝ) + noncentrality V θ) < 0 := mul_neg_of_neg_of_pos hw hden
      have h2 : w * ((K : ℝ) + noncentrality V θ) - 2 * K < 0 := by linarith
      have h3 := mul_pos_of_neg_of_neg hw h2
      linarith
    · subst hw
      simp at hneg
    · refine ⟨hw, ?_⟩
      by_contra hc0
      have hc := not_lt.mp hc0
      have h3 : 0 ≤ w * (w * ((K : ℝ) + noncentrality V θ) - 2 * K) :=
        mul_nonneg hw.le (by linarith)
      linarith
  · rintro ⟨hw0, hw1⟩
    nlinarith [mul_pos hw0 (sub_pos.mpr hw1)]

/-- PSE Theorem 15.2.
Part 2 with uniqueness: under `Assumption15_1` and `0 < K`, every weight `w ≠ w₀ = K / (K + λ)`
has strictly larger weighted MSE than `w₀`, so `w₀` is the unique global minimizer over `ℝ`. -/
theorem theorem_15_2_part2_unique
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {K : ℕ}
    (hK : 0 < K) {θ : EuclideanSpace ℝ (Fin K)} {V : Matrix (Fin K) (Fin K) ℝ}
    {θhat : Ω → EuclideanSpace ℝ (Fin K)} (hA : Assumption15_1 μ θ V θhat) {w : ℝ}
    (hw : w ≠ (K : ℝ) / ((K : ℝ) + noncentrality V θ)) :
    mse μ V θ (fun ω => (1 - (K : ℝ) / ((K : ℝ) + noncentrality V θ)) • θhat ω) <
      mse μ V θ (fun ω => (1 - w) • θhat ω) := by
  rw [result_15_3_fixed_weight_shrinkage_risk hA, result_15_3_fixed_weight_shrinkage_risk hA w]
  have hlam : 0 ≤ noncentrality V θ := noncentrality_nonneg hA.posDef θ
  have hKr : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hden : 0 < (K : ℝ) + noncentrality V θ := by linarith
  set w₀ : ℝ := (K : ℝ) / ((K : ℝ) + noncentrality V θ) with hw₀
  have hsq : w ^ 2 * noncentrality V θ + (1 - w) ^ 2 * (K : ℝ) -
      (w₀ ^ 2 * noncentrality V θ + (1 - w₀) ^ 2 * (K : ℝ)) =
      ((K : ℝ) + noncentrality V θ) * (w - w₀) ^ 2 := by
    rw [hw₀]
    field_simp [hden.ne']
    ring
  have hpos : 0 < (w - w₀) ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.mpr hw)))
  nlinarith [mul_pos hden hpos]

end Hansen_PSE.Ch15
