import StatLean.CausalInference.Observational.SelectionBias
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Function.AEEqFun
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.CondVar
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Conditional
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.Variance

/-!
ECON Chapter 2, Part B: Best Linear Projection, FWL, OVB, Random Coefficients,
Potential Outcomes, CIA, and Conditional Expectation Identification (Sections 2.18-2.32).
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Matrix Finset StatLean.CausalInference
open scoped ENNReal NNReal Topology

namespace Hansen_METRICS.Ch02

/-! ### Population Linear Projection Definitions and Assumption 2.1 -/

/-- ECON Result (2.18 explicit linear projection).
Population regressor Gram matrix `Q_{XX} = 𝔼[X X']` with `(i, j)` entry `∫ ω, X ω i * X ω j ∂μ`. -/
def gramMatrix {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ι → ℝ) :
    Matrix ι ι ℝ :=
  Matrix.of fun i j => ∫ ω, X ω i * X ω j ∂μ

/-- ECON Result (2.22 regression coefficient sub-vectors).
Population cross-moment matrix `Q_{XZ} = 𝔼[X Z']` with `(i, j)` entry `∫ ω, X ω i * Z ω j ∂μ`. -/
def crossMatrix {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → ι₁ → ℝ) (Z : Ω → ι₂ → ℝ) : Matrix ι₁ ι₂ ℝ :=
  Matrix.of fun i j => ∫ ω, X ω i * Z ω j ∂μ

/-- ECON Result (2.18 explicit linear projection).
Population regressor-outcome cross-moment vector `Q_{XY} = 𝔼[X Y]` with `i`-th entry
`∫ ω, X ω i * Y ω ∂μ`. -/
def crossMoment {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → ι → ℝ) (Y : Ω → ℝ) : ι → ℝ :=
  fun i => ∫ ω, X ω i * Y ω ∂μ

/-- ECON Result (2.18 explicit linear projection).
Population best linear projection coefficient `β = (𝔼[X X'])⁻¹ 𝔼[X Y]` (Definition 2.5). -/
def blpCoef {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    (μ : Measure Ω) (X : Ω → ι → ℝ) (Y : Ω → ℝ) : ι → ℝ :=
  (gramMatrix μ X)⁻¹ *ᵥ crossMoment μ X Y

/-- ECON Result (2.18 explicit linear projection).
Population mean squared linear prediction error `S(b) = 𝔼[(Y - X' b)²]` (Definition 2.5). -/
def blpSqError {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) (X : Ω → ι → ℝ) (Y : Ω → ℝ) (b : ι → ℝ) : ℝ :=
  ∫ ω, (Y ω - X ω ⬝ᵥ b) ^ 2 ∂μ

/-- ECON Result (2.18 projection error orthogonality).
Population linear projection error `e = Y - X' β` where `β = blpCoef μ X Y`. -/
def blpError {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    (μ : Measure Ω) (X : Ω → ι → ℝ) (Y : Ω → ℝ) : Ω → ℝ :=
  fun ω => Y ω - X ω ⬝ᵥ blpCoef μ X Y

/-- ECON Theorem 2.10.
Population covariance matrix `var[X]` with `(i, j)` entry `cov[X · i, X · j; μ]`. -/
def covMat {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ι → ℝ) :
    Matrix ι ι ℝ :=
  Matrix.of fun i j => cov[fun ω => X ω i, fun ω => X ω j; μ]

/-- ECON Theorem 2.10.
Population cross-covariance vector `cov(X, Y)` with `i`-th entry `cov[X · i, Y; μ]`. -/
def covVec {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → ι → ℝ) (Y : Ω → ℝ) : ι → ℝ :=
  fun i => cov[fun ω => X ω i, Y; μ]

/-- ECON Assumption 2.1.
Population linear projection assumptions: `Y ∈ L²(μ)`, each coordinate `X · i ∈ L²(μ)`,
and the regressor second-moment matrix `Q_{XX} = 𝔼[X X']` (`gramMatrix μ X`) is positive
definite. -/
structure Assumption2_1 {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    (μ : Measure Ω) (X : Ω → ι → ℝ) (Y : Ω → ℝ) : Prop where
  memLp_Y : MemLp Y 2 μ
  memLp_X : ∀ i : ι, MemLp (fun ω => X ω i) 2 μ
  posDef_gram : (gramMatrix μ X).PosDef

/-! ### Internal Helpers for Moments and Matrix Algebra -/

private lemma integrable_mul_of_memLp_two {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun ω => f ω * g ω) μ :=
  hf.integrable_mul hg

private lemma memLp_dotProduct {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω}
    {X : Ω → ι → ℝ} {p : ℝ≥0∞} (hX : ∀ i : ι, MemLp (fun ω => X ω i) p μ) (b : ι → ℝ) :
    MemLp (fun ω => X ω ⬝ᵥ b) p μ := by
  simp only [dotProduct]
  exact memLp_finsetSum Finset.univ fun i _ => (hX i).mul_const (b i)

private lemma mulVec_inv_mulVec_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℝ} (hC : C.PosDef) (v : ι → ℝ) :
    C *ᵥ (C⁻¹ *ᵥ v) = v := by
  have hdet : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det C).mp hC.isUnit
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv C hdet, Matrix.one_mulVec]

private lemma inv_mulVec_mulVec_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℝ} (hC : C.PosDef) (v : ι → ℝ) :
    C⁻¹ *ᵥ (C *ᵥ v) = v := by
  have hdet : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det C).mp hC.isUnit
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul C hdet, Matrix.one_mulVec]

private lemma sumElim_dotProduct_sumElim {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (u₁ v₁ : ι₁ → ℝ) (u₂ v₂ : ι₂ → ℝ) :
    Sum.elim u₁ u₂ ⬝ᵥ Sum.elim v₁ v₂ = u₁ ⬝ᵥ v₁ + u₂ ⬝ᵥ v₂ := by
  simp [dotProduct, Fintype.sum_sum_type]

/-- ECON Assumption 2.1.
Under coordinatewise `L²(μ)` integrability, `gramMatrix μ X` is symmetric, satisfies the
quadratic-form identity `c ⬝ᵥ (Q *ᵥ c) = ∫ (X ⬝ᵥ c)² ∂μ`, and is positive semidefinite. -/
theorem gramMatrix_posSemidef {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {μ : Measure Ω} {X : Ω → ι → ℝ} (hX : ∀ i : ι, MemLp (fun ω => X ω i) 2 μ) :
    (gramMatrix μ X).transpose = gramMatrix μ X ∧
      (∀ c : ι → ℝ, c ⬝ᵥ (gramMatrix μ X *ᵥ c) = ∫ ω, (X ω ⬝ᵥ c) ^ 2 ∂μ) ∧
      (gramMatrix μ X).PosSemidef := by
  have hsymm : (gramMatrix μ X).transpose = gramMatrix μ X := by
    ext i j
    simp only [transpose_apply, gramMatrix, of_apply]
    exact integral_congr_ae (ae_of_all μ fun ω => mul_comm _ _)
  have hquad : ∀ c : ι → ℝ, c ⬝ᵥ (gramMatrix μ X *ᵥ c) = ∫ ω, (X ω ⬝ᵥ c) ^ 2 ∂μ := by
    intro c
    have hexp : ∀ ω, (X ω ⬝ᵥ c) ^ 2 = ∑ i : ι, ∑ j : ι, c i * c j * (X ω i * X ω j) := by
      intro ω
      simp only [dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    simp_rw [hexp]
    rw [integral_finsetSum Finset.univ fun i _ =>
      integrable_finsetSum Finset.univ fun j _ =>
        (integrable_mul_of_memLp_two (hX i) (hX j)).const_mul (c i * c j)]
    simp only [dotProduct, mulVec, gramMatrix, of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum Finset.univ fun j _ =>
      (integrable_mul_of_memLp_two (hX i) (hX j)).const_mul (c i * c j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul]
    ring
  refine ⟨hsymm, hquad, ?_⟩
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun c => ?_⟩
  · rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
  · simp only [star_trivial, hquad c]
    exact integral_nonneg fun ω => sq_nonneg _

/-! ### Sections 2.18-2.20: Best Linear Predictor, Normal Equations, and Error Variance -/

/-- ECON Result (2.18 minimization of a quadratic function).
For a positive definite matrix `C`, the quadratic function
`f x = a - 2 * (b ⬝ᵥ x) + x ⬝ᵥ (C *ᵥ x)` satisfies `f (C⁻¹ *ᵥ b) = a - b ⬝ᵥ (C⁻¹ *ᵥ b)`,
the completing-the-square identity `f x = f (C⁻¹ *ᵥ b) + (x - C⁻¹ *ᵥ b) ⬝ᵥ (C *ᵥ (x - C⁻¹ *ᵥ b))`,
and is strictly minimized at `x₀ = C⁻¹ *ᵥ b` (`∀ x ≠ x₀, f x₀ < f x`). -/
theorem result_2_18_minimization_quadratic_function {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ℝ) (b : ι → ℝ) {C : Matrix ι ι ℝ} (hC : C.PosDef) :
    let f : (ι → ℝ) → ℝ := fun x => a - 2 * (b ⬝ᵥ x) + x ⬝ᵥ (C *ᵥ x)
    let x₀ : ι → ℝ := C⁻¹ *ᵥ b
    (f x₀ = a - b ⬝ᵥ (C⁻¹ *ᵥ b)) ∧
      (∀ x : ι → ℝ, f x = f x₀ + (x - x₀) ⬝ᵥ (C *ᵥ (x - x₀))) ∧
      (∀ x : ι → ℝ, x ≠ x₀ → f x₀ < f x) := by
  intro f x₀
  have hCsym : Cᵀ = C := by
    have h := hC.isHermitian
    rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] at h
  have hCx₀ : C *ᵥ x₀ = b := mulVec_inv_mulVec_of_posDef hC b
  have hsym_bilin : ∀ u v : ι → ℝ, u ⬝ᵥ (C *ᵥ v) = v ⬝ᵥ (C *ᵥ u) := by
    intro u v
    rw [dotProduct_mulVec, ← mulVec_transpose, hCsym, dotProduct_comm]
  have hfx₀ : f x₀ = a - b ⬝ᵥ x₀ := by
    dsimp only [f]
    have h1 : x₀ ⬝ᵥ (C *ᵥ x₀) = b ⬝ᵥ x₀ := by rw [hCx₀, dotProduct_comm]
    linarith
  have hcomp : ∀ x : ι → ℝ, f x = f x₀ + (x - x₀) ⬝ᵥ (C *ᵥ (x - x₀)) := by
    intro x
    rw [hfx₀]
    dsimp only [f]
    rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hCx₀,
      hsym_bilin x₀ x, hCx₀, dotProduct_comm x b, dotProduct_comm x₀ b]
    ring
  refine ⟨hfx₀, hcomp, fun x hx => ?_⟩
  rw [hcomp x]
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hC).2 (sub_ne_zero.mpr hx)
  simp only [star_trivial] at hpos
  linarith

private lemma blpSqError_eq_quadratic {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {μ : Measure Ω} {X : Ω → ι → ℝ} {Y : Ω → ℝ}
    (hY : MemLp Y 2 μ) (hX : ∀ i : ι, MemLp (fun ω => X ω i) 2 μ) (b : ι → ℝ) :
    blpSqError μ X Y b =
      (∫ ω, Y ω ^ 2 ∂μ) - 2 * (crossMoment μ X Y ⬝ᵥ b) + b ⬝ᵥ (gramMatrix μ X *ᵥ b) := by
  have hXb : MemLp (fun ω => X ω ⬝ᵥ b) 2 μ := memLp_dotProduct hX b
  have hY2 : Integrable (fun ω => Y ω ^ 2) μ := hY.integrable_sq
  have hXb2 : Integrable (fun ω => (X ω ⬝ᵥ b) ^ 2) μ := hXb.integrable_sq
  have hYXb : Integrable (fun ω => 2 * (Y ω * (X ω ⬝ᵥ b))) μ :=
    (integrable_mul_of_memLp_two hY hXb).const_mul 2
  have hY2_sub : Integrable (fun ω => Y ω ^ 2 - 2 * (Y ω * (X ω ⬝ᵥ b))) μ := hY2.sub hYXb
  have hexp : (fun ω => (Y ω - X ω ⬝ᵥ b) ^ 2) =
      fun ω => (Y ω ^ 2 - 2 * (Y ω * (X ω ⬝ᵥ b))) + (X ω ⬝ᵥ b) ^ 2 := by
    ext ω; ring
  rw [blpSqError, hexp, integral_add hY2_sub hXb2, integral_sub hY2 hYXb,
    integral_const_mul]
  have hcross : ∫ ω, Y ω * (X ω ⬝ᵥ b) ∂μ = crossMoment μ X Y ⬝ᵥ b := by
    have hsum : (fun ω => Y ω * (X ω ⬝ᵥ b)) = fun ω => ∑ i : ι, (X ω i * Y ω) * b i := by
      ext ω
      simp only [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsum, integral_finsetSum Finset.univ fun i _ =>
      (integrable_mul_of_memLp_two (hX i) hY).mul_const (b i)]
    simp only [dotProduct, crossMoment]
    refine Finset.sum_congr rfl fun i _ => integral_mul_const (b i) _
  have hquad := (gramMatrix_posSemidef hX).2.1 b
  rw [hcross, ← hquad]

/-- ECON Result (2.18 explicit linear projection).
Under `Assumption 2.1`, the population mean squared error satisfies the Pythagorean decomposition
`S(b) = S(β) + (b - β)' Q_{XX} (b - β)` for all `b`, and `β = Q_{XX}⁻¹ Q_{XY}` (`blpCoef μ X Y`)
is the unique global minimizer (`∀ b ≠ β, S(β) < S(b)`). -/
theorem result_2_18_explicit_linear_projection {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {μ : Measure Ω}
    {X : Ω → ι → ℝ} {Y : Ω → ℝ} (hA : Assumption2_1 μ X Y) :
    (∀ b : ι → ℝ,
      blpSqError μ X Y b =
        blpSqError μ X Y (blpCoef μ X Y) +
          (b - blpCoef μ X Y) ⬝ᵥ (gramMatrix μ X *ᵥ (b - blpCoef μ X Y))) ∧
      (∀ b : ι → ℝ, b ≠ blpCoef μ X Y →
        blpSqError μ X Y (blpCoef μ X Y) < blpSqError μ X Y b) := by
  have hmin := result_2_18_minimization_quadratic_function
    (∫ ω, Y ω ^ 2 ∂μ) (crossMoment μ X Y) hA.posDef_gram
  rcases hmin with ⟨_, hcomp, hstrict⟩
  refine ⟨fun b => ?_, fun b hb => ?_⟩
  · rw [blpSqError_eq_quadratic hA.memLp_Y hA.memLp_X b,
      blpSqError_eq_quadratic hA.memLp_Y hA.memLp_X (blpCoef μ X Y)]
    exact hcomp b
  · rw [blpSqError_eq_quadratic hA.memLp_Y hA.memLp_X b,
      blpSqError_eq_quadratic hA.memLp_Y hA.memLp_X (blpCoef μ X Y)]
    exact hstrict b hb

/-- ECON Result (2.18 projection error orthogonality).
Under `Assumption 2.1`, the projection error `e = Y - X' β` is orthogonal to every regressor:
`∀ i, ∫ ω, X ω i * (Y ω - X ω ⬝ᵥ blpCoef μ X Y) ∂μ = 0`. -/
theorem result_2_18_projection_error_orthogonality {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {μ : Measure Ω}
    {X : Ω → ι → ℝ} {Y : Ω → ℝ} (hA : Assumption2_1 μ X Y) :
    ∀ i : ι, ∫ ω, X ω i * (Y ω - X ω ⬝ᵥ blpCoef μ X Y) ∂μ = 0 := by
  intro i
  let β := blpCoef μ X Y
  have hXb : MemLp (fun ω => X ω ⬝ᵥ β) 2 μ := memLp_dotProduct hA.memLp_X β
  have hXY : Integrable (fun ω => X ω i * Y ω) μ :=
    integrable_mul_of_memLp_two (hA.memLp_X i) hA.memLp_Y
  have hXXb : Integrable (fun ω => X ω i * (X ω ⬝ᵥ β)) μ :=
    integrable_mul_of_memLp_two (hA.memLp_X i) hXb
  have hsub : (fun ω => X ω i * (Y ω - X ω ⬝ᵥ β)) =
      fun ω => X ω i * Y ω - X ω i * (X ω ⬝ᵥ β) := by
    ext ω; ring
  rw [hsub, integral_sub hXY hXXb]
  have hsum : (fun ω => X ω i * (X ω ⬝ᵥ β)) = fun ω => ∑ j : ι, (X ω i * X ω j) * β j := by
    ext ω
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
  have hint_sum : ∫ ω, X ω i * (X ω ⬝ᵥ β) ∂μ = (gramMatrix μ X *ᵥ β) i := by
    rw [hsum, integral_finsetSum Finset.univ fun j _ =>
      (integrable_mul_of_memLp_two (hA.memLp_X i) (hA.memLp_X j)).mul_const (β j)]
    simp only [mulVec, dotProduct, gramMatrix, of_apply]
    refine Finset.sum_congr rfl fun j _ => integral_mul_const (β j) _
  rw [hint_sum]
  dsimp only [β, blpCoef]
  rw [mulVec_inv_mulVec_of_posDef hA.posDef_gram (crossMoment μ X Y)]
  simp [crossMoment]

/-- ECON Result (2.18 mean-zero projection error with a constant).
Under `Assumption 2.1` on a probability space, if some regressor coordinate equals `1` almost
surely (`∃ j, ∀ᵐ ω ∂μ, X ω j = 1`), then the projection error `e = Y - X' β` has mean zero and
zero covariance with every regressor coordinate. -/
theorem result_2_18_mean_zero_projection_error {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ι → ℝ} {Y : Ω → ℝ} (hA : Assumption2_1 μ X Y)
    (hconst : ∃ j : ι, ∀ᵐ ω ∂μ, X ω j = 1) :
    (∫ ω, blpError μ X Y ω ∂μ = 0) ∧
      (∀ i : ι, cov[fun ω => X ω i, blpError μ X Y; μ] = 0) := by
  rcases hconst with ⟨j, hj⟩
  have horth := result_2_18_projection_error_orthogonality hA
  have he_memLp : MemLp (blpError μ X Y) 2 μ :=
    hA.memLp_Y.sub (memLp_dotProduct hA.memLp_X (blpCoef μ X Y))
  have hmean : ∫ ω, blpError μ X Y ω ∂μ = 0 := by
    have hae : blpError μ X Y =ᵐ[μ] fun ω => X ω j * blpError μ X Y ω := by
      filter_upwards [hj] with ω hω
      simp [blpError, hω]
    rw [integral_congr_ae hae]
    exact horth j
  refine ⟨hmean, fun i => ?_⟩
  rw [covariance_eq_sub (hA.memLp_X i) he_memLp]
  change (∫ ω, X ω i * (Y ω - X ω ⬝ᵥ blpCoef μ X Y) ∂μ) -
    (∫ ω, X ω i ∂μ) * (∫ ω, blpError μ X Y ω ∂μ) = 0
  rw [horth i, hmean, mul_zero, sub_zero]

/-- ECON Theorem 2.9.
Properties of the population linear projection model under `Assumption 2.1`:
(1) `X · i * X · j` and `X · i * Y` are integrable.
(2-3) `β = blpCoef μ X Y` uniquely minimizes `blpSqError μ X Y`.
(4) `e = blpError μ X Y ∈ L²(μ)` and `∫ X · i * e = 0`.
(5) If `X` contains an a.s. unit regressor, `∫ e = 0` and `cov[X · i, e; μ] = 0`.
(6) For any `r ≥ 2`, `Y ∈ Lʳ(μ)` and `∀ i, X · i ∈ Lʳ(μ)` imply `e ∈ Lʳ(μ)`. -/
theorem theorem_2_9 {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ι → ℝ} {Y : Ω → ℝ} (hA : Assumption2_1 μ X Y) :
    (∀ i j : ι, Integrable (fun ω => X ω i * X ω j) μ) ∧
      (∀ i : ι, Integrable (fun ω => X ω i * Y ω) μ) ∧
      (∀ b : ι → ℝ, b ≠ blpCoef μ X Y →
        blpSqError μ X Y (blpCoef μ X Y) < blpSqError μ X Y b) ∧
      MemLp (blpError μ X Y) 2 μ ∧
      (∀ i : ι, ∫ ω, X ω i * blpError μ X Y ω ∂μ = 0) ∧
      ((∃ j : ι, ∀ᵐ ω ∂μ, X ω j = 1) →
        (∫ ω, blpError μ X Y ω ∂μ = 0) ∧
          (∀ i : ι, cov[fun ω => X ω i, blpError μ X Y; μ] = 0)) ∧
      (∀ {r : ℝ≥0∞}, 2 ≤ r → MemLp Y r μ → (∀ i : ι, MemLp (fun ω => X ω i) r μ) →
        MemLp (blpError μ X Y) r μ) := by
  refine ⟨fun i j => (hA.memLp_X i).integrable_mul (hA.memLp_X j),
    fun i => (hA.memLp_X i).integrable_mul hA.memLp_Y,
    (result_2_18_explicit_linear_projection hA).2,
    hA.memLp_Y.sub (memLp_dotProduct hA.memLp_X (blpCoef μ X Y)),
    result_2_18_projection_error_orthogonality hA,
    result_2_18_mean_zero_projection_error hA,
    fun {_} _ hYr hXr => hYr.sub (memLp_dotProduct hXr (blpCoef μ X Y))⟩

/-- ECON Result (2.18 invertibility and identification).
When `gramMatrix μ X` is positive definite, the normal equations `Q_{XX} b = Q_{XY}` have a
unique solution (`b = blpCoef μ X Y`). -/
theorem result_2_18_invertibility_identification {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {μ : Measure Ω}
    {X : Ω → ι → ℝ} (Y : Ω → ℝ) (hQ : (gramMatrix μ X).PosDef) :
    ∃! b : ι → ℝ, gramMatrix μ X *ᵥ b = crossMoment μ X Y := by
  refine ⟨blpCoef μ X Y, mulVec_inv_mulVec_of_posDef hQ (crossMoment μ X Y), fun b hb => ?_⟩
  calc
    b = (gramMatrix μ X)⁻¹ *ᵥ (gramMatrix μ X *ᵥ b) := (inv_mulVec_mulVec_of_posDef hQ b).symm
    _ = blpCoef μ X Y := by rw [hb, blpCoef]

/-- ECON Result (2.20 linear predictor error variance).
Under `Assumption 2.1`, the second moment of the linear projection error satisfies
`∫ e² = Q_{YY} - Q_{XY}' Q_{XX}⁻¹ Q_{XY}` and `0 ≤ ∫ e² ≤ Q_{YY}`. -/
theorem result_2_20_linear_predictor_error_variance {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {μ : Measure Ω}
    {X : Ω → ι → ℝ} {Y : Ω → ℝ} (hA : Assumption2_1 μ X Y) :
    let e := blpError μ X Y
    let Q_YY := ∫ ω, Y ω ^ 2 ∂μ
    let q := crossMoment μ X Y
    let Q := gramMatrix μ X
    (∫ ω, e ω ^ 2 ∂μ = Q_YY - q ⬝ᵥ (Q⁻¹ *ᵥ q)) ∧
      0 ≤ ∫ ω, e ω ^ 2 ∂μ ∧
      (∫ ω, e ω ^ 2 ∂μ) ≤ Q_YY := by
  intro e Q_YY q Q
  have hmin := result_2_18_minimization_quadratic_function Q_YY q hA.posDef_gram
  have heq : ∫ ω, e ω ^ 2 ∂μ = Q_YY - q ⬝ᵥ (Q⁻¹ *ᵥ q) := by
    change blpSqError μ X Y (blpCoef μ X Y) = Q_YY - q ⬝ᵥ (Q⁻¹ *ᵥ q)
    rw [blpSqError_eq_quadratic hA.memLp_Y hA.memLp_X (blpCoef μ X Y)]
    exact hmin.1
  have hnn : 0 ≤ ∫ ω, e ω ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
  have hQinv_psd : Q⁻¹.PosSemidef := hA.posDef_gram.inv.posSemidef
  have hquad_nn : 0 ≤ q ⬝ᵥ (Q⁻¹ *ᵥ q) := by
    simpa only [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hQinv_psd).2 q
  refine ⟨heq, hnn, ?_⟩
  linarith

/-! ### Sections 2.21-2.24: Intercept Representation, Sub-vectors, FWL, and OVB -/

/-- ECON Theorem 2.10.
In the linear projection of `Y` on the augmented regressor vector `X_aug ω = Fin.snoc (X ω) 1`:
(1) `gramMatrix μ X_aug` is positive definite if and only if `covMat μ X` is positive definite.
(2) When `covMat μ X` is positive definite, `blpCoef μ X_aug Y = Fin.snoc β α` where
`β = (covMat μ X)⁻¹ *ᵥ covVec μ X Y` and `α = (∫ Y ∂μ) - (fun i => ∫ X · i ∂μ) ⬝ᵥ β`. -/
theorem theorem_2_10 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {k : ℕ} {X : Ω → Fin k → ℝ} {Y : Ω → ℝ}
    (hY : MemLp Y 2 μ) (hX : ∀ i : Fin k, MemLp (fun ω => X ω i) 2 μ) :
    let X_aug : Ω → Fin (k + 1) → ℝ := fun ω => Fin.snoc (X ω) 1
    let μX : Fin k → ℝ := fun i => ∫ ω, X ω i ∂μ
    let β : Fin k → ℝ := (covMat μ X)⁻¹ *ᵥ covVec μ X Y
    let α : ℝ := (∫ ω, Y ω ∂μ) - μX ⬝ᵥ β
    ((gramMatrix μ X_aug).PosDef ↔ (covMat μ X).PosDef) ∧
      ((covMat μ X).PosDef → blpCoef μ X_aug Y = Fin.snoc β α) := by
  intro X_aug μX β α
  have hX_aug : ∀ i : Fin (k + 1), MemLp (fun ω => X_aug ω i) 2 μ := by
    intro i
    refine Fin.lastCases ?_ ?_ i
    · simpa [X_aug] using memLp_const (1 : ℝ)
    · intro j
      simpa [X_aug] using hX j
  have hcov_symm : (covMat μ X).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    ext i j
    simp [covMat, covariance_comm]
  have hgram_symm : (gramMatrix μ X_aug).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    ext i j
    simp only [transpose_apply, gramMatrix, of_apply]
    exact integral_congr_ae (ae_of_all μ fun ω => mul_comm _ _)
  have hcov_quad : ∀ cX : Fin k → ℝ,
      cX ⬝ᵥ (covMat μ X *ᵥ cX) =
        (∫ ω, (X ω ⬝ᵥ cX) ^ 2 ∂μ) - (μX ⬝ᵥ cX) ^ 2 := by
    intro cX
    have hexp : ∀ i j : Fin k, covMat μ X i j =
        (∫ ω, X ω i * X ω j ∂μ) - μX i * μX j := fun i j =>
      covariance_eq_sub (hX i) (hX j)
    have h1 : cX ⬝ᵥ (covMat μ X *ᵥ cX) =
        (∑ i : Fin k, ∑ j : Fin k, cX i * cX j * ∫ ω, X ω i * X ω j ∂μ) -
          (∑ i : Fin k, cX i * μX i) * (∑ j : Fin k, cX j * μX j) := by
      simp only [dotProduct, mulVec, hexp, Finset.mul_sum, Finset.sum_mul]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have h2 : ∫ ω, (X ω ⬝ᵥ cX) ^ 2 ∂μ =
        ∑ i : Fin k, ∑ j : Fin k, cX i * cX j * ∫ ω, X ω i * X ω j ∂μ := by
      rw [← (gramMatrix_posSemidef hX).2.1 cX]
      simp only [dotProduct, mulVec, gramMatrix, of_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have h3 : (∑ i : Fin k, cX i * μX i) * (∑ j : Fin k, cX j * μX j) = (μX ⬝ᵥ cX) ^ 2 := by
      simp only [dotProduct, sq]
      congr 1 <;> refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [h1, h2, h3]
  have haug_quad : ∀ c : Fin (k + 1) → ℝ,
      c ⬝ᵥ (gramMatrix μ X_aug *ᵥ c) =
        (Fin.init c) ⬝ᵥ (covMat μ X *ᵥ Fin.init c) +
          (μX ⬝ᵥ Fin.init c + c (Fin.last k)) ^ 2 := by
    intro c
    let cX := Fin.init c
    let c0 := c (Fin.last k)
    have hdot : ∀ ω, X_aug ω ⬝ᵥ c = X ω ⬝ᵥ cX + c0 := by
      intro ω
      simp only [dotProduct, Fin.sum_univ_castSucc, X_aug, Fin.snoc_castSucc, Fin.snoc_last,
        one_mul, cX, c0, Fin.init]
    rw [(gramMatrix_posSemidef hX_aug).2.1 c]
    simp_rw [hdot]
    have hXcX : MemLp (fun ω => X ω ⬝ᵥ cX) 2 μ := memLp_dotProduct hX cX
    have hint1 : Integrable (fun ω => (X ω ⬝ᵥ cX) ^ 2) μ := hXcX.integrable_sq
    have hint2 : Integrable (fun ω => 2 * c0 * (X ω ⬝ᵥ cX)) μ :=
      (hXcX.integrable one_le_two).const_mul (2 * c0)
    have hint12 : Integrable (fun ω => (X ω ⬝ᵥ cX) ^ 2 + 2 * c0 * (X ω ⬝ᵥ cX)) μ :=
      hint1.add hint2
    have hint3 : Integrable (fun _ : Ω => c0 ^ 2) μ := integrable_const (c0 ^ 2)
    have hexp2 : (fun ω => (X ω ⬝ᵥ cX + c0) ^ 2) =
        fun ω => ((X ω ⬝ᵥ cX) ^ 2 + 2 * c0 * (X ω ⬝ᵥ cX)) + c0 ^ 2 := by
      ext ω; ring
    have hint_lin : ∫ ω, X ω ⬝ᵥ cX ∂μ = μX ⬝ᵥ cX := by
      simp only [dotProduct, μX]
      rw [integral_finsetSum Finset.univ fun i _ =>
        ((hX i).integrable one_le_two).mul_const (cX i)]
      refine Finset.sum_congr rfl fun i _ => integral_mul_const (cX i) _
    rw [hexp2, integral_add hint12 hint3, integral_add hint1 hint2,
      integral_const_mul, integral_const, probReal_univ, one_smul, hint_lin, hcov_quad cX]
    ring
  have hiff : (gramMatrix μ X_aug).PosDef ↔ (covMat μ X).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec, Matrix.posDef_iff_dotProduct_mulVec]
    constructor
    · rintro ⟨_, hpos⟩
      refine ⟨hcov_symm, fun cX hcX => ?_⟩
      let c : Fin (k + 1) → ℝ := Fin.snoc cX (-(μX ⬝ᵥ cX))
      have hc_ne : c ≠ 0 := by
        intro hc0
        apply hcX
        ext i
        simpa [c] using congr_fun hc0 (Fin.castSucc i)
      have hp := hpos hc_ne
      simp only [star_trivial, haug_quad c] at hp
      have hinit : Fin.init c = cX := by ext j; simp [c, Fin.init]
      have hlast : c (Fin.last k) = -(μX ⬝ᵥ cX) := by simp [c]
      rw [hinit, hlast] at hp
      simpa using hp
    · rintro ⟨_, hpos⟩
      refine ⟨hgram_symm, fun c hc => ?_⟩
      simp only [star_trivial, haug_quad c]
      by_cases hcX : Fin.init c = 0
      · have hc0 : c (Fin.last k) ≠ 0 := by
          intro h0
          apply hc
          rw [← Fin.snoc_init_self c, hcX, h0]
          ext i
          refine Fin.lastCases ?_ ?_ i <;> simp
        have hsq_pos : 0 < (c (Fin.last k)) ^ 2 := sq_pos_of_ne_zero hc0
        simp [hcX, hsq_pos]
      · have hp := hpos hcX
        simp only [star_trivial] at hp
        have hsq_nn : 0 ≤ (μX ⬝ᵥ Fin.init c + c (Fin.last k)) ^ 2 := sq_nonneg _
        linarith
  refine ⟨hiff, fun hcov => ?_⟩
  have hQ_pd : (gramMatrix μ X_aug).PosDef := hiff.mpr hcov
  have hnorm : gramMatrix μ X_aug *ᵥ Fin.snoc β α = crossMoment μ X_aug Y := by
    have hcov_β : covMat μ X *ᵥ β = covVec μ X Y :=
      mulVec_inv_mulVec_of_posDef hcov (covVec μ X Y)
    ext r
    refine Fin.lastCases ?_ ?_ r
    · simp only [mulVec, dotProduct, Fin.sum_univ_castSucc, gramMatrix, of_apply, X_aug,
        Fin.snoc_last, Fin.snoc_castSucc, one_mul, crossMoment]
      have h1 : ∑ i : Fin k, (∫ ω, X ω i ∂μ) * β i = μX ⬝ᵥ β := rfl
      have h2 : ∫ ω : Ω, (1 : ℝ) ∂μ = 1 := by simp
      rw [h1, h2]
      dsimp only [α]
      ring
    · intro i
      simp only [mulVec, dotProduct, Fin.sum_univ_castSucc, gramMatrix, of_apply, X_aug,
        Fin.snoc_castSucc, Fin.snoc_last, mul_one, crossMoment]
      have hrow := congr_fun hcov_β i
      simp only [mulVec, dotProduct, covMat, of_apply, covVec] at hrow
      have hcov_iY : cov[fun ω => X ω i, Y; μ] =
          (∫ ω, X ω i * Y ω ∂μ) - μX i * (∫ ω, Y ω ∂μ) :=
        covariance_eq_sub (hX i) hY
      have hcov_ij : ∀ j : Fin k, cov[fun ω => X ω i, fun ω => X ω j; μ] =
          (∫ ω, X ω i * X ω j ∂μ) - μX i * μX j := fun j =>
        covariance_eq_sub (hX i) (hX j)
      simp_rw [hcov_ij, hcov_iY] at hrow
      have hsplit : (∑ j : Fin k, ((∫ ω, X ω i * X ω j ∂μ) - μX i * μX j) * β j) =
          (∑ j : Fin k, (∫ ω, X ω i * X ω j ∂μ) * β j) - μX i * (μX ⬝ᵥ β) := by
        simp only [dotProduct, Finset.mul_sum, sub_mul, Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsplit] at hrow
      have hμXi : ∫ ω, X ω i ∂μ = μX i := rfl
      rw [hμXi]
      dsimp only [α]
      linarith
  calc
    blpCoef μ X_aug Y = (gramMatrix μ X_aug)⁻¹ *ᵥ (gramMatrix μ X_aug *ᵥ Fin.snoc β α) := by
      rw [hnorm, blpCoef]
    _ = Fin.snoc β α := inv_mulVec_mulVec_of_posDef hQ_pd _

private lemma posDef_fromBlocks_parts {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {Q₁₁ : Matrix ι₁ ι₁ ℝ} {Q₁₂ : Matrix ι₁ ι₂ ℝ}
    {Q₂₁ : Matrix ι₂ ι₁ ℝ} {Q₂₂ : Matrix ι₂ ι₂ ℝ}
    (hQ : (Matrix.fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂).PosDef) :
    Q₁₁.PosDef ∧ Q₂₂.PosDef ∧
      (Q₁₁ - Q₁₂ * Q₂₂⁻¹ * Q₂₁).PosDef ∧
      (Q₂₂ - Q₂₁ * Q₁₁⁻¹ * Q₁₂).PosDef := by
  have hsym : (Matrix.fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂)ᵀ = Matrix.fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂ := by
    have h := hQ.isHermitian
    rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] at h
  have hQ₁₁_sym : Q₁₁ᵀ = Q₁₁ := by
    ext i j
    simpa [fromBlocks] using congr_arg (fun M => M (Sum.inl i) (Sum.inl j)) hsym
  have hQ₂₂_sym : Q₂₂ᵀ = Q₂₂ := by
    ext i j
    simpa [fromBlocks] using congr_arg (fun M => M (Sum.inr i) (Sum.inr j)) hsym
  have hQ₁₂_sym : Q₂₁ᵀ = Q₁₂ := by
    ext i j
    simpa [fromBlocks] using congr_arg (fun M => M (Sum.inl i) (Sum.inr j)) hsym
  have hQ_pos := (Matrix.posDef_iff_dotProduct_mulVec.mp hQ).2
  have hQ₁₁ : Q₁₁.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial], fun c₁ hc₁ => ?_⟩
    have hc : (Sum.elim c₁ (0 : ι₂ → ℝ)) ≠ 0 := by
      intro h0
      apply hc₁
      ext i
      simpa using congr_fun h0 (Sum.inl i)
    have hp := hQ_pos hc
    simp only [star_trivial, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
      mulVec_zero, add_zero, sumElim_dotProduct_sumElim, zero_dotProduct] at hp ⊢
    exact hp
  have hQ₂₂ : Q₂₂.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial], fun c₂ hc₂ => ?_⟩
    have hc : (Sum.elim (0 : ι₁ → ℝ) c₂) ≠ 0 := by
      intro h0
      apply hc₂
      ext i
      simpa using congr_fun h0 (Sum.inr i)
    have hp := hQ_pos hc
    simp only [star_trivial, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
      mulVec_zero, zero_add, sumElim_dotProduct_sumElim, zero_dotProduct] at hp ⊢
    exact hp
  have hQ₂₂_inv_sym : (Q₂₂⁻¹)ᵀ = Q₂₂⁻¹ := by
    have h := hQ₂₂.inv.isHermitian
    rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] at h
  have hQ₁₁_inv_sym : (Q₁₁⁻¹)ᵀ = Q₁₁⁻¹ := by
    have h := hQ₁₁.inv.isHermitian
    rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] at h
  have hS₁ : (Q₁₁ - Q₁₂ * Q₂₂⁻¹ * Q₂₁).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun c₁ hc₁ => ?_⟩
    · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_sub,
        transpose_mul, transpose_mul, hQ₁₁_sym, hQ₁₂_sym, hQ₂₂_inv_sym, ← hQ₁₂_sym,
        transpose_transpose, Matrix.mul_assoc]
    · let c₂ : ι₂ → ℝ := -(Q₂₂⁻¹ *ᵥ (Q₂₁ *ᵥ c₁))
      have hc : Sum.elim c₁ c₂ ≠ 0 := by
        intro h0
        apply hc₁
        ext i
        simpa using congr_fun h0 (Sum.inl i)
      have hp := hQ_pos hc
      simp only [star_trivial, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
        sumElim_dotProduct_sumElim] at hp
      have hQ₂₂c₂ : Q₂₂ *ᵥ c₂ = -(Q₂₁ *ᵥ c₁) := by
        dsimp only [c₂]
        rw [mulVec_neg, mulVec_inv_mulVec_of_posDef hQ₂₂]
      rw [hQ₂₂c₂, add_neg_cancel, dotProduct_zero, add_zero] at hp
      dsimp only [c₂] at hp
      rw [mulVec_neg, dotProduct_add, dotProduct_neg] at hp
      simp only [star_trivial, sub_mulVec, dotProduct_sub]
      rw [← Matrix.mulVec_mulVec c₁ (Q₁₂ * Q₂₂⁻¹) Q₂₁,
        ← Matrix.mulVec_mulVec (Q₂₁ *ᵥ c₁) Q₁₂ Q₂₂⁻¹]
      linarith
  have hS₂ : (Q₂₂ - Q₂₁ * Q₁₁⁻¹ * Q₁₂).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun c₂ hc₂ => ?_⟩
    · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_sub,
        transpose_mul, transpose_mul, hQ₂₂_sym, ← hQ₁₂_sym, transpose_transpose, hQ₁₁_inv_sym,
        hQ₁₂_sym, Matrix.mul_assoc]
    · let c₁ : ι₁ → ℝ := -(Q₁₁⁻¹ *ᵥ (Q₁₂ *ᵥ c₂))
      have hc : Sum.elim c₁ c₂ ≠ 0 := by
        intro h0
        apply hc₂
        ext i
        simpa using congr_fun h0 (Sum.inr i)
      have hp := hQ_pos hc
      simp only [star_trivial, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
        sumElim_dotProduct_sumElim] at hp
      have hQ₁₁c₁ : Q₁₁ *ᵥ c₁ = -(Q₁₂ *ᵥ c₂) := by
        dsimp only [c₁]
        rw [mulVec_neg, mulVec_inv_mulVec_of_posDef hQ₁₁]
      rw [hQ₁₁c₁, neg_add_cancel, dotProduct_zero, zero_add] at hp
      dsimp only [c₁] at hp
      rw [mulVec_neg, dotProduct_add, dotProduct_neg] at hp
      simp only [star_trivial, sub_mulVec, dotProduct_sub]
      rw [← Matrix.mulVec_mulVec c₂ (Q₂₁ * Q₁₁⁻¹) Q₁₂,
        ← Matrix.mulVec_mulVec (Q₁₂ *ᵥ c₂) Q₂₁ Q₁₁⁻¹]
      linarith
  exact ⟨hQ₁₁, hQ₂₂, hS₁, hS₂⟩

/-- ECON Result (2.22 regression coefficient sub-vectors).
For a positive definite block Gram matrix `Q = Matrix.fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂`, the principal
blocks `Q₁₁, Q₂₂` and Schur complements `Q₁₁·₂ = Q₁₁ - Q₁₂ Q₂₂⁻¹ Q₂₁` and
`Q₂₂·₁ = Q₂₂ - Q₂₁ Q₁₁⁻¹ Q₁₂` are positive definite, and the sub-vectors of `β = Q⁻¹ (q₁ ⊕ᵥ q₂)`
are `β₁ = Q₁₁·₂⁻¹ (q₁ - Q₁₂ Q₂₂⁻¹ q₂)` and `β₂ = Q₂₂·₁⁻¹ (q₂ - Q₂₁ Q₁₁⁻¹ q₁)`. -/
theorem result_2_22_regression_coefficient_sub_vectors
    {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {Q₁₁ : Matrix ι₁ ι₁ ℝ} {Q₁₂ : Matrix ι₁ ι₂ ℝ}
    {Q₂₁ : Matrix ι₂ ι₁ ℝ} {Q₂₂ : Matrix ι₂ ι₂ ℝ}
    (hQ : (Matrix.fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂).PosDef)
    (q₁ : ι₁ → ℝ) (q₂ : ι₂ → ℝ) :
    let Q := Matrix.fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂
    let β := Q⁻¹ *ᵥ Sum.elim q₁ q₂
    let Q₁₁_2 := Q₁₁ - Q₁₂ * Q₂₂⁻¹ * Q₂₁
    let Q₂₂_1 := Q₂₂ - Q₂₁ * Q₁₁⁻¹ * Q₁₂
    Q₁₁.PosDef ∧ Q₂₂.PosDef ∧ Q₁₁_2.PosDef ∧ Q₂₂_1.PosDef ∧
      (β ∘ Sum.inl = Q₁₁_2⁻¹ *ᵥ (q₁ - Q₁₂ *ᵥ (Q₂₂⁻¹ *ᵥ q₂))) ∧
      (β ∘ Sum.inr = Q₂₂_1⁻¹ *ᵥ (q₂ - Q₂₁ *ᵥ (Q₁₁⁻¹ *ᵥ q₁))) := by
  intro Q β Q₁₁_2 Q₂₂_1
  obtain ⟨hQ₁₁, hQ₂₂, hS₁, hS₂⟩ := posDef_fromBlocks_parts hQ
  have hQb : Q *ᵥ β = Sum.elim q₁ q₂ := mulVec_inv_mulVec_of_posDef hQ (Sum.elim q₁ q₂)
  let b₁ : ι₁ → ℝ := β ∘ Sum.inl
  let b₂ : ι₂ → ℝ := β ∘ Sum.inr
  have h_eq1 : Q₁₁ *ᵥ b₁ + Q₁₂ *ᵥ b₂ = q₁ := by
    have h := congr_arg (· ∘ Sum.inl) hQb
    simpa [Q, fromBlocks_mulVec, b₁, b₂] using h
  have h_eq2 : Q₂₁ *ᵥ b₁ + Q₂₂ *ᵥ b₂ = q₂ := by
    have h := congr_arg (· ∘ Sum.inr) hQb
    simpa [Q, fromBlocks_mulVec, b₁, b₂] using h
  have hb₂_expr : b₂ = Q₂₂⁻¹ *ᵥ q₂ - Q₂₂⁻¹ *ᵥ (Q₂₁ *ᵥ b₁) := by
    have h : Q₂₂ *ᵥ b₂ = q₂ - Q₂₁ *ᵥ b₁ := eq_sub_of_add_eq' h_eq2
    calc
      b₂ = Q₂₂⁻¹ *ᵥ (Q₂₂ *ᵥ b₂) := (inv_mulVec_mulVec_of_posDef hQ₂₂ b₂).symm
      _ = Q₂₂⁻¹ *ᵥ (q₂ - Q₂₁ *ᵥ b₁) := by rw [h]
      _ = Q₂₂⁻¹ *ᵥ q₂ - Q₂₂⁻¹ *ᵥ (Q₂₁ *ᵥ b₁) := mulVec_sub _ _ _
  have hS₁_b₁ : Q₁₁_2 *ᵥ b₁ = q₁ - Q₁₂ *ᵥ (Q₂₂⁻¹ *ᵥ q₂) := by
    have hsub := h_eq1
    rw [hb₂_expr, mulVec_sub] at hsub
    dsimp only [Q₁₁_2]
    rw [sub_mulVec, ← Matrix.mulVec_mulVec b₁ (Q₁₂ * Q₂₂⁻¹) Q₂₁,
      ← Matrix.mulVec_mulVec (Q₂₁ *ᵥ b₁) Q₁₂ Q₂₂⁻¹]
    ext i
    have hi := congr_fun hsub i
    simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢
    linarith
  have hb₁_sol : b₁ = Q₁₁_2⁻¹ *ᵥ (q₁ - Q₁₂ *ᵥ (Q₂₂⁻¹ *ᵥ q₂)) := by
    calc
      b₁ = Q₁₁_2⁻¹ *ᵥ (Q₁₁_2 *ᵥ b₁) := (inv_mulVec_mulVec_of_posDef hS₁ b₁).symm
      _ = Q₁₁_2⁻¹ *ᵥ (q₁ - Q₁₂ *ᵥ (Q₂₂⁻¹ *ᵥ q₂)) := by rw [hS₁_b₁]
  have hb₁_expr : b₁ = Q₁₁⁻¹ *ᵥ q₁ - Q₁₁⁻¹ *ᵥ (Q₁₂ *ᵥ b₂) := by
    have h : Q₁₁ *ᵥ b₁ = q₁ - Q₁₂ *ᵥ b₂ := eq_sub_of_add_eq h_eq1
    calc
      b₁ = Q₁₁⁻¹ *ᵥ (Q₁₁ *ᵥ b₁) := (inv_mulVec_mulVec_of_posDef hQ₁₁ b₁).symm
      _ = Q₁₁⁻¹ *ᵥ (q₁ - Q₁₂ *ᵥ b₂) := by rw [h]
      _ = Q₁₁⁻¹ *ᵥ q₁ - Q₁₁⁻¹ *ᵥ (Q₁₂ *ᵥ b₂) := mulVec_sub _ _ _
  have hS₂_b₂ : Q₂₂_1 *ᵥ b₂ = q₂ - Q₂₁ *ᵥ (Q₁₁⁻¹ *ᵥ q₁) := by
    have hsub := h_eq2
    rw [hb₁_expr, mulVec_sub] at hsub
    dsimp only [Q₂₂_1]
    rw [sub_mulVec, ← Matrix.mulVec_mulVec b₂ (Q₂₁ * Q₁₁⁻¹) Q₁₂,
      ← Matrix.mulVec_mulVec (Q₁₂ *ᵥ b₂) Q₂₁ Q₁₁⁻¹]
    ext i
    have hi := congr_fun hsub i
    simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢
    linarith
  have hb₂_sol : b₂ = Q₂₂_1⁻¹ *ᵥ (q₂ - Q₂₁ *ᵥ (Q₁₁⁻¹ *ᵥ q₁)) := by
    calc
      b₂ = Q₂₂_1⁻¹ *ᵥ (Q₂₂_1 *ᵥ b₂) := (inv_mulVec_mulVec_of_posDef hS₂ b₂).symm
      _ = Q₂₂_1⁻¹ *ᵥ (q₂ - Q₂₁ *ᵥ (Q₁₁⁻¹ *ᵥ q₁)) := by rw [hS₂_b₂]
  exact ⟨hQ₁₁, hQ₂₂, hS₁, hS₂, hb₁_sol, hb₂_sol⟩

private lemma gramMatrix_sumElim {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (X₁ : Ω → ι₁ → ℝ) (X₂ : Ω → ι₂ → ℝ) :
    gramMatrix μ (fun ω => Sum.elim (X₁ ω) (X₂ ω)) =
      Matrix.fromBlocks (gramMatrix μ X₁) (crossMatrix μ X₁ X₂)
        (crossMatrix μ X₂ X₁) (gramMatrix μ X₂) := by
  ext (i | i) (j | j) <;> rfl

private lemma crossMoment_sumElim {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (X₁ : Ω → ι₁ → ℝ) (X₂ : Ω → ι₂ → ℝ) (Y : Ω → ℝ) :
    crossMoment μ (fun ω => Sum.elim (X₁ ω) (X₂ ω)) Y =
      Sum.elim (crossMoment μ X₁ Y) (crossMoment μ X₂ Y) := by
  ext (i | i) <;> rfl

/-- ECON Result (2.23 coefficient decomposition).
Population Frisch-Waugh-Lovell decomposition: under `Assumption 2.1` on the partitioned regressor
vector `X₁ ⊕ᵥ X₂`, let `Γ = Q₂₂⁻¹ Q₂₁` and `u₁ = X₁ - Γᵀ X₂` be the population residual from
projecting `X₁` on `X₂`. Then `gramMatrix μ u₁ = Q₁₁·₂`, `crossMoment μ u₁ Y = Q₁₁·₂ β₁`, and
`blpCoef μ u₁ Y = β₁`. -/
theorem result_2_23_coefficient_decomposition {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] {μ : Measure Ω}
    {X₁ : Ω → ι₁ → ℝ} {X₂ : Ω → ι₂ → ℝ} {Y : Ω → ℝ}
    (hA : Assumption2_1 μ (fun ω => Sum.elim (X₁ ω) (X₂ ω)) Y) :
    let Q₁₁ := gramMatrix μ X₁
    let Q₁₂ := crossMatrix μ X₁ X₂
    let Q₂₁ := crossMatrix μ X₂ X₁
    let Q₂₂ := gramMatrix μ X₂
    let Q₁₁_2 := Q₁₁ - Q₁₂ * Q₂₂⁻¹ * Q₂₁
    let Γ := Q₂₂⁻¹ * Q₂₁
    let u₁ : Ω → ι₁ → ℝ := fun ω => X₁ ω - Γᵀ *ᵥ X₂ ω
    let β₁ : ι₁ → ℝ := blpCoef μ (fun ω => Sum.elim (X₁ ω) (X₂ ω)) Y ∘ Sum.inl
    (gramMatrix μ u₁ = Q₁₁_2) ∧
      (crossMoment μ u₁ Y = Q₁₁_2 *ᵥ β₁) ∧
      (blpCoef μ u₁ Y = β₁) := by
  intro Q₁₁ Q₁₂ Q₂₁ Q₂₂ Q₁₁_2 Γ u₁ β₁
  have hQ_block : (Matrix.fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂).PosDef := by
    simpa only [gramMatrix_sumElim] using hA.posDef_gram
  have hsub := result_2_22_regression_coefficient_sub_vectors hQ_block
    (crossMoment μ X₁ Y) (crossMoment μ X₂ Y)
  obtain ⟨_, hQ₂₂, hS₁, _, hβ₁_eq_raw, _⟩ := hsub
  have hβ₁_eq : β₁ = Q₁₁_2⁻¹ *ᵥ (crossMoment μ X₁ Y - Q₁₂ *ᵥ (Q₂₂⁻¹ *ᵥ crossMoment μ X₂ Y)) := by
    dsimp only [β₁, blpCoef]
    rw [gramMatrix_sumElim, crossMoment_sumElim]
    exact hβ₁_eq_raw
  have hX₁ : ∀ i : ι₁, MemLp (fun ω => X₁ ω i) 2 μ := fun i => hA.memLp_X (Sum.inl i)
  have hX₂ : ∀ j : ι₂, MemLp (fun ω => X₂ ω j) 2 μ := fun j => hA.memLp_X (Sum.inr j)
  have hQ₁₂_t : Q₂₁ᵀ = Q₁₂ := by
    ext i j
    simp only [transpose_apply, crossMatrix, of_apply, Q₂₁, Q₁₂]
    exact integral_congr_ae (ae_of_all μ fun ω => mul_comm _ _)
  have hQ₂₂_inv_t : (Q₂₂⁻¹)ᵀ = Q₂₂⁻¹ := by
    have h := hQ₂₂.inv.isHermitian
    rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] at h
  have hΓ_t : Γᵀ = Q₁₂ * Q₂₂⁻¹ := by
    dsimp only [Γ]
    rw [transpose_mul, hQ₁₂_t, hQ₂₂_inv_t]
  have hu₁_memLp : ∀ i : ι₁, MemLp (fun ω => u₁ ω i) 2 μ := by
    intro i
    have hlin : (fun ω => u₁ ω i) = fun ω => X₁ ω i - X₂ ω ⬝ᵥ (fun k => Γᵀ i k) := by
      ext ω; simp [u₁, mulVec, dotProduct, mul_comm]
    rw [hlin]
    exact (hX₁ i).sub (memLp_dotProduct hX₂ _)
  have horth_u₁_X₂ : ∀ (i : ι₁) (k : ι₂), ∫ ω, u₁ ω i * X₂ ω k ∂μ = 0 := by
    intro i k
    have hexp : (fun ω => u₁ ω i * X₂ ω k) =
        fun ω => X₁ ω i * X₂ ω k - ∑ m : ι₂, Γᵀ i m * (X₂ ω m * X₂ ω k) := by
      ext ω
      simp only [u₁, Pi.sub_apply, mulVec, dotProduct, sub_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun m _ => by ring
    have hint1 : Integrable (fun ω => X₁ ω i * X₂ ω k) μ :=
      integrable_mul_of_memLp_two (hX₁ i) (hX₂ k)
    have hint2 : Integrable (fun ω => ∑ m : ι₂, Γᵀ i m * (X₂ ω m * X₂ ω k)) μ :=
      integrable_finsetSum Finset.univ fun m _ =>
        (integrable_mul_of_memLp_two (hX₂ m) (hX₂ k)).const_mul (Γᵀ i m)
    rw [hexp, integral_sub hint1 hint2, integral_finsetSum Finset.univ fun m _ =>
      (integrable_mul_of_memLp_two (hX₂ m) (hX₂ k)).const_mul (Γᵀ i m)]
    have hsum_eq : (∑ m : ι₂, ∫ ω, Γᵀ i m * (X₂ ω m * X₂ ω k) ∂μ) = (Γᵀ * Q₂₂) i k := by
      simp only [Matrix.mul_apply, Q₂₂, gramMatrix, of_apply]
      refine Finset.sum_congr rfl fun m _ => integral_const_mul _ _
    have hΓQ₂₂ : Γᵀ * Q₂₂ = Q₁₂ := by
      have hdet : IsUnit Q₂₂.det := (Matrix.isUnit_iff_isUnit_det Q₂₂).mp hQ₂₂.isUnit
      rw [hΓ_t, Matrix.mul_assoc, Matrix.nonsing_inv_mul Q₂₂ hdet, Matrix.mul_one]
    rw [hsum_eq, hΓQ₂₂]
    simp [Q₁₂, crossMatrix]
  have hgram_u₁ : gramMatrix μ u₁ = Q₁₁_2 := by
    ext i j
    have hexp : (fun ω => u₁ ω i * u₁ ω j) =
        fun ω => u₁ ω i * X₁ ω j - ∑ m : ι₂, Γᵀ j m * (u₁ ω i * X₂ ω m) := by
      ext ω
      simp only [u₁, Pi.sub_apply, mulVec, dotProduct, mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun m _ => by ring
    have hint1 : Integrable (fun ω => u₁ ω i * X₁ ω j) μ :=
      integrable_mul_of_memLp_two (hu₁_memLp i) (hX₁ j)
    have hint2 : Integrable (fun ω => ∑ m : ι₂, Γᵀ j m * (u₁ ω i * X₂ ω m)) μ :=
      integrable_finsetSum Finset.univ fun m _ =>
        (integrable_mul_of_memLp_two (hu₁_memLp i) (hX₂ m)).const_mul _
    simp only [gramMatrix, of_apply]
    rw [hexp, integral_sub hint1 hint2, integral_finsetSum Finset.univ fun m _ =>
      (integrable_mul_of_memLp_two (hu₁_memLp i) (hX₂ m)).const_mul _]
    have hzero : (∑ m : ι₂, ∫ ω, Γᵀ j m * (u₁ ω i * X₂ ω m) ∂μ) = 0 := by
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [integral_const_mul, horth_u₁_X₂ i m, mul_zero]
    rw [hzero, sub_zero]
    have hexp2 : (fun ω => u₁ ω i * X₁ ω j) =
        fun ω => X₁ ω i * X₁ ω j - ∑ m : ι₂, Γᵀ i m * (X₂ ω m * X₁ ω j) := by
      ext ω
      simp only [u₁, Pi.sub_apply, mulVec, dotProduct, sub_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun m _ => by ring
    have hint3 : Integrable (fun ω => X₁ ω i * X₁ ω j) μ :=
      integrable_mul_of_memLp_two (hX₁ i) (hX₁ j)
    have hint4 : Integrable (fun ω => ∑ m : ι₂, Γᵀ i m * (X₂ ω m * X₁ ω j)) μ :=
      integrable_finsetSum Finset.univ fun m _ =>
        (integrable_mul_of_memLp_two (hX₂ m) (hX₁ j)).const_mul _
    rw [hexp2, integral_sub hint3 hint4, integral_finsetSum Finset.univ fun m _ =>
      (integrable_mul_of_memLp_two (hX₂ m) (hX₁ j)).const_mul _]
    simp only [Q₁₁_2, Matrix.sub_apply, Q₁₁, gramMatrix, of_apply]
    congr 1
    have hprod : (Q₁₂ * Q₂₂⁻¹ * Q₂₁) i j = (Γᵀ * Q₂₁) i j := by rw [hΓ_t]
    rw [hprod, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [integral_const_mul]
    rfl
  have hcross_u₁ : crossMoment μ u₁ Y = Q₁₁_2 *ᵥ β₁ := by
    have hcr : crossMoment μ u₁ Y = crossMoment μ X₁ Y - Q₁₂ *ᵥ (Q₂₂⁻¹ *ᵥ crossMoment μ X₂ Y) := by
      ext i
      have hexp : (fun ω => u₁ ω i * Y ω) =
          fun ω => X₁ ω i * Y ω - ∑ m : ι₂, Γᵀ i m * (X₂ ω m * Y ω) := by
        ext ω
        simp only [u₁, Pi.sub_apply, mulVec, dotProduct, sub_mul, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun m _ => by ring
      have hint1 : Integrable (fun ω => X₁ ω i * Y ω) μ :=
        integrable_mul_of_memLp_two (hX₁ i) hA.memLp_Y
      have hint2 : Integrable (fun ω => ∑ m : ι₂, Γᵀ i m * (X₂ ω m * Y ω)) μ :=
        integrable_finsetSum Finset.univ fun m _ =>
          (integrable_mul_of_memLp_two (hX₂ m) hA.memLp_Y).const_mul _
      simp only [crossMoment, Pi.sub_apply]
      rw [hexp, integral_sub hint1 hint2, integral_finsetSum Finset.univ fun m _ =>
        (integrable_mul_of_memLp_two (hX₂ m) hA.memLp_Y).const_mul _]
      congr 1
      have hrhs : (Q₁₂ *ᵥ (Q₂₂⁻¹ *ᵥ crossMoment μ X₂ Y)) i = (Γᵀ *ᵥ crossMoment μ X₂ Y) i := by
        rw [hΓ_t, Matrix.mulVec_mulVec]
      rw [hrhs]
      simp only [mulVec, dotProduct, crossMoment]
      refine Finset.sum_congr rfl fun m _ => integral_const_mul _ _
    rw [hcr, hβ₁_eq, mulVec_inv_mulVec_of_posDef hS₁]
  refine ⟨hgram_u₁, hcross_u₁, ?_⟩
  dsimp only [blpCoef]
  rw [hgram_u₁, hcross_u₁, inv_mulVec_mulVec_of_posDef hS₁]

/-- ECON Result (2.18 invertibility and identification).
Under coordinatewise `L²(μ)` integrability of `X` and `Y` alone (no positive definiteness),
the normal equations `Q_{XX} b = Q_{XY}` are always consistent (`Q_{XY}` lies in the column
space of `Q_{XX}`). If `Q_{XX}` is not positive definite they have two distinct solutions, so `β`
is not identified. Hence they have a unique solution if and only if `Q_{XX}` is positive definite. -/
theorem result_2_18_invertibility_identification_iff {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {μ : Measure Ω}
    {X : Ω → ι → ℝ} {Y : Ω → ℝ} (hY : MemLp Y 2 μ)
    (hX : ∀ i : ι, MemLp (fun ω => X ω i) 2 μ) :
    (∃ b : ι → ℝ, gramMatrix μ X *ᵥ b = crossMoment μ X Y) ∧
      (¬ (gramMatrix μ X).PosDef → ∃ b₁ b₂ : ι → ℝ, b₁ ≠ b₂ ∧
        gramMatrix μ X *ᵥ b₁ = crossMoment μ X Y ∧ gramMatrix μ X *ᵥ b₂ = crossMoment μ X Y) ∧
      ((∃! b : ι → ℝ, gramMatrix μ X *ᵥ b = crossMoment μ X Y) ↔ (gramMatrix μ X).PosDef) := by
  obtain ⟨-, hquad, hpsd⟩ := gramMatrix_posSemidef hX
  have hdotmem : ∀ v : ι → ℝ, MemLp (fun ω => X ω ⬝ᵥ v) 2 μ := fun v => by
    simp only [dotProduct]
    exact memLp_finsetSum Finset.univ fun i _ => (hX i).mul_const (v i)
  have hker : ∀ v : ι → ℝ, gramMatrix μ X *ᵥ v = 0 → (fun ω => X ω ⬝ᵥ v) =ᵐ[μ] 0 := by
    intro v hv
    have h0 : ∫ ω, (X ω ⬝ᵥ v) ^ 2 ∂μ = 0 := by rw [← hquad v, hv, dotProduct_zero]
    rw [integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) (hdotmem v).integrable_sq] at h0
    filter_upwards [h0] with ω hω
    simpa using hω
  have hlin : ∀ v : ι → ℝ, v ⬝ᵥ crossMoment μ X Y = ∫ ω, (X ω ⬝ᵥ v) * Y ω ∂μ := by
    intro v
    have hsum : (fun ω => (X ω ⬝ᵥ v) * Y ω) = fun ω => ∑ i : ι, v i * (X ω i * Y ω) := by
      ext ω
      simp only [dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hint : ∀ i, Integrable (fun ω => X ω i * Y ω) μ := fun i => (hX i).integrable_mul hY
    rw [hsum, integral_finsetSum Finset.univ fun i _ => (hint i).const_mul (v i)]
    simp only [dotProduct, crossMoment]
    refine Finset.sum_congr rfl fun i _ => (integral_const_mul _ _).symm
  have horth : ∀ v : ι → ℝ, gramMatrix μ X *ᵥ v = 0 → v ⬝ᵥ crossMoment μ X Y = 0 := by
    intro v hv
    rw [hlin v]
    have hae : (fun ω => (X ω ⬝ᵥ v) * Y ω) =ᵐ[μ] 0 := by
      filter_upwards [hker v hv] with ω hω
      simp only [Pi.zero_apply] at hω ⊢
      rw [hω, zero_mul]
    rw [integral_congr_ae hae]
    simp
  have hcons : ∃ b : ι → ℝ, gramMatrix μ X *ᵥ b = crossMoment μ X Y := by
    have hT : (Matrix.toEuclideanLin (gramMatrix μ X)).IsSymmetric :=
      Matrix.isSymmetric_toEuclideanLin_iff.mpr hpsd.isHermitian
    have hrange : LinearMap.range (Matrix.toEuclideanLin (gramMatrix μ X)) =
        (LinearMap.ker (Matrix.toEuclideanLin (gramMatrix μ X)))ᗮ := by
      rw [← hT.orthogonal_range, Submodule.orthogonal_orthogonal]
    have hmem : (WithLp.toLp 2 (crossMoment μ X Y) : EuclideanSpace ℝ ι) ∈
        LinearMap.range (Matrix.toEuclideanLin (gramMatrix μ X)) := by
      rw [hrange, Submodule.mem_orthogonal]
      intro u hu
      rw [LinearMap.mem_ker] at hu
      have hQu : gramMatrix μ X *ᵥ WithLp.ofLp u = 0 := by
        have h := congrArg WithLp.ofLp hu
        simpa [Matrix.toLpLin_apply] using h
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial]
      rw [dotProduct_comm]
      exact horth _ hQu
    obtain ⟨b, hb⟩ := hmem
    refine ⟨WithLp.ofLp b, ?_⟩
    have h := congrArg WithLp.ofLp hb
    simpa [Matrix.toLpLin_apply] using h
  have hkervec : ¬ (gramMatrix μ X).PosDef →
      ∃ v : ι → ℝ, v ≠ 0 ∧ gramMatrix μ X *ᵥ v = 0 := by
    intro hnot
    by_contra hcon
    push Not at hcon
    apply hnot
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hpsd.isHermitian, fun x hx => ?_⟩
    rcases (hpsd.dotProduct_mulVec_nonneg x).lt_or_eq with hlt | heq
    · exact hlt
    · exact absurd (hpsd.dotProduct_mulVec_zero_iff.mp heq.symm) (hcon x hx)
  have hmulti : ¬ (gramMatrix μ X).PosDef → ∃ b₁ b₂ : ι → ℝ, b₁ ≠ b₂ ∧
      gramMatrix μ X *ᵥ b₁ = crossMoment μ X Y ∧ gramMatrix μ X *ᵥ b₂ = crossMoment μ X Y := by
    intro hnot
    obtain ⟨v, hv0, hv⟩ := hkervec hnot
    obtain ⟨b, hb⟩ := hcons
    refine ⟨b, b + v, fun h => hv0 ?_, hb, ?_⟩
    · simpa using (congrArg (· - b) h).symm
    · rw [mulVec_add, hb, hv, add_zero]
  refine ⟨hcons, hmulti, fun huniq => ?_,
    fun hPD => result_2_18_invertibility_identification Y hPD⟩
  by_contra hnot
  obtain ⟨b₁, b₂, hne, h₁, h₂⟩ := hmulti hnot
  exact hne (huniq.unique h₁ h₂)

/-- ECON Result (2.18 invertibility and identification).
Under coordinatewise `L²(μ)` integrability of `X` and `Y`, the mean squared prediction error
`S(b) = 𝔼[(Y - X'b)²]` has a unique global minimizer if and only if `Q_{XX}` is positive
definite. -/
theorem result_2_18_invertibility_identification_minimizer_iff {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {μ : Measure Ω}
    {X : Ω → ι → ℝ} {Y : Ω → ℝ} (hY : MemLp Y 2 μ)
    (hX : ∀ i : ι, MemLp (fun ω => X ω i) 2 μ) :
    (∃! b : ι → ℝ, ∀ b' : ι → ℝ, blpSqError μ X Y b ≤ blpSqError μ X Y b') ↔
      (gramMatrix μ X).PosDef := by
  obtain ⟨-, hquad, hpsd⟩ := gramMatrix_posSemidef hX
  constructor
  · rintro ⟨b, hbmin, hbuniq⟩
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hpsd.isHermitian, fun v hv => ?_⟩
    rcases (hpsd.dotProduct_mulVec_nonneg v).lt_or_eq with hlt | heq
    · exact hlt
    · exfalso
      have hv0 : ∫ ω, (X ω ⬝ᵥ v) ^ 2 ∂μ = 0 := by
        rw [← hquad v]
        simpa using heq.symm
      have hdotmem : MemLp (fun ω => X ω ⬝ᵥ v) 2 μ := by
        simp only [dotProduct]
        exact memLp_finsetSum Finset.univ fun i _ => (hX i).mul_const (v i)
      rw [integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) hdotmem.integrable_sq] at hv0
      have hS : blpSqError μ X Y (b + v) = blpSqError μ X Y b := by
        unfold blpSqError
        refine integral_congr_ae ?_
        filter_upwards [hv0] with ω hω
        have hω' : X ω ⬝ᵥ v = 0 := by simpa using hω
        simp only [dotProduct_add, hω', add_zero]
      have hbv := hbuniq (b + v) (fun b' => by rw [hS]; exact hbmin b')
      apply hv
      simpa using congrArg (· - b) hbv
  · intro hPD
    obtain ⟨-, hstrict⟩ :=
      result_2_18_explicit_linear_projection (⟨hY, hX, hPD⟩ : Assumption2_1 μ X Y)
    refine ⟨blpCoef μ X Y, fun b' => ?_, fun b hb => ?_⟩
    · by_cases h : b' = blpCoef μ X Y
      · rw [h]
      · exact (hstrict b' h).le
    · by_contra hne
      exact absurd (hb (blpCoef μ X Y)) (not_le.mpr (hstrict b hne))

/-- ECON Result (2.18 mean-zero projection error with a constant).
If the constant lies in the linear span of the regressors
(`∃ c, X'c = 1` almost surely, e.g. an exhaustive dummy pair `(D, 1 - D)` with `c = (1, 1)`), the
projection error has mean zero and zero covariance with every regressor coordinate. -/
theorem result_2_18_mean_zero_projection_error_span {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ι → ℝ} {Y : Ω → ℝ} (hA : Assumption2_1 μ X Y)
    (hspan : ∃ c : ι → ℝ, ∀ᵐ ω ∂μ, X ω ⬝ᵥ c = 1) :
    (∫ ω, blpError μ X Y ω ∂μ = 0) ∧
      (∀ i : ι, cov[fun ω => X ω i, blpError μ X Y; μ] = 0) := by
  obtain ⟨c, hc⟩ := hspan
  have horth := result_2_18_projection_error_orthogonality hA
  have hd : MemLp (fun ω => X ω ⬝ᵥ blpCoef μ X Y) 2 μ := by
    simp only [dotProduct]
    exact memLp_finsetSum Finset.univ fun i _ => (hA.memLp_X i).mul_const _
  have he : MemLp (blpError μ X Y) 2 μ := hA.memLp_Y.sub hd
  have hmean : ∫ ω, blpError μ X Y ω ∂μ = 0 := by
    have hae : blpError μ X Y =ᵐ[μ] fun ω => ∑ i : ι, c i * (X ω i * blpError μ X Y ω) := by
      filter_upwards [hc] with ω hω
      have hsum : ∑ i : ι, c i * (X ω i * blpError μ X Y ω) =
          (X ω ⬝ᵥ c) * blpError μ X Y ω := by
        simp only [dotProduct, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsum, hω, one_mul]
    have hint : ∀ i, Integrable (fun ω => X ω i * blpError μ X Y ω) μ := fun i =>
      (hA.memLp_X i).integrable_mul he
    rw [integral_congr_ae hae, integral_finsetSum Finset.univ fun i _ =>
      (hint i).const_mul (c i)]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_const_mul]
    have h := horth i
    simp only [blpError]
    rw [h, mul_zero]
  refine ⟨hmean, fun i => ?_⟩
  rw [covariance_eq_sub (hA.memLp_X i) he]
  change (∫ ω, X ω i * (Y ω - X ω ⬝ᵥ blpCoef μ X Y) ∂μ) -
    (∫ ω, X ω i ∂μ) * (∫ ω, blpError μ X Y ω ∂μ) = 0
  rw [horth i, hmean, mul_zero, sub_zero]

/-- ECON Result (2.20 linear predictor error variance).
Equality case of `0 ≤ Q_{YY·X}`: `Q_{YY} - Q_{XY}' Q_{XX}⁻¹ Q_{XY} = 0` if and only if `Y = X'β`
almost surely. -/
theorem result_2_20_linear_predictor_error_variance_eq_zero_iff {Ω ι : Type*}
    [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] {μ : Measure Ω}
    {X : Ω → ι → ℝ} {Y : Ω → ℝ} (hA : Assumption2_1 μ X Y) :
    ((∫ ω, Y ω ^ 2 ∂μ) - crossMoment μ X Y ⬝ᵥ ((gramMatrix μ X)⁻¹ *ᵥ crossMoment μ X Y) = 0) ↔
      Y =ᵐ[μ] fun ω => X ω ⬝ᵥ blpCoef μ X Y := by
  have h := (result_2_20_linear_predictor_error_variance hA).1
  rw [← h]
  have hd : MemLp (fun ω => X ω ⬝ᵥ blpCoef μ X Y) 2 μ := by
    simp only [dotProduct]
    exact memLp_finsetSum Finset.univ fun i _ => (hA.memLp_X i).mul_const _
  have he : MemLp (blpError μ X Y) 2 μ := hA.memLp_Y.sub hd
  rw [integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) he.integrable_sq]
  constructor
  · intro h0
    filter_upwards [h0] with ω hω
    simp only [Pi.zero_apply, blpError] at hω
    have h1 := pow_eq_zero_iff (two_ne_zero) |>.mp hω
    linarith
  · intro hY0
    filter_upwards [hY0] with ω hω
    simp [blpError, hω]

/-- ECON Theorem 2.9.
Part 6 without the restriction `2 ≤ r` and without `Assumption 2.1`: for every exponent `r`,
`Y ∈ Lʳ(μ)` and `X · i ∈ Lʳ(μ)` for all `i` imply `e = Y - X'β ∈ Lʳ(μ)`. -/
theorem theorem_2_9_memLp_error {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {μ : Measure Ω} {X : Ω → ι → ℝ} {Y : Ω → ℝ} {r : ℝ≥0∞}
    (hYr : MemLp Y r μ) (hXr : ∀ i : ι, MemLp (fun ω => X ω i) r μ) :
    MemLp (blpError μ X Y) r μ := by
  have hd : MemLp (fun ω => X ω ⬝ᵥ blpCoef μ X Y) r μ := by
    simp only [dotProduct]
    exact memLp_finsetSum Finset.univ fun i _ => (hXr i).mul_const _
  exact hYr.sub hd

/-- ECON Theorem 2.9.
Under `Assumption 2.1` on a finite measure, `e ∈ Lʳ(μ)` for every `r ≤ 2`
(Lyapunov), with no further moment condition. -/
theorem theorem_2_9_memLp_error_le_two {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ι → ℝ} {Y : Ω → ℝ}
    (hA : Assumption2_1 μ X Y) {r : ℝ≥0∞} (hr : r ≤ 2) :
    MemLp (blpError μ X Y) r μ :=
  (theorem_2_9_memLp_error hA.memLp_Y hA.memLp_X).mono_exponent hr

/-- ECON Result (2.22 regression coefficient sub-vectors).
Population form: under `Assumption 2.1` on `X₁ ⊕ᵥ X₂`, the sub-vectors of the projection coefficient
`blpCoef` are `β₁ = Q₁₁·₂⁻¹ Q_{1Y·2}` and `β₂ = Q₂₂·₁⁻¹ Q_{2Y·1}`, with the population blocks
`Q₁₁ = 𝔼[X₁X₁']`, `Q₁₂ = 𝔼[X₁X₂']`, `Q₂₁ = 𝔼[X₂X₁']`, `Q₂₂ = 𝔼[X₂X₂']` and `q_j = 𝔼[X_j Y]`. -/
theorem result_2_22_regression_coefficient_sub_vectors_blpCoef {Ω ι₁ ι₂ : Type*}
    [MeasurableSpace Ω] [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {μ : Measure Ω} {X₁ : Ω → ι₁ → ℝ} {X₂ : Ω → ι₂ → ℝ} {Y : Ω → ℝ}
    (hA : Assumption2_1 μ (fun ω => Sum.elim (X₁ ω) (X₂ ω)) Y) :
    let Q₁₁ := gramMatrix μ X₁
    let Q₁₂ := crossMatrix μ X₁ X₂
    let Q₂₁ := crossMatrix μ X₂ X₁
    let Q₂₂ := gramMatrix μ X₂
    let q₁ := crossMoment μ X₁ Y
    let q₂ := crossMoment μ X₂ Y
    let β := blpCoef μ (fun ω => Sum.elim (X₁ ω) (X₂ ω)) Y
    (β ∘ Sum.inl = (Q₁₁ - Q₁₂ * Q₂₂⁻¹ * Q₂₁)⁻¹ *ᵥ (q₁ - Q₁₂ *ᵥ (Q₂₂⁻¹ *ᵥ q₂))) ∧
      (β ∘ Sum.inr = (Q₂₂ - Q₂₁ * Q₁₁⁻¹ * Q₁₂)⁻¹ *ᵥ (q₂ - Q₂₁ *ᵥ (Q₁₁⁻¹ *ᵥ q₁))) := by
  intro Q₁₁ Q₁₂ Q₂₁ Q₂₂ q₁ q₂ β
  have hgram : gramMatrix μ (fun ω => Sum.elim (X₁ ω) (X₂ ω)) =
      Matrix.fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂ := by
    ext (i | i) (j | j) <;> rfl
  have hcross : crossMoment μ (fun ω => Sum.elim (X₁ ω) (X₂ ω)) Y = Sum.elim q₁ q₂ := by
    ext (i | i) <;> rfl
  have hQ : (Matrix.fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂).PosDef := by
    rw [← hgram]; exact hA.posDef_gram
  obtain ⟨-, -, -, -, h₁, h₂⟩ := result_2_22_regression_coefficient_sub_vectors hQ q₁ q₂
  have hβ : β = (Matrix.fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂)⁻¹ *ᵥ Sum.elim q₁ q₂ := by
    show (gramMatrix μ (fun ω => Sum.elim (X₁ ω) (X₂ ω)))⁻¹ *ᵥ
      crossMoment μ (fun ω => Sum.elim (X₁ ω) (X₂ ω)) Y = _
    rw [hgram, hcross]
  rw [hβ]
  exact ⟨h₁, h₂⟩

/-- ECON Result (2.23 coefficient decomposition).
The residual `u₁ = X₁ - Γᵀ X₂` (`Γ = Q₂₂⁻¹ Q₂₁`) of `result_2_23_coefficient_decomposition` is,
coordinatewise, the projection error of `X₁` on `X₂` (`blpError μ X₂ (X₁ · i)`). It is orthogonal
to `X₂`, and the coefficient is unchanged when `Y` is replaced by its own projection error on `X₂`
(double residualization): `blpCoef μ u₁ Ỹ = β₁`. -/
theorem result_2_23_coefficient_decomposition_residual {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] {μ : Measure Ω}
    {X₁ : Ω → ι₁ → ℝ} {X₂ : Ω → ι₂ → ℝ} {Y : Ω → ℝ}
    (hA : Assumption2_1 μ (fun ω => Sum.elim (X₁ ω) (X₂ ω)) Y) :
    let Γ := (gramMatrix μ X₂)⁻¹ * crossMatrix μ X₂ X₁
    let u₁ : Ω → ι₁ → ℝ := fun ω => X₁ ω - Γᵀ *ᵥ X₂ ω
    let β₁ : ι₁ → ℝ := blpCoef μ (fun ω => Sum.elim (X₁ ω) (X₂ ω)) Y ∘ Sum.inl
    let Yt : Ω → ℝ := blpError μ X₂ Y
    (∀ ω i, u₁ ω i = blpError μ X₂ (fun ω => X₁ ω i) ω) ∧
      (∀ i k, ∫ ω, X₂ ω k * u₁ ω i ∂μ = 0) ∧
      (crossMoment μ u₁ Yt = crossMoment μ u₁ Y) ∧
      (blpCoef μ u₁ Yt = β₁) := by
  intro Γ u₁ β₁ Yt
  have hX₁ : ∀ i : ι₁, MemLp (fun ω => X₁ ω i) 2 μ := fun i => hA.memLp_X (Sum.inl i)
  have hX₂ : ∀ j : ι₂, MemLp (fun ω => X₂ ω j) 2 μ := fun j => hA.memLp_X (Sum.inr j)
  have hgram : gramMatrix μ (fun ω => Sum.elim (X₁ ω) (X₂ ω)) =
      Matrix.fromBlocks (gramMatrix μ X₁) (crossMatrix μ X₁ X₂)
        (crossMatrix μ X₂ X₁) (gramMatrix μ X₂) := by
    ext (i | i) (j | j) <;> rfl
  have hQ : (Matrix.fromBlocks (gramMatrix μ X₁) (crossMatrix μ X₁ X₂)
      (crossMatrix μ X₂ X₁) (gramMatrix μ X₂)).PosDef := by
    rw [← hgram]; exact hA.posDef_gram
  have hQ₂₂ : (gramMatrix μ X₂).PosDef :=
    (result_2_22_regression_coefficient_sub_vectors hQ (0 : ι₁ → ℝ) (0 : ι₂ → ℝ)).2.1
  have hu : ∀ ω i, u₁ ω i = blpError μ X₂ (fun ω => X₁ ω i) ω := by
    intro ω i
    simp only [u₁, Γ, blpError, blpCoef, Pi.sub_apply, mulVec, dotProduct, transpose_apply,
      Matrix.mul_apply, crossMatrix, crossMoment, of_apply]
    congr 1
    refine Finset.sum_congr rfl fun k _ => by ring
  have horth : ∀ i k, ∫ ω, X₂ ω k * u₁ ω i ∂μ = 0 := by
    intro i k
    simp_rw [hu]
    exact result_2_18_projection_error_orthogonality
      (⟨hX₁ i, hX₂, hQ₂₂⟩ : Assumption2_1 μ X₂ (fun ω => X₁ ω i)) k
  have hu_mem : ∀ i, MemLp (fun ω => u₁ ω i) 2 μ := by
    intro i
    have hfun : (fun ω => u₁ ω i) =
        fun ω => X₁ ω i - X₂ ω ⬝ᵥ blpCoef μ X₂ (fun ω => X₁ ω i) := funext fun ω => hu ω i
    have hd : MemLp (fun ω => X₂ ω ⬝ᵥ blpCoef μ X₂ (fun ω => X₁ ω i)) 2 μ := by
      simp only [dotProduct]
      exact memLp_finsetSum Finset.univ fun k _ => (hX₂ k).mul_const _
    rw [hfun]
    exact (hX₁ i).sub hd
  have hcross : crossMoment μ u₁ Yt = crossMoment μ u₁ Y := by
    ext i
    simp only [crossMoment, Yt, blpError]
    have hexp : (fun ω => u₁ ω i * (Y ω - X₂ ω ⬝ᵥ blpCoef μ X₂ Y)) =
        fun ω => u₁ ω i * Y ω - ∑ k : ι₂, blpCoef μ X₂ Y k * (X₂ ω k * u₁ ω i) := by
      ext ω
      simp only [dotProduct, mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => by ring
    have hint : ∀ k, Integrable (fun ω => X₂ ω k * u₁ ω i) μ := fun k =>
      (hX₂ k).integrable_mul (hu_mem i)
    have hintY : Integrable (fun ω => u₁ ω i * Y ω) μ := (hu_mem i).integrable_mul hA.memLp_Y
    rw [hexp, integral_sub hintY
      (integrable_finsetSum Finset.univ fun k _ => (hint k).const_mul (blpCoef μ X₂ Y k)),
      integral_finsetSum Finset.univ fun k _ => (hint k).const_mul (blpCoef μ X₂ Y k)]
    simp only [integral_const_mul, horth i, mul_zero, Finset.sum_const_zero, sub_zero]
  have hdec := result_2_23_coefficient_decomposition hA
  refine ⟨hu, horth, hcross, ?_⟩
  show (gramMatrix μ u₁)⁻¹ *ᵥ crossMoment μ u₁ Yt = β₁
  rw [hcross]
  exact hdec.2.2

/-- ECON Result (2.23 coefficient decomposition).
Double residualization: with `Γ = Q₂₂⁻¹ Q₂₁` and `u₁ = X₁ - Γᵀ X₂`, the short projection
coefficient of `Y` on `X₂` is `Q₂₂⁻¹ Q_{2Y} = β₂ + Γ β₁`, and the double-residualized error
`Ỹ - u₁' β₁` (with `Ỹ = blpError μ X₂ Y`) equals the long-regression projection error `e`
pointwise. -/
theorem result_2_23_coefficient_decomposition_double_residual {Ω ι₁ ι₂ : Type*}
    [MeasurableSpace Ω] [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {μ : Measure Ω} {X₁ : Ω → ι₁ → ℝ} {X₂ : Ω → ι₂ → ℝ} {Y : Ω → ℝ}
    (hA : Assumption2_1 μ (fun ω => Sum.elim (X₁ ω) (X₂ ω)) Y) :
    let Γ := (gramMatrix μ X₂)⁻¹ * crossMatrix μ X₂ X₁
    let u₁ : Ω → ι₁ → ℝ := fun ω => X₁ ω - Γᵀ *ᵥ X₂ ω
    let β := blpCoef μ (fun ω => Sum.elim (X₁ ω) (X₂ ω)) Y
    (blpCoef μ X₂ Y = β ∘ Sum.inr + Γ *ᵥ (β ∘ Sum.inl)) ∧
      (∀ ω, blpError μ X₂ Y ω - u₁ ω ⬝ᵥ (β ∘ Sum.inl) =
        blpError μ (fun ω => Sum.elim (X₁ ω) (X₂ ω)) Y ω) := by
  intro Γ u₁ β
  have hgram : gramMatrix μ (fun ω => Sum.elim (X₁ ω) (X₂ ω)) =
      Matrix.fromBlocks (gramMatrix μ X₁) (crossMatrix μ X₁ X₂)
        (crossMatrix μ X₂ X₁) (gramMatrix μ X₂) := by
    ext (i | i) (j | j) <;> rfl
  have hcross : crossMoment μ (fun ω => Sum.elim (X₁ ω) (X₂ ω)) Y =
      Sum.elim (crossMoment μ X₁ Y) (crossMoment μ X₂ Y) := by
    ext (i | i) <;> rfl
  have hQ : (Matrix.fromBlocks (gramMatrix μ X₁) (crossMatrix μ X₁ X₂)
      (crossMatrix μ X₂ X₁) (gramMatrix μ X₂)).PosDef := by
    rw [← hgram]; exact hA.posDef_gram
  have hQ₂₂ : (gramMatrix μ X₂).PosDef :=
    (result_2_22_regression_coefficient_sub_vectors hQ (0 : ι₁ → ℝ) (0 : ι₂ → ℝ)).2.1
  have hnorm : gramMatrix μ (fun ω => Sum.elim (X₁ ω) (X₂ ω)) *ᵥ β =
      crossMoment μ (fun ω => Sum.elim (X₁ ω) (X₂ ω)) Y := by
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hA.posDef_gram.isUnit
    show _ *ᵥ ((gramMatrix μ (fun ω => Sum.elim (X₁ ω) (X₂ ω)))⁻¹ *ᵥ _) = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have h2 : crossMatrix μ X₂ X₁ *ᵥ (β ∘ Sum.inl) + gramMatrix μ X₂ *ᵥ (β ∘ Sum.inr) =
      crossMoment μ X₂ Y := by
    rw [hgram, hcross] at hnorm
    have h := congrArg (· ∘ Sum.inr) hnorm
    simpa [fromBlocks_mulVec] using h
  have hγ : blpCoef μ X₂ Y = β ∘ Sum.inr + Γ *ᵥ (β ∘ Sum.inl) := by
    have hdet₂ := (Matrix.isUnit_iff_isUnit_det _).mp hQ₂₂.isUnit
    show (gramMatrix μ X₂)⁻¹ *ᵥ crossMoment μ X₂ Y = _
    rw [← h2, mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hdet₂, Matrix.one_mulVec]
    exact add_comm _ _
  refine ⟨hγ, fun ω => ?_⟩
  have hsplit : Sum.elim (X₁ ω) (X₂ ω) ⬝ᵥ β =
      X₁ ω ⬝ᵥ (β ∘ Sum.inl) + X₂ ω ⬝ᵥ (β ∘ Sum.inr) := by
    simp [dotProduct, Fintype.sum_sum_type]
  have htr : (Γᵀ *ᵥ X₂ ω) ⬝ᵥ (β ∘ Sum.inl) = X₂ ω ⬝ᵥ (Γ *ᵥ (β ∘ Sum.inl)) := by
    rw [mulVec_transpose, dotProduct_mulVec]
  show Y ω - X₂ ω ⬝ᵥ blpCoef μ X₂ Y - (X₁ ω - Γᵀ *ᵥ X₂ ω) ⬝ᵥ (β ∘ Sum.inl) =
    Y ω - Sum.elim (X₁ ω) (X₂ ω) ⬝ᵥ β
  rw [hsplit, hγ, sub_dotProduct, htr, dotProduct_add]
  ring

/-- ECON Result (2.24 omitted variable bias).
Omitted variable bias formula: under `Assumption 2.1` on `X₁ ⊕ᵥ X₂`, the short-regression
projection coefficient `γ₁ = blpCoef μ X₁ Y` relates to the long-regression sub-vectors
`(β₁, β₂)` via `γ₁ = β₁ + (Q₁₁⁻¹ Q₁₂) *ᵥ β₂`. -/
theorem result_2_24_omitted_variable_bias {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] {μ : Measure Ω}
    {X₁ : Ω → ι₁ → ℝ} {X₂ : Ω → ι₂ → ℝ} {Y : Ω → ℝ}
    (hA : Assumption2_1 μ (fun ω => Sum.elim (X₁ ω) (X₂ ω)) Y) :
    let β := blpCoef μ (fun ω => Sum.elim (X₁ ω) (X₂ ω)) Y
    let β₁ : ι₁ → ℝ := β ∘ Sum.inl
    let β₂ : ι₂ → ℝ := β ∘ Sum.inr
    let γ₁ : ι₁ → ℝ := blpCoef μ X₁ Y
    let Γ₁₂ : Matrix ι₁ ι₂ ℝ := (gramMatrix μ X₁)⁻¹ * crossMatrix μ X₁ X₂
    γ₁ = β₁ + Γ₁₂ *ᵥ β₂ := by
  intro β β₁ β₂ γ₁ Γ₁₂
  have hQ_block : (Matrix.fromBlocks (gramMatrix μ X₁) (crossMatrix μ X₁ X₂)
      (crossMatrix μ X₂ X₁) (gramMatrix μ X₂)).PosDef := by
    simpa only [gramMatrix_sumElim] using hA.posDef_gram
  have hQ₁₁ : (gramMatrix μ X₁).PosDef := (posDef_fromBlocks_parts hQ_block).1
  have hQb : gramMatrix μ (fun ω => Sum.elim (X₁ ω) (X₂ ω)) *ᵥ β =
      crossMoment μ (fun ω => Sum.elim (X₁ ω) (X₂ ω)) Y :=
    mulVec_inv_mulVec_of_posDef hA.posDef_gram _
  rw [gramMatrix_sumElim, crossMoment_sumElim] at hQb
  have hrow1 : gramMatrix μ X₁ *ᵥ β₁ + crossMatrix μ X₁ X₂ *ᵥ β₂ = crossMoment μ X₁ Y := by
    have h := congr_arg (· ∘ Sum.inl) hQb
    simpa [fromBlocks_mulVec, β₁, β₂] using h
  dsimp only [γ₁, blpCoef, Γ₁₂]
  rw [← hrow1, mulVec_add, inv_mulVec_mulVec_of_posDef hQ₁₁, Matrix.mulVec_mulVec]

/-- ECON Result (2.24 omitted variable bias).
The short and long coefficients coincide exactly when the omitted-variable bias vanishes:
`γ₁ = β₁ ↔ Γ₁₂ *ᵥ β₂ = 0`. -/
theorem result_2_24_omitted_variable_bias_iff {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] {μ : Measure Ω}
    {X₁ : Ω → ι₁ → ℝ} {X₂ : Ω → ι₂ → ℝ} {Y : Ω → ℝ}
    (hA : Assumption2_1 μ (fun ω => Sum.elim (X₁ ω) (X₂ ω)) Y) :
    blpCoef μ X₁ Y = blpCoef μ (fun ω => Sum.elim (X₁ ω) (X₂ ω)) Y ∘ Sum.inl ↔
      ((gramMatrix μ X₁)⁻¹ * crossMatrix μ X₁ X₂) *ᵥ
        (blpCoef μ (fun ω => Sum.elim (X₁ ω) (X₂ ω)) Y ∘ Sum.inr) = 0 := by
  have h := result_2_24_omitted_variable_bias hA
  simp only at h
  rw [h]
  exact ⟨fun h' => by simpa using h', fun h' => by rw [h', add_zero]⟩

/-- ECON Result (2.24 omitted variable bias).
With a single omitted regressor (`Unique ι₂`), the short and long coefficients coincide
exactly when `Γ₁₂ = 0` or `β₂ = 0`. -/
theorem result_2_24_omitted_variable_bias_iff_unique {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Unique ι₂] {μ : Measure Ω}
    {X₁ : Ω → ι₁ → ℝ} {X₂ : Ω → ι₂ → ℝ} {Y : Ω → ℝ}
    (hA : Assumption2_1 μ (fun ω => Sum.elim (X₁ ω) (X₂ ω)) Y) :
    blpCoef μ X₁ Y = blpCoef μ (fun ω => Sum.elim (X₁ ω) (X₂ ω)) Y ∘ Sum.inl ↔
      ((gramMatrix μ X₁)⁻¹ * crossMatrix μ X₁ X₂ = 0 ∨
        blpCoef μ (fun ω => Sum.elim (X₁ ω) (X₂ ω)) Y ∘ Sum.inr = 0) := by
  rw [result_2_24_omitted_variable_bias_iff hA]
  generalize (gramMatrix μ X₁)⁻¹ * crossMatrix μ X₁ X₂ = Γ
  generalize blpCoef μ (fun ω => Sum.elim (X₁ ω) (X₂ ω)) Y ∘ Sum.inr = b
  have hmv : ∀ i, (Γ *ᵥ b) i = Γ i default * b default := by
    intro i
    simp [mulVec, dotProduct]
  constructor
  · intro h
    by_cases hb : b default = 0
    · right
      funext j
      rw [Unique.eq_default j]
      exact hb
    · left
      ext i j
      rw [Matrix.zero_apply, Unique.eq_default j]
      have hi := congr_fun h i
      rw [hmv, Pi.zero_apply] at hi
      exact (mul_eq_zero.mp hi).resolve_right hb
  · rintro (h | h)
    · rw [h, Matrix.zero_mulVec]
    · rw [h, Matrix.mulVec_zero]

/-! ### Sections 2.25-2.29: Linear Approximation, Stable Populations, Reverse Regression, and Random Coefficients -/

/-- ECON Result (2.25 equivalence of linear approximation and prediction).
Under `Assumption 2.1` and measurability of `X`, for every `b`,
`∫ (𝔼[Y | X] - X' b)² = S(b) - ∫ (Y - 𝔼[Y | X])²`, so `β = blpCoef μ X Y` uniquely minimizes
the mean squared approximation error to the CEF `𝔼[Y | X]`. -/
theorem result_2_25_equivalence_linear_approximation_prediction
    {Ω ι : Type*} [mΩ : MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ι → ℝ} {Y : Ω → ℝ} (hA : Assumption2_1 μ X Y) (hX : Measurable X) :
    (∀ b : ι → ℝ,
      ∫ ω, (μ[Y | MeasurableSpace.comap X inferInstance] ω - X ω ⬝ᵥ b) ^ 2 ∂μ =
        blpSqError μ X Y b -
          ∫ ω, (Y ω - μ[Y | MeasurableSpace.comap X inferInstance] ω) ^ 2 ∂μ) ∧
      (∀ b : ι → ℝ, b ≠ blpCoef μ X Y →
        ∫ ω, (μ[Y | MeasurableSpace.comap X inferInstance] ω -
            X ω ⬝ᵥ blpCoef μ X Y) ^ 2 ∂μ <
          ∫ ω, (μ[Y | MeasurableSpace.comap X inferInstance] ω - X ω ⬝ᵥ b) ^ 2 ∂μ) := by
  have hm_le : MeasurableSpace.comap X inferInstance ≤ mΩ := hX.comap_le
  have hmX_memLp : MemLp (μ[Y | MeasurableSpace.comap X inferInstance]) 2 μ :=
    hA.memLp_Y.condExp one_le_two
  have he_cef : MemLp (fun ω => Y ω - μ[Y | MeasurableSpace.comap X inferInstance] ω) 2 μ :=
    hA.memLp_Y.sub hmX_memLp
  have hY_int : Integrable Y μ := hA.memLp_Y.integrable one_le_two
  have hmX_int : Integrable (μ[Y | MeasurableSpace.comap X inferInstance]) μ := integrable_condExp
  have he_cef_int : Integrable (fun ω => Y ω - μ[Y | MeasurableSpace.comap X inferInstance] ω) μ :=
    hY_int.sub hmX_int
  have hce_zero :
      μ[fun ω => Y ω - μ[Y | MeasurableSpace.comap X inferInstance] ω |
        MeasurableSpace.comap X inferInstance] =ᵐ[μ] 0 := by
    have hself :
        μ[μ[Y | MeasurableSpace.comap X inferInstance] |
          MeasurableSpace.comap X inferInstance] =
          μ[Y | MeasurableSpace.comap X inferInstance] :=
      condExp_of_stronglyMeasurable hm_le stronglyMeasurable_condExp hmX_int
    filter_upwards [condExp_sub hY_int hmX_int (MeasurableSpace.comap X inferInstance)] with ω h1
    change μ[fun ω' => Y ω' - μ[Y | MeasurableSpace.comap X inferInstance] ω' |
      MeasurableSpace.comap X inferInstance] ω = 0
    have h1' : (Y - μ[Y | MeasurableSpace.comap X inferInstance]) =
        fun ω' => Y ω' - μ[Y | MeasurableSpace.comap X inferInstance] ω' := rfl
    rw [← h1', h1, Pi.sub_apply, hself, sub_self]
  have hid : ∀ b : ι → ℝ,
      ∫ ω, (μ[Y | MeasurableSpace.comap X inferInstance] ω - X ω ⬝ᵥ b) ^ 2 ∂μ =
        blpSqError μ X Y b -
          ∫ ω, (Y ω - μ[Y | MeasurableSpace.comap X inferInstance] ω) ^ 2 ∂μ := by
    intro b
    let g : Ω → ℝ := fun ω => μ[Y | MeasurableSpace.comap X inferInstance] ω - X ω ⬝ᵥ b
    have hXb : MemLp (fun ω => X ω ⬝ᵥ b) 2 μ := memLp_dotProduct hA.memLp_X b
    have hg_memLp : MemLp g 2 μ := hmX_memLp.sub hXb
    have hdot_cont : Continuous (fun v : ι → ℝ => v ⬝ᵥ b) := by
      simp only [dotProduct]
      exact continuous_finsetSum Finset.univ fun i _ => (continuous_apply i).mul continuous_const
    have hXb_sm : StronglyMeasurable[MeasurableSpace.comap X inferInstance]
        (fun ω => X ω ⬝ᵥ b) :=
      (hdot_cont.measurable.comp (comap_measurable X)).stronglyMeasurable
    have hg_sm : StronglyMeasurable[MeasurableSpace.comap X inferInstance] g :=
      stronglyMeasurable_condExp.sub hXb_sm
    have hprod_int : Integrable (g * fun ω => Y ω - μ[Y | MeasurableSpace.comap X inferInstance] ω) μ :=
      hg_memLp.integrable_mul he_cef
    have hpulled := condExp_mul_of_stronglyMeasurable_left hg_sm hprod_int he_cef_int
    have hcross_zero :
        ∫ ω, g ω * (Y ω - μ[Y | MeasurableSpace.comap X inferInstance] ω) ∂μ = 0 := by
      have h1 :
          ∫ ω, (g * fun ω' => Y ω' - μ[Y | MeasurableSpace.comap X inferInstance] ω') ω ∂μ =
            ∫ ω, μ[g * fun ω' => Y ω' - μ[Y | MeasurableSpace.comap X inferInstance] ω' |
              MeasurableSpace.comap X inferInstance] ω ∂μ :=
        (integral_condExp hm_le).symm
      change ∫ ω, (g * fun ω' => Y ω' - μ[Y | MeasurableSpace.comap X inferInstance] ω') ω ∂μ = 0
      rw [h1]
      have hae0 :
          μ[g * fun ω' => Y ω' - μ[Y | MeasurableSpace.comap X inferInstance] ω' |
            MeasurableSpace.comap X inferInstance] =ᵐ[μ] fun _ => (0 : ℝ) := by
        filter_upwards [hpulled, hce_zero] with ω hp hz
        simp only [Pi.mul_apply, Pi.zero_apply] at hp hz
        rw [hp, hz, mul_zero]
      rw [integral_congr_ae hae0, integral_zero]
    have hsq1 : Integrable (fun ω => (Y ω - μ[Y | MeasurableSpace.comap X inferInstance] ω) ^ 2) μ :=
      he_cef.integrable_sq
    have hsq2 : Integrable (fun ω => g ω ^ 2) μ := hg_memLp.integrable_sq
    have hsq12 :
        Integrable (fun ω =>
          (Y ω - μ[Y | MeasurableSpace.comap X inferInstance] ω) ^ 2 + g ω ^ 2) μ :=
      hsq1.add hsq2
    have hprod_int' :
        Integrable (fun ω => g ω * (Y ω - μ[Y | MeasurableSpace.comap X inferInstance] ω)) μ :=
      hprod_int
    have hcr2 :
        Integrable (fun ω => 2 * (g ω * (Y ω - μ[Y | MeasurableSpace.comap X inferInstance] ω))) μ :=
      hprod_int'.const_mul 2
    have hexp : (fun ω => (Y ω - X ω ⬝ᵥ b) ^ 2) =
        fun ω =>
          ((Y ω - μ[Y | MeasurableSpace.comap X inferInstance] ω) ^ 2 + g ω ^ 2) +
            2 * (g ω * (Y ω - μ[Y | MeasurableSpace.comap X inferInstance] ω)) := by
      ext ω; dsimp only [g]; ring
    have hS : blpSqError μ X Y b =
        (∫ ω, (Y ω - μ[Y | MeasurableSpace.comap X inferInstance] ω) ^ 2 ∂μ) +
          ∫ ω, g ω ^ 2 ∂μ := by
      rw [blpSqError, hexp, integral_add hsq12 hcr2, integral_add hsq1 hsq2,
        integral_const_mul, hcross_zero, mul_zero, add_zero]
    linarith
  refine ⟨hid, fun b hb => ?_⟩
  rw [hid (blpCoef μ X Y), hid b]
  have hstrict := (result_2_18_explicit_linear_projection hA).2 b hb
  linarith

/-- ECON Result (2.25 equivalence of linear approximation and prediction).
Only the moment part of `Assumption 2.1` (`Y, X · i ∈ L²(μ)`) is needed for the decomposition
`S(b) = 𝔼[(Y - 𝔼[Y | X])²] + d(b)` for every `b`. Hence `S` and `d` order all coefficient vectors
identically and have the same minimizers even when `𝔼[X X']` is singular. -/
theorem result_2_25_equivalence_linear_approximation_prediction_memLp
    {Ω ι : Type*} [mΩ : MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ι → ℝ} {Y : Ω → ℝ} (hY : MemLp Y 2 μ)
    (hXL2 : ∀ i : ι, MemLp (fun ω => X ω i) 2 μ) (hX : Measurable X) :
    (∀ b : ι → ℝ,
      blpSqError μ X Y b =
        (∫ ω, (Y ω - μ[Y | MeasurableSpace.comap X inferInstance] ω) ^ 2 ∂μ) +
          ∫ ω, (μ[Y | MeasurableSpace.comap X inferInstance] ω - X ω ⬝ᵥ b) ^ 2 ∂μ) ∧
      (∀ b b' : ι → ℝ,
        (∫ ω, (μ[Y | MeasurableSpace.comap X inferInstance] ω - X ω ⬝ᵥ b) ^ 2 ∂μ ≤
          ∫ ω, (μ[Y | MeasurableSpace.comap X inferInstance] ω - X ω ⬝ᵥ b') ^ 2 ∂μ) ↔
          blpSqError μ X Y b ≤ blpSqError μ X Y b') := by
  have hm_le : MeasurableSpace.comap X inferInstance ≤ mΩ := hX.comap_le
  have hmX_memLp : MemLp (μ[Y | MeasurableSpace.comap X inferInstance]) 2 μ :=
    hY.condExp one_le_two
  have he_cef : MemLp (fun ω => Y ω - μ[Y | MeasurableSpace.comap X inferInstance] ω) 2 μ :=
    hY.sub hmX_memLp
  have hY_int : Integrable Y μ := hY.integrable one_le_two
  have hmX_int : Integrable (μ[Y | MeasurableSpace.comap X inferInstance]) μ := integrable_condExp
  have he_cef_int :
      Integrable (fun ω => Y ω - μ[Y | MeasurableSpace.comap X inferInstance] ω) μ :=
    hY_int.sub hmX_int
  have hce_zero :
      μ[fun ω => Y ω - μ[Y | MeasurableSpace.comap X inferInstance] ω |
        MeasurableSpace.comap X inferInstance] =ᵐ[μ] 0 := by
    have hself :
        μ[μ[Y | MeasurableSpace.comap X inferInstance] |
          MeasurableSpace.comap X inferInstance] =
          μ[Y | MeasurableSpace.comap X inferInstance] :=
      condExp_of_stronglyMeasurable hm_le stronglyMeasurable_condExp hmX_int
    filter_upwards [condExp_sub hY_int hmX_int (MeasurableSpace.comap X inferInstance)] with ω h1
    change μ[fun ω' => Y ω' - μ[Y | MeasurableSpace.comap X inferInstance] ω' |
      MeasurableSpace.comap X inferInstance] ω = 0
    have h1' : (Y - μ[Y | MeasurableSpace.comap X inferInstance]) =
        fun ω' => Y ω' - μ[Y | MeasurableSpace.comap X inferInstance] ω' := rfl
    rw [← h1', h1, Pi.sub_apply, hself, sub_self]
  have hid : ∀ b : ι → ℝ,
      blpSqError μ X Y b =
        (∫ ω, (Y ω - μ[Y | MeasurableSpace.comap X inferInstance] ω) ^ 2 ∂μ) +
          ∫ ω, (μ[Y | MeasurableSpace.comap X inferInstance] ω - X ω ⬝ᵥ b) ^ 2 ∂μ := by
    intro b
    let g : Ω → ℝ := fun ω => μ[Y | MeasurableSpace.comap X inferInstance] ω - X ω ⬝ᵥ b
    have hXb : MemLp (fun ω => X ω ⬝ᵥ b) 2 μ := by
      simp only [dotProduct]
      exact memLp_finsetSum Finset.univ fun i _ => (hXL2 i).mul_const (b i)
    have hg_memLp : MemLp g 2 μ := hmX_memLp.sub hXb
    have hdot_cont : Continuous (fun v : ι → ℝ => v ⬝ᵥ b) := by
      simp only [dotProduct]
      exact continuous_finsetSum Finset.univ fun i _ => (continuous_apply i).mul continuous_const
    have hXb_sm : StronglyMeasurable[MeasurableSpace.comap X inferInstance]
        (fun ω => X ω ⬝ᵥ b) :=
      (hdot_cont.measurable.comp (comap_measurable X)).stronglyMeasurable
    have hg_sm : StronglyMeasurable[MeasurableSpace.comap X inferInstance] g :=
      stronglyMeasurable_condExp.sub hXb_sm
    have hprod_int :
        Integrable (g * fun ω => Y ω - μ[Y | MeasurableSpace.comap X inferInstance] ω) μ :=
      hg_memLp.integrable_mul he_cef
    have hpulled := condExp_mul_of_stronglyMeasurable_left hg_sm hprod_int he_cef_int
    have hcross_zero :
        ∫ ω, g ω * (Y ω - μ[Y | MeasurableSpace.comap X inferInstance] ω) ∂μ = 0 := by
      have h1 :
          ∫ ω, (g * fun ω' => Y ω' - μ[Y | MeasurableSpace.comap X inferInstance] ω') ω ∂μ =
            ∫ ω, μ[g * fun ω' => Y ω' - μ[Y | MeasurableSpace.comap X inferInstance] ω' |
              MeasurableSpace.comap X inferInstance] ω ∂μ :=
        (integral_condExp hm_le).symm
      change ∫ ω, (g * fun ω' => Y ω' - μ[Y | MeasurableSpace.comap X inferInstance] ω') ω ∂μ = 0
      rw [h1]
      have hae0 :
          μ[g * fun ω' => Y ω' - μ[Y | MeasurableSpace.comap X inferInstance] ω' |
            MeasurableSpace.comap X inferInstance] =ᵐ[μ] fun _ => (0 : ℝ) := by
        filter_upwards [hpulled, hce_zero] with ω hp hz
        simp only [Pi.mul_apply, Pi.zero_apply] at hp hz
        rw [hp, hz, mul_zero]
      rw [integral_congr_ae hae0, integral_zero]
    have hsq1 :
        Integrable (fun ω => (Y ω - μ[Y | MeasurableSpace.comap X inferInstance] ω) ^ 2) μ :=
      he_cef.integrable_sq
    have hsq2 : Integrable (fun ω => g ω ^ 2) μ := hg_memLp.integrable_sq
    have hsq12 :
        Integrable (fun ω =>
          (Y ω - μ[Y | MeasurableSpace.comap X inferInstance] ω) ^ 2 + g ω ^ 2) μ :=
      hsq1.add hsq2
    have hcr2 :
        Integrable
          (fun ω => 2 * (g ω * (Y ω - μ[Y | MeasurableSpace.comap X inferInstance] ω))) μ :=
      hprod_int.const_mul 2
    have hexp : (fun ω => (Y ω - X ω ⬝ᵥ b) ^ 2) =
        fun ω =>
          ((Y ω - μ[Y | MeasurableSpace.comap X inferInstance] ω) ^ 2 + g ω ^ 2) +
            2 * (g ω * (Y ω - μ[Y | MeasurableSpace.comap X inferInstance] ω)) := by
      ext ω; dsimp only [g]; ring
    have hS : blpSqError μ X Y b =
        (∫ ω, (Y ω - μ[Y | MeasurableSpace.comap X inferInstance] ω) ^ 2 ∂μ) +
          ∫ ω, g ω ^ 2 ∂μ := by
      rw [blpSqError, hexp, integral_add hsq12 hcr2, integral_add hsq1 hsq2,
        integral_const_mul, hcross_zero, mul_zero, add_zero]
    exact hS
  refine ⟨hid, fun b b' => ?_⟩
  rw [hid b, hid b']
  constructor <;> intro h <;> linarith

/-- ECON Result (2.26 regression slope in a stable population).
In a bivariate stable population (`MemLp X 2 μ`, `MemLp Y 2 μ`, `0 < Var[X; μ]`,
`Var[X; μ] = Var[Y; μ]`, `∫ X = ∫ Y`), the simple linear projection slope
`β = cov[X, Y; μ] / Var[X; μ]` satisfies `β ≤ 1`, with `β < 1 ↔ ¬ (Y =ᵐ[μ] X)`. -/
theorem result_2_26_regression_slope_stable_population {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hVar_pos : 0 < Var[X; μ]) (hVar_eq : Var[X; μ] = Var[Y; μ])
    (hmean_eq : ∫ ω, X ω ∂μ = ∫ ω, Y ω ∂μ) :
    let β := cov[X, Y; μ] / Var[X; μ]
    β ≤ 1 ∧ (β < 1 ↔ ¬ (Y =ᵐ[μ] X)) := by
  intro β
  have hsub_memLp : MemLp (fun ω => Y ω - X ω) 2 μ := hY.sub hX
  have hsub_mean : ∫ ω, (Y ω - X ω) ∂μ = 0 := by
    rw [integral_sub (hY.integrable one_le_two) (hX.integrable one_le_two), hmean_eq, sub_self]
  have hvar_sub : Var[fun ω => Y ω - X ω; μ] = ∫ ω, (Y ω - X ω) ^ 2 ∂μ := by
    rw [variance_eq_sub hsub_memLp]
    change (∫ ω, (Y ω - X ω) ^ 2 ∂μ) - (∫ ω, (Y ω - X ω) ∂μ) ^ 2 = _
    rw [hsub_mean]
    ring
  have hvar_expand : ∫ ω, (Y ω - X ω) ^ 2 ∂μ = 2 * (Var[X; μ] - cov[X, Y; μ]) := by
    rw [← hvar_sub, variance_fun_sub hY hX, ← hVar_eq, covariance_comm Y X]
    ring
  have hsq_nn : 0 ≤ ∫ ω, (Y ω - X ω) ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
  have hcov_le : cov[X, Y; μ] ≤ Var[X; μ] := by linarith
  have hβ_le : β ≤ 1 := (div_le_one hVar_pos).mpr hcov_le
  refine ⟨hβ_le, ?_⟩
  have hβ_eq_one_iff : β = 1 ↔ Y =ᵐ[μ] X := by
    have h1 : β = 1 ↔ ∫ ω, (Y ω - X ω) ^ 2 ∂μ = 0 := by
      dsimp only [β]
      rw [div_eq_one_iff_eq hVar_pos.ne', hvar_expand]
      constructor <;> intro h <;> linarith
    rw [h1, integral_eq_zero_iff_of_nonneg_ae (ae_of_all μ fun ω => sq_nonneg _)
      hsub_memLp.integrable_sq]
    constructor
    · intro hae
      filter_upwards [hae] with ω hω
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hω)
    · intro hae
      filter_upwards [hae] with ω hω
      simp [hω]
  constructor
  · intro hlt heq
    exact hlt.ne (hβ_eq_one_iff.mpr heq)
  · intro hne
    exact lt_of_le_of_ne hβ_le (mt hβ_eq_one_iff.mp hne)

/-- ECON Result (2.26 regression slope in a stable population).
Lower half of the correlation bound `-1 ≤ corr(X, Y)`: if `0 < Var[X; μ] = Var[Y; μ]`, the
simple projection slope `β = cov[X, Y; μ] / Var[X; μ]` satisfies `-1 ≤ β`. -/
theorem result_2_26_regression_slope_stable_population_ge_neg_one {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hVar_pos : 0 < Var[X; μ]) (hVar_eq : Var[X; μ] = Var[Y; μ]) :
    -1 ≤ cov[X, Y; μ] / Var[X; μ] := by
  have h := variance_nonneg (fun ω => X ω + Y ω) μ
  rw [variance_fun_add hX hY, ← hVar_eq] at h
  rw [le_div_iff₀ hVar_pos]
  linarith

/-- ECON Result (2.26 condition for variance convergence).
In the simple linear projection `Y = X β + α + e` with `0 < Var[X; μ]`,
`Var[Y; μ] = β² Var[X; μ] + Var[e; μ]`, so `Var[Y; μ] < Var[X; μ] ↔ β² < 1 - Var[e; μ] / Var[X; μ]`. -/
theorem result_2_26_condition_variance_convergence {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (hVarX : 0 < Var[X; μ]) :
    let β := cov[X, Y; μ] / Var[X; μ]
    let α := (∫ ω, Y ω ∂μ) - β * (∫ ω, X ω ∂μ)
    let e : Ω → ℝ := fun ω => Y ω - (X ω * β + α)
    (Var[Y; μ] = β ^ 2 * Var[X; μ] + Var[e; μ]) ∧
      (Var[Y; μ] < Var[X; μ] ↔ β ^ 2 < 1 - Var[e; μ] / Var[X; μ]) := by
  intro β α e
  let pred : Ω → ℝ := fun ω => X ω * β + α
  have hpred_memLp : MemLp pred 2 μ := (hX.mul_const β).add (memLp_const α)
  have he_memLp : MemLp e 2 μ := hY.sub hpred_memLp
  have hcov_X_e : cov[X, e; μ] = 0 := by
    have he_eq : e = (Y - fun ω => β * X ω) - fun _ => α := by
      ext ω; simp only [e, Pi.sub_apply]; ring
    rw [he_eq, covariance_sub_right hX (hY.sub (hX.const_mul β)) (memLp_const α),
      covariance_const_right, sub_zero, covariance_sub_right hX hY (hX.const_mul β),
      covariance_const_mul_right, covariance_self hX.aemeasurable]
    dsimp only [β]
    rw [div_mul_cancel₀ _ hVarX.ne', sub_self]
  have hcov_pred_e : cov[pred, e; μ] = 0 := by
    have hp_eq : pred = (fun ω => β * X ω) + fun _ => α := by
      ext ω; simp only [pred, Pi.add_apply]; ring
    rw [hp_eq, covariance_add_left (hX.const_mul β) (memLp_const α) he_memLp,
      covariance_const_left, add_zero, covariance_const_mul_left, hcov_X_e, mul_zero]
  have hvar_pred : Var[pred; μ] = β ^ 2 * Var[X; μ] := by
    have hp_eq : pred = fun ω => β * X ω + α := by ext ω; dsimp only [pred]; ring
    rw [hp_eq, variance_add_const (hX.const_mul β).aestronglyMeasurable α, variance_const_mul]
  have hY_split : Y = fun ω => pred ω + e ω := by ext ω; dsimp only [pred, e]; ring
  have hvar_decomp : Var[Y; μ] = β ^ 2 * Var[X; μ] + Var[e; μ] := by
    conv_lhs => rw [hY_split]
    rw [variance_fun_add hpred_memLp he_memLp, hcov_pred_e, hvar_pred]
    ring
  refine ⟨hvar_decomp, ?_⟩
  rw [hvar_decomp]
  constructor
  · intro hlt
    have hdiv : (β ^ 2 * Var[X; μ] + Var[e; μ]) / Var[X; μ] < Var[X; μ] / Var[X; μ] :=
      div_lt_div_of_pos_right hlt hVarX
    rw [add_div, mul_div_cancel_right₀ _ hVarX.ne', div_self hVarX.ne'] at hdiv
    linarith
  · intro hlt
    have hmul : (β ^ 2 + Var[e; μ] / Var[X; μ]) * Var[X; μ] < 1 * Var[X; μ] :=
      mul_lt_mul_of_pos_right (by linarith) hVarX
    rw [add_mul, div_mul_cancel₀ _ hVarX.ne', one_mul] at hmul
    exact hmul

/-- ECON Result (2.27 coefficients of reverse regression).
When `X` and `Y` have unit variance (`Var[X; μ] = 1`, `Var[Y; μ] = 1`), both the forward
projection slope of `Y` on `(X, 1)` and the reverse projection slope of `X` on `(Y, 1)` equal
`cov[X, Y; μ]`. -/
theorem result_2_27_coefficients_reverse_regression {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hVarX : Var[X; μ] = 1) (hVarY : Var[Y; μ] = 1) :
    let β := cov[X, Y; μ] / Var[X; μ]
    let β_star := cov[Y, X; μ] / Var[Y; μ]
    let X_aug : Ω → Fin 2 → ℝ := fun ω => Fin.snoc (fun _ : Fin 1 => X ω) 1
    let Y_aug : Ω → Fin 2 → ℝ := fun ω => Fin.snoc (fun _ : Fin 1 => Y ω) 1
    (β = cov[X, Y; μ]) ∧ (β_star = cov[X, Y; μ]) ∧ (β = β_star) ∧
      (blpCoef μ X_aug Y 0 = cov[X, Y; μ]) ∧
      (blpCoef μ Y_aug X 0 = cov[X, Y; μ]) := by
  intro β β_star X_aug Y_aug
  have hβ : β = cov[X, Y; μ] := by dsimp only [β]; rw [hVarX, div_one]
  have hβs : β_star = cov[X, Y; μ] := by
    dsimp only [β_star]; rw [hVarY, div_one, covariance_comm]
  have hcovX_pd : (covMat μ (fun ω => fun _ : Fin 1 => X ω)).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun c hc => ?_⟩
    · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
      ext i j; fin_cases i; fin_cases j; rfl
    · have hc0 : c 0 ≠ 0 := fun h0 => hc (by ext i; fin_cases i; exact h0)
      simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_one, covMat, of_apply,
        covariance_self hX.aemeasurable, hVarX, one_mul]
      exact mul_self_pos.mpr hc0
  have hcovY_pd : (covMat μ (fun ω => fun _ : Fin 1 => Y ω)).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun c hc => ?_⟩
    · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
      ext i j; fin_cases i; fin_cases j; rfl
    · have hc0 : c 0 ≠ 0 := fun h0 => hc (by ext i; fin_cases i; exact h0)
      simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_one, covMat, of_apply,
        covariance_self hY.aemeasurable, hVarY, one_mul]
      exact mul_self_pos.mpr hc0
  have htX := (theorem_2_10 hY (fun _ : Fin 1 => hX)).2 hcovX_pd
  have htY := (theorem_2_10 hX (fun _ : Fin 1 => hY)).2 hcovY_pd
  have hblpX : blpCoef μ X_aug Y 0 = cov[X, Y; μ] := by
    have h0 := congr_fun htX (Fin.castSucc (0 : Fin 1))
    simp only [Fin.snoc_castSucc] at h0
    change blpCoef μ X_aug Y 0 = _ at h0
    rw [h0]
    have hcov1 : covMat μ (fun ω => fun _ : Fin 1 => X ω) = 1 := by
      ext i j; fin_cases i; fin_cases j
      simp [covMat, covariance_self hX.aemeasurable, hVarX]
    rw [hcov1, inv_one, Matrix.one_mulVec]
    rfl
  have hblpY : blpCoef μ Y_aug X 0 = cov[X, Y; μ] := by
    have h0 := congr_fun htY (Fin.castSucc (0 : Fin 1))
    simp only [Fin.snoc_castSucc] at h0
    change blpCoef μ Y_aug X 0 = _ at h0
    rw [h0]
    have hcov1 : covMat μ (fun ω => fun _ : Fin 1 => Y ω) = 1 := by
      ext i j; fin_cases i; fin_cases j
      simp [covMat, covariance_self hY.aemeasurable, hVarY]
    rw [hcov1, inv_one, Matrix.one_mulVec]
    exact covariance_comm Y X
  exact ⟨hβ, hβs, hβ.trans hβs.symm, hblpX, hblpY⟩

/-- ECON Result (2.27 coefficients of reverse regression).
Stable-population form of the book's proof: if `0 < Var[X; μ] = Var[Y; μ]` and `∫ X = ∫ Y`,
the projection of `Y` on `(X, 1)` and the reverse projection of `X` on `(Y, 1)` have the same
coefficient vector, so `β* = β` and `α* = α`. -/
theorem result_2_27_coefficients_reverse_regression_stable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hVar_pos : 0 < Var[X; μ]) (hVar_eq : Var[X; μ] = Var[Y; μ])
    (hmean_eq : ∫ ω, X ω ∂μ = ∫ ω, Y ω ∂μ) :
    blpCoef μ (fun ω => Fin.snoc (fun _ : Fin 1 => X ω) 1) Y =
      blpCoef μ (fun ω => Fin.snoc (fun _ : Fin 1 => Y ω) 1) X := by
  have hVarY_pos : 0 < Var[Y; μ] := hVar_eq ▸ hVar_pos
  have hcovX_pd : (covMat μ (fun ω => fun _ : Fin 1 => X ω)).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun c hc => ?_⟩
    · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
      ext i j; fin_cases i; fin_cases j; rfl
    · have hc0 : c 0 ≠ 0 := fun h0 => hc (by ext i; fin_cases i; exact h0)
      simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_one, covMat, of_apply,
        covariance_self hX.aemeasurable]
      nlinarith [mul_self_pos.mpr hc0, hVar_pos]
  have hcovY_pd : (covMat μ (fun ω => fun _ : Fin 1 => Y ω)).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun c hc => ?_⟩
    · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
      ext i j; fin_cases i; fin_cases j; rfl
    · have hc0 : c 0 ≠ 0 := fun h0 => hc (by ext i; fin_cases i; exact h0)
      simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_one, covMat, of_apply,
        covariance_self hY.aemeasurable]
      nlinarith [mul_self_pos.mpr hc0, hVarY_pos]
  have htX := (theorem_2_10 hY (fun _ : Fin 1 => hX)).2 hcovX_pd
  have htY := (theorem_2_10 hX (fun _ : Fin 1 => hY)).2 hcovY_pd
  have hmat : covMat μ (fun ω => fun _ : Fin 1 => X ω) =
      covMat μ (fun ω => fun _ : Fin 1 => Y ω) := by
    ext i j; fin_cases i; fin_cases j
    simp [covMat, covariance_self hX.aemeasurable, covariance_self hY.aemeasurable, hVar_eq]
  have hvec : covVec μ (fun ω => fun _ : Fin 1 => X ω) Y =
      covVec μ (fun ω => fun _ : Fin 1 => Y ω) X := by
    ext i; simp [covVec, covariance_comm]
  simp only [hmat, hvec, hmean_eq] at htX htY
  exact htX.trans htY.symm

/-- ECON Result (2.28 linear CEF and linear projection).
Under `Assumption 2.1` and measurability of `X`, if the conditional expectation is linear
(`μ[Y | σX] =ᵐ[μ] fun ω => X ω ⬝ᵥ b₀`), then `b₀` equals the linear projection coefficient
`blpCoef μ X Y`. -/
theorem result_2_28_linear_cef_linear_projection
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ι → ℝ} {Y : Ω → ℝ} (hA : Assumption2_1 μ X Y) (hX : Measurable X)
    {b₀ : ι → ℝ}
    (hlin : μ[Y | MeasurableSpace.comap X inferInstance] =ᵐ[μ] fun ω => X ω ⬝ᵥ b₀) :
    b₀ = blpCoef μ X Y := by
  by_contra hne
  have h25 := (result_2_25_equivalence_linear_approximation_prediction hA hX).2 b₀ hne
  have hzero : ∫ ω, (μ[Y | MeasurableSpace.comap X inferInstance] ω - X ω ⬝ᵥ b₀) ^ 2 ∂μ = 0 := by
    have hae0 :
        (fun ω => (μ[Y | MeasurableSpace.comap X inferInstance] ω - X ω ⬝ᵥ b₀) ^ 2) =ᵐ[μ]
          fun _ => (0 : ℝ) := by
      filter_upwards [hlin] with ω hω
      simp [hω]
    rw [integral_congr_ae hae0, integral_zero]
  have hnn : 0 ≤ ∫ ω,
      (μ[Y | MeasurableSpace.comap X inferInstance] ω - X ω ⬝ᵥ blpCoef μ X Y) ^ 2 ∂μ :=
    integral_nonneg fun ω => sq_nonneg _
  linarith

/-- ECON Theorem 2.11.
Random coefficient model: if `X` and `η` are independent random vectors with square-integrable
coordinates and `Y ω = X ω ⬝ᵥ η ω`, then `μ[Y | σX] =ᵐ[μ] fun ω => X ω ⬝ᵥ (fun i => ∫ η · i ∂μ)`
and `Var[Y; μ | σX] =ᵐ[μ] fun ω => X ω ⬝ᵥ (covMat μ η *ᵥ X ω)`. -/
theorem theorem_2_11 {Ω ι : Type*} [mΩ : MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X η : Ω → ι → ℝ} (hX_meas : Measurable X) (hη_meas : Measurable η)
    (hindep : IndepFun X η μ)
    (hX : ∀ i : ι, MemLp (fun ω => X ω i) 2 μ)
    (hη : ∀ i : ι, MemLp (fun ω => η ω i) 2 μ) :
    let Y : Ω → ℝ := fun ω => X ω ⬝ᵥ η ω
    let β : ι → ℝ := fun i => ∫ ω, η ω i ∂μ
    (μ[Y | MeasurableSpace.comap X inferInstance] =ᵐ[μ] fun ω => X ω ⬝ᵥ β) ∧
      (Var[Y; μ | MeasurableSpace.comap X inferInstance] =ᵐ[μ]
        fun ω => X ω ⬝ᵥ (covMat μ η *ᵥ X ω)) := by
  intro Y β
  have hmX_le : MeasurableSpace.comap X inferInstance ≤ mΩ := hX_meas.comap_le
  have hmη_le : MeasurableSpace.comap η inferInstance ≤ mΩ := hη_meas.comap_le
  have h_indep_m :
      Indep (MeasurableSpace.comap η inferInstance) (MeasurableSpace.comap X inferInstance) μ :=
    hindep.symm
  have hXi_sm : ∀ i : ι,
      StronglyMeasurable[MeasurableSpace.comap X inferInstance] (fun ω => X ω i) := fun i =>
    ((continuous_apply i).measurable.comp (comap_measurable X)).stronglyMeasurable
  have hηi_sm : ∀ i : ι,
      StronglyMeasurable[MeasurableSpace.comap η inferInstance] (fun ω => η ω i) := fun i =>
    ((continuous_apply i).measurable.comp (comap_measurable η)).stronglyMeasurable
  have hXiηi_int : ∀ i : ι, Integrable (fun ω => X ω i * η ω i) μ := by
    intro i
    have hi : IndepFun (fun ω => X ω i) (fun ω => η ω i) μ :=
      hindep.comp (continuous_apply i).measurable (continuous_apply i).measurable
    exact hi.integrable_mul ((hX i).integrable one_le_two) ((hη i).integrable one_le_two)
  have hterm_ce : ∀ i : ι,
      μ[fun ω => X ω i * η ω i | MeasurableSpace.comap X inferInstance] =ᵐ[μ]
        fun ω => X ω i * β i := by
    intro i
    have hp := condExp_mul_of_stronglyMeasurable_left (hXi_sm i)
      (hXiηi_int i) ((hη i).integrable one_le_two)
    have hind := condExp_indep_eq hmη_le hmX_le (hηi_sm i) h_indep_m
    filter_upwards [hp, hind] with ω h1 h2
    simp only [Pi.mul_apply] at h1
    change μ[fun ω' => X ω' i * η ω' i | MeasurableSpace.comap X inferInstance] ω = _ at h1
    rw [h1, h2]
  have hce_Y : μ[Y | MeasurableSpace.comap X inferInstance] =ᵐ[μ] fun ω => X ω ⬝ᵥ β := by
    have hY_sum : Y = ∑ i : ι, fun ω => X ω i * η ω i := by
      ext ω; simp [Y, dotProduct]
    rw [hY_sum]
    refine (condExp_finsetSum (fun i _ => hXiηi_int i)
      (MeasurableSpace.comap X inferInstance)).trans ?_
    have hall : ∀ᵐ ω ∂μ, ∀ i : ι,
        μ[fun ω' => X ω' i * η ω' i | MeasurableSpace.comap X inferInstance] ω =
          X ω i * β i :=
      eventually_all.mpr hterm_ce
    filter_upwards [hall] with ω hω
    simp only [Finset.sum_apply, dotProduct]
    exact Finset.sum_congr rfl fun i _ => hω i
  refine ⟨hce_Y, ?_⟩
  let u : Ω → ι → ℝ := fun ω i => η ω i - β i
  have he_ae : (fun ω => (Y ω - μ[Y | MeasurableSpace.comap X inferInstance] ω) ^ 2) =ᵐ[μ]
      fun ω => ∑ i : ι, ∑ j : ι, (X ω i * X ω j) * (u ω i * u ω j) := by
    filter_upwards [hce_Y] with ω hω
    have hdiff : Y ω - μ[Y | MeasurableSpace.comap X inferInstance] ω =
        ∑ i : ι, X ω i * u ω i := by
      rw [hω]
      simp only [Y, dotProduct, u, mul_sub, Finset.sum_sub_distrib]
    rw [hdiff, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hXXuu_int : ∀ i j : ι,
      Integrable (fun ω => (X ω i * X ω j) * (u ω i * u ω j)) μ := by
    intro i j
    have hij : IndepFun ((fun x : ι → ℝ => x i * x j) ∘ X)
        ((fun y : ι → ℝ => (y i - β i) * (y j - β j)) ∘ η) μ := by
      refine hindep.comp ?_ ?_
      · exact ((continuous_apply i).mul (continuous_apply j)).measurable
      · exact (((continuous_apply i).sub continuous_const).mul
          ((continuous_apply j).sub continuous_const)).measurable
    have hXX : Integrable ((fun x : ι → ℝ => x i * x j) ∘ X) μ :=
      integrable_mul_of_memLp_two (hX i) (hX j)
    have hu_i : MemLp (fun ω => u ω i) 2 μ := (hη i).sub (memLp_const (β i))
    have hu_j : MemLp (fun ω => u ω j) 2 μ := (hη j).sub (memLp_const (β j))
    have huu : Integrable ((fun y : ι → ℝ => (y i - β i) * (y j - β j)) ∘ η) μ :=
      integrable_mul_of_memLp_two hu_i hu_j
    exact hij.integrable_mul hXX huu
  have hterm_var : ∀ i j : ι,
      μ[fun ω => (X ω i * X ω j) * (u ω i * u ω j) |
        MeasurableSpace.comap X inferInstance] =ᵐ[μ]
        fun ω => (X ω i * X ω j) * covMat μ η i j := by
    intro i j
    have hu_i : MemLp (fun ω => u ω i) 2 μ := (hη i).sub (memLp_const (β i))
    have hu_j : MemLp (fun ω => u ω j) 2 μ := (hη j).sub (memLp_const (β j))
    have huu_int : Integrable (fun ω => u ω i * u ω j) μ := integrable_mul_of_memLp_two hu_i hu_j
    have hXX_sm : StronglyMeasurable[MeasurableSpace.comap X inferInstance]
        (fun ω => X ω i * X ω j) :=
      (hXi_sm i).mul (hXi_sm j)
    have huu_sm : StronglyMeasurable[MeasurableSpace.comap η inferInstance]
        (fun ω => u ω i * u ω j) :=
      ((hηi_sm i).sub stronglyMeasurable_const).mul ((hηi_sm j).sub stronglyMeasurable_const)
    have hp := condExp_mul_of_stronglyMeasurable_left hXX_sm (hXXuu_int i j) huu_int
    have hind := condExp_indep_eq hmη_le hmX_le huu_sm h_indep_m
    have hcov_ij : (∫ ω, u ω i * u ω j ∂μ) = covMat μ η i j := by
      simp [covMat, covariance, u, β]
    filter_upwards [hp, hind] with ω h1 h2
    simp only [Pi.mul_apply] at h1
    change μ[fun ω' => (X ω' i * X ω' j) * (u ω' i * u ω' j) |
      MeasurableSpace.comap X inferInstance] ω = _ at h1
    rw [h1, h2, hcov_ij]
  have hvar_eq : Var[Y; μ | MeasurableSpace.comap X inferInstance] =ᵐ[μ]
      μ[fun ω => ∑ i : ι, ∑ j : ι, (X ω i * X ω j) * (u ω i * u ω j) |
        MeasurableSpace.comap X inferInstance] := by
    rw [condVar]
    exact condExp_congr_ae he_ae
  refine hvar_eq.trans ?_
  have hsum_outer : (fun ω => ∑ i : ι, ∑ j : ι, (X ω i * X ω j) * (u ω i * u ω j)) =
      ∑ i : ι, fun ω => ∑ j : ι, (X ω i * X ω j) * (u ω i * u ω j) := by
    ext ω; simp
  rw [hsum_outer]
  refine (condExp_finsetSum (fun i _ =>
    integrable_finsetSum Finset.univ fun j _ => hXXuu_int i j)
    (MeasurableSpace.comap X inferInstance)).trans ?_
  have hinner : ∀ i : ι,
      μ[fun ω => ∑ j : ι, (X ω i * X ω j) * (u ω i * u ω j) |
        MeasurableSpace.comap X inferInstance] =ᵐ[μ]
        fun ω => ∑ j : ι, (X ω i * X ω j) * covMat μ η i j := by
    intro i
    have hs : (fun ω => ∑ j : ι, (X ω i * X ω j) * (u ω i * u ω j)) =
        ∑ j : ι, fun ω => (X ω i * X ω j) * (u ω i * u ω j) := by ext ω; simp
    rw [hs]
    refine (condExp_finsetSum (fun j _ => hXXuu_int i j)
      (MeasurableSpace.comap X inferInstance)).trans ?_
    have hall : ∀ᵐ ω ∂μ, ∀ j : ι,
        μ[fun ω' => (X ω' i * X ω' j) * (u ω' i * u ω' j) |
          MeasurableSpace.comap X inferInstance] ω =
          (X ω i * X ω j) * covMat μ η i j :=
      eventually_all.mpr (fun j => hterm_var i j)
    filter_upwards [hall] with ω hω
    simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => hω j
  have hall_outer : ∀ᵐ ω ∂μ, ∀ i : ι,
      μ[fun ω' => ∑ j : ι, (X ω' i * X ω' j) * (u ω' i * u ω' j) |
        MeasurableSpace.comap X inferInstance] ω =
        ∑ j : ι, (X ω i * X ω j) * covMat μ η i j :=
    eventually_all.mpr hinner
  filter_upwards [hall_outer] with ω hω
  simp only [Finset.sum_apply, dotProduct, mulVec]
  rw [Finset.sum_congr rfl fun i _ => hω i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- ECON Theorem 2.11.
In the random coefficient model with `X ⟂ η` and square-integrable coordinates, the outcome
`Y = X' η` is itself square integrable (`𝔼[Y²] < ∞`), so `𝔼[Y | X]` and `var[Y | X]` are the
genuine conditional moments. -/
theorem theorem_2_11_memLp {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X η : Ω → ι → ℝ} (hindep : IndepFun X η μ)
    (hX : ∀ i : ι, MemLp (fun ω => X ω i) 2 μ)
    (hη : ∀ i : ι, MemLp (fun ω => η ω i) 2 μ) :
    MemLp (fun ω => X ω ⬝ᵥ η ω) 2 μ := by
  have hterm : ∀ i : ι, MemLp (fun ω => X ω i * η ω i) 2 μ := by
    intro i
    have hi : IndepFun ((fun x : ι → ℝ => x i ^ 2) ∘ X) ((fun y : ι → ℝ => y i ^ 2) ∘ η) μ :=
      hindep.comp ((continuous_apply i).pow 2).measurable ((continuous_apply i).pow 2).measurable
    have hprod := hi.integrable_mul (hX i).integrable_sq (hη i).integrable_sq
    have hint : Integrable (fun ω => (X ω i * η ω i) ^ 2) μ := by
      refine hprod.congr (ae_of_all μ fun ω => ?_)
      simp only [Pi.mul_apply, Function.comp_apply]
      ring
    exact (memLp_two_iff_integrable_sq
      ((hX i).aestronglyMeasurable.mul (hη i).aestronglyMeasurable)).mpr hint
  simp only [dotProduct]
  exact memLp_finsetSum Finset.univ fun i _ => hterm i

/-! ### Sections 2.30-2.32: Potential Outcomes, Random Assignment, CIA, and CE Identification -/

/-- ECON Result (2.30 observation of potential outcomes).
Switching / consistency identities for realized outcomes `obs D Y1 Y0`:
`obs D Y1 Y0 ω = if D ω then Y1 ω else Y0 ω = Y0 ω + (if D ω then 1 else 0) * (Y1 ω - Y0 ω)`,
revealing `Y1` when `D ω = true` and `Y0` when `D ω = false`. -/
theorem result_2_30_observation_potential_outcomes {Ω : Type*}
    (D : Ω → Bool) (Y1 Y0 : Ω → ℝ) :
    (∀ ω : Ω, obs D Y1 Y0 ω = if D ω then Y1 ω else Y0 ω) ∧
      (∀ ω : Ω, obs D Y1 Y0 ω = Y0 ω + (if D ω then (1 : ℝ) else 0) * (Y1 ω - Y0 ω)) ∧
      (∀ ω : Ω, D ω = true → obs D Y1 Y0 ω = Y1 ω) ∧
      (∀ ω : Ω, D ω = false → obs D Y1 Y0 ω = Y0 ω) := by
  refine ⟨fun _ => rfl, fun ω => ?_, fun ω h => by simp [obs, h], fun ω h => by simp [obs, h]⟩
  cases h : D ω <;> simp [obs, h]

/-- ECON Result (2.30 random assignment and average causal effect).
Under random assignment `(Y1, Y0) ⟂ D` with integrable potential outcomes and non-degenerate
treatment overlap (`μ {D = true} ≠ 0`, `μ {D = false} ≠ 0`), both the difference in group means
`𝔼[Y | D = 1] - 𝔼[Y | D = 0]` (`primaFacie μ D (obs D Y1 Y0)`) and the population simple-regression
slope `cov[1_D, Y; μ] / Var[1_D; μ]` (as well as `blpCoef` on `(1_D, 1)` under `L²` moments via
`Theorem 2.10`) equal the average causal effect `𝔼[Y1 - Y0]` (`ate μ Y1 Y0`). -/
theorem result_2_30_random_assignment_average_causal {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {D : Ω → Bool} {Y1 Y0 : Ω → ℝ}
    (hindep : IndepFun (fun ω => (Y1 ω, Y0 ω)) D μ)
    (hY1 : Measurable Y1) (hY0 : Measurable Y0) (hD : Measurable D)
    (hi1 : Integrable Y1 μ) (hi0 : Integrable Y0 μ)
    (hT : μ (treatedEvent D) ≠ 0) (hC : μ {ω | D ω = false} ≠ 0) :
    let Y := obs D Y1 Y0
    let dReal : Ω → ℝ := fun ω => if D ω then 1 else 0
    let D_aug : Ω → Fin 2 → ℝ := fun ω => Fin.snoc (fun _ : Fin 1 => dReal ω) 1
    (primaFacie μ D Y = ate μ Y1 Y0) ∧
      (Var[dReal; μ] = (μ (treatedEvent D)).toReal * (1 - (μ (treatedEvent D)).toReal)) ∧
      (0 < Var[dReal; μ]) ∧
      (cov[dReal, Y; μ] / Var[dReal; μ] = ate μ Y1 Y0) ∧
      (MemLp Y1 2 μ → MemLp Y0 2 μ → blpCoef μ D_aug Y 0 = ate μ Y1 Y0) := by
  intro Y dReal D_aug
  have hpf : primaFacie μ D Y = ate μ Y1 Y0 :=
    primaFacie_eq_ate_of_indep hindep hY1 hY0 hD hi1 hi0 hT hC
  have hTs : MeasurableSet (treatedEvent D) := hD (measurableSet_singleton true)
  have hCs : MeasurableSet {ω | D ω = false} := hD (measurableSet_singleton false)
  have hcompl : {ω | D ω = false} = (treatedEvent D)ᶜ := by
    ext ω; simp [treatedEvent]
  let p : ℝ := (μ (treatedEvent D)).toReal
  have hp_pos : 0 < p := ENNReal.toReal_pos hT (measure_ne_top μ _)
  have h1p_eq : 1 - p = (μ {ω | D ω = false}).toReal := by
    have hprob := prob_compl_eq_one_sub hTs (μ := μ)
    rw [hcompl, hprob, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
  have h1p_pos : 0 < 1 - p := h1p_eq ▸ ENNReal.toReal_pos hC (measure_ne_top μ _)
  have hd_ind : dReal = (treatedEvent D).indicator 1 := by
    ext ω
    by_cases h : D ω = true <;> simp [dReal, treatedEvent, h]
  have hd_memLp : MemLp dReal 2 μ := by
    rw [hd_ind]
    exact (memLp_const (1 : ℝ)).indicator hTs
  have hd_mean : ∫ ω, dReal ω ∂μ = p := by
    rw [hd_ind, integral_indicator_one hTs, measureReal_def]
  have hd_sq : (fun ω => dReal ω ^ 2) = dReal := by
    ext ω; cases D ω <;> simp [dReal]
  have hd_var : Var[dReal; μ] = p * (1 - p) := by
    rw [variance_eq_sub hd_memLp]
    change (∫ ω, dReal ω ^ 2 ∂μ) - (∫ ω, dReal ω ∂μ) ^ 2 = p * (1 - p)
    rw [hd_sq, hd_mean]
    ring
  have hd_var_pos : 0 < Var[dReal; μ] := by
    rw [hd_var]
    exact mul_pos hp_pos h1p_pos
  have hY_ind_eq :
      Y = fun ω => (treatedEvent D).indicator Y1 ω + {ω | D ω = false}.indicator Y0 ω := by
    ext ω
    cases h : D ω <;> simp [Y, obs, treatedEvent, h]
  have hY_int : Integrable Y μ := by
    rw [hY_ind_eq]
    exact (hi1.indicator hTs).add (hi0.indicator hCs)
  have hdY_eq : (fun ω => dReal ω * Y ω) = (treatedEvent D).indicator Y := by
    ext ω
    by_cases h : D ω = true <;> simp [dReal, treatedEvent, h]
  have hdY_int : Integrable (fun ω => dReal ω * Y ω) μ := by
    rw [hdY_eq]
    exact hY_int.indicator hTs
  have hint_dY : ∫ ω, dReal ω * Y ω ∂μ = p * ∫ ω, Y ω ∂(μ[|treatedEvent D]) := by
    rw [hdY_eq, integral_indicator hTs]
    exact (measureReal_mul_integral_cond (μ := μ) (f := Y) (measure_ne_top μ (treatedEvent D))).symm
  have hint_Y : ∫ ω, Y ω ∂μ =
      p * (∫ ω, Y ω ∂(μ[|treatedEvent D])) +
        (1 - p) * (∫ ω, Y ω ∂(μ[|{ω | D ω = false}])) := by
    have hsplit := (integral_add_compl hTs hY_int).symm
    rw [← hcompl] at hsplit
    have hm1 := measureReal_mul_integral_cond (μ := μ) (f := Y) (measure_ne_top μ (treatedEvent D))
    have hm0 := measureReal_mul_integral_cond (μ := μ) (f := Y) (measure_ne_top μ {ω | D ω = false})
    rw [hsplit, ← hm1, ← hm0, ← h1p_eq]
  have hcov : cov[dReal, Y; μ] = Var[dReal; μ] * primaFacie μ D Y := by
    rw [covariance]
    let μY := ∫ ω, Y ω ∂μ
    have hd_int : Integrable dReal μ := hd_memLp.integrable one_le_two
    have hexp : (fun ω => (dReal ω - ∫ x, dReal x ∂μ) * (Y ω - ∫ x, Y x ∂μ)) =
        fun ω => ((dReal ω * Y ω - p * Y ω) - μY * dReal ω) + p * μY := by
      ext ω
      change (dReal ω - ∫ x, dReal x ∂μ) * (Y ω - μY) = _
      rw [hd_mean]
      ring
    have hi_pY : Integrable (fun ω => p * Y ω) μ := hY_int.const_mul p
    have hi_1 : Integrable (fun ω => dReal ω * Y ω - p * Y ω) μ := hdY_int.sub hi_pY
    have hi_2 : Integrable (fun ω => μY * dReal ω) μ := hd_int.const_mul μY
    have hi_12 : Integrable (fun ω => (dReal ω * Y ω - p * Y ω) - μY * dReal ω) μ :=
      hi_1.sub hi_2
    have hi_3 : Integrable (fun _ : Ω => p * μY) μ := integrable_const (p * μY)
    rw [hexp, integral_add hi_12 hi_3, integral_sub hi_1 hi_2,
      integral_sub hdY_int hi_pY, integral_const_mul, integral_const_mul,
      integral_const, probReal_univ, one_smul, hd_mean]
    change (∫ ω, dReal ω * Y ω ∂μ) - p * μY - μY * p + p * μY = _
    dsimp only [μY]
    rw [hint_dY, hint_Y, hd_var, primaFacie]
    ring
  have hslope : cov[dReal, Y; μ] / Var[dReal; μ] = ate μ Y1 Y0 := by
    rw [hcov, mul_div_cancel_left₀ _ hd_var_pos.ne', hpf]
  refine ⟨hpf, hd_var, hd_var_pos, hslope, fun hY1_L2 hY0_L2 => ?_⟩
  have hY_L2 : MemLp Y 2 μ := by
    rw [hY_ind_eq]
    exact (hY1_L2.indicator hTs).add (hY0_L2.indicator hCs)
  have hcovD_pd : (covMat μ (fun ω => fun _ : Fin 1 => dReal ω)).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun c hc => ?_⟩
    · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
      ext i j; fin_cases i; fin_cases j; rfl
    · have hc0 : c 0 ≠ 0 := fun h0 => hc (by ext i; fin_cases i; exact h0)
      simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_one, covMat, of_apply,
        covariance_self hd_memLp.aemeasurable]
      nlinarith [mul_self_pos.mpr hc0, hd_var_pos]
  have htD := (theorem_2_10 hY_L2 (fun _ : Fin 1 => hd_memLp)).2 hcovD_pd
  have h0 := congr_fun htD (Fin.castSucc (0 : Fin 1))
  simp only [Fin.snoc_castSucc] at h0
  change blpCoef μ D_aug Y 0 = _ at h0
  have hmul := congr_fun (mulVec_inv_mulVec_of_posDef hcovD_pd
    (covVec μ (fun ω => fun _ : Fin 1 => dReal ω) Y)) 0
  have hmul' : Var[dReal; μ] *
      (((covMat μ (fun ω => fun _ : Fin 1 => dReal ω))⁻¹ *ᵥ
        covVec μ (fun ω => fun _ : Fin 1 => dReal ω) Y) 0) = cov[dReal, Y; μ] := by
    simpa only [mulVec, dotProduct, Fin.sum_univ_one, covMat, of_apply,
      covariance_self hd_memLp.aemeasurable, covVec] using hmul
  rw [h0, ← hslope, eq_div_iff hd_var_pos.ne']
  dsimp only [dReal] at hmul'
  linarith

/-- ECON Result (2.30 random assignment and average causal effect).
Mean-independence form, weaker than independence: if
`𝔼[1{D = 1} Y(1)] = P[D = 1] 𝔼[Y(1)]` and `𝔼[1{D = 0} Y(0)] = P[D = 0] 𝔼[Y(0)]` (implied by mean
independence `𝔼[Y(d) | D] = 𝔼[Y(d)]`, hence by `(Y(1), Y(0)) ⟂ D`), with integrable potential
outcomes and `0 < P[D = 1] < 1`, then `𝔼[Y | D = 1] - 𝔼[Y | D = 0] = ACE`. -/
theorem result_2_30_random_assignment_average_causal_meanIndep {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {D : Ω → Bool} {Y1 Y0 : Ω → ℝ} (hD : Measurable D)
    (hi1 : Integrable Y1 μ) (hi0 : Integrable Y0 μ)
    (hT : μ (treatedEvent D) ≠ 0) (hC : μ {ω | D ω = false} ≠ 0)
    (hm1 : ∫ ω in treatedEvent D, Y1 ω ∂μ = (μ (treatedEvent D)).toReal * ∫ ω, Y1 ω ∂μ)
    (hm0 : ∫ ω in {ω | D ω = false}, Y0 ω ∂μ =
      (μ {ω | D ω = false}).toReal * ∫ ω, Y0 ω ∂μ) :
    primaFacie μ D (obs D Y1 Y0) = ate μ Y1 Y0 := by
  have hTs : MeasurableSet (treatedEvent D) := hD (measurableSet_singleton true)
  have hCs : MeasurableSet {ω | D ω = false} := hD (measurableSet_singleton false)
  have hTr : (μ (treatedEvent D)).toReal ≠ 0 :=
    (ENNReal.toReal_pos hT (measure_ne_top μ _)).ne'
  have hCr : (μ {ω | D ω = false}).toReal ≠ 0 :=
    (ENNReal.toReal_pos hC (measure_ne_top μ _)).ne'
  have h1 : ∫ ω, obs D Y1 Y0 ω ∂(μ[|treatedEvent D]) = ∫ ω, Y1 ω ∂μ := by
    have hm := measureReal_mul_integral_cond (μ := μ) (f := obs D Y1 Y0)
      (measure_ne_top μ (treatedEvent D))
    have hset : ∫ ω in treatedEvent D, obs D Y1 Y0 ω ∂μ = ∫ ω in treatedEvent D, Y1 ω ∂μ :=
      setIntegral_congr_fun hTs fun ω hω => by
        have h' : D ω = true := hω
        simp [obs, h']
    apply mul_left_cancel₀ hTr
    rw [hm, hset, hm1]
  have h0 : ∫ ω, obs D Y1 Y0 ω ∂(μ[|{ω | D ω = false}]) = ∫ ω, Y0 ω ∂μ := by
    have hm := measureReal_mul_integral_cond (μ := μ) (f := obs D Y1 Y0)
      (measure_ne_top μ {ω | D ω = false})
    have hset : ∫ ω in {ω | D ω = false}, obs D Y1 Y0 ω ∂μ =
        ∫ ω in {ω | D ω = false}, Y0 ω ∂μ :=
      setIntegral_congr_fun hCs fun ω hω => by
        have h' : D ω = false := hω
        simp [obs, h']
    apply mul_left_cancel₀ hCr
    rw [hm, hset, hm0]
  rw [primaFacie, h1, h0, ate, integral_sub hi1 hi0]

private lemma condExp_mul_of_condIndepFun_comap {Ω 𝒳 : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace 𝒳]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → 𝒳} (hX : Measurable X)
    {f g : Ω → ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_int : Integrable f μ) (hg_int : Integrable g μ)
    (hfg_int : Integrable (fun ω => f ω * g ω) μ)
    (hc : CondIndepFun (MeasurableSpace.comap X inferInstance) hX.comap_le f g μ) :
    μ[fun ω => f ω * g ω | MeasurableSpace.comap X inferInstance] =ᵐ[μ]
      fun ω =>
        μ[f | MeasurableSpace.comap X inferInstance] ω *
          μ[g | MeasurableSpace.comap X inferInstance] ω := by
  have hmap_trim := (condIndepFun_iff_map_prod_eq_prod_map_map hf_meas hg_meas).mp hc
  have hmap : ∀ᵐ ω ∂μ,
      ((condExpKernel μ (MeasurableSpace.comap X inferInstance)).map (fun y => (f y, g y))) ω =
        (((condExpKernel μ (MeasurableSpace.comap X inferInstance)).map f) ×ₖ
          ((condExpKernel μ (MeasurableSpace.comap X inferInstance)).map g)) ω :=
    ae_eq_of_ae_eq_trim hmap_trim
  filter_upwards [hmap,
    condExp_ae_eq_integral_condExpKernel hX.comap_le hfg_int,
    condExp_ae_eq_integral_condExpKernel hX.comap_le hf_int,
    condExp_ae_eq_integral_condExpKernel hX.comap_le hg_int] with ω hω hfg_ce hf_ce hg_ce
  rw [Kernel.map_apply _ (hf_meas.prodMk hg_meas), Kernel.prod_apply,
    Kernel.map_apply _ hf_meas, Kernel.map_apply _ hg_meas] at hω
  have hind : IndepFun f g (condExpKernel μ (MeasurableSpace.comap X inferInstance) ω) :=
    (indepFun_iff_map_prod_eq_prod_map_map hf_meas.aemeasurable hg_meas.aemeasurable).mpr hω
  have hmul := hind.integral_fun_mul_eq_mul_integral
    hf_meas.aestronglyMeasurable hg_meas.aestronglyMeasurable
  rw [hfg_ce, hf_ce, hg_ce, hmul]

/-- ECON Theorem 2.12.
Under the Conditional Independence Assumption `D ⟂ (Y0, Y1) | X`, integrability of `Y0` and `Y1`,
and strict propensity-score overlap `0 < 𝔼[1_D | X] < 1` `μ`-a.e., if `m(d, x)` represents
`𝔼[Y | D, X]` (`μ[obs D Y1 Y0 | σ(D, X)] =ᵐ[μ] fun ω => m (D ω, X ω)`), then
`m(true, X) - m(false, X) =ᵐ[μ] μ[Y1 - Y0 | σX]`. -/
theorem theorem_2_12 {Ω 𝒳 : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace 𝒳] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {D : Ω → Bool} {X : Ω → 𝒳} {Y0 Y1 : Ω → ℝ}
    (hD : Measurable D) (hX : Measurable X)
    (hY0_meas : Measurable Y0) (hY1_meas : Measurable Y1)
    (hY0 : Integrable Y0 μ) (hY1 : Integrable Y1 μ)
    (hcia : CondIndepFun (MeasurableSpace.comap X inferInstance) hX.comap_le
      D (fun ω => (Y0 ω, Y1 ω)) μ)
    (hoverlap : ∀ᵐ ω ∂μ,
      0 < μ[fun ω' => if D ω' then (1 : ℝ) else 0 | MeasurableSpace.comap X inferInstance] ω ∧
        μ[fun ω' => if D ω' then (1 : ℝ) else 0 | MeasurableSpace.comap X inferInstance] ω < 1)
    {m : Bool × 𝒳 → ℝ} (hm : Measurable m)
    (hm_eq : μ[obs D Y1 Y0 | MeasurableSpace.comap (fun ω => (D ω, X ω)) inferInstance] =ᵐ[μ]
      fun ω => m (D ω, X ω)) :
    (fun ω => m (true, X ω) - m (false, X ω)) =ᵐ[μ]
      μ[fun ω => Y1 ω - Y0 ω | MeasurableSpace.comap X inferInstance] := by
  have hσX_le : MeasurableSpace.comap X inferInstance ≤ mΩ := hX.comap_le
  have hσDX_le : MeasurableSpace.comap (fun ω => (D ω, X ω)) inferInstance ≤ mΩ :=
    (hD.prodMk hX).comap_le
  have hσX_le_σDX :
      MeasurableSpace.comap X inferInstance ≤
        MeasurableSpace.comap (fun ω => (D ω, X ω)) inferInstance := by
    rintro s ⟨A, hA, rfl⟩
    exact ⟨Prod.snd ⁻¹' A, measurable_snd hA, rfl⟩
  have hTs : MeasurableSet (treatedEvent D) := hD (measurableSet_singleton true)
  have hCs : MeasurableSet {ω | D ω = false} := hD (measurableSet_singleton false)
  let Y := obs D Y1 Y0
  let d1 : Ω → ℝ := fun ω => if D ω then 1 else 0
  let d0 : Ω → ℝ := fun ω => if D ω then 0 else 1
  have hd1_ind : d1 = (treatedEvent D).indicator 1 := by
    ext ω; by_cases h : D ω = true <;> simp [d1, treatedEvent, h]
  have hd0_ind : d0 = {ω | D ω = false}.indicator 1 := by
    ext ω; by_cases h : D ω = false <;> simp [d0, h]
  have hd1_meas : Measurable d1 :=
    (show Measurable (fun b : Bool => if b then (1 : ℝ) else 0) from measurable_of_finite _).comp hD
  have hd0_meas : Measurable d0 :=
    (show Measurable (fun b : Bool => if b then (0 : ℝ) else 1) from measurable_of_finite _).comp hD
  have hd1_int : Integrable d1 μ := hd1_ind ▸ (integrable_const (1 : ℝ)).indicator hTs
  have hd0_int : Integrable d0 μ := hd0_ind ▸ (integrable_const (1 : ℝ)).indicator hCs
  have hd1_Y1_int : Integrable (fun ω => d1 ω * Y1 ω) μ := by
    have heq : (fun ω => d1 ω * Y1 ω) = (treatedEvent D).indicator Y1 := by
      ext ω; by_cases h : D ω = true <;> simp [d1, treatedEvent, h]
    exact heq ▸ hY1.indicator hTs
  have hd0_Y0_int : Integrable (fun ω => d0 ω * Y0 ω) μ := by
    have heq : (fun ω => d0 ω * Y0 ω) = {ω | D ω = false}.indicator Y0 := by
      ext ω; by_cases h : D ω = false <;> simp [d0, h]
    exact heq ▸ hY0.indicator hCs
  have hY_eq : Y = fun ω => d1 ω * Y1 ω + d0 ω * Y0 ω := by
    ext ω
    simp only [Y, obs, d1, d0]
    cases D ω <;> simp
  have hY_int : Integrable Y μ := hY_eq ▸ hd1_Y1_int.add hd0_Y0_int
  -- Treated arm: m(true, X) =ᵐ μ[Y1 | σX]
  have hcia1 : CondIndepFun (MeasurableSpace.comap X inferInstance) hσX_le d1 Y1 μ :=
    hcia.comp
      (show Measurable (fun b : Bool => if b then (1 : ℝ) else 0) from measurable_of_finite _)
      measurable_snd
  have h1_way1 : μ[fun ω => d1 ω * Y ω | MeasurableSpace.comap X inferInstance] =ᵐ[μ]
      fun ω => μ[d1 | MeasurableSpace.comap X inferInstance] ω *
        μ[Y1 | MeasurableSpace.comap X inferInstance] ω := by
    have hd1Y : (fun ω => d1 ω * Y ω) = fun ω => d1 ω * Y1 ω := by
      ext ω
      simp only [Y, obs, d1]
      cases D ω <;> simp
    rw [hd1Y]
    exact condExp_mul_of_condIndepFun_comap hX hd1_meas hY1_meas hd1_int hY1 hd1_Y1_int hcia1
  have hd1_sm_DX :
      StronglyMeasurable[MeasurableSpace.comap (fun ω => (D ω, X ω)) inferInstance] d1 :=
    (((show Measurable (fun b : Bool => if b then (1 : ℝ) else 0) from
      measurable_of_finite _).comp measurable_fst).comp
      (comap_measurable (fun ω => (D ω, X ω)))).stronglyMeasurable
  have hmDX_int : Integrable (fun ω => m (D ω, X ω)) μ :=
    (integrable_congr hm_eq).mp integrable_condExp
  have hd1_m_int : Integrable ((fun ω => m (true, X ω)) * d1) μ := by
    have heq : ((fun ω => m (true, X ω)) * d1) =
        (treatedEvent D).indicator (fun ω => m (D ω, X ω)) := by
      ext ω
      simp only [Pi.mul_apply, d1, treatedEvent]
      cases h : D ω <;> simp [h]
    exact heq ▸ hmDX_int.indicator hTs
  have hm1_sm_X :
      StronglyMeasurable[MeasurableSpace.comap X inferInstance] (fun ω => m (true, X ω)) :=
    ((hm.comp (measurable_const.prodMk measurable_id)).comp (comap_measurable X)).stronglyMeasurable
  have h1_way2 : μ[fun ω => d1 ω * Y ω | MeasurableSpace.comap X inferInstance] =ᵐ[μ]
      fun ω => m (true, X ω) * μ[d1 | MeasurableSpace.comap X inferInstance] ω := by
    have htower : μ[fun ω => d1 ω * Y ω | MeasurableSpace.comap X inferInstance] =ᵐ[μ]
        μ[μ[fun ω => d1 ω * Y ω |
          MeasurableSpace.comap (fun ω => (D ω, X ω)) inferInstance] |
          MeasurableSpace.comap X inferInstance] :=
      (condExp_condExp_of_le hσX_le_σDX hσDX_le).symm
    have hpull_DX :
        μ[fun ω => d1 ω * Y ω |
          MeasurableSpace.comap (fun ω => (D ω, X ω)) inferInstance] =ᵐ[μ]
          ((fun ω => m (true, X ω)) * d1) := by
      have hp := condExp_stronglyMeasurable_mul_of_bound hσDX_le hd1_sm_DX hY_int 1
        (ae_of_all μ fun ω => by dsimp only [d1]; cases D ω <;> simp)
      filter_upwards [hp, hm_eq] with ω h1 h2
      simp only [Pi.mul_apply] at h1 ⊢
      change μ[fun ω' => d1 ω' * Y ω' |
        MeasurableSpace.comap (fun ω' => (D ω', X ω')) inferInstance] ω = _ at h1
      rw [h1, h2]
      dsimp only [d1]
      cases D ω <;> simp [mul_comm]
    have hpull_X := condExp_mul_of_stronglyMeasurable_left hm1_sm_X hd1_m_int hd1_int
    exact htower.trans ((condExp_congr_ae hpull_DX).trans hpull_X)
  have hm1_eq : (fun ω => m (true, X ω)) =ᵐ[μ]
      μ[Y1 | MeasurableSpace.comap X inferInstance] := by
    filter_upwards [h1_way1, h1_way2, hoverlap] with ω hw1 hw2 hov
    have heq : m (true, X ω) * μ[d1 | MeasurableSpace.comap X inferInstance] ω =
        μ[Y1 | MeasurableSpace.comap X inferInstance] ω *
          μ[d1 | MeasurableSpace.comap X inferInstance] ω := by
      linarith
    exact mul_right_cancel₀ hov.1.ne' heq
  -- Control arm: m(false, X) =ᵐ μ[Y0 | σX]
  have hcia0 : CondIndepFun (MeasurableSpace.comap X inferInstance) hσX_le d0 Y0 μ :=
    hcia.comp
      (show Measurable (fun b : Bool => if b then (0 : ℝ) else 1) from measurable_of_finite _)
      measurable_fst
  have h0_way1 : μ[fun ω => d0 ω * Y ω | MeasurableSpace.comap X inferInstance] =ᵐ[μ]
      fun ω => μ[d0 | MeasurableSpace.comap X inferInstance] ω *
        μ[Y0 | MeasurableSpace.comap X inferInstance] ω := by
    have hd0Y : (fun ω => d0 ω * Y ω) = fun ω => d0 ω * Y0 ω := by
      ext ω
      simp only [Y, obs, d0]
      cases D ω <;> simp
    rw [hd0Y]
    exact condExp_mul_of_condIndepFun_comap hX hd0_meas hY0_meas hd0_int hY0 hd0_Y0_int hcia0
  have hd0_sm_DX :
      StronglyMeasurable[MeasurableSpace.comap (fun ω => (D ω, X ω)) inferInstance] d0 :=
    (((show Measurable (fun b : Bool => if b then (0 : ℝ) else 1) from
      measurable_of_finite _).comp measurable_fst).comp
      (comap_measurable (fun ω => (D ω, X ω)))).stronglyMeasurable
  have hd0_m_int : Integrable ((fun ω => m (false, X ω)) * d0) μ := by
    have heq : ((fun ω => m (false, X ω)) * d0) =
        {ω | D ω = false}.indicator (fun ω => m (D ω, X ω)) := by
      ext ω
      simp only [Pi.mul_apply, d0]
      cases h : D ω <;> simp [h]
    exact heq ▸ hmDX_int.indicator hCs
  have hm0_sm_X :
      StronglyMeasurable[MeasurableSpace.comap X inferInstance] (fun ω => m (false, X ω)) :=
    ((hm.comp (measurable_const.prodMk measurable_id)).comp (comap_measurable X)).stronglyMeasurable
  have h0_way2 : μ[fun ω => d0 ω * Y ω | MeasurableSpace.comap X inferInstance] =ᵐ[μ]
      fun ω => m (false, X ω) * μ[d0 | MeasurableSpace.comap X inferInstance] ω := by
    have htower : μ[fun ω => d0 ω * Y ω | MeasurableSpace.comap X inferInstance] =ᵐ[μ]
        μ[μ[fun ω => d0 ω * Y ω |
          MeasurableSpace.comap (fun ω => (D ω, X ω)) inferInstance] |
          MeasurableSpace.comap X inferInstance] :=
      (condExp_condExp_of_le hσX_le_σDX hσDX_le).symm
    have hpull_DX :
        μ[fun ω => d0 ω * Y ω |
          MeasurableSpace.comap (fun ω => (D ω, X ω)) inferInstance] =ᵐ[μ]
          ((fun ω => m (false, X ω)) * d0) := by
      have hp := condExp_stronglyMeasurable_mul_of_bound hσDX_le hd0_sm_DX hY_int 1
        (ae_of_all μ fun ω => by dsimp only [d0]; cases D ω <;> simp)
      filter_upwards [hp, hm_eq] with ω h1 h2
      simp only [Pi.mul_apply] at h1 ⊢
      change μ[fun ω' => d0 ω' * Y ω' |
        MeasurableSpace.comap (fun ω' => (D ω', X ω')) inferInstance] ω = _ at h1
      rw [h1, h2]
      dsimp only [d0]
      cases D ω <;> simp [mul_comm]
    have hpull_X := condExp_mul_of_stronglyMeasurable_left hm0_sm_X hd0_m_int hd0_int
    exact htower.trans ((condExp_congr_ae hpull_DX).trans hpull_X)
  have hd0_ce : μ[d0 | MeasurableSpace.comap X inferInstance] =ᵐ[μ]
      fun ω => 1 - μ[d1 | MeasurableSpace.comap X inferInstance] ω := by
    have hd0_sub : d0 = (fun _ : Ω => (1 : ℝ)) - d1 := by
      ext ω
      simp only [Pi.sub_apply, d0, d1]
      cases D ω <;> simp
    rw [hd0_sub]
    filter_upwards [condExp_sub (integrable_const (1 : ℝ)) hd1_int
      (MeasurableSpace.comap X inferInstance)] with ω h1
    rw [h1, Pi.sub_apply, condExp_const hσX_le (1 : ℝ)]
  have hm0_eq : (fun ω => m (false, X ω)) =ᵐ[μ]
      μ[Y0 | MeasurableSpace.comap X inferInstance] := by
    filter_upwards [h0_way1, h0_way2, hd0_ce, hoverlap] with ω hw1 hw2 hd0c hov
    have hne : μ[d0 | MeasurableSpace.comap X inferInstance] ω ≠ 0 := by
      rw [hd0c]; linarith [hov.2]
    have heq : m (false, X ω) * μ[d0 | MeasurableSpace.comap X inferInstance] ω =
        μ[Y0 | MeasurableSpace.comap X inferInstance] ω *
          μ[d0 | MeasurableSpace.comap X inferInstance] ω := by
      linarith
    exact mul_right_cancel₀ hne heq
  filter_upwards [hm1_eq, hm0_eq,
    condExp_sub hY1 hY0 (MeasurableSpace.comap X inferInstance)] with ω h1 h0 hsub
  change μ[fun ω' => Y1 ω' - Y0 ω' | MeasurableSpace.comap X inferInstance] ω =
    μ[Y1 | MeasurableSpace.comap X inferInstance] ω -
      μ[Y0 | MeasurableSpace.comap X inferInstance] ω at hsub
  rw [h1, h0, hsub]

/-- ECON Theorem 2.12.
Conditional-mean-independence form of the CIA, a weaker hypothesis than conditional independence:
if `𝔼[Y(d) | D, X] = 𝔼[Y(d) | X]` a.s. for `d ∈ {0, 1}`, the potential outcomes are integrable
and `0 < 𝔼[1_D | X] < 1` a.s., then every representative `m(d, x)` of `𝔼[Y | D, X]` satisfies
`m(true, X) - m(false, X) =ᵐ[μ] 𝔼[Y(1) - Y(0) | X]`. No `StandardBorelSpace Ω` is needed. -/
theorem theorem_2_12_meanIndep {Ω 𝒳 : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace 𝒳] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {D : Ω → Bool} {X : Ω → 𝒳} {Y0 Y1 : Ω → ℝ}
    (hD : Measurable D) (hX : Measurable X)
    (hY0 : Integrable Y0 μ) (hY1 : Integrable Y1 μ)
    (hmi1 : μ[Y1 | MeasurableSpace.comap (fun ω => (D ω, X ω)) inferInstance] =ᵐ[μ]
      μ[Y1 | MeasurableSpace.comap X inferInstance])
    (hmi0 : μ[Y0 | MeasurableSpace.comap (fun ω => (D ω, X ω)) inferInstance] =ᵐ[μ]
      μ[Y0 | MeasurableSpace.comap X inferInstance])
    (hoverlap : ∀ᵐ ω ∂μ,
      0 < μ[fun ω' => if D ω' then (1 : ℝ) else 0 | MeasurableSpace.comap X inferInstance] ω ∧
        μ[fun ω' => if D ω' then (1 : ℝ) else 0 | MeasurableSpace.comap X inferInstance] ω < 1)
    {m : Bool × 𝒳 → ℝ} (hm : Measurable m)
    (hm_eq : μ[obs D Y1 Y0 | MeasurableSpace.comap (fun ω => (D ω, X ω)) inferInstance] =ᵐ[μ]
      fun ω => m (D ω, X ω)) :
    (fun ω => m (true, X ω) - m (false, X ω)) =ᵐ[μ]
      μ[fun ω => Y1 ω - Y0 ω | MeasurableSpace.comap X inferInstance] := by
  have hσX_le : MeasurableSpace.comap X inferInstance ≤ mΩ := hX.comap_le
  have hσDX_le : MeasurableSpace.comap (fun ω => (D ω, X ω)) inferInstance ≤ mΩ :=
    (hD.prodMk hX).comap_le
  have hσX_le_σDX :
      MeasurableSpace.comap X inferInstance ≤
        MeasurableSpace.comap (fun ω => (D ω, X ω)) inferInstance := by
    rintro s ⟨A, hA, rfl⟩
    exact ⟨Prod.snd ⁻¹' A, measurable_snd hA, rfl⟩
  have hTs : MeasurableSet (treatedEvent D) := hD (measurableSet_singleton true)
  have hCs : MeasurableSet {ω | D ω = false} := hD (measurableSet_singleton false)
  let Y := obs D Y1 Y0
  let d1 : Ω → ℝ := fun ω => if D ω then 1 else 0
  let d0 : Ω → ℝ := fun ω => if D ω then 0 else 1
  have hd1_ind : d1 = (treatedEvent D).indicator 1 := by
    ext ω; by_cases h : D ω = true <;> simp [d1, treatedEvent, h]
  have hd0_ind : d0 = {ω | D ω = false}.indicator 1 := by
    ext ω; by_cases h : D ω = false <;> simp [d0, h]
  have hd1_int : Integrable d1 μ := hd1_ind ▸ (integrable_const (1 : ℝ)).indicator hTs
  have hd0_int : Integrable d0 μ := hd0_ind ▸ (integrable_const (1 : ℝ)).indicator hCs
  have hd1_Y1_int : Integrable (fun ω => d1 ω * Y1 ω) μ := by
    have heq : (fun ω => d1 ω * Y1 ω) = (treatedEvent D).indicator Y1 := by
      ext ω; by_cases h : D ω = true <;> simp [d1, treatedEvent, h]
    exact heq ▸ hY1.indicator hTs
  have hd0_Y0_int : Integrable (fun ω => d0 ω * Y0 ω) μ := by
    have heq : (fun ω => d0 ω * Y0 ω) = {ω | D ω = false}.indicator Y0 := by
      ext ω; by_cases h : D ω = false <;> simp [d0, h]
    exact heq ▸ hY0.indicator hCs
  have hY_eq : Y = fun ω => d1 ω * Y1 ω + d0 ω * Y0 ω := by
    ext ω
    simp only [Y, obs, d1, d0]
    cases D ω <;> simp
  have hY_int : Integrable Y μ := hY_eq ▸ hd1_Y1_int.add hd0_Y0_int
  have hd1_sm_DX :
      StronglyMeasurable[MeasurableSpace.comap (fun ω => (D ω, X ω)) inferInstance] d1 :=
    (((show Measurable (fun b : Bool => if b then (1 : ℝ) else 0) from
      measurable_of_finite _).comp measurable_fst).comp
      (comap_measurable (fun ω => (D ω, X ω)))).stronglyMeasurable
  have hd0_sm_DX :
      StronglyMeasurable[MeasurableSpace.comap (fun ω => (D ω, X ω)) inferInstance] d0 :=
    (((show Measurable (fun b : Bool => if b then (0 : ℝ) else 1) from
      measurable_of_finite _).comp measurable_fst).comp
      (comap_measurable (fun ω => (D ω, X ω)))).stronglyMeasurable
  -- Treated arm, first way: `𝔼[d1 Y | X] = 𝔼[d1 | X] 𝔼[Y1 | X]` from mean independence.
  have h1_way1 : μ[fun ω => d1 ω * Y ω | MeasurableSpace.comap X inferInstance] =ᵐ[μ]
      fun ω => μ[d1 | MeasurableSpace.comap X inferInstance] ω *
        μ[Y1 | MeasurableSpace.comap X inferInstance] ω := by
    have hd1Y : (fun ω => d1 ω * Y ω) = fun ω => d1 ω * Y1 ω := by
      ext ω
      simp only [Y, obs, d1]
      cases D ω <;> simp
    rw [hd1Y]
    have htower : μ[fun ω => d1 ω * Y1 ω | MeasurableSpace.comap X inferInstance] =ᵐ[μ]
        μ[μ[fun ω => d1 ω * Y1 ω |
          MeasurableSpace.comap (fun ω => (D ω, X ω)) inferInstance] |
          MeasurableSpace.comap X inferInstance] :=
      (condExp_condExp_of_le hσX_le_σDX hσDX_le).symm
    have hpull_DX :
        μ[fun ω => d1 ω * Y1 ω |
          MeasurableSpace.comap (fun ω => (D ω, X ω)) inferInstance] =ᵐ[μ]
          (μ[Y1 | MeasurableSpace.comap X inferInstance] * d1) := by
      have hp := condExp_stronglyMeasurable_mul_of_bound hσDX_le hd1_sm_DX hY1 1
        (ae_of_all μ fun ω => by dsimp only [d1]; cases D ω <;> simp)
      filter_upwards [hp, hmi1] with ω h1 h2
      simp only [Pi.mul_apply] at h1 ⊢
      change μ[fun ω' => d1 ω' * Y1 ω' |
        MeasurableSpace.comap (fun ω' => (D ω', X ω')) inferInstance] ω = _ at h1
      rw [h1, h2, mul_comm]
    have hint : Integrable (μ[Y1 | MeasurableSpace.comap X inferInstance] * d1) μ := by
      have heq : μ[Y1 | MeasurableSpace.comap X inferInstance] * d1 =
          (treatedEvent D).indicator (μ[Y1 | MeasurableSpace.comap X inferInstance]) := by
        ext ω
        simp only [Pi.mul_apply, d1, treatedEvent]
        cases h : D ω <;> simp [h]
      exact heq ▸ integrable_condExp.indicator hTs
    have hpull_X := condExp_mul_of_stronglyMeasurable_left
      (stronglyMeasurable_condExp (m := MeasurableSpace.comap X inferInstance) (μ := μ)
        (f := Y1)) hint hd1_int
    filter_upwards [htower.trans ((condExp_congr_ae hpull_DX).trans hpull_X)] with ω hω
    rw [hω, Pi.mul_apply, mul_comm]
  have hmDX_int : Integrable (fun ω => m (D ω, X ω)) μ :=
    (integrable_congr hm_eq).mp integrable_condExp
  have hd1_m_int : Integrable ((fun ω => m (true, X ω)) * d1) μ := by
    have heq : ((fun ω => m (true, X ω)) * d1) =
        (treatedEvent D).indicator (fun ω => m (D ω, X ω)) := by
      ext ω
      simp only [Pi.mul_apply, d1, treatedEvent]
      cases h : D ω <;> simp [h]
    exact heq ▸ hmDX_int.indicator hTs
  have hm1_sm_X :
      StronglyMeasurable[MeasurableSpace.comap X inferInstance] (fun ω => m (true, X ω)) :=
    ((hm.comp (measurable_const.prodMk measurable_id)).comp (comap_measurable X)).stronglyMeasurable
  have h1_way2 : μ[fun ω => d1 ω * Y ω | MeasurableSpace.comap X inferInstance] =ᵐ[μ]
      fun ω => m (true, X ω) * μ[d1 | MeasurableSpace.comap X inferInstance] ω := by
    have htower : μ[fun ω => d1 ω * Y ω | MeasurableSpace.comap X inferInstance] =ᵐ[μ]
        μ[μ[fun ω => d1 ω * Y ω |
          MeasurableSpace.comap (fun ω => (D ω, X ω)) inferInstance] |
          MeasurableSpace.comap X inferInstance] :=
      (condExp_condExp_of_le hσX_le_σDX hσDX_le).symm
    have hpull_DX :
        μ[fun ω => d1 ω * Y ω |
          MeasurableSpace.comap (fun ω => (D ω, X ω)) inferInstance] =ᵐ[μ]
          ((fun ω => m (true, X ω)) * d1) := by
      have hp := condExp_stronglyMeasurable_mul_of_bound hσDX_le hd1_sm_DX hY_int 1
        (ae_of_all μ fun ω => by dsimp only [d1]; cases D ω <;> simp)
      filter_upwards [hp, hm_eq] with ω h1 h2
      simp only [Pi.mul_apply] at h1 ⊢
      change μ[fun ω' => d1 ω' * Y ω' |
        MeasurableSpace.comap (fun ω' => (D ω', X ω')) inferInstance] ω = _ at h1
      rw [h1, h2]
      dsimp only [d1]
      cases D ω <;> simp [mul_comm]
    have hpull_X := condExp_mul_of_stronglyMeasurable_left hm1_sm_X hd1_m_int hd1_int
    exact htower.trans ((condExp_congr_ae hpull_DX).trans hpull_X)
  have hm1_eq : (fun ω => m (true, X ω)) =ᵐ[μ]
      μ[Y1 | MeasurableSpace.comap X inferInstance] := by
    filter_upwards [h1_way1, h1_way2, hoverlap] with ω hw1 hw2 hov
    have heq : m (true, X ω) * μ[d1 | MeasurableSpace.comap X inferInstance] ω =
        μ[Y1 | MeasurableSpace.comap X inferInstance] ω *
          μ[d1 | MeasurableSpace.comap X inferInstance] ω := by
      linarith
    exact mul_right_cancel₀ hov.1.ne' heq
  -- Control arm.
  have h0_way1 : μ[fun ω => d0 ω * Y ω | MeasurableSpace.comap X inferInstance] =ᵐ[μ]
      fun ω => μ[d0 | MeasurableSpace.comap X inferInstance] ω *
        μ[Y0 | MeasurableSpace.comap X inferInstance] ω := by
    have hd0Y : (fun ω => d0 ω * Y ω) = fun ω => d0 ω * Y0 ω := by
      ext ω
      simp only [Y, obs, d0]
      cases D ω <;> simp
    rw [hd0Y]
    have htower : μ[fun ω => d0 ω * Y0 ω | MeasurableSpace.comap X inferInstance] =ᵐ[μ]
        μ[μ[fun ω => d0 ω * Y0 ω |
          MeasurableSpace.comap (fun ω => (D ω, X ω)) inferInstance] |
          MeasurableSpace.comap X inferInstance] :=
      (condExp_condExp_of_le hσX_le_σDX hσDX_le).symm
    have hpull_DX :
        μ[fun ω => d0 ω * Y0 ω |
          MeasurableSpace.comap (fun ω => (D ω, X ω)) inferInstance] =ᵐ[μ]
          (μ[Y0 | MeasurableSpace.comap X inferInstance] * d0) := by
      have hp := condExp_stronglyMeasurable_mul_of_bound hσDX_le hd0_sm_DX hY0 1
        (ae_of_all μ fun ω => by dsimp only [d0]; cases D ω <;> simp)
      filter_upwards [hp, hmi0] with ω h1 h2
      simp only [Pi.mul_apply] at h1 ⊢
      change μ[fun ω' => d0 ω' * Y0 ω' |
        MeasurableSpace.comap (fun ω' => (D ω', X ω')) inferInstance] ω = _ at h1
      rw [h1, h2, mul_comm]
    have hint : Integrable (μ[Y0 | MeasurableSpace.comap X inferInstance] * d0) μ := by
      have heq : μ[Y0 | MeasurableSpace.comap X inferInstance] * d0 =
          {ω | D ω = false}.indicator (μ[Y0 | MeasurableSpace.comap X inferInstance]) := by
        ext ω
        simp only [Pi.mul_apply, d0]
        cases h : D ω <;> simp [h]
      exact heq ▸ integrable_condExp.indicator hCs
    have hpull_X := condExp_mul_of_stronglyMeasurable_left
      (stronglyMeasurable_condExp (m := MeasurableSpace.comap X inferInstance) (μ := μ)
        (f := Y0)) hint hd0_int
    filter_upwards [htower.trans ((condExp_congr_ae hpull_DX).trans hpull_X)] with ω hω
    rw [hω, Pi.mul_apply, mul_comm]
  have hd0_m_int : Integrable ((fun ω => m (false, X ω)) * d0) μ := by
    have heq : ((fun ω => m (false, X ω)) * d0) =
        {ω | D ω = false}.indicator (fun ω => m (D ω, X ω)) := by
      ext ω
      simp only [Pi.mul_apply, d0]
      cases h : D ω <;> simp [h]
    exact heq ▸ hmDX_int.indicator hCs
  have hm0_sm_X :
      StronglyMeasurable[MeasurableSpace.comap X inferInstance] (fun ω => m (false, X ω)) :=
    ((hm.comp (measurable_const.prodMk measurable_id)).comp (comap_measurable X)).stronglyMeasurable
  have h0_way2 : μ[fun ω => d0 ω * Y ω | MeasurableSpace.comap X inferInstance] =ᵐ[μ]
      fun ω => m (false, X ω) * μ[d0 | MeasurableSpace.comap X inferInstance] ω := by
    have htower : μ[fun ω => d0 ω * Y ω | MeasurableSpace.comap X inferInstance] =ᵐ[μ]
        μ[μ[fun ω => d0 ω * Y ω |
          MeasurableSpace.comap (fun ω => (D ω, X ω)) inferInstance] |
          MeasurableSpace.comap X inferInstance] :=
      (condExp_condExp_of_le hσX_le_σDX hσDX_le).symm
    have hpull_DX :
        μ[fun ω => d0 ω * Y ω |
          MeasurableSpace.comap (fun ω => (D ω, X ω)) inferInstance] =ᵐ[μ]
          ((fun ω => m (false, X ω)) * d0) := by
      have hp := condExp_stronglyMeasurable_mul_of_bound hσDX_le hd0_sm_DX hY_int 1
        (ae_of_all μ fun ω => by dsimp only [d0]; cases D ω <;> simp)
      filter_upwards [hp, hm_eq] with ω h1 h2
      simp only [Pi.mul_apply] at h1 ⊢
      change μ[fun ω' => d0 ω' * Y ω' |
        MeasurableSpace.comap (fun ω' => (D ω', X ω')) inferInstance] ω = _ at h1
      rw [h1, h2]
      dsimp only [d0]
      cases D ω <;> simp [mul_comm]
    have hpull_X := condExp_mul_of_stronglyMeasurable_left hm0_sm_X hd0_m_int hd0_int
    exact htower.trans ((condExp_congr_ae hpull_DX).trans hpull_X)
  have hd0_ce : μ[d0 | MeasurableSpace.comap X inferInstance] =ᵐ[μ]
      fun ω => 1 - μ[d1 | MeasurableSpace.comap X inferInstance] ω := by
    have hd0_sub : d0 = (fun _ : Ω => (1 : ℝ)) - d1 := by
      ext ω
      simp only [Pi.sub_apply, d0, d1]
      cases D ω <;> simp
    rw [hd0_sub]
    filter_upwards [condExp_sub (integrable_const (1 : ℝ)) hd1_int
      (MeasurableSpace.comap X inferInstance)] with ω h1
    rw [h1, Pi.sub_apply, condExp_const hσX_le (1 : ℝ)]
  have hm0_eq : (fun ω => m (false, X ω)) =ᵐ[μ]
      μ[Y0 | MeasurableSpace.comap X inferInstance] := by
    filter_upwards [h0_way1, h0_way2, hd0_ce, hoverlap] with ω hw1 hw2 hd0c hov
    have hne : μ[d0 | MeasurableSpace.comap X inferInstance] ω ≠ 0 := by
      rw [hd0c]; linarith [hov.2]
    have heq : m (false, X ω) * μ[d0 | MeasurableSpace.comap X inferInstance] ω =
        μ[Y0 | MeasurableSpace.comap X inferInstance] ω *
          μ[d0 | MeasurableSpace.comap X inferInstance] ω := by
      linarith
    exact mul_right_cancel₀ hne heq
  filter_upwards [hm1_eq, hm0_eq,
    condExp_sub hY1 hY0 (MeasurableSpace.comap X inferInstance)] with ω h1 h0 hsub
  change μ[fun ω' => Y1 ω' - Y0 ω' | MeasurableSpace.comap X inferInstance] ω =
    μ[Y1 | MeasurableSpace.comap X inferInstance] ω -
      μ[Y0 | MeasurableSpace.comap X inferInstance] ω at hsub
  rw [h1, h0, hsub]

/-- ECON Theorem 2.13.
Existence and `(μ.map X)`-almost-everywhere uniqueness of the conditional expectation function:
for measurable `X : Ω → 𝒳` and integrable `Y : Ω → ℝ` on a probability space `(Ω, μ)`, there
exists a measurable `m : 𝒳 → ℝ` with `Integrable (m ∘ X) μ` satisfying
`∫ ω in X ⁻¹' A, Y ω ∂μ = ∫ ω in X ⁻¹' A, m (X ω) ∂μ` for every measurable set `A`, and any
other measurable `h : 𝒳 → ℝ` with `Integrable (h ∘ X) μ` satisfying the same set-integral
equations agrees with `m` `(μ.map X)`-almost everywhere. -/
theorem theorem_2_13 {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → ℝ} (hY : Integrable Y μ) :
    ∃ m : 𝒳 → ℝ,
      Measurable m ∧ Integrable (m ∘ X) μ ∧
      (∀ A : Set 𝒳, MeasurableSet A →
        ∫ ω in X ⁻¹' A, Y ω ∂μ = ∫ ω in X ⁻¹' A, m (X ω) ∂μ) ∧
      (∀ h : 𝒳 → ℝ, Measurable h → Integrable (h ∘ X) μ →
        (∀ A : Set 𝒳, MeasurableSet A →
          ∫ ω in X ⁻¹' A, Y ω ∂μ = ∫ ω in X ⁻¹' A, h (X ω) ∂μ) →
        m =ᵐ[μ.map X] h) := by
  obtain ⟨m, hm_sm, hm_eq⟩ :=
    (stronglyMeasurable_condExp (μ := μ) (m := MeasurableSpace.comap X inferInstance)
      (f := Y)).exists_eq_measurable_comp
  have hm : Measurable m := hm_sm.measurable
  have hmX_int : Integrable (m ∘ X) μ := by
    rw [← hm_eq]
    exact integrable_condExp
  have hm_set : ∀ A : Set 𝒳, MeasurableSet A →
      ∫ ω in X ⁻¹' A, Y ω ∂μ = ∫ ω in X ⁻¹' A, m (X ω) ∂μ := by
    intro A hA
    have hce := setIntegral_condExp (μ := μ) hX.comap_le hY ⟨A, hA, rfl⟩
    rw [hm_eq] at hce
    exact hce.symm
  refine ⟨m, hm, hmX_int, hm_set, ?_⟩
  intro h hh hhX_int hh_set
  have hh_ce : h ∘ X =ᵐ[μ] μ[Y | MeasurableSpace.comap X inferInstance] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hX.comap_le hY
      (fun _ _ _ => hhX_int.integrableOn) ?_ ?_
    · rintro s ⟨A, hA, rfl⟩ _
      exact (hh_set A hA).symm
    · exact (hh.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable.aestronglyMeasurable
  have hm_ae_P : ∀ᵐ ω ∂μ, m (X ω) = h (X ω) := by
    rw [hm_eq] at hh_ce
    exact hh_ce.symm
  have h_eq_meas : MeasurableSet {x : 𝒳 | m x = h x} := measurableSet_eq_fun hm hh
  exact (ae_map_iff hX.aemeasurable h_eq_meas).mpr hm_ae_P

/-- ECON Theorem 2.14.
Point-identification predicate (Definition 2.10): a parameter functional `τ : S → Θ` on a family
of structures `S` with observable-law map `M : S → F` is identified if `τ` factors uniquely
through `M s` (`∃ g : F → Θ, ∀ s, τ s = g (M s)`). -/
def IsIdentified {S F Θ : Type*} (M : S → F) (τ : S → Θ) : Prop :=
  ∃ g : F → Θ, ∀ s : S, τ s = g (M s)

/-- ECON Theorem 2.14.
Equivalence between functional identification (`∃ g, ∀ s, τ s = g (M s)`) and uniqueness of `τ s`
for each observable distribution `M s` (`M s₁ = M s₂ → τ s₁ = τ s₂`). -/
theorem isIdentified_iff {S F Θ : Type*} [Nonempty Θ] (M : S → F) (τ : S → Θ) :
    IsIdentified M τ ↔ ∀ s₁ s₂ : S, M s₁ = M s₂ → τ s₁ = τ s₂ := by
  constructor
  · rintro ⟨g, hg⟩ s₁ s₂ hM
    rw [hg s₁, hg s₂, hM]
  · intro hinj
    classical
    let defaultΘ : Θ := Classical.arbitrary Θ
    refine ⟨fun f => if h : ∃ s : S, M s = f then τ (Classical.choose h) else defaultΘ, fun s => ?_⟩
    have hex : ∃ s' : S, M s' = M s := ⟨s, rfl⟩
    dsimp only
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    exact hinj s (Classical.choose hex) (Classical.choose_spec hex).symm

/-- ECON Theorem 2.14.
Identification of the conditional expectation function from the joint distribution:
if `(X₁, Y₁)` under `μ₁` and `(X₂, Y₂)` under `μ₂` have the same joint distribution
`μ₁.map (fun ω => (X₁ ω, Y₁ ω)) = μ₂.map (fun ω => (X₂ ω, Y₂ ω))` with `Integrable Y₁ μ₁`,
then any measurable conditional expectation representatives `m₁, m₂` agree `(μ₁.map X₁)`-almost
everywhere (`m₁ =ᵐ[μ₁.map X₁] m₂`). -/
theorem theorem_2_14 {Ω₁ Ω₂ 𝒳 : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace 𝒳]
    {μ₁ : Measure Ω₁} [IsProbabilityMeasure μ₁]
    {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₂]
    {X₁ : Ω₁ → 𝒳} {Y₁ : Ω₁ → ℝ} {X₂ : Ω₂ → 𝒳} {Y₂ : Ω₂ → ℝ}
    (hX₁ : Measurable X₁) (hY₁_meas : Measurable Y₁)
    (hX₂ : Measurable X₂) (hY₂_meas : Measurable Y₂)
    (hlaw : μ₁.map (fun ω => (X₁ ω, Y₁ ω)) = μ₂.map (fun ω => (X₂ ω, Y₂ ω)))
    (hY₁ : Integrable Y₁ μ₁)
    {m₁ m₂ : 𝒳 → ℝ}
    (hm₁ : Measurable m₁) (hm₁_int : Integrable (m₁ ∘ X₁) μ₁)
    (hm₁_eq : ∀ A : Set 𝒳, MeasurableSet A →
      ∫ ω in X₁ ⁻¹' A, Y₁ ω ∂μ₁ = ∫ ω in X₁ ⁻¹' A, m₁ (X₁ ω) ∂μ₁)
    (hm₂ : Measurable m₂) (hm₂_int : Integrable (m₂ ∘ X₂) μ₂)
    (hm₂_eq : ∀ A : Set 𝒳, MeasurableSet A →
      ∫ ω in X₂ ⁻¹' A, Y₂ ω ∂μ₂ = ∫ ω in X₂ ⁻¹' A, m₂ (X₂ ω) ∂μ₂) :
    m₁ =ᵐ[μ₁.map X₁] m₂ := by
  have hlaw_X : μ₁.map X₁ = μ₂.map X₂ := by
    have h1 : μ₁.map X₁ = (μ₁.map (fun ω => (X₁ ω, Y₁ ω))).map Prod.fst := by
      rw [Measure.map_map measurable_fst (hX₁.prodMk hY₁_meas)]; rfl
    have h2 : μ₂.map X₂ = (μ₂.map (fun ω => (X₂ ω, Y₂ ω))).map Prod.fst := by
      rw [Measure.map_map measurable_fst (hX₂.prodMk hY₂_meas)]; rfl
    rw [h1, hlaw, ← h2]
  have hm₂_int_1 : Integrable (m₂ ∘ X₁) μ₁ := by
    have hi : Integrable m₂ (μ₂.map X₂) :=
      (integrable_map_measure hm₂.aestronglyMeasurable hX₂.aemeasurable).mpr hm₂_int
    rw [← hlaw_X] at hi
    exact (integrable_map_measure hm₂.aestronglyMeasurable hX₁.aemeasurable).mp hi
  have hm₂_eq_1 : ∀ A : Set 𝒳, MeasurableSet A →
      ∫ ω in X₁ ⁻¹' A, Y₁ ω ∂μ₁ = ∫ ω in X₁ ⁻¹' A, m₂ (X₁ ω) ∂μ₁ := by
    intro A hA
    let φ : 𝒳 × ℝ → ℝ := (A ×ˢ (univ : Set ℝ)).indicator fun p => p.2
    have hφ_meas : Measurable φ := measurable_snd.indicator (hA.prod MeasurableSet.univ)
    have hLHS₁ : ∫ ω in X₁ ⁻¹' A, Y₁ ω ∂μ₁ = ∫ p, φ p ∂μ₁.map (fun ω => (X₁ ω, Y₁ ω)) := by
      rw [integral_map (hX₁.prodMk hY₁_meas).aemeasurable hφ_meas.aestronglyMeasurable,
        ← integral_indicator (hX₁ hA)]
      congr 1 with ω
      by_cases hω : X₁ ω ∈ A <;> simp [φ, hω]
    have hLHS₂ : ∫ ω in X₂ ⁻¹' A, Y₂ ω ∂μ₂ = ∫ p, φ p ∂μ₂.map (fun ω => (X₂ ω, Y₂ ω)) := by
      rw [integral_map (hX₂.prodMk hY₂_meas).aemeasurable hφ_meas.aestronglyMeasurable,
        ← integral_indicator (hX₂ hA)]
      congr 1 with ω
      by_cases hω : X₂ ω ∈ A <;> simp [φ, hω]
    have hRHS₁ : ∫ ω in X₁ ⁻¹' A, m₂ (X₁ ω) ∂μ₁ = ∫ x in A, m₂ x ∂μ₁.map X₁ := by
      rw [setIntegral_map hA hm₂.aestronglyMeasurable hX₁.aemeasurable]
    have hRHS₂ : ∫ ω in X₂ ⁻¹' A, m₂ (X₂ ω) ∂μ₂ = ∫ x in A, m₂ x ∂μ₂.map X₂ := by
      rw [setIntegral_map hA hm₂.aestronglyMeasurable hX₂.aemeasurable]
    rw [hLHS₁, hlaw, ← hLHS₂, hm₂_eq A hA, hRHS₂, ← hlaw_X, ← hRHS₁]
  obtain ⟨m₀, _, _, _, huniq⟩ := theorem_2_13 hX₁ hY₁
  have h1 : m₀ =ᵐ[μ₁.map X₁] m₁ := huniq m₁ hm₁ hm₁_int hm₁_eq
  have h2 : m₀ =ᵐ[μ₁.map X₁] m₂ := huniq m₂ hm₂ hm₂_int_1 hm₂_eq_1
  exact h1.symm.trans h2

/-- ECON Theorem 2.14.
Data-generating structure for an integrable scalar outcome `Y` and covariate `X : Ω → 𝒳`
with marginal covariate distribution `μX`. -/
structure CEModelOn (𝒳 : Type) [MeasurableSpace 𝒳] (μX : Measure 𝒳) where
  Ω : Type
  [mΩ : MeasurableSpace Ω]
  μ : Measure Ω
  [hμ : IsProbabilityMeasure μ]
  X : Ω → 𝒳
  Y : Ω → ℝ
  hX : Measurable X
  hY_meas : Measurable Y
  hY_int : Integrable Y μ
  hμX : μ.map X = μX

attribute [instance] CEModelOn.mΩ CEModelOn.hμ

/-- ECON Theorem 2.14.
Canonical `μX`-almost-everywhere equivalence class `[m] ∈ L⁰(μX)` of the conditional expectation
function associated with `s : CEModelOn 𝒳 μX`. -/
def CEModelOn.ceClass {𝒳 : Type} [MeasurableSpace 𝒳] {μX : Measure 𝒳}
    (s : CEModelOn 𝒳 μX) : 𝒳 →ₘ[μX] ℝ :=
  AEEqFun.mk (Classical.choose (theorem_2_13 s.hX s.hY_int))
    (Classical.choose_spec (theorem_2_13 s.hX s.hY_int)).1.aestronglyMeasurable

/-- ECON Theorem 2.14.
Functional identification (`IsIdentified`) of the conditional expectation equivalence class
`CEModelOn.ceClass` from the joint distribution `μ.map (fun ω => (X ω, Y ω))`. -/
theorem theorem_2_14_identified {𝒳 : Type} [MeasurableSpace 𝒳] (μX : Measure 𝒳) :
    IsIdentified
      (fun s : CEModelOn 𝒳 μX => s.μ.map (fun ω => (s.X ω, s.Y ω)))
      CEModelOn.ceClass := by
  rw [isIdentified_iff]
  intro s₁ s₂ hlaw
  let m₁ : 𝒳 → ℝ := Classical.choose (theorem_2_13 s₁.hX s₁.hY_int)
  let m₂ : 𝒳 → ℝ := Classical.choose (theorem_2_13 s₂.hX s₂.hY_int)
  have hspec₁ := Classical.choose_spec (theorem_2_13 s₁.hX s₁.hY_int)
  have hspec₂ := Classical.choose_spec (theorem_2_13 s₂.hX s₂.hY_int)
  have hae : m₁ =ᵐ[s₁.μ.map s₁.X] m₂ :=
    theorem_2_14 s₁.hX s₁.hY_meas s₂.hX s₂.hY_meas hlaw s₁.hY_int
      hspec₁.1 hspec₁.2.1 hspec₁.2.2.1 hspec₂.1 hspec₂.2.1 hspec₂.2.2.1
  have hae' : m₁ =ᵐ[μX] m₂ := s₁.hμX ▸ hae
  exact AEEqFun.mk_eq_mk.mpr hae'

end Hansen_METRICS.Ch02
