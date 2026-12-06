import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Probability.IdentDistrib

/-!
ECON Chapter 3: The Algebra of Least Squares.

Lean 4 formalization of all 22 results (`Assumption 3.1`, `Theorems 3.1-3.7`, and all 14
numbered results) of Bruce E. Hansen (2022), *Econometrics*, Chapter 3, together with polymorphic
finite-sample least squares definitions (`olsCoef`, `olsFitted`, `olsResid`, `hat`, `annih`, `lev`,
`looCoef`, `looError`, `olsSSE`, `olsRSquared`) for downstream reuse.
-/

noncomputable section

open Finset Function Matrix MeasureTheory ProbabilityTheory

namespace Hansen_METRICS.Ch03

/-! ### Internal Matrix-Vector Helpers -/

/-- ECON Theorem 3.1.
Transpose identity `(A *ᵥ u) ⬝ᵥ w = u ⬝ᵥ (Aᵀ *ᵥ w)` for real matrix-vector dot products. -/
private theorem mulVec_dotProduct_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (u : κ → ℝ) (w : ι → ℝ) : (A *ᵥ u) ⬝ᵥ w = u ⬝ᵥ (Aᵀ *ᵥ w) := by
  rw [← Matrix.transpose_transpose A, Matrix.mulVec_transpose,
    Matrix.dotProduct_mulVec, Matrix.transpose_transpose]

/-- ECON Theorem 3.7.
Outer-product action `vecMulVec u w *ᵥ v = (w ⬝ᵥ v) • u` over `ℝ`. -/
private theorem vecMulVec_mulVec_real {κ : Type*} [Fintype κ] (u w v : κ → ℝ) :
    Matrix.vecMulVec u w *ᵥ v = (w ⬝ᵥ v) • u := by
  rw [Matrix.vecMulVec_mulVec, op_smul_eq_smul]

/-! ### Core Reusable Definitions (Sections 3.3-3.20) -/

/-- ECON Definition (3.3 sample mean).
Sample average `(card ι)⁻¹ * ∑ j, Y j` of a finite-sample outcome vector `Y : ι → ℝ`. -/
def sampleMean {ι : Type*} [Fintype ι] (Y : ι → ℝ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ j, Y j

/-- ECON Definition (3.4 sum of squared errors).
Sum of squared errors `SSE(b) = ∑ i, (Y i - (X *ᵥ b) i) ^ 2` for candidate parameter `b : κ → ℝ`. -/
def olsSSE {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) (Y : ι → ℝ) (b : κ → ℝ) : ℝ :=
  ∑ i, (Y i - (X *ᵥ b) i) ^ 2

/-- ECON Definition 3.1.
Ordinary least squares (OLS) coefficient vector `β̂ = (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ Y)`. -/
def olsCoef {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (X : Matrix ι κ ℝ) (Y : ι → ℝ) : κ → ℝ :=
  (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ Y)

/-- ECON Definition (3.8 fitted value and residual).
Least squares fitted value vector `Ŷ = X *ᵥ olsCoef X Y`. -/
def olsFitted {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (X : Matrix ι κ ℝ) (Y : ι → ℝ) : ι → ℝ :=
  X *ᵥ olsCoef X Y

/-- ECON Definition (3.8 fitted value and residual).
Least squares residual vector `ê = Y - olsFitted X Y`. -/
def olsResid {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (X : Matrix ι κ ℝ) (Y : ι → ℝ) : ι → ℝ :=
  Y - olsFitted X Y

/-- ECON Definition (3.11 projection and hat matrix).
Least squares projection (hat) matrix `P = X * (Xᵀ * X)⁻¹ * Xᵀ`. -/
def hat {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (X : Matrix ι κ ℝ) : Matrix ι ι ℝ :=
  X * (Xᵀ * X)⁻¹ * Xᵀ

/-- ECON Definition (3.12 annihilator matrix).
Least squares residual-maker (annihilator) matrix `M = 1 - hat X`. -/
def annih {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (X : Matrix ι κ ℝ) : Matrix ι ι ℝ :=
  1 - hat X

/-- ECON Definition (3.14 coefficient of determination).
Centered total sum of squares `SST = ∑ i, (Y i - sampleMean Y) ^ 2`. -/
def olsSST {ι : Type*} [Fintype ι] (Y : ι → ℝ) : ℝ :=
  ∑ i, (Y i - (Fintype.card ι : ℝ)⁻¹ * ∑ j, Y j) ^ 2

/-- ECON Definition (3.14 coefficient of determination).
Centered explained sum of squares `ESS = ∑ i, (olsFitted X Y i - sampleMean Y) ^ 2`. -/
def olsESS {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (X : Matrix ι κ ℝ) (Y : ι → ℝ) : ℝ :=
  ∑ i, (olsFitted X Y i - (Fintype.card ι : ℝ)⁻¹ * ∑ j, Y j) ^ 2

/-- ECON Definition (3.14 coefficient of determination).
Centered coefficient of determination `R² = 1 - SSE(β̂) / SST`. -/
def olsRSquared {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (X : Matrix ι κ ℝ) (Y : ι → ℝ) : ℝ :=
  1 - olsSSE X Y (olsCoef X Y) / (∑ i, (Y i - (Fintype.card ι : ℝ)⁻¹ * ∑ j, Y j) ^ 2)

/-- ECON Definition (3.19 leverage value).
Leverage value `h_{ii} = (hat X) i i` for observation `i`. -/
def lev {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (X : Matrix ι κ ℝ) (i : ι) : ℝ :=
  hat X i i

/-- ECON Definition (3.20 leave-one-out regression estimator).
Leave-one-out OLS coefficient vector `β̂_{(-i)} = (XᵀX - X_i X_iᵀ)⁻¹ (XᵀY - Y_i X_i)`. -/
def looCoef {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (X : Matrix ι κ ℝ) (Y : ι → ℝ) (i : ι) : κ → ℝ :=
  (Xᵀ * X - Matrix.vecMulVec (X i) (X i))⁻¹ *ᵥ (Xᵀ *ᵥ Y - Y i • X i)

/-- ECON Definition (3.20 leave-one-out prediction and residual).
Leave-one-out predicted value `Ỹ_i = X_i ⬝ᵥ β̂_{(-i)}`. -/
def looPred {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (X : Matrix ι κ ℝ) (Y : ι → ℝ) (i : ι) : ℝ :=
  X i ⬝ᵥ looCoef X Y i

/-- ECON Definition (3.20 leave-one-out prediction and residual).
Leave-one-out prediction error `ẽ_i = Y_i - X_i ⬝ᵥ β̂_{(-i)}`. -/
def looError {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (X : Matrix ι κ ℝ) (Y : ι → ℝ) (i : ι) : ℝ :=
  Y i - X i ⬝ᵥ looCoef X Y i

/-! ### Assumption 3.1 (Section 3.2) -/

/-- ECON Assumption 3.1.
Identically distributed observations `Z i : Ω → ℝ × (Fin k → ℝ)` (`i : Fin n`), requiring Borel
measurability and identical marginal distributions without assuming independence across `i`. -/
structure Assumption3_1 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {n k : ℕ} [NeZero n]
    (Z : Fin n → Ω → ℝ × (Fin k → ℝ)) : Prop where
  measurable : ∀ i, Measurable (Z i)
  identDistrib : ∀ i, IdentDistrib (Z i) (Z 0) P P

/-- ECON Assumption 3.1.
Pairwise identical marginal distribution across any two sample indices `i, j : Fin n`. -/
theorem Assumption3_1.identDistrib_pair {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {n k : ℕ} [NeZero n] {Z : Fin n → Ω → ℝ × (Fin k → ℝ)} (h : Assumption3_1 P Z)
    (i j : Fin n) : IdentDistrib (Z i) (Z j) P P :=
  (h.identDistrib i).trans (h.identDistrib j).symm

/-! ### Scalar and Intercept-Only Least Squares (Section 3.5) -/

/-- ECON Result (3.5 scalar least squares coefficient).
With positive regressor sum of squares `0 < ∑ i, x i ^ 2`, completing the square gives
`SSE(b) = SSE(β̂) + (∑ x_i²) * (b - β̂)²` where `β̂ = (∑ x_i y_i) / (∑ x_i²)`, establishing that `β̂`
is the unique global minimizer of `SSE` on `ℝ` with `SSE(β̂) = ∑ y_i² - (∑ x_i y_i)² / (∑ x_i²)`. -/
theorem result_3_5_scalar_least_squares_coefficient {ι : Type*} [Fintype ι]
    (x y : ι → ℝ) (hx : 0 < ∑ i, x i ^ 2) :
    let sse : ℝ → ℝ := fun b => ∑ i, (y i - x i * b) ^ 2
    let βhat : ℝ := (∑ i, x i * y i) / (∑ i, x i ^ 2)
    (∀ b : ℝ, sse b = sse βhat + (∑ i, x i ^ 2) * (b - βhat) ^ 2) ∧
      IsMinOn sse Set.univ βhat ∧
      (∀ b : ℝ, IsMinOn sse Set.univ b → b = βhat) ∧
      sse βhat = (∑ i, y i ^ 2) - (∑ i, x i * y i) ^ 2 / (∑ i, x i ^ 2) := by
  intro sse βhat
  let Sxx : ℝ := ∑ i, x i ^ 2
  let Sxy : ℝ := ∑ i, x i * y i
  let Syy : ℝ := ∑ i, y i ^ 2
  have hSxx_pos : 0 < Sxx := hx
  have hSxx_ne : Sxx ≠ 0 := hSxx_pos.ne'
  have hβhat : βhat = Sxy / Sxx := rfl
  have hsse_expand : ∀ b : ℝ, sse b = Syy - 2 * b * Sxy + b ^ 2 * Sxx := by
    intro b
    have hpt : ∀ i : ι, (y i - x i * b) ^ 2 = y i ^ 2 - 2 * b * (x i * y i) + b ^ 2 * x i ^ 2 :=
      fun _ => by ring
    simp_rw [sse, hpt, sum_add_distrib, sum_sub_distrib, ← mul_sum]; rfl
  have hsse_min : sse βhat = Syy - Sxy ^ 2 / Sxx := by
    rw [hsse_expand βhat, hβhat]; field_simp [hSxx_ne]; ring
  have hdecomp : ∀ b : ℝ, sse b = sse βhat + Sxx * (b - βhat) ^ 2 := by
    intro b; rw [hsse_expand b, hsse_min, hβhat]; field_simp [hSxx_ne]; ring
  refine ⟨hdecomp, ?_, ?_, hsse_min⟩
  · intro b _
    change sse βhat ≤ sse b
    rw [hdecomp b]; linarith [mul_nonneg hSxx_pos.le (sq_nonneg (b - βhat))]
  · intro b hb
    have hle : sse b ≤ sse βhat := hb (Set.mem_univ βhat)
    rw [hdecomp b] at hle
    have hsq_le : (b - βhat) ^ 2 ≤ 0 := by nlinarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _)))

/-- ECON Result (3.5 intercept-only least squares).
In the intercept-only model (`X_i = 1`, `0 < card ι`), the OLS coefficient equals the sample mean
`Ȳ = (card ι)⁻¹ * ∑ i, Y i`, both via the scalar ratio `(∑ 1 * Y_i) / (∑ 1²)` and via `olsCoef`,
and uniquely minimizes `∑ i, (Y i - b) ^ 2` over `b ∈ ℝ`. -/
theorem result_3_5_intercept_only_least_squares {ι : Type*} [Fintype ι]
    (hι : 0 < Fintype.card ι) (Y : ι → ℝ) :
    let X : Matrix ι (Fin 1) ℝ := Matrix.of fun _ _ => 1
    (∑ i : ι, (1 : ℝ) * Y i) / (∑ _i : ι, (1 : ℝ) ^ 2) = sampleMean Y ∧
      olsCoef X Y 0 = sampleMean Y ∧
      IsMinOn (fun b : ℝ => ∑ i, (Y i - b) ^ 2) Set.univ (sampleMean Y) ∧
      (∀ b : ℝ, IsMinOn (fun b : ℝ => ∑ i, (Y i - b) ^ 2) Set.univ b → b = sampleMean Y) := by
  intro X
  have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr hι
  have hn_ne : (Fintype.card ι : ℝ) ≠ 0 := hn_pos.ne'
  have hsum_ones : (∑ _i : ι, (1 : ℝ) ^ 2) = (Fintype.card ι : ℝ) := by simp
  have hratio : (∑ i : ι, (1 : ℝ) * Y i) / (∑ _i : ι, (1 : ℝ) ^ 2) = sampleMean Y := by
    rw [hsum_ones, sampleMean, div_eq_inv_mul]; simp
  have hscalar := result_3_5_scalar_least_squares_coefficient (fun _ : ι => (1 : ℝ)) Y
    (by rw [hsum_ones]; exact hn_pos)
  have hsse_eq :
      (fun b : ℝ => ∑ i, (Y i - (1 : ℝ) * b) ^ 2) = (fun b : ℝ => ∑ i, (Y i - b) ^ 2) := by
    ext b; simp
  rw [hratio, hsse_eq] at hscalar
  refine ⟨hratio, ?_, hscalar.2.1, hscalar.2.2.1⟩
  have hXtX : Xᵀ * X = (Fintype.card ι : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext a b; fin_cases a; fin_cases b; simp [X, Matrix.mul_apply]
  have hXtY : (Xᵀ *ᵥ Y) 0 = ∑ i, Y i := by simp [X, Matrix.mulVec, dotProduct]
  have hinv : (Xᵀ * X)⁻¹ = (Fintype.card ι : ℝ)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
    Matrix.inv_eq_right_inv (by rw [hXtX, smul_mul_smul_comm, mul_inv_cancel₀ hn_ne, one_mul, one_smul])
  rw [olsCoef, hinv, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
    hXtY, sampleMean]

/-! ### Moment Representation of Least Squares (Section 3.6) -/

/-- ECON Result (3.6 moment representation of least squares).
Sum-of-outer-products identity `Xᵀ * X = ∑ i, vecMulVec (X i) (X i)`. -/
theorem transpose_mul_self_eq_sum_vecMulVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) : Xᵀ * X = ∑ i, Matrix.vecMulVec (X i) (X i) := by
  ext j l; simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.sum_apply]

/-- ECON Result (3.6 moment representation of least squares).
Sample cross-product identity `Xᵀ *ᵥ Y = ∑ i, Y i • X i`. -/
theorem transpose_mulVec_eq_sum_smul {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) (Y : ι → ℝ) : Xᵀ *ᵥ Y = ∑ i, Y i • X i := by
  ext j; simp [Matrix.mulVec, dotProduct, mul_comm]

/-- ECON Result (3.6 moment representation of least squares).
When `0 < card ι` and `Xᵀ * X` is positive definite, the sample-moment plug-in estimator
`((card ι)⁻¹ • (Xᵀ * X))⁻¹ *ᵥ ((card ι)⁻¹ • (Xᵀ *ᵥ Y))` equals `olsCoef X Y`, with
`Xᵀ * X = ∑ i, vecMulVec (X i) (X i)` and `Xᵀ *ᵥ Y = ∑ i, Y i • X i`. -/
theorem result_3_6_moment_representation_least_squares {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (hι : 0 < Fintype.card ι) (X : Matrix ι κ ℝ) (hX : (Xᵀ * X).PosDef) (Y : ι → ℝ) :
    ((Fintype.card ι : ℝ)⁻¹ • (Xᵀ * X))⁻¹ *ᵥ ((Fintype.card ι : ℝ)⁻¹ • (Xᵀ *ᵥ Y)) =
        olsCoef X Y ∧
      Xᵀ * X = ∑ i, Matrix.vecMulVec (X i) (X i) ∧
      Xᵀ *ᵥ Y = ∑ i, Y i • X i := by
  refine ⟨?_, transpose_mul_self_eq_sum_vecMulVec X, transpose_mulVec_eq_sum_smul X Y⟩
  have hn_ne : (Fintype.card ι : ℝ) ≠ 0 := (Nat.cast_pos.mpr hι).ne'
  let u : ℝˣ := Units.mk0 (Fintype.card ι : ℝ)⁻¹ (inv_ne_zero hn_ne)
  have hudet : IsUnit (Xᵀ * X).det := (Matrix.isUnit_iff_isUnit_det _).mp hX.isUnit
  have hinv : ((Fintype.card ι : ℝ)⁻¹ • (Xᵀ * X))⁻¹ = (Fintype.card ι : ℝ) • (Xᵀ * X)⁻¹ := by
    change (u • (Xᵀ * X))⁻¹ = _
    rw [Matrix.inv_smul' _ u hudet]
    change ((u⁻¹ : ℝˣ) : ℝ) • (Xᵀ * X)⁻¹ = _; simp [u]
  rw [hinv, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hn_ne, one_smul]; rfl

/-! ### Theorem 3.1, Uniqueness and Formula for OLS (Section 3.6) -/

/-- ECON Theorem 3.1.
Positive definiteness of `Xᵀ * X` is equivalent to injectivity of `X.mulVec` (`ker X = {0}`). -/
theorem posDef_transpose_mul_self_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) : (Xᵀ * X).PosDef ↔ Function.Injective X.mulVec := by
  constructor
  · intro hX u v huv
    have hsub : X *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
    by_contra hne
    have hpos := hX.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
    rw [star_trivial, ← Matrix.mulVec_mulVec, hsub, Matrix.mulVec_zero, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  · intro hinj
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosDef.conjTranspose_mul_self X hinj

/-- ECON Theorem 3.1.
Positive definiteness of `Xᵀ * X` is equivalent to full column rank `X.rank = card κ`. -/
theorem posDef_transpose_mul_self_iff_rank {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (X : Matrix ι κ ℝ) : (Xᵀ * X).PosDef ↔ X.rank = Fintype.card κ := by
  rw [posDef_transpose_mul_self_iff]
  have hfin := LinearMap.finrank_range_add_finrank_ker X.mulVecLin
  rw [Module.finrank_pi (R := ℝ)] at hfin
  change Function.Injective X.mulVecLin ↔
    Module.finrank ℝ (LinearMap.range X.mulVecLin) = Fintype.card κ
  rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]; omega

/-- ECON Theorem 3.1.
Dot-product form of the sum of squared errors: `olsSSE X Y b = (Y - X *ᵥ b) ⬝ᵥ (Y - X *ᵥ b)`. -/
theorem olsSSE_eq_dotProduct {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) (Y : ι → ℝ) (b : κ → ℝ) :
    olsSSE X Y b = (Y - X *ᵥ b) ⬝ᵥ (Y - X *ᵥ b) := by
  simp [olsSSE, dotProduct, sq]

/-- ECON Theorem 3.2.
Normal equations satisfied by `olsCoef X Y` when `(Xᵀ * X).PosDef`:
`(Xᵀ * X) *ᵥ olsCoef X Y = Xᵀ *ᵥ Y`. -/
theorem normal_eq_olsCoef {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {X : Matrix ι κ ℝ} (hX : (Xᵀ * X).PosDef) (Y : ι → ℝ) :
    (Xᵀ * X) *ᵥ olsCoef X Y = Xᵀ *ᵥ Y := by
  have hudet : IsUnit (Xᵀ * X).det := (Matrix.isUnit_iff_isUnit_det _).mp hX.isUnit
  rw [olsCoef, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hudet, Matrix.one_mulVec]

/-- ECON Theorem 3.1.
Exact quadratic decomposition of `olsSSE` around `β̂ = olsCoef X Y` under `(Xᵀ * X).PosDef`:
`olsSSE X Y b = olsSSE X Y β̂ + (b - β̂) ⬝ᵥ ((Xᵀ * X) *ᵥ (b - β̂))`. -/
theorem olsSSE_eq_olsSSE_olsCoef_add {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {X : Matrix ι κ ℝ} (hX : (Xᵀ * X).PosDef) (Y : ι → ℝ) (b : κ → ℝ) :
    olsSSE X Y b =
      olsSSE X Y (olsCoef X Y) + (b - olsCoef X Y) ⬝ᵥ ((Xᵀ * X) *ᵥ (b - olsCoef X Y)) := by
  let βhat := olsCoef X Y
  let ehat := Y - X *ᵥ βhat
  have horth : Xᵀ *ᵥ ehat = 0 := by
    dsimp [ehat, βhat]; rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, normal_eq_olsCoef hX Y, sub_self]
  have hdiff : Y - X *ᵥ b = ehat - X *ᵥ (b - βhat) := by
    dsimp [ehat]; rw [Matrix.mulVec_sub]; abel
  have hcross2 : (X *ᵥ (b - βhat)) ⬝ᵥ ehat = 0 := by
    rw [mulVec_dotProduct_eq, horth, dotProduct_zero]
  have hcross1 : ehat ⬝ᵥ (X *ᵥ (b - βhat)) = 0 := by rw [dotProduct_comm, hcross2]
  have hquad : (X *ᵥ (b - βhat)) ⬝ᵥ (X *ᵥ (b - βhat)) =
      (b - βhat) ⬝ᵥ ((Xᵀ * X) *ᵥ (b - βhat)) := by
    rw [mulVec_dotProduct_eq, Matrix.mulVec_mulVec]
  have hcalc : (ehat - X *ᵥ (b - βhat)) ⬝ᵥ (ehat - X *ᵥ (b - βhat)) =
      ehat ⬝ᵥ ehat + (b - βhat) ⬝ᵥ ((Xᵀ * X) *ᵥ (b - βhat)) := by
    rw [sub_dotProduct, dotProduct_sub ehat, dotProduct_sub (X *ᵥ (b - βhat)),
      hcross1, hcross2, hquad]; ring
  rw [olsSSE_eq_dotProduct X Y b, olsSSE_eq_dotProduct X Y βhat, hdiff]; exact hcalc

/-- ECON Theorem 3.1.
Under `(Xᵀ * X).PosDef`, `olsCoef X Y` is a global minimizer of `olsSSE X Y` on `Set.univ`. -/
theorem isMinOn_olsSSE_olsCoef {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {X : Matrix ι κ ℝ} (hX : (Xᵀ * X).PosDef) (Y : ι → ℝ) :
    IsMinOn (olsSSE X Y) Set.univ (olsCoef X Y) := by
  intro b _
  change olsSSE X Y (olsCoef X Y) ≤ olsSSE X Y b
  rw [olsSSE_eq_olsSSE_olsCoef_add hX Y b]
  have hnn : 0 ≤ (b - olsCoef X Y) ⬝ᵥ ((Xᵀ * X) *ᵥ (b - olsCoef X Y)) := by
    simpa only [star_trivial] using hX.posSemidef.dotProduct_mulVec_nonneg (b - olsCoef X Y)
  linarith

/-- ECON Theorem 3.1.
Under `(Xᵀ * X).PosDef`, any global minimizer of `olsSSE X Y` on `Set.univ` equals `olsCoef X Y`. -/
theorem eq_olsCoef_of_isMinOn_olsSSE {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {X : Matrix ι κ ℝ} (hX : (Xᵀ * X).PosDef) {Y : ι → ℝ} {b : κ → ℝ}
    (hb : IsMinOn (olsSSE X Y) Set.univ b) : b = olsCoef X Y := by
  have hle : olsSSE X Y b ≤ olsSSE X Y (olsCoef X Y) := hb (Set.mem_univ _)
  rw [olsSSE_eq_olsSSE_olsCoef_add hX Y b] at hle
  by_contra hne
  have hpos := hX.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  rw [star_trivial] at hpos; linarith

/-- ECON Theorem 3.1.
Characterization of `(Xᵀ * X).PosDef ↔ Function.Injective X.mulVec`, and under `(Xᵀ * X).PosDef`:
explicit sum-of-outer-products formula, quadratic SSE decomposition, global optimality, and
uniqueness of the least squares estimator `olsCoef X Y`. -/
theorem theorem_3_1 {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (X : Matrix ι κ ℝ) (Y : ι → ℝ) :
    ((Xᵀ * X).PosDef ↔ Function.Injective X.mulVec) ∧
      ((Xᵀ * X).PosDef →
        olsCoef X Y = (∑ i, Matrix.vecMulVec (X i) (X i))⁻¹ *ᵥ (∑ i, Y i • X i) ∧
        (∀ b : κ → ℝ,
          olsSSE X Y b =
            olsSSE X Y (olsCoef X Y) + (b - olsCoef X Y) ⬝ᵥ ((Xᵀ * X) *ᵥ (b - olsCoef X Y))) ∧
        IsMinOn (olsSSE X Y) Set.univ (olsCoef X Y) ∧
        (∀ b : κ → ℝ, IsMinOn (olsSSE X Y) Set.univ b → b = olsCoef X Y)) := by
  refine ⟨posDef_transpose_mul_self_iff X, fun hX => ?_⟩
  refine ⟨?_, olsSSE_eq_olsSSE_olsCoef_add hX Y, isMinOn_olsSSE_olsCoef hX Y,
    fun b hb => eq_olsCoef_of_isMinOn_olsSSE hX hb⟩
  rw [← transpose_mul_self_eq_sum_vecMulVec, ← transpose_mulVec_eq_sum_smul]; rfl

/-- ECON Theorem 3.1.
Linear-model decomposition of `olsCoef`: when `(Xᵀ * X).PosDef`,
`olsCoef X (X *ᵥ β + e) = β + (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ e)`. -/
theorem olsCoef_linear_model {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {X : Matrix ι κ ℝ} (hX : (Xᵀ * X).PosDef) (β : κ → ℝ) (e : ι → ℝ) :
    olsCoef X (X *ᵥ β + e) = β + (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ e) := by
  have hudet : IsUnit (Xᵀ * X).det := (Matrix.isUnit_iff_isUnit_det _).mp hX.isUnit
  rw [olsCoef, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_add,
    Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hudet, Matrix.one_mulVec]

/-! ### Residual Orthogonality and Zero Mean (Section 3.8) -/

/-- ECON Result (3.8 residual orthogonality and zero mean).
For any normal-equation solution `(Xᵀ * X) *ᵥ b = Xᵀ *ᵥ Y` (without rank assumptions), the
residual vector `Y - X *ᵥ b` is orthogonal to the regressors (`Xᵀ *ᵥ (Y - X *ᵥ b) = 0`), and if
`1` lies in the column space of `X` (`∃ c, X *ᵥ c = 1`), the residuals sum to zero and have
sample mean zero. -/
theorem result_3_8_residual_orthogonality_zero_mean {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) (Y : ι → ℝ) (b : κ → ℝ) (hnorm : (Xᵀ * X) *ᵥ b = Xᵀ *ᵥ Y) :
    Xᵀ *ᵥ (Y - X *ᵥ b) = 0 ∧
      ((∃ c : κ → ℝ, X *ᵥ c = 1) →
        (∑ i, (Y - X *ᵥ b) i = 0 ∧ sampleMean (Y - X *ᵥ b) = 0)) := by
  have horth : Xᵀ *ᵥ (Y - X *ᵥ b) = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hnorm, sub_self]
  refine ⟨horth, ?_⟩
  rintro ⟨c, hc⟩
  have hsum : ∑ i, (Y - X *ᵥ b) i = 0 := by
    calc
      ∑ i, (Y - X *ᵥ b) i = (1 : ι → ℝ) ⬝ᵥ (Y - X *ᵥ b) := by simp [dotProduct]
      _ = (X *ᵥ c) ⬝ᵥ (Y - X *ᵥ b) := by rw [hc]
      _ = c ⬝ᵥ (Xᵀ *ᵥ (Y - X *ᵥ b)) := mulVec_dotProduct_eq X c (Y - X *ᵥ b)
      _ = 0 := by rw [horth, dotProduct_zero]
  exact ⟨hsum, by rw [sampleMean, hsum, mul_zero]⟩

/-- ECON Theorem 3.1.
Rank-free least squares, which also gives the rank-free forms of Results 3.8 and 3.24.
For any design `X`, with no rank hypothesis, (1) `SSE(d) = SSE(b) + ‖X(d - b)‖²` for
every solution `b` of the normal equations, (2) the normal equations are always solvable,
(3) `b` minimizes `SSE` iff it solves them, (4) a minimizer exists, and (5) all minimizers give
the same fitted vector. -/
theorem theorem_3_1_rank_free {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (X : Matrix ι κ ℝ) (Y : ι → ℝ) :
    (∀ b d : κ → ℝ, (Xᵀ * X) *ᵥ b = Xᵀ *ᵥ Y →
        olsSSE X Y d = olsSSE X Y b + (X *ᵥ (d - b)) ⬝ᵥ (X *ᵥ (d - b))) ∧
      (∃ b : κ → ℝ, (Xᵀ * X) *ᵥ b = Xᵀ *ᵥ Y) ∧
      (∀ b : κ → ℝ, IsMinOn (olsSSE X Y) Set.univ b ↔ (Xᵀ * X) *ᵥ b = Xᵀ *ᵥ Y) ∧
      (∃ b : κ → ℝ, IsMinOn (olsSSE X Y) Set.univ b) ∧
      (∀ b b' : κ → ℝ, IsMinOn (olsSSE X Y) Set.univ b → IsMinOn (olsSSE X Y) Set.univ b' →
        X *ᵥ b = X *ᵥ b') := by
  have key : ∀ (u : κ → ℝ) (w : ι → ℝ), (X *ᵥ u) ⬝ᵥ w = u ⬝ᵥ (Xᵀ *ᵥ w) := fun u w => by
    rw [Matrix.dotProduct_mulVec u Xᵀ w, Matrix.vecMul_transpose X u]
  have alg : ∀ e z : ι → ℝ, z ⬝ᵥ e = 0 → (e - z) ⬝ᵥ (e - z) = e ⬝ᵥ e + z ⬝ᵥ z := by
    intro e z h
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm e z, h]; ring
  have nonneg : ∀ z : ι → ℝ, 0 ≤ z ⬝ᵥ z := fun z => by
    simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg (z i)
  have hdec : ∀ b d : κ → ℝ, (Xᵀ * X) *ᵥ b = Xᵀ *ᵥ Y →
      olsSSE X Y d = olsSSE X Y b + (X *ᵥ (d - b)) ⬝ᵥ (X *ᵥ (d - b)) := by
    intro b d hb
    have horth : Xᵀ *ᵥ (Y - X *ᵥ b) = 0 :=
      (result_3_8_residual_orthogonality_zero_mean X Y b hb).1
    have hdiff : Y - X *ᵥ d = (Y - X *ᵥ b) - X *ᵥ (d - b) := by
      rw [Matrix.mulVec_sub]; abel
    have hc : (X *ᵥ (d - b)) ⬝ᵥ (Y - X *ᵥ b) = 0 := by rw [key, horth, dotProduct_zero]
    rw [olsSSE_eq_dotProduct X Y d, olsSSE_eq_dotProduct X Y b, hdiff]
    exact alg _ _ hc
  have hexists : ∃ b : κ → ℝ, (Xᵀ * X) *ᵥ b = Xᵀ *ᵥ Y := by
    have hle : LinearMap.range (Xᵀ * X).mulVecLin ≤ LinearMap.range Xᵀ.mulVecLin := by
      rintro _ ⟨v, rfl⟩
      exact ⟨X *ᵥ v, by simp⟩
    have hrank : Module.finrank ℝ (LinearMap.range (Xᵀ * X).mulVecLin) =
        Module.finrank ℝ (LinearMap.range Xᵀ.mulVecLin) := by
      change (Xᵀ * X).rank = Xᵀ.rank
      rw [Matrix.rank_transpose_mul_self, Matrix.rank_transpose]
    have heq := Submodule.eq_of_le_of_finrank_eq hle hrank
    have hmem : Xᵀ *ᵥ Y ∈ LinearMap.range (Xᵀ * X).mulVecLin := by
      rw [heq]; exact ⟨Y, Matrix.mulVecLin_apply _ _⟩
    obtain ⟨b, hb⟩ := hmem
    exact ⟨b, by rw [Matrix.mulVecLin_apply] at hb; exact hb⟩
  have hiff : ∀ b : κ → ℝ, IsMinOn (olsSSE X Y) Set.univ b ↔ (Xᵀ * X) *ᵥ b = Xᵀ *ᵥ Y := by
    obtain ⟨b₀, hb₀⟩ := hexists
    intro b
    constructor
    · intro hb
      have hle : olsSSE X Y b ≤ olsSSE X Y b₀ := hb (Set.mem_univ _)
      rw [hdec b₀ b hb₀] at hle
      have hz : (X *ᵥ (b - b₀)) ⬝ᵥ (X *ᵥ (b - b₀)) = 0 :=
        le_antisymm (by linarith) (nonneg _)
      have hXb : X *ᵥ b = X *ᵥ b₀ := by
        have h0 := dotProduct_self_eq_zero.mp hz
        rwa [Matrix.mulVec_sub, sub_eq_zero] at h0
      rw [← Matrix.mulVec_mulVec, hXb, Matrix.mulVec_mulVec, hb₀]
    · intro hb d _
      change olsSSE X Y b ≤ olsSSE X Y d
      rw [hdec b d hb]
      linarith [nonneg (X *ᵥ (d - b))]
  have hmin : ∃ b : κ → ℝ, IsMinOn (olsSSE X Y) Set.univ b := by
    obtain ⟨b, hb⟩ := hexists; exact ⟨b, (hiff b).mpr hb⟩
  refine ⟨hdec, hexists, hiff, hmin, fun b b' hb hb' => ?_⟩
  have hle : olsSSE X Y b' ≤ olsSSE X Y b := hb' (Set.mem_univ _)
  rw [hdec b b' ((hiff b).mp hb)] at hle
  have hz : (X *ᵥ (b' - b)) ⬝ᵥ (X *ᵥ (b' - b)) = 0 := le_antisymm (by linarith) (nonneg _)
  have h0 := dotProduct_self_eq_zero.mp hz
  rw [Matrix.mulVec_sub, sub_eq_zero] at h0
  exact h0.symm

/-! ### Matrix Expressions, Projection `P`, and Annihilator `M` (Sections 3.10-3.12) -/

/-- ECON Theorem 3.2.
Under `(Xᵀ * X).PosDef`, the OLS coefficient `olsCoef X Y = (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ Y)` and residual
vector `olsResid X Y = Y - X *ᵥ olsCoef X Y` satisfy `Xᵀ *ᵥ (Y - X *ᵥ olsCoef X Y) = 0`. -/
theorem theorem_3_2 {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {X : Matrix ι κ ℝ} (hX : (Xᵀ * X).PosDef) (Y : ι → ℝ) :
    Xᵀ *ᵥ (Y - X *ᵥ olsCoef X Y) = 0 :=
  (result_3_8_residual_orthogonality_zero_mean X Y (olsCoef X Y) (normal_eq_olsCoef hX Y)).1

/-- ECON Definition (3.11 projection and hat matrix).
Applying `hat X` to `Y` yields the fitted value vector `olsFitted X Y`. -/
theorem hat_mulVec {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (X : Matrix ι κ ℝ) (Y : ι → ℝ) : hat X *ᵥ Y = olsFitted X Y := by
  rw [hat, olsFitted, olsCoef, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

/-- ECON Definition (3.12 annihilator matrix).
Applying `annih X` to `Y` yields the residual vector `olsResid X Y`. -/
theorem annih_mulVec {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (X : Matrix ι κ ℝ) (Y : ι → ℝ) : annih X *ᵥ Y = olsResid X Y := by
  rw [annih, Matrix.sub_mulVec, Matrix.one_mulVec, hat_mulVec, olsResid]

/-- ECON Theorem 3.3.
Symmetry of the hat matrix: `(hat X)ᵀ = hat X` (holds for any `X`, without rank assumptions). -/
theorem hat_transpose {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (X : Matrix ι κ ℝ) : (hat X)ᵀ = hat X := by
  simp [hat, Matrix.transpose_nonsing_inv, Matrix.mul_assoc]

/-- ECON Theorem 3.3.
The real hat matrix `hat X` is Hermitian (`(hat X).IsHermitian`). -/
theorem hat_isHermitian {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (X : Matrix ι κ ℝ) : (hat X).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hat_transpose X

/-- ECON Result (3.11 projection fixes the regressor space).
Under `(Xᵀ * X).PosDef`, `hat X * X = X`. -/
theorem hat_mul_self_design {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {X : Matrix ι κ ℝ} (hX : (Xᵀ * X).PosDef) : hat X * X = X := by
  have hudet : IsUnit (Xᵀ * X).det := (Matrix.isUnit_iff_isUnit_det _).mp hX.isUnit
  rw [hat, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hudet, Matrix.mul_one]

/-- ECON Result (3.11 projection fixes the regressor space).
Under `(Xᵀ * X).PosDef`, `hat X * (X * Γ) = X * Γ` for any conformable `Γ`, and in particular for
a partitioned full-rank design `X = fromCols X₁ X₂`, `hat X * X₁ = X₁` and `hat X * X₂ = X₂`. -/
theorem result_3_11_projection_fixes_regressor_space {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ] :
    (∀ {X : Matrix ι κ ℝ} (_hX : (Xᵀ * X).PosDef) {μ : Type*} [Fintype μ] (Γ : Matrix κ μ ℝ),
      hat X * (X * Γ) = X * Γ) ∧
    (∀ {κ₁ κ₂ : Type*} [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
      {X₁ : Matrix ι κ₁ ℝ} {X₂ : Matrix ι κ₂ ℝ}
      (_hX : ((Matrix.fromCols X₁ X₂)ᵀ * Matrix.fromCols X₁ X₂).PosDef),
      hat (Matrix.fromCols X₁ X₂) * X₁ = X₁ ∧ hat (Matrix.fromCols X₁ X₂) * X₂ = X₂) := by
  refine ⟨fun {X} hX {μ} _ Γ => ?_, fun {κ₁ κ₂} _ _ _ _ {X₁ X₂} hX => ?_⟩
  · rw [← Matrix.mul_assoc, hat_mul_self_design hX]
  · have h1 : Matrix.fromCols X₁ X₂ * Matrix.fromRows (1 : Matrix κ₁ κ₁ ℝ) (0 : Matrix κ₂ κ₁ ℝ) =
        X₁ := by rw [Matrix.fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_zero, add_zero]
    have h2 : Matrix.fromCols X₁ X₂ * Matrix.fromRows (0 : Matrix κ₁ κ₂ ℝ) (1 : Matrix κ₂ κ₂ ℝ) =
        X₂ := by rw [Matrix.fromCols_mul_fromRows, Matrix.mul_zero, Matrix.mul_one, zero_add]
    refine ⟨?_, ?_⟩
    · calc
        hat (Matrix.fromCols X₁ X₂) * X₁
          = hat (Matrix.fromCols X₁ X₂) * (Matrix.fromCols X₁ X₂ * Matrix.fromRows 1 0) := by
            rw [h1]
        _ = Matrix.fromCols X₁ X₂ * Matrix.fromRows 1 0 := by
            rw [← Matrix.mul_assoc, hat_mul_self_design hX]
        _ = X₁ := h1
    · calc
        hat (Matrix.fromCols X₁ X₂) * X₂
          = hat (Matrix.fromCols X₁ X₂) * (Matrix.fromCols X₁ X₂ * Matrix.fromRows 0 1) := by
            rw [h2]
        _ = Matrix.fromCols X₁ X₂ * Matrix.fromRows 0 1 := by
            rw [← Matrix.mul_assoc, hat_mul_self_design hX]
        _ = X₂ := h2

/-- ECON Result (3.11 projection fixes the regressor space).
Converse: under `(Xᵀ * X).PosDef`, `hat X * Z = Z ↔ ∃ Γ, Z = X * Γ`. -/
theorem result_3_11_projection_fixes_regressor_space_iff {ι κ μ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype μ]
    {X : Matrix ι κ ℝ} (hX : (Xᵀ * X).PosDef) (Z : Matrix ι μ ℝ) :
    hat X * Z = Z ↔ ∃ Γ : Matrix κ μ ℝ, Z = X * Γ := by
  constructor
  · intro h
    exact ⟨(Xᵀ * X)⁻¹ * Xᵀ * Z, by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]; exact h.symm⟩
  · rintro ⟨Γ, rfl⟩
    rw [← Matrix.mul_assoc, hat_mul_self_design hX]

/-- ECON Theorem 3.3.
Idempotence of the hat matrix under `(Xᵀ * X).PosDef`: `IsIdempotentElem (hat X)`. -/
theorem hat_idempotent {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {X : Matrix ι κ ℝ} (hX : (Xᵀ * X).PosDef) : IsIdempotentElem (hat X) := by
  change hat X * hat X = hat X
  calc
    hat X * hat X = (hat X * X) * (Xᵀ * X)⁻¹ * Xᵀ := by simp only [hat, Matrix.mul_assoc]
    _ = hat X := by rw [hat_mul_self_design hX, hat]

/-- ECON Theorem 3.3.
Trace of the hat matrix under `(Xᵀ * X).PosDef`: `(hat X).trace = card κ`. -/
theorem hat_trace {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {X : Matrix ι κ ℝ} (hX : (Xᵀ * X).PosDef) : (hat X).trace = (Fintype.card κ : ℝ) := by
  have hudet : IsUnit (Xᵀ * X).det := (Matrix.isUnit_iff_isUnit_det _).mp hX.isUnit
  calc
    (hat X).trace = ((X * (Xᵀ * X)⁻¹) * Xᵀ).trace := rfl
    _ = (Xᵀ * (X * (Xᵀ * X)⁻¹)).trace := Matrix.trace_mul_comm _ _
    _ = ((Xᵀ * X) * (Xᵀ * X)⁻¹).trace := by rw [Matrix.mul_assoc]
    _ = (1 : Matrix κ κ ℝ).trace := by rw [Matrix.mul_nonsing_inv _ hudet]
    _ = (Fintype.card κ : ℝ) := by simp [Matrix.trace_one]

/-- ECON Theorem 3.3.
Spectral and rank characterization for any real symmetric idempotent matrix `Q`. -/
private theorem symmetric_idempotent_spectrum_and_rank {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ_herm : Q.IsHermitian) (hQ_idem : IsIdempotentElem Q) :
    spectrum ℝ Q ⊆ ({0, 1} : Set ℝ) ∧
      (Q.trace = (Fintype.card {i : ι // hQ_herm.eigenvalues i = 1} : ℝ)) ∧
      Q.rank = Fintype.card {i : ι // hQ_herm.eigenvalues i = 1} ∧
      Fintype.card {i : ι // hQ_herm.eigenvalues i = 0} = Fintype.card ι - Q.rank := by
  have hspec : spectrum ℝ Q ⊆ ({0, 1} : Set ℝ) := IsIdempotentElem.spectrum_subset ℝ hQ_idem
  set ev := hQ_herm.eigenvalues
  have hev01 : ∀ i : ι, ev i = 0 ∨ ev i = 1 := fun i => by
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using
      hspec (hQ_herm.eigenvalues_mem_spectrum_real i)
  set S₁ := Finset.univ.filter (fun i : ι => ev i = 1)
  set S₀ := Finset.univ.filter (fun i : ι => ev i = 0)
  have hdisj : Disjoint S₁ S₀ := by
    rw [Finset.disjoint_filter]; intro i _ h1 h0; linarith
  have hunion : S₁ ∪ S₀ = Finset.univ := by
    ext i; simp only [S₁, S₀, mem_union, mem_filter, mem_univ, true_and, iff_true]
    exact (hev01 i).symm
  have htrace_eq : Q.trace = (S₁.card : ℝ) := by
    have htr := hQ_herm.trace_eq_sum_eigenvalues
    change Q.trace = ∑ i : ι, ev i at htr
    rw [htr, ← hunion, sum_union hdisj]
    have hsum1 : ∑ i ∈ S₁, ev i = (S₁.card : ℝ) := by
      calc
        ∑ i ∈ S₁, ev i = ∑ _i ∈ S₁, (1 : ℝ) := sum_congr rfl fun i hi => (mem_filter.mp hi).2
        _ = (S₁.card : ℝ) := by simp
    have hsum0 : ∑ i ∈ S₀, ev i = 0 := sum_eq_zero fun i hi => (mem_filter.mp hi).2
    rw [hsum1, hsum0, add_zero]
  have hcard1 : Fintype.card {i : ι // ev i = 1} = S₁.card := Fintype.card_subtype _
  have hcard0 : Fintype.card {i : ι // ev i = 0} = S₀.card := Fintype.card_subtype _
  have hrank : Q.rank = S₁.card := by
    rw [hQ_herm.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
    congr 1; ext i; simp only [S₁, mem_filter, mem_univ, true_and]
    change hQ_herm.eigenvalues i ≠ 0 ↔ hQ_herm.eigenvalues i = 1
    rcases hev01 i with h0 | h1
    · dsimp [ev] at h0; simp [h0]
    · dsimp [ev] at h1; simp [h1]
  have hpart : S₁.card + S₀.card = Fintype.card ι := by
    rw [← card_union_of_disjoint hdisj, hunion, card_univ]
  exact ⟨hspec, by rw [htrace_eq, hcard1], by rw [hrank, hcard1], by rw [hcard0, hrank]; omega⟩

/-- ECON Theorem 3.3.
Algebraic properties of the projection matrix `P = hat X` under `(Xᵀ * X).PosDef`:
(1) symmetry `Pᵀ = P`, (2) idempotence `IsIdempotentElem P`, (3) `P.trace = card κ`,
(4) `spectrum ℝ P ⊆ {0, 1}`, (5) `card κ` eigenvalues equal `1` and `card ι - card κ` equal `0`,
and (6) `P.rank = card κ`. -/
theorem theorem_3_3 {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {X : Matrix ι κ ℝ} (hX : (Xᵀ * X).PosDef) :
    (hat X)ᵀ = hat X ∧
      IsIdempotentElem (hat X) ∧
      (hat X).trace = (Fintype.card κ : ℝ) ∧
      spectrum ℝ (hat X) ⊆ ({0, 1} : Set ℝ) ∧
      (Fintype.card {i : ι // (hat_isHermitian X).eigenvalues i = 1} = Fintype.card κ ∧
        Fintype.card {i : ι // (hat_isHermitian X).eigenvalues i = 0} =
          Fintype.card ι - Fintype.card κ) ∧
      (hat X).rank = Fintype.card κ := by
  have hidem := hat_idempotent hX
  have htr := hat_trace hX
  obtain ⟨hspec, htr_card, hrank_card, hcard0⟩ :=
    symmetric_idempotent_spectrum_and_rank (hat_isHermitian X) hidem
  have hcard1 : Fintype.card {i : ι // (hat_isHermitian X).eigenvalues i = 1} = Fintype.card κ := by
    exact_mod_cast htr_card.symm.trans htr
  have hrank : (hat X).rank = Fintype.card κ := hrank_card.trans hcard1
  exact ⟨hat_transpose X, hidem, htr, hspec, ⟨hcard1, hcard0.trans (by rw [hrank])⟩, hrank⟩

/-- ECON Theorem 3.3.
Positive semidefiniteness of `hat X` under `(Xᵀ * X).PosDef`. -/
theorem hat_posSemidef {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {X : Matrix ι κ ℝ} (hX : (Xᵀ * X).PosDef) : (hat X).PosSemidef := by
  have hsq : (hat X)ᴴ * hat X = hat X := by
    rw [conjTranspose_eq_transpose_of_trivial, hat_transpose, hat_idempotent hX]
  rw [← hsq]; exact Matrix.posSemidef_conjTranspose_mul_self (hat X)

/-- ECON Result (3.12 annihilator properties and trace).
Symmetry of `annih X`: `(annih X)ᵀ = annih X`. -/
theorem annih_transpose {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (X : Matrix ι κ ℝ) : (annih X)ᵀ = annih X := by
  rw [annih, Matrix.transpose_sub, Matrix.transpose_one, hat_transpose]

/-- ECON Result (3.12 annihilator properties and trace).
Hermitian property of `annih X`: `(annih X).IsHermitian`. -/
theorem annih_isHermitian {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (X : Matrix ι κ ℝ) : (annih X).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact annih_transpose X

/-- ECON Result (3.12 annihilator properties and trace).
Under `(Xᵀ * X).PosDef`, `annih X * X = 0`. -/
theorem annih_mul_self_design {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {X : Matrix ι κ ℝ} (hX : (Xᵀ * X).PosDef) : annih X * X = 0 := by
  rw [annih, Matrix.sub_mul, Matrix.one_mul, hat_mul_self_design hX, sub_self]

/-- ECON Result (3.12 annihilator properties and trace).
Under `(Xᵀ * X).PosDef`, `annih X` is idempotent (`IsIdempotentElem (annih X)`). -/
theorem annih_idempotent {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {X : Matrix ι κ ℝ} (hX : (Xᵀ * X).PosDef) : IsIdempotentElem (annih X) :=
  (hat_idempotent hX).one_sub

/-- ECON Result (3.12 annihilator properties and trace).
Under `(Xᵀ * X).PosDef`, `annih X` is positive semidefinite. -/
theorem annih_posSemidef {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {X : Matrix ι κ ℝ} (hX : (Xᵀ * X).PosDef) : (annih X).PosSemidef := by
  have hsq : (annih X)ᴴ * annih X = annih X := by
    rw [conjTranspose_eq_transpose_of_trivial, annih_transpose, annih_idempotent hX]
  rw [← hsq]; exact Matrix.posSemidef_conjTranspose_mul_self (annih X)

/-- ECON Result (3.12 annihilator properties and trace).
Under `(Xᵀ * X).PosDef`, `M = annih X = 1 - hat X` is symmetric, idempotent, and has
`M.trace = card ι - card κ` and `M.rank = card ι - card κ`. -/
theorem result_3_12_annihilator_properties_trace {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {X : Matrix ι κ ℝ} (hX : (Xᵀ * X).PosDef) :
    (annih X)ᵀ = annih X ∧
      IsIdempotentElem (annih X) ∧
      (annih X).trace = (Fintype.card ι : ℝ) - (Fintype.card κ : ℝ) ∧
      (annih X).rank = Fintype.card ι - Fintype.card κ := by
  have hidem := annih_idempotent hX
  have htr : (annih X).trace = (Fintype.card ι : ℝ) - (Fintype.card κ : ℝ) := by
    rw [annih, Matrix.trace_sub, Matrix.trace_one, hat_trace hX]
  have hle : Fintype.card κ ≤ Fintype.card ι := by
    have hinj := (posDef_transpose_mul_self_iff X).mp hX
    simpa [Module.finrank_pi (R := ℝ)] using
      LinearMap.finrank_le_finrank_of_injective (f := X.mulVecLin) hinj
  obtain ⟨_, htr_card, hrank_card, _⟩ :=
    symmetric_idempotent_spectrum_and_rank (annih_isHermitian X) hidem
  have htr_nat : (annih X).trace = ((Fintype.card ι - Fintype.card κ : ℕ) : ℝ) := by
    rw [htr, Nat.cast_sub hle]
  have hcard1 : Fintype.card {i : ι // (annih_isHermitian X).eigenvalues i = 1} =
      Fintype.card ι - Fintype.card κ := by exact_mod_cast htr_card.symm.trans htr_nat
  exact ⟨annih_transpose X, hidem, htr, hrank_card.trans hcard1⟩

/-- ECON Result (3.12 residuals as transformed errors).
Under `(Xᵀ * X).PosDef`, `annih X *ᵥ Y = Y - X *ᵥ olsCoef X Y`, and for any linear decomposition
`Y = X *ᵥ β + e`, `annih X *ᵥ Y = annih X *ᵥ e` (so `olsResid X Y = annih X *ᵥ e`). -/
theorem result_3_12_residuals_transformed_errors {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {X : Matrix ι κ ℝ} (hX : (Xᵀ * X).PosDef) (Y : ι → ℝ) :
    annih X *ᵥ Y = Y - X *ᵥ olsCoef X Y ∧
      (∀ (β : κ → ℝ) (e : ι → ℝ), Y = X *ᵥ β + e →
        annih X *ᵥ Y = annih X *ᵥ e ∧ olsResid X Y = annih X *ᵥ e) := by
  refine ⟨annih_mulVec X Y, fun β e hY => ?_⟩
  have hMY : annih X *ᵥ Y = annih X *ᵥ e := by
    rw [hY, Matrix.mulVec_add, Matrix.mulVec_mulVec, annih_mul_self_design hX,
      Matrix.zero_mulVec, zero_add]
  exact ⟨hMY, (annih_mulVec X Y).symm.trans hMY⟩

/-- ECON Result (3.12 residuals as transformed errors).
Equality case: under `(Xᵀ * X).PosDef` and `Y = X *ᵥ β + e`,
`olsResid X Y = e ↔ hat X *ᵥ e = 0`, `hat X *ᵥ e = 0 ↔ Xᵀ *ᵥ e = 0`, and
`olsCoef X Y = β ↔ Xᵀ *ᵥ e = 0`. -/
theorem result_3_12_residuals_transformed_errors_eq_iff {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {X : Matrix ι κ ℝ} (hX : (Xᵀ * X).PosDef) {Y : ι → ℝ} (β : κ → ℝ) (e : ι → ℝ)
    (hY : Y = X *ᵥ β + e) :
    (olsResid X Y = e ↔ hat X *ᵥ e = 0) ∧ (hat X *ᵥ e = 0 ↔ Xᵀ *ᵥ e = 0) ∧
      (olsCoef X Y = β ↔ Xᵀ *ᵥ e = 0) := by
  have hudet : IsUnit (Xᵀ * X).det := (Matrix.isUnit_iff_isUnit_det _).mp hX.isUnit
  have hres : olsResid X Y = e - hat X *ᵥ e := by
    rw [((result_3_12_residuals_transformed_errors hX Y).2 β e hY).2, annih, Matrix.sub_mulVec,
      Matrix.one_mulVec]
  have hPe : hat X *ᵥ e = X *ᵥ ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ e)) := hat_mulVec X e
  have hXtP : Xᵀ *ᵥ (hat X *ᵥ e) = Xᵀ *ᵥ e := by
    rw [hat_mulVec, olsFitted, Matrix.mulVec_mulVec, normal_eq_olsCoef hX e]
  have hcoef : olsCoef X Y = β + (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ e) := by
    rw [hY]; exact olsCoef_linear_model hX β e
  refine ⟨by rw [hres, sub_eq_self], ⟨fun h => by rw [← hXtP, h, Matrix.mulVec_zero],
    fun h => by rw [hPe, h, Matrix.mulVec_zero, Matrix.mulVec_zero]⟩, ?_⟩
  rw [hcoef, add_eq_left]
  constructor
  · intro h
    calc Xᵀ *ᵥ e = (Xᵀ * X) *ᵥ ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ e)) := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hudet, Matrix.one_mulVec]
      _ = 0 := by rw [h, Matrix.mulVec_zero]
  · intro h; rw [h, Matrix.mulVec_zero]

/-! ### Partitioned Schur-Complement & FWL Infrastructure -/

/-- ECON Theorem 3.4.
Idempotent residualized Gram identity `(annih X₁ * X₂)ᵀ * (annih X₁ * X₂) = X₂ᵀ * annih X₁ * X₂`. -/
private theorem transpose_annih_mul_annih_mul {ι κ₁ κ₂ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂]
    {X₁ : Matrix ι κ₁ ℝ} (hX₁ : (X₁ᵀ * X₁).PosDef) (X₂ : Matrix ι κ₂ ℝ) :
    (annih X₁ * X₂)ᵀ * (annih X₁ * X₂) = X₂ᵀ * annih X₁ * X₂ := by
  calc
    (annih X₁ * X₂)ᵀ * (annih X₁ * X₂)
      = (X₂ᵀ * (annih X₁)ᵀ) * (annih X₁ * X₂) := by rw [Matrix.transpose_mul]
    _ = X₂ᵀ * ((annih X₁ * annih X₁) * X₂) := by
      rw [annih_transpose X₁, Matrix.mul_assoc, ← Matrix.mul_assoc (annih X₁) (annih X₁) X₂]
    _ = X₂ᵀ * annih X₁ * X₂ := by rw [annih_idempotent hX₁, ← Matrix.mul_assoc]

/-- ECON Theorem 3.4.
Positive-definiteness Schur-complement equivalence for a column-partitioned design
`X = fromCols X₁ X₂`: `(Xᵀ * X).PosDef ↔ (X₁ᵀ * X₁).PosDef ∧ (X₂ᵀ * annih X₁ * X₂).PosDef`. -/
theorem posDef_fromCols_iff {ι κ₁ κ₂ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    (X₁ : Matrix ι κ₁ ℝ) (X₂ : Matrix ι κ₂ ℝ) :
    ((Matrix.fromCols X₁ X₂)ᵀ * Matrix.fromCols X₁ X₂).PosDef ↔
      (X₁ᵀ * X₁).PosDef ∧ (X₂ᵀ * annih X₁ * X₂).PosDef := by
  rw [posDef_transpose_mul_self_iff, posDef_transpose_mul_self_iff]
  constructor
  · intro hinj
    have hinj1 : Function.Injective X₁.mulVec := by
      intro u v huv
      have hsum : Matrix.fromCols X₁ X₂ *ᵥ Sum.elim u 0 = Matrix.fromCols X₁ X₂ *ᵥ Sum.elim v 0 := by
        rw [Matrix.fromCols_mulVec_sumElim, Matrix.fromCols_mulVec_sumElim, huv]
      funext j; exact congr_fun (hinj hsum) (Sum.inl j)
    have hX1 : (X₁ᵀ * X₁).PosDef := (posDef_transpose_mul_self_iff X₁).mpr hinj1
    rw [← transpose_annih_mul_annih_mul hX1 X₂, posDef_transpose_mul_self_iff]
    refine ⟨hinj1, fun u v huv => ?_⟩
    have hsub : (annih X₁ * X₂) *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
    let d := u - v
    let c₁ : κ₁ → ℝ := -((X₁ᵀ * X₁)⁻¹ *ᵥ (X₁ᵀ *ᵥ (X₂ *ᵥ d)))
    have hM : (annih X₁ * X₂) *ᵥ d = X₂ *ᵥ d + X₁ *ᵥ c₁ := by
      calc
        (annih X₁ * X₂) *ᵥ d = annih X₁ *ᵥ (X₂ *ᵥ d) := by rw [← Matrix.mulVec_mulVec]
        _ = X₂ *ᵥ d - hat X₁ *ᵥ (X₂ *ᵥ d) := by rw [annih, Matrix.sub_mulVec, Matrix.one_mulVec]
        _ = X₂ *ᵥ d - X₁ *ᵥ ((X₁ᵀ * X₁)⁻¹ *ᵥ (X₁ᵀ *ᵥ (X₂ *ᵥ d))) := by
          rw [hat_mulVec, olsFitted, olsCoef]
        _ = X₂ *ᵥ d + X₁ *ᵥ c₁ := by dsimp [c₁]; rw [Matrix.mulVec_neg, sub_eq_add_neg]
    have hcomb : Matrix.fromCols X₁ X₂ *ᵥ Sum.elim c₁ d = 0 := by
      rw [Matrix.fromCols_mulVec_sumElim, add_comm, ← hM]; exact hsub
    have hzero : Sum.elim c₁ d = 0 := hinj (by rw [hcomb, Matrix.mulVec_zero])
    exact sub_eq_zero.mp (funext fun j => congr_fun hzero (Sum.inr j))
  · rintro ⟨hinj1, hS2⟩
    have hX1 : (X₁ᵀ * X₁).PosDef := (posDef_transpose_mul_self_iff X₁).mpr hinj1
    rw [← transpose_annih_mul_annih_mul hX1 X₂, posDef_transpose_mul_self_iff] at hS2
    intro u v huv
    have hsub : Matrix.fromCols X₁ X₂ *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
    let d := u - v
    let d₁ : κ₁ → ℝ := d ∘ Sum.inl
    let d₂ : κ₂ → ℝ := d ∘ Sum.inr
    have hd_elim : Sum.elim d₁ d₂ = d := Sum.elim_comp_inl_inr d
    have hsplit : X₁ *ᵥ d₁ + X₂ *ᵥ d₂ = 0 := by
      rw [← Matrix.fromCols_mulVec_sumElim, hd_elim]; exact hsub
    have hM : annih X₁ *ᵥ (X₁ *ᵥ d₁ + X₂ *ᵥ d₂) = 0 := by rw [hsplit, Matrix.mulVec_zero]
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, annih_mul_self_design hX1,
      Matrix.zero_mulVec, zero_add, Matrix.mulVec_mulVec] at hM
    have hd₂ : d₂ = 0 := hS2 (by rw [hM, Matrix.mulVec_zero])
    rw [hd₂, Matrix.mulVec_zero, add_zero] at hsplit
    have hd₁ : d₁ = 0 := hinj1 (by rw [hsplit, Matrix.mulVec_zero])
    have hd0 : d = 0 := by rw [← hd_elim, hd₁, hd₂]; ext x; cases x <;> rfl
    exact sub_eq_zero.mp hd0

/-- ECON Theorem 3.4.
Algebraic partitioned OLS block formulas (3.37) and (3.38) and positive definiteness of both
residualized Gram matrices `X₁ᵀ * annih X₂ * X₁` and `X₂ᵀ * annih X₁ * X₂` for a full-rank
partitioned design `X = fromCols X₁ X₂`. -/
theorem theorem_3_4 {ι κ₁ κ₂ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    {X₁ : Matrix ι κ₁ ℝ} {X₂ : Matrix ι κ₂ ℝ}
    (hX : ((Matrix.fromCols X₁ X₂)ᵀ * Matrix.fromCols X₁ X₂).PosDef) (Y : ι → ℝ) :
    ((X₁ᵀ * annih X₂ * X₁).PosDef ∧ (X₂ᵀ * annih X₁ * X₂).PosDef) ∧
      (olsCoef (Matrix.fromCols X₁ X₂) Y ∘ Sum.inl =
          (X₁ᵀ * annih X₂ * X₁)⁻¹ *ᵥ ((X₁ᵀ * annih X₂) *ᵥ Y) ∧
        olsCoef (Matrix.fromCols X₁ X₂) Y ∘ Sum.inr =
          (X₂ᵀ * annih X₁ * X₂)⁻¹ *ᵥ ((X₂ᵀ * annih X₁) *ᵥ Y)) := by
  have hswap_inj : Function.Injective (Matrix.fromCols X₂ X₁).mulVec := by
    have hinj := (posDef_transpose_mul_self_iff (Matrix.fromCols X₁ X₂)).mp hX
    intro u v huv
    have hsum :
        Matrix.fromCols X₁ X₂ *ᵥ Sum.elim (u ∘ Sum.inr) (u ∘ Sum.inl) =
        Matrix.fromCols X₁ X₂ *ᵥ Sum.elim (v ∘ Sum.inr) (v ∘ Sum.inl) := by
      rw [Matrix.fromCols_mulVec_sumElim, Matrix.fromCols_mulVec_sumElim,
        add_comm (X₁ *ᵥ _), add_comm (X₁ *ᵥ _)]
      simpa only [← Matrix.fromCols_mulVec_sumElim, Sum.elim_comp_inl_inr] using huv
    have heq := hinj hsum
    ext x; cases x with
    | inl j => exact congr_fun heq (Sum.inr j)
    | inr j => exact congr_fun heq (Sum.inl j)
  have hX_swap : ((Matrix.fromCols X₂ X₁)ᵀ * Matrix.fromCols X₂ X₁).PosDef :=
    (posDef_transpose_mul_self_iff _).mpr hswap_inj
  obtain ⟨hX1, hS2⟩ := (posDef_fromCols_iff X₁ X₂).mp hX
  obtain ⟨hX2, hS1⟩ := (posDef_fromCols_iff X₂ X₁).mp hX_swap
  let β := olsCoef (Matrix.fromCols X₁ X₂) Y
  let β₁ : κ₁ → ℝ := β ∘ Sum.inl
  let β₂ : κ₂ → ℝ := β ∘ Sum.inr
  let ehat := Y - Matrix.fromCols X₁ X₂ *ᵥ β
  have hfit_split : Matrix.fromCols X₁ X₂ *ᵥ β = X₁ *ᵥ β₁ + X₂ *ᵥ β₂ := by
    conv_lhs => rw [← Sum.elim_comp_inl_inr β, Matrix.fromCols_mulVec_sumElim]
  have horth : (Matrix.fromCols X₁ X₂)ᵀ *ᵥ ehat = 0 := theorem_3_2 hX Y
  have horth1 : X₁ᵀ *ᵥ ehat = 0 := funext fun j => by
    simpa only [Matrix.mulVec, Matrix.transpose_apply, Matrix.fromCols_apply_inl,
      Pi.zero_apply] using congr_fun horth (Sum.inl j)
  have horth2 : X₂ᵀ *ᵥ ehat = 0 := funext fun j => by
    simpa only [Matrix.mulVec, Matrix.transpose_apply, Matrix.fromCols_apply_inr,
      Pi.zero_apply] using congr_fun horth (Sum.inr j)
  have hβ₁_from_2 : (X₁ᵀ * X₁) *ᵥ β₁ = X₁ᵀ *ᵥ (Y - X₂ *ᵥ β₂) := by
    have heq : Y - X₂ *ᵥ β₂ - X₁ *ᵥ β₁ = ehat := by
      dsimp [ehat]; rw [hfit_split, sub_add_eq_sub_sub, sub_right_comm]
    have h1 : X₁ᵀ *ᵥ (Y - X₂ *ᵥ β₂ - X₁ *ᵥ β₁) = 0 := by rw [heq]; exact horth1
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, sub_eq_zero] at h1; exact h1.symm
  have hudet1 : IsUnit (X₁ᵀ * X₁).det := (Matrix.isUnit_iff_isUnit_det _).mp hX1.isUnit
  have hβ₁_eq : β₁ = (X₁ᵀ * X₁)⁻¹ *ᵥ (X₁ᵀ *ᵥ (Y - X₂ *ᵥ β₂)) := by
    rw [← hβ₁_from_2, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hudet1, Matrix.one_mulVec]
  have hehat_M1 : ehat = annih X₁ *ᵥ (Y - X₂ *ᵥ β₂) := by
    calc
      ehat = (Y - X₂ *ᵥ β₂) - X₁ *ᵥ β₁ := by
        dsimp [ehat]; rw [hfit_split, sub_add_eq_sub_sub, sub_right_comm]
      _ = (Y - X₂ *ᵥ β₂) - hat X₁ *ᵥ (Y - X₂ *ᵥ β₂) := by rw [hβ₁_eq, hat_mulVec, olsFitted, olsCoef]
      _ = annih X₁ *ᵥ (Y - X₂ *ᵥ β₂) := by rw [annih, Matrix.sub_mulVec, Matrix.one_mulVec]
  have hS2_eq : (X₂ᵀ * annih X₁ * X₂) *ᵥ β₂ = (X₂ᵀ * annih X₁) *ᵥ Y := by
    have h2 := horth2
    rw [hehat_M1, Matrix.mulVec_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec, sub_eq_zero] at h2
    exact h2.symm
  have hudetS2 : IsUnit (X₂ᵀ * annih X₁ * X₂).det := (Matrix.isUnit_iff_isUnit_det _).mp hS2.isUnit
  have hsol2 : β₂ = (X₂ᵀ * annih X₁ * X₂)⁻¹ *ᵥ ((X₂ᵀ * annih X₁) *ᵥ Y) := by
    rw [← hS2_eq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hudetS2, Matrix.one_mulVec]
  have hβ₂_from_1 : (X₂ᵀ * X₂) *ᵥ β₂ = X₂ᵀ *ᵥ (Y - X₁ *ᵥ β₁) := by
    have heq : Y - X₁ *ᵥ β₁ - X₂ *ᵥ β₂ = ehat := by
      dsimp [ehat]; rw [hfit_split, sub_add_eq_sub_sub]
    have h2 : X₂ᵀ *ᵥ (Y - X₁ *ᵥ β₁ - X₂ *ᵥ β₂) = 0 := by rw [heq]; exact horth2
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, sub_eq_zero] at h2; exact h2.symm
  have hudet2 : IsUnit (X₂ᵀ * X₂).det := (Matrix.isUnit_iff_isUnit_det _).mp hX2.isUnit
  have hβ₂_eq : β₂ = (X₂ᵀ * X₂)⁻¹ *ᵥ (X₂ᵀ *ᵥ (Y - X₁ *ᵥ β₁)) := by
    rw [← hβ₂_from_1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hudet2, Matrix.one_mulVec]
  have hehat_M2 : ehat = annih X₂ *ᵥ (Y - X₁ *ᵥ β₁) := by
    calc
      ehat = (Y - X₁ *ᵥ β₁) - X₂ *ᵥ β₂ := by dsimp [ehat]; rw [hfit_split, sub_add_eq_sub_sub]
      _ = (Y - X₁ *ᵥ β₁) - hat X₂ *ᵥ (Y - X₁ *ᵥ β₁) := by rw [hβ₂_eq, hat_mulVec, olsFitted, olsCoef]
      _ = annih X₂ *ᵥ (Y - X₁ *ᵥ β₁) := by rw [annih, Matrix.sub_mulVec, Matrix.one_mulVec]
  have hS1_eq : (X₁ᵀ * annih X₂ * X₁) *ᵥ β₁ = (X₁ᵀ * annih X₂) *ᵥ Y := by
    have h1 := horth1
    rw [hehat_M2, Matrix.mulVec_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec, sub_eq_zero] at h1
    exact h1.symm
  have hudetS1 : IsUnit (X₁ᵀ * annih X₂ * X₁).det := (Matrix.isUnit_iff_isUnit_det _).mp hS1.isUnit
  have hsol1 : β₁ = (X₁ᵀ * annih X₂ * X₁)⁻¹ *ᵥ ((X₁ᵀ * annih X₂) *ᵥ Y) := by
    rw [← hS1_eq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hudetS1, Matrix.one_mulVec]
  exact ⟨⟨hS1, hS2⟩, ⟨hsol1, hsol2⟩⟩

/-- ECON Theorem 3.4.
Second Schur-complement criterion: for `X = fromCols X₁ X₂`,
`Xᵀ * X` is positive definite iff `X₂ᵀ * X₂` and `X₁ᵀ * annih X₂ * X₁` are both positive definite
(the converse of the `X₁ᵀ * annih X₂ * X₁` half of `theorem_3_4` (a)). -/
theorem theorem_3_4_posDef_iff_swap {ι κ₁ κ₂ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    (X₁ : Matrix ι κ₁ ℝ) (X₂ : Matrix ι κ₂ ℝ) :
    ((Matrix.fromCols X₁ X₂)ᵀ * Matrix.fromCols X₁ X₂).PosDef ↔
      (X₂ᵀ * X₂).PosDef ∧ (X₁ᵀ * annih X₂ * X₁).PosDef := by
  rw [← posDef_fromCols_iff X₂ X₁, posDef_transpose_mul_self_iff, posDef_transpose_mul_self_iff]
  constructor
  · intro hinj u v huv
    have hsum : Matrix.fromCols X₁ X₂ *ᵥ Sum.elim (u ∘ Sum.inr) (u ∘ Sum.inl) =
        Matrix.fromCols X₁ X₂ *ᵥ Sum.elim (v ∘ Sum.inr) (v ∘ Sum.inl) := by
      rw [Matrix.fromCols_mulVec_sumElim, Matrix.fromCols_mulVec_sumElim,
        add_comm (X₁ *ᵥ _), add_comm (X₁ *ᵥ _)]
      simpa only [← Matrix.fromCols_mulVec_sumElim, Sum.elim_comp_inl_inr] using huv
    have heq := hinj hsum
    ext x; cases x with
    | inl j => exact congr_fun heq (Sum.inr j)
    | inr j => exact congr_fun heq (Sum.inl j)
  · intro hinj u v huv
    have hsum : Matrix.fromCols X₂ X₁ *ᵥ Sum.elim (u ∘ Sum.inr) (u ∘ Sum.inl) =
        Matrix.fromCols X₂ X₁ *ᵥ Sum.elim (v ∘ Sum.inr) (v ∘ Sum.inl) := by
      rw [Matrix.fromCols_mulVec_sumElim, Matrix.fromCols_mulVec_sumElim,
        add_comm (X₂ *ᵥ _), add_comm (X₂ *ᵥ _)]
      simpa only [← Matrix.fromCols_mulVec_sumElim, Sum.elim_comp_inl_inr] using huv
    have heq := hinj hsum
    ext x; cases x with
    | inl j => exact congr_fun heq (Sum.inr j)
    | inr j => exact congr_fun heq (Sum.inl j)

/-- ECON Theorem 3.5.
Frisch-Waugh-Lovell (FWL) Theorem: for a full-rank partitioned design `X = fromCols X₁ X₂`,
regressing the residualized outcome `ẽ₁ = annih X₁ *ᵥ Y` on the residualized regressors
`X̃₂ = annih X₁ * X₂` is well-posed (`(X̃₂ᵀ * X̃₂).PosDef`) and yields both the exact second-block
OLS slope `olsCoef X̃₂ ẽ₁ = (olsCoef X Y) ∘ Sum.inr` and the exact full-regression OLS residuals
`ẽ₁ - X̃₂ *ᵥ olsCoef X̃₂ ẽ₁ = Y - X *ᵥ olsCoef X Y`. -/
theorem theorem_3_5 {ι κ₁ κ₂ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    {X₁ : Matrix ι κ₁ ℝ} {X₂ : Matrix ι κ₂ ℝ}
    (hX : ((Matrix.fromCols X₁ X₂)ᵀ * Matrix.fromCols X₁ X₂).PosDef) (Y : ι → ℝ) :
    let X := Matrix.fromCols X₁ X₂
    let Xtilde₂ := annih X₁ * X₂
    let etilde₁ := annih X₁ *ᵥ Y
    (Xtilde₂ᵀ * Xtilde₂).PosDef ∧
      olsCoef Xtilde₂ etilde₁ = olsCoef X Y ∘ Sum.inr ∧
      etilde₁ - Xtilde₂ *ᵥ olsCoef Xtilde₂ etilde₁ = Y - X *ᵥ olsCoef X Y := by
  intro X Xtilde₂ etilde₁
  obtain ⟨hX1, hS2⟩ := (posDef_fromCols_iff X₁ X₂).mp hX
  have hgram : Xtilde₂ᵀ * Xtilde₂ = X₂ᵀ * annih X₁ * X₂ :=
    transpose_annih_mul_annih_mul hX1 X₂
  have hrhs : Xtilde₂ᵀ *ᵥ etilde₁ = (X₂ᵀ * annih X₁) *ᵥ Y := by
    dsimp [Xtilde₂, etilde₁]
    rw [Matrix.transpose_mul, annih_transpose X₁, Matrix.mulVec_mulVec,
      Matrix.mul_assoc X₂ᵀ (annih X₁) (annih X₁), annih_idempotent hX1]
  have hcoef : olsCoef Xtilde₂ etilde₁ = olsCoef X Y ∘ Sum.inr := by
    rw [olsCoef, hgram, hrhs, ((theorem_3_4 hX Y).2).2]
  refine ⟨hgram ▸ hS2, hcoef, ?_⟩
  rw [hcoef]
  let β := olsCoef X Y
  let β₁ : κ₁ → ℝ := β ∘ Sum.inl
  let β₂ : κ₂ → ℝ := β ∘ Sum.inr
  have hfit_split : X *ᵥ β = X₁ *ᵥ β₁ + X₂ *ᵥ β₂ := by
    conv_lhs => rw [← Sum.elim_comp_inl_inr β, Matrix.fromCols_mulVec_sumElim]
  have horth : Xᵀ *ᵥ (Y - X *ᵥ β) = 0 := theorem_3_2 hX Y
  have horth1 : X₁ᵀ *ᵥ (Y - X *ᵥ β) = 0 := funext fun j => by
    simpa only [X, Matrix.mulVec, Matrix.transpose_apply, Matrix.fromCols_apply_inl,
      Pi.zero_apply] using congr_fun horth (Sum.inl j)
  have hβ₁_from_2 : (X₁ᵀ * X₁) *ᵥ β₁ = X₁ᵀ *ᵥ (Y - X₂ *ᵥ β₂) := by
    have heq : Y - X₂ *ᵥ β₂ - X₁ *ᵥ β₁ = Y - X *ᵥ β := by
      rw [hfit_split, sub_add_eq_sub_sub, sub_right_comm]
    have h1 : X₁ᵀ *ᵥ (Y - X₂ *ᵥ β₂ - X₁ *ᵥ β₁) = 0 := by rw [heq]; exact horth1
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, sub_eq_zero] at h1; exact h1.symm
  have hudet1 : IsUnit (X₁ᵀ * X₁).det := (Matrix.isUnit_iff_isUnit_det _).mp hX1.isUnit
  have hβ₁_eq : β₁ = (X₁ᵀ * X₁)⁻¹ *ᵥ (X₁ᵀ *ᵥ (Y - X₂ *ᵥ β₂)) := by
    rw [← hβ₁_from_2, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hudet1, Matrix.one_mulVec]
  calc
    etilde₁ - Xtilde₂ *ᵥ β₂ = annih X₁ *ᵥ (Y - X₂ *ᵥ β₂) := by
      dsimp [etilde₁, Xtilde₂]; rw [Matrix.mulVec_sub, ← Matrix.mulVec_mulVec]
    _ = (Y - X₂ *ᵥ β₂) - hat X₁ *ᵥ (Y - X₂ *ᵥ β₂) := by rw [annih, Matrix.sub_mulVec, Matrix.one_mulVec]
    _ = (Y - X₂ *ᵥ β₂) - X₁ *ᵥ β₁ := by rw [hβ₁_eq, hat_mulVec, olsFitted, olsCoef]
    _ = Y - X *ᵥ β := by rw [hfit_split, sub_add_eq_sub_sub, sub_right_comm]

/-! ### Least Squares with Demeaned Regressors (Section 3.9) -/

/-- ECON Result (3.9 least squares with demeaned regressors).
For an augmented design `Xa = fromCols (replicateCol (Fin 1) 1) X` on a nonempty sample `ι` with
regressor mean `X̄ = (card ι)⁻¹ • ∑ i, X i` and centered cross-product
`Sc = ∑ i, vecMulVec (X i - X̄) (X i - X̄)`:
(1) `Sc.PosDef ↔ (Xaᵀ * Xa).PosDef`, and
(2) under `Sc.PosDef`, the slope block `olsCoef Xa Y ∘ Sum.inr` equals both demeaned formulas in
(3.18): `Sc⁻¹ *ᵥ ∑ i, (Y i - sampleMean Y) • (X i - X̄)` and
`(∑ i, vecMulVec (X i) (X i - X̄))⁻¹ *ᵥ ∑ i, (Y i - sampleMean Y) • X i`. -/
theorem result_3_9_least_squares_demeaned_regressors {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ] [DecidableEq κ]
    (X : Matrix ι κ ℝ) (Y : ι → ℝ) :
    let Xa := Matrix.fromCols (Matrix.replicateCol (Fin 1) (1 : ι → ℝ)) X
    let Xbar : κ → ℝ := (Fintype.card ι : ℝ)⁻¹ • ∑ i, X i
    let Sc : Matrix κ κ ℝ := ∑ i, Matrix.vecMulVec (X i - Xbar) (X i - Xbar)
    (Sc.PosDef ↔ (Xaᵀ * Xa).PosDef) ∧
      (Sc.PosDef →
        olsCoef Xa Y ∘ Sum.inr = Sc⁻¹ *ᵥ (∑ i, (Y i - sampleMean Y) • (X i - Xbar)) ∧
        olsCoef Xa Y ∘ Sum.inr =
          (∑ i, Matrix.vecMulVec (X i) (X i - Xbar))⁻¹ *ᵥ (∑ i, (Y i - sampleMean Y) • X i)) := by
  intro Xa Xbar Sc
  let X₁ : Matrix ι (Fin 1) ℝ := Matrix.replicateCol (Fin 1) (1 : ι → ℝ)
  have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hn_ne : (Fintype.card ι : ℝ) ≠ 0 := hn_pos.ne'
  have hX₁_pd : (X₁ᵀ * X₁).PosDef := by
    rw [posDef_transpose_mul_self_iff]
    intro u v huv
    have h0 := congr_fun huv (Classical.arbitrary ι)
    simp only [X₁, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.replicateCol_apply,
      Pi.one_apply, one_mul] at h0
    ext a; fin_cases a; exact h0
  have hXtX₁ : X₁ᵀ * X₁ = (Fintype.card ι : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext a b; fin_cases a; fin_cases b; simp [X₁, Matrix.mul_apply]
  have hXtX₁_inv : (X₁ᵀ * X₁)⁻¹ = (Fintype.card ι : ℝ)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
    Matrix.inv_eq_right_inv
      (by rw [hXtX₁, smul_mul_smul_comm, mul_inv_cancel₀ hn_ne, one_mul, one_smul])
  have hM₁_vec : ∀ z : ι → ℝ, annih X₁ *ᵥ z = fun i => z i - sampleMean z := by
    intro z
    have hcoef : olsCoef X₁ z 0 = sampleMean z := by
      have hXtZ : (X₁ᵀ *ᵥ z) 0 = ∑ j, z j := by simp [X₁, Matrix.mulVec, dotProduct]
      rw [olsCoef, hXtX₁_inv, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
        smul_eq_mul, hXtZ, sampleMean]
    ext i; rw [annih_mulVec, olsResid, Pi.sub_apply]; congr 1
    simp [olsFitted, X₁, Matrix.mulVec, dotProduct, hcoef]
  have hXbar_apply : ∀ j : κ, Xbar j = sampleMean (fun m => X m j) := by
    intro j
    have hsum : (∑ i : ι, (fun k : κ => X i k)) j = ∑ i : ι, X i j :=
      Finset.sum_apply j Finset.univ (fun i : ι => fun k : κ => X i k)
    dsimp [Xbar, sampleMean]; rw [← hsum]
  have hM₁_X_row : ∀ i : ι, (annih X₁ * X) i = X i - Xbar := by
    intro i; funext j
    have hcol := congr_fun (hM₁_vec (fun m => X m j)) i
    have hmul : (annih X₁ * X) i j = (annih X₁ *ᵥ fun m => X m j) i := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [hmul, hcol, ← hXbar_apply j]; rfl
  have hgram_Sc : Xᵀ * annih X₁ * X = Sc := by
    calc
      Xᵀ * annih X₁ * X = (annih X₁ * X)ᵀ * (annih X₁ * X) :=
        (transpose_annih_mul_annih_mul hX₁_pd X).symm
      _ = ∑ i, Matrix.vecMulVec ((annih X₁ * X) i) ((annih X₁ * X) i) :=
        transpose_mul_self_eq_sum_vecMulVec (annih X₁ * X)
      _ = Sc := by simp_rw [hM₁_X_row]; rfl
  have hgram_half : Xᵀ * annih X₁ * X = ∑ i, Matrix.vecMulVec (X i) (X i - Xbar) := by
    ext j l; rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.sum_apply]
    refine sum_congr rfl fun i _ => ?_
    simp [Matrix.vecMulVec_apply, congr_fun (hM₁_X_row i) l]
  have hrhs_Sc : (Xᵀ * annih X₁) *ᵥ Y = ∑ i, (Y i - sampleMean Y) • (X i - Xbar) := by
    calc
      (Xᵀ * annih X₁) *ᵥ Y = (annih X₁ * X)ᵀ *ᵥ (annih X₁ *ᵥ Y) := by
        rw [Matrix.transpose_mul, annih_transpose X₁, Matrix.mulVec_mulVec,
          Matrix.mul_assoc Xᵀ (annih X₁) (annih X₁), annih_idempotent hX₁_pd]
      _ = ∑ i, (annih X₁ *ᵥ Y) i • (annih X₁ * X) i :=
        transpose_mulVec_eq_sum_smul (annih X₁ * X) (annih X₁ *ᵥ Y)
      _ = ∑ i, (Y i - sampleMean Y) • (X i - Xbar) :=
        sum_congr rfl fun i _ => by rw [hM₁_vec Y, hM₁_X_row i]
  have hrhs_half : (Xᵀ * annih X₁) *ᵥ Y = ∑ i, (Y i - sampleMean Y) • X i := by
    calc
      (Xᵀ * annih X₁) *ᵥ Y = Xᵀ *ᵥ (annih X₁ *ᵥ Y) := by rw [← Matrix.mulVec_mulVec]
      _ = ∑ i, (annih X₁ *ᵥ Y) i • X i := transpose_mulVec_eq_sum_smul X (annih X₁ *ᵥ Y)
      _ = ∑ i, (Y i - sampleMean Y) • X i := sum_congr rfl fun i _ => by rw [hM₁_vec Y]
  have hpd_iff : Sc.PosDef ↔ (Xaᵀ * Xa).PosDef := by
    change Sc.PosDef ↔ ((Matrix.fromCols X₁ X)ᵀ * Matrix.fromCols X₁ X).PosDef
    rw [posDef_fromCols_iff X₁ X, hgram_Sc]
    exact ⟨fun h => ⟨hX₁_pd, h⟩, fun h => h.2⟩
  refine ⟨hpd_iff, fun hSc => ?_⟩
  have hblock := ((theorem_3_4 (hpd_iff.mp hSc) Y).2).2
  exact ⟨by rw [hblock, hgram_Sc, hrhs_Sc], by rw [hblock, hgram_half, hrhs_half]⟩

/-! ### Feasible vs. Infeasible Error Variance (Section 3.13) -/

/-- ECON Result (3.13 feasible and infeasible error variance comparison).
Under `(Xᵀ * X).PosDef` and `Y = X *ᵥ β + e`, the difference between the infeasible error second
moment `σ̃² = (card ι)⁻¹ * (e ⬝ᵥ e)` and the feasible residual variance
`σ̂² = (card ι)⁻¹ * (olsResid X Y ⬝ᵥ olsResid X Y)` equals `(card ι)⁻¹ * (e ⬝ᵥ (hat X *ᵥ e))`, with
`0 ≤ e ⬝ᵥ (hat X *ᵥ e)` (hence `σ̂² ≤ σ̃²`). -/
theorem result_3_13_feasible_infeasible_error_variance {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {X : Matrix ι κ ℝ} (hX : (Xᵀ * X).PosDef) {Y : ι → ℝ} (β : κ → ℝ) (e : ι → ℝ)
    (hY : Y = X *ᵥ β + e) :
    (Fintype.card ι : ℝ)⁻¹ * (e ⬝ᵥ e) -
        (Fintype.card ι : ℝ)⁻¹ * (olsResid X Y ⬝ᵥ olsResid X Y) =
      (Fintype.card ι : ℝ)⁻¹ * (e ⬝ᵥ (hat X *ᵥ e)) ∧
      0 ≤ e ⬝ᵥ (hat X *ᵥ e) := by
  have hehat : olsResid X Y = annih X *ᵥ e :=
    ((result_3_12_residuals_transformed_errors hX Y).2 β e hY).2
  have hehat_sq : olsResid X Y ⬝ᵥ olsResid X Y = e ⬝ᵥ (annih X *ᵥ e) := by
    rw [hehat, mulVec_dotProduct_eq, annih_transpose, Matrix.mulVec_mulVec, annih_idempotent hX]
  have hdiff : e ⬝ᵥ e - olsResid X Y ⬝ᵥ olsResid X Y = e ⬝ᵥ (hat X *ᵥ e) := by
    rw [hehat_sq, annih, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, sub_sub_cancel]
  have hnn : 0 ≤ e ⬝ᵥ (hat X *ᵥ e) := by
    simpa only [star_trivial] using (hat_posSemidef hX).dotProduct_mulVec_nonneg e
  exact ⟨by rw [← mul_sub, hdiff], hnn⟩

/-- ECON Result (3.13 feasible and infeasible error variance comparison).
Unscaled identity and equality case: under `(Xᵀ * X).PosDef` and
`Y = X *ᵥ β + e`, `e ⬝ (P e) = ‖P e‖²`, `ê ⬝ ê = e ⬝ e - ‖P e‖²`, and
`ê ⬝ ê = e ⬝ e ↔ Xᵀ *ᵥ e = 0 ↔ olsCoef X Y = β`. -/
theorem result_3_13_feasible_infeasible_error_variance_eq_iff {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {X : Matrix ι κ ℝ} (hX : (Xᵀ * X).PosDef) {Y : ι → ℝ} (β : κ → ℝ) (e : ι → ℝ)
    (hY : Y = X *ᵥ β + e) :
    e ⬝ᵥ (hat X *ᵥ e) = (hat X *ᵥ e) ⬝ᵥ (hat X *ᵥ e) ∧
      olsResid X Y ⬝ᵥ olsResid X Y = e ⬝ᵥ e - (hat X *ᵥ e) ⬝ᵥ (hat X *ᵥ e) ∧
      (olsResid X Y ⬝ᵥ olsResid X Y = e ⬝ᵥ e ↔ Xᵀ *ᵥ e = 0) ∧
      (olsResid X Y ⬝ᵥ olsResid X Y = e ⬝ᵥ e ↔ olsCoef X Y = β) := by
  obtain ⟨_, hPX, hcoef⟩ := result_3_12_residuals_transformed_errors_eq_iff hX β e hY
  have hres : olsResid X Y = e - hat X *ᵥ e := by
    rw [((result_3_12_residuals_transformed_errors hX Y).2 β e hY).2, annih, Matrix.sub_mulVec,
      Matrix.one_mulVec]
  have hPP : hat X * hat X = hat X := hat_idempotent hX
  have hsym : e ⬝ᵥ (hat X *ᵥ e) = (hat X *ᵥ e) ⬝ᵥ (hat X *ᵥ e) := by
    calc e ⬝ᵥ (hat X *ᵥ e) = e ⬝ᵥ ((hat X)ᵀ *ᵥ (hat X *ᵥ e)) := by
          rw [hat_transpose, Matrix.mulVec_mulVec, hPP]
      _ = (hat X *ᵥ e) ⬝ᵥ (hat X *ᵥ e) := by
          rw [Matrix.dotProduct_mulVec e (hat X)ᵀ (hat X *ᵥ e), Matrix.vecMul_transpose (hat X) e]
  have hss : olsResid X Y ⬝ᵥ olsResid X Y = e ⬝ᵥ e - (hat X *ᵥ e) ⬝ᵥ (hat X *ᵥ e) := by
    rw [hres, sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm (hat X *ᵥ e) e,
      ← hsym]
    ring
  have hz : olsResid X Y ⬝ᵥ olsResid X Y = e ⬝ᵥ e ↔ hat X *ᵥ e = 0 := by
    rw [hss, sub_eq_self, dotProduct_self_eq_zero]
  exact ⟨hsym, hss, hz.trans hPX, hz.trans (hPX.trans hcoef.symm)⟩

/-! ### Analysis of Variance and Nested R-Squared (Section 3.14) -/

/-- ECON Result (3.14 analysis of variance).
Uncentered Pythagorean identity `∑ Y_i² = ∑ Ŷ_i² + ∑ ê_i²` (holds under `(Xᵀ * X).PosDef` without
requiring an intercept). -/
theorem ols_anova_uncentered {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {X : Matrix ι κ ℝ} (hX : (Xᵀ * X).PosDef) (Y : ι → ℝ) :
    ∑ i, Y i ^ 2 = ∑ i, olsFitted X Y i ^ 2 + ∑ i, olsResid X Y i ^ 2 := by
  have horth : olsFitted X Y ⬝ᵥ olsResid X Y = 0 := by
    rw [olsFitted, mulVec_dotProduct_eq, olsResid, olsFitted, theorem_3_2 hX Y, dotProduct_zero]
  have hpt : ∀ i : ι, Y i ^ 2 =
      olsFitted X Y i ^ 2 + olsResid X Y i ^ 2 + 2 * (olsFitted X Y i * olsResid X Y i) := by
    intro i
    have hsplit : Y i = olsFitted X Y i + olsResid X Y i := by simp [olsResid]
    rw [hsplit]; ring
  have hcross : ∑ i, olsFitted X Y i * olsResid X Y i = 0 := horth
  simp_rw [hpt, sum_add_distrib, ← mul_sum, hcross, mul_zero, add_zero]

/-- ECON Result (3.14 analysis of variance).
Centered analysis-of-variance (ANOVA) decomposition: when `(Xᵀ * X).PosDef` and `1` lies in the
column space of `X` (`∃ c, X *ᵥ c = 1`), `∑ (Y_i - Ȳ)² = ∑ (Ŷ_i - Ȳ)² + ∑ ê_i²`. -/
theorem result_3_14_analysis_variance {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {X : Matrix ι κ ℝ} (hX : (Xᵀ * X).PosDef) (hc : ∃ c : κ → ℝ, X *ᵥ c = 1) (Y : ι → ℝ) :
    ∑ i, (Y i - sampleMean Y) ^ 2 =
      ∑ i, (olsFitted X Y i - sampleMean Y) ^ 2 + ∑ i, olsResid X Y i ^ 2 := by
  have horth_fit : ∑ i, olsFitted X Y i * olsResid X Y i = 0 := by
    change olsFitted X Y ⬝ᵥ olsResid X Y = 0
    rw [olsFitted, mulVec_dotProduct_eq, olsResid, olsFitted, theorem_3_2 hX Y, dotProduct_zero]
  have hsum_ehat : ∑ i, olsResid X Y i = 0 :=
    ((result_3_8_residual_orthogonality_zero_mean X Y (olsCoef X Y)
      (normal_eq_olsCoef hX Y)).2 hc).1
  have hcross : ∑ i, (olsFitted X Y i - sampleMean Y) * olsResid X Y i = 0 := by
    have hpt : ∀ i, (olsFitted X Y i - sampleMean Y) * olsResid X Y i =
        olsFitted X Y i * olsResid X Y i - sampleMean Y * olsResid X Y i := fun _ => by ring
    simp_rw [hpt, sum_sub_distrib, ← mul_sum, horth_fit, hsum_ehat, mul_zero, sub_zero]
  have hpt2 : ∀ i, (Y i - sampleMean Y) ^ 2 =
      (olsFitted X Y i - sampleMean Y) ^ 2 + olsResid X Y i ^ 2 +
        2 * ((olsFitted X Y i - sampleMean Y) * olsResid X Y i) := by
    intro i
    have hsplit : Y i - sampleMean Y = (olsFitted X Y i - sampleMean Y) + olsResid X Y i := by
      simp [olsResid]
    rw [hsplit]; ring
  simp_rw [hpt2, sum_add_distrib, ← mul_sum, hcross, mul_zero, add_zero]

/-- ECON Definition (3.14 coefficient of determination).
Equivalence of the explained-variance and residual-variance expressions for `R²`, and `[0, 1]`
bounds under `(Xᵀ * X).PosDef`, `∃ c, X *ᵥ c = 1`, and `0 < olsSST Y`. -/
theorem olsRSquared_eq_ess_div_sst_and_bounds {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    {X : Matrix ι κ ℝ} (hX : (Xᵀ * X).PosDef) (hc : ∃ c : κ → ℝ, X *ᵥ c = 1)
    {Y : ι → ℝ} (hSST : 0 < olsSST Y) :
    olsRSquared X Y = olsESS X Y / olsSST Y ∧
      0 ≤ olsRSquared X Y ∧ olsRSquared X Y ≤ 1 := by
  have hanova : olsSST Y = olsESS X Y + olsSSE X Y (olsCoef X Y) :=
    result_3_14_analysis_variance hX hc Y
  have hess_nn : 0 ≤ olsESS X Y := sum_nonneg fun _ _ => sq_nonneg _
  have hsse_nn : 0 ≤ olsSSE X Y (olsCoef X Y) := sum_nonneg fun _ _ => sq_nonneg _
  have heq : olsRSquared X Y = olsESS X Y / olsSST Y := by
    change 1 - olsSSE X Y (olsCoef X Y) / olsSST Y = olsESS X Y / olsSST Y
    field_simp [hSST.ne']; linarith
  refine ⟨heq, by rw [heq]; exact div_nonneg hess_nn hSST.le, ?_⟩
  change 1 - olsSSE X Y (olsCoef X Y) / olsSST Y ≤ 1
  linarith [div_nonneg hsse_nn hSST.le]

/-- ECON Result (3.14 R-squared in nested regressions).
Adding regressors cannot increase the minimized sum of squared errors: for `X = fromCols X₁ X₂`
with `(Xᵀ * X).PosDef`, `olsSSE X Y (olsCoef X Y) ≤ olsSSE X₁ Y (olsCoef X₁ Y)`. -/
theorem olsSSE_fromCols_le {ι κ₁ κ₂ : Type*}
    [Fintype ι] [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    {X₁ : Matrix ι κ₁ ℝ} {X₂ : Matrix ι κ₂ ℝ}
    (hX : ((Matrix.fromCols X₁ X₂)ᵀ * Matrix.fromCols X₁ X₂).PosDef) (Y : ι → ℝ) :
    olsSSE (Matrix.fromCols X₁ X₂) Y (olsCoef (Matrix.fromCols X₁ X₂) Y) ≤
      olsSSE X₁ Y (olsCoef X₁ Y) := by
  have hmin := isMinOn_olsSSE_olsCoef hX Y (Set.mem_univ (Sum.elim (olsCoef X₁ Y) 0))
  exact hmin.trans_eq (by simp [olsSSE])

/-- ECON Result (3.14 R-squared in nested regressions).
Monotonicity of centered `R²` in nested regressions: for `X = fromCols X₁ X₂` with `(Xᵀ * X).PosDef`,
`∃ c, X₁ *ᵥ c = 1`, and `0 < olsSST Y`, `olsRSquared X₁ Y ≤ olsRSquared X Y` (with both lying in
`[0, 1]`). -/
theorem result_3_14_r_squared_nested_regressions {ι κ₁ κ₂ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    {X₁ : Matrix ι κ₁ ℝ} {X₂ : Matrix ι κ₂ ℝ}
    (hX : ((Matrix.fromCols X₁ X₂)ᵀ * Matrix.fromCols X₁ X₂).PosDef)
    (hc : ∃ c : κ₁ → ℝ, X₁ *ᵥ c = 1) {Y : ι → ℝ} (hSST : 0 < olsSST Y) :
    olsRSquared X₁ Y ≤ olsRSquared (Matrix.fromCols X₁ X₂) Y ∧
      0 ≤ olsRSquared X₁ Y ∧ olsRSquared (Matrix.fromCols X₁ X₂) Y ≤ 1 := by
  have hX₁ : (X₁ᵀ * X₁).PosDef := ((posDef_fromCols_iff X₁ X₂).mp hX).1
  obtain ⟨c₁, hc₁⟩ := hc
  have hc_full : ∃ c : κ₁ ⊕ κ₂ → ℝ, Matrix.fromCols X₁ X₂ *ᵥ c = 1 :=
    ⟨Sum.elim c₁ 0, by simp [hc₁]⟩
  have hdiv : olsSSE (Matrix.fromCols X₁ X₂) Y (olsCoef (Matrix.fromCols X₁ X₂) Y) / olsSST Y ≤
      olsSSE X₁ Y (olsCoef X₁ Y) / olsSST Y :=
    div_le_div_of_nonneg_right (olsSSE_fromCols_le hX Y) hSST.le
  exact ⟨sub_le_sub_left hdiv 1,
    (olsRSquared_eq_ess_div_sst_and_bounds hX₁ ⟨c₁, hc₁⟩ hSST).2.1,
    (olsRSquared_eq_ess_div_sst_and_bounds hX hc_full hSST).2.2⟩

/-- ECON Result (3.14 R-squared in nested regressions).
Exact decomposition and equality case: for `X = fromCols X₁ X₂` of full
rank, with `X̃₂ = annih X₁ * X₂` and `β̂₂ = olsCoef X Y ∘ Sum.inr`,
`SSE₁ = SSE + ‖X̃₂ β̂₂‖²`, `SSE₁ = SSE ↔ β̂₂ = 0`, and, when `0 < olsSST Y`,
`olsRSquared X₁ Y = olsRSquared X Y ↔ β̂₂ = 0`. -/
theorem result_3_14_r_squared_nested_regressions_eq_iff {ι κ₁ κ₂ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    {X₁ : Matrix ι κ₁ ℝ} {X₂ : Matrix ι κ₂ ℝ}
    (hX : ((Matrix.fromCols X₁ X₂)ᵀ * Matrix.fromCols X₁ X₂).PosDef) (Y : ι → ℝ) :
    olsSSE X₁ Y (olsCoef X₁ Y) =
        olsSSE (Matrix.fromCols X₁ X₂) Y (olsCoef (Matrix.fromCols X₁ X₂) Y) +
          ((annih X₁ * X₂) *ᵥ (olsCoef (Matrix.fromCols X₁ X₂) Y ∘ Sum.inr)) ⬝ᵥ
            ((annih X₁ * X₂) *ᵥ (olsCoef (Matrix.fromCols X₁ X₂) Y ∘ Sum.inr)) ∧
      (olsSSE X₁ Y (olsCoef X₁ Y) =
          olsSSE (Matrix.fromCols X₁ X₂) Y (olsCoef (Matrix.fromCols X₁ X₂) Y) ↔
        olsCoef (Matrix.fromCols X₁ X₂) Y ∘ Sum.inr = 0) ∧
      (0 < olsSST Y →
        (olsRSquared X₁ Y = olsRSquared (Matrix.fromCols X₁ X₂) Y ↔
          olsCoef (Matrix.fromCols X₁ X₂) Y ∘ Sum.inr = 0)) := by
  obtain ⟨hPD2, hcoef, hres⟩ := theorem_3_5 hX Y
  have alg : ∀ eh z : ι → ℝ, z ⬝ᵥ eh = 0 → (eh + z) ⬝ᵥ (eh + z) = eh ⬝ᵥ eh + z ⬝ᵥ z := by
    intro eh z h
    rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm eh z, h]; ring
  have hS1 : olsSSE X₁ Y (olsCoef X₁ Y) = (annih X₁ *ᵥ Y) ⬝ᵥ (annih X₁ *ᵥ Y) := by
    rw [olsSSE_eq_dotProduct, annih_mulVec]; rfl
  have hS : olsSSE (Matrix.fromCols X₁ X₂) Y (olsCoef (Matrix.fromCols X₁ X₂) Y) =
      (Y - Matrix.fromCols X₁ X₂ *ᵥ olsCoef (Matrix.fromCols X₁ X₂) Y) ⬝ᵥ
        (Y - Matrix.fromCols X₁ X₂ *ᵥ olsCoef (Matrix.fromCols X₁ X₂) Y) :=
    olsSSE_eq_dotProduct _ _ _
  have horth : (annih X₁ * X₂)ᵀ *ᵥ
      (Y - Matrix.fromCols X₁ X₂ *ᵥ olsCoef (Matrix.fromCols X₁ X₂) Y) = 0 := by
    have h := theorem_3_2 hPD2 (annih X₁ *ᵥ Y)
    rw [hres] at h
    exact h
  rw [hcoef] at hres
  have hsplit : annih X₁ *ᵥ Y =
      (Y - Matrix.fromCols X₁ X₂ *ᵥ olsCoef (Matrix.fromCols X₁ X₂) Y) +
        (annih X₁ * X₂) *ᵥ (olsCoef (Matrix.fromCols X₁ X₂) Y ∘ Sum.inr) :=
    sub_eq_iff_eq_add.mp hres
  have hz : ((annih X₁ * X₂) *ᵥ (olsCoef (Matrix.fromCols X₁ X₂) Y ∘ Sum.inr)) ⬝ᵥ
      (Y - Matrix.fromCols X₁ X₂ *ᵥ olsCoef (Matrix.fromCols X₁ X₂) Y) = 0 := by
    rw [← Matrix.vecMul_transpose (annih X₁ * X₂) (olsCoef (Matrix.fromCols X₁ X₂) Y ∘ Sum.inr),
      ← Matrix.dotProduct_mulVec, horth, dotProduct_zero]
  have hdecomp : olsSSE X₁ Y (olsCoef X₁ Y) =
      olsSSE (Matrix.fromCols X₁ X₂) Y (olsCoef (Matrix.fromCols X₁ X₂) Y) +
        ((annih X₁ * X₂) *ᵥ (olsCoef (Matrix.fromCols X₁ X₂) Y ∘ Sum.inr)) ⬝ᵥ
          ((annih X₁ * X₂) *ᵥ (olsCoef (Matrix.fromCols X₁ X₂) Y ∘ Sum.inr)) := by
    rw [hS1, hsplit, hS]; exact alg _ _ hz
  have hinj : Function.Injective (annih X₁ * X₂).mulVec :=
    (posDef_transpose_mul_self_iff _).mp hPD2
  have hEq : olsSSE X₁ Y (olsCoef X₁ Y) =
      olsSSE (Matrix.fromCols X₁ X₂) Y (olsCoef (Matrix.fromCols X₁ X₂) Y) ↔
        olsCoef (Matrix.fromCols X₁ X₂) Y ∘ Sum.inr = 0 := by
    rw [hdecomp, add_eq_left, dotProduct_self_eq_zero]
    constructor
    · intro h; exact hinj (by rw [h, Matrix.mulVec_zero])
    · intro h; rw [h, Matrix.mulVec_zero]
  refine ⟨hdecomp, hEq, fun hSST => ?_⟩
  rw [← hEq]
  have hne : (∑ i, (Y i - (Fintype.card ι : ℝ)⁻¹ * ∑ j, Y j) ^ 2) ≠ 0 := hSST.ne'
  constructor
  · intro h
    unfold olsRSquared at h
    exact (div_left_inj' hne).mp (sub_right_injective h)
  · intro h
    unfold olsRSquared; rw [h]

/-! ### Theorem 3.6, Leverage Bounds and Sum (Section 3.19) -/

/-- ECON Definition (3.19 leverage value).
Quadratic-form expression (3.40) for leverage: `lev X i = X i ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ X i)`. -/
theorem lev_eq_quadForm {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (X : Matrix ι κ ℝ) (i : ι) : lev X i = X i ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ X i) := by
  simp only [lev, hat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct]
  calc
    ∑ a : κ, (∑ b : κ, X i b * (Xᵀ * X)⁻¹ b a) * X i a
      = ∑ b : κ, ∑ a : κ, X i b * ((Xᵀ * X)⁻¹ b a * X i a) := by
        rw [sum_comm]; refine sum_congr rfl fun b _ => ?_
        rw [sum_mul]; exact sum_congr rfl fun a _ => mul_assoc _ _ _
    _ = ∑ b : κ, X i b * ∑ a : κ, (Xᵀ * X)⁻¹ b a * X i a :=
        sum_congr rfl fun b _ => (mul_sum _ _ _).symm

/-- ECON Theorem 3.6.
Under `(Xᵀ * X).PosDef`, `lev X i = ∑ j, (hat X i j) ^ 2`. -/
theorem lev_eq_sum_sq {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {X : Matrix ι κ ℝ} (hX : (Xᵀ * X).PosDef) (i : ι) : lev X i = ∑ j, (hat X i j) ^ 2 := by
  have hidem : hat X * hat X = hat X := hat_idempotent hX
  have hsymm : (hat X)ᵀ = hat X := hat_transpose X
  calc
    lev X i = (hat X * hat X) i i := by rw [hidem]; rfl
    _ = ∑ j, hat X i j * hat X j i := by simp [Matrix.mul_apply]
    _ = ∑ j, (hat X i j) ^ 2 := sum_congr rfl fun j _ => by
      have hji : hat X j i = hat X i j := by
        simpa [Matrix.transpose_apply] using congr_fun (congr_fun hsymm i) j
      rw [hji, sq]

/-- ECON Theorem 3.6.
Properties of leverage values `lev X i` under `(Xᵀ * X).PosDef`:
(1) `0 ≤ lev X i ∧ lev X i ≤ 1` for every `i`,
(2) if `1` lies in the column space of `X` (`∃ c, X *ᵥ c = 1`), then `1 / card ι ≤ lev X i`, and
(3) `∑ i, lev X i = card κ`. -/
theorem theorem_3_6 {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {X : Matrix ι κ ℝ} (hX : (Xᵀ * X).PosDef) :
    (∀ i : ι, 0 ≤ lev X i ∧ lev X i ≤ 1) ∧
      ((∃ c : κ → ℝ, X *ᵥ c = 1) → ∀ i : ι, 1 / (Fintype.card ι : ℝ) ≤ lev X i) ∧
      (∑ i : ι, lev X i = (Fintype.card κ : ℝ)) := by
  refine ⟨fun i => ?_, fun hc i => ?_, hat_trace hX⟩
  · have hsum := lev_eq_sum_sq hX i
    have hnn : 0 ≤ lev X i := by rw [hsum]; exact sum_nonneg fun _ _ => sq_nonneg _
    have hsq_le : (lev X i) ^ 2 ≤ lev X i := by
      calc
        (lev X i) ^ 2 = (hat X i i) ^ 2 := rfl
        _ ≤ ∑ j, (hat X i j) ^ 2 := single_le_sum (fun j _ => sq_nonneg (hat X i j)) (mem_univ i)
        _ = lev X i := hsum.symm
    exact ⟨hnn, by nlinarith⟩
  · rcases hc with ⟨c, hc⟩
    have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i⟩)
    have hP1 : hat X *ᵥ (1 : ι → ℝ) = 1 := by
      rw [← hc, Matrix.mulVec_mulVec, hat_mul_self_design hX]
    have hrow_sum : ∑ j : ι, hat X i j * 1 = 1 := by
      simpa [Matrix.mulVec, dotProduct] using congr_fun hP1 i
    have hcs :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j : ι => hat X i j) (fun _ : ι => (1 : ℝ))
    rw [hrow_sum, ← lev_eq_sum_sq hX i] at hcs
    have hcs' : 1 ≤ lev X i * (Fintype.card ι : ℝ) := by simpa using hcs
    rwa [div_le_iff₀ hn_pos]

/-- ECON Theorem 3.6.
Boundary cases: under `(Xᵀ * X).PosDef`, `lev X i = 0 ↔ X i = 0`, and
`lev X i = 1 ↔ ∀ Y, olsResid X Y i = 0`: a leverage-one observation is fitted exactly for every
outcome vector. -/
theorem theorem_3_6_boundary {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {X : Matrix ι κ ℝ} (hX : (Xᵀ * X).PosDef) (i : ι) :
    (lev X i = 0 ↔ X i = 0) ∧ (lev X i = 1 ↔ ∀ Y : ι → ℝ, olsResid X Y i = 0) := by
  constructor
  · rw [lev_eq_quadForm]
    constructor
    · intro h
      by_contra hne
      have hpos := hX.inv.dotProduct_mulVec_pos hne
      rw [star_trivial, h] at hpos
      exact lt_irrefl 0 hpos
    · intro h; simp [h]
  · have hfit : ∀ Y : ι → ℝ, olsFitted X Y i = ∑ j, hat X i j * Y j := by
      intro Y; rw [← hat_mulVec]; rfl
    constructor
    · intro h1 Y
      have hii : hat X i i = 1 := h1
      have hrest : ∑ j : {j // j ≠ i}, hat X i j.1 ^ 2 = 0 := by
        have hs := lev_eq_sum_sq hX i
        rw [Fintype.sum_eq_add_sum_subtype_ne _ i] at hs
        have hii' : hat X i i ^ 2 = 1 := by rw [hii]; norm_num
        have hs' : lev X i = hat X i i ^ 2 + ∑ j : {j // j ≠ i}, hat X i j.1 ^ 2 := hs
        linarith
      have hzero : ∀ j : {j // j ≠ i}, hat X i j.1 = 0 := by
        intro j
        have hj := (Finset.sum_eq_zero_iff_of_nonneg
          (fun j _ => sq_nonneg _)).mp hrest j (Finset.mem_univ _)
        exact (pow_eq_zero_iff two_ne_zero).mp hj
      have hfY : olsFitted X Y i = Y i := by
        rw [hfit, Fintype.sum_eq_add_sum_subtype_ne _ i]
        have hsum : ∑ j : {j // j ≠ i}, hat X i j.1 * Y j.1 = 0 :=
          Finset.sum_eq_zero fun j _ => by rw [hzero j, zero_mul]
        rw [hsum, add_zero, hii, one_mul]
      show Y i - olsFitted X Y i = 0
      rw [hfY, sub_self]
    · intro h
      have hr := h (Pi.single i 1)
      have hf : olsFitted X (Pi.single i 1) i = lev X i := by
        rw [hfit]; simp [lev, Pi.single_apply]
      have hr' : olsResid X (Pi.single i 1) i = 1 - lev X i := by
        show (Pi.single i (1 : ℝ) : ι → ℝ) i - olsFitted X (Pi.single i 1) i = 1 - lev X i
        rw [hf, Pi.single_eq_same]
      linarith

/-! ### Leave-One-Out Regression and Case Deletion (Sections 3.20-3.21) -/

/-- ECON Theorem 3.7.
Rank-one Sherman-Morrison inverse formula for the deleted-observation Gram matrix: under
`(Xᵀ * X).PosDef` and `lev X i < 1`,
`(Xᵀ * X - vecMulVec (X i) (X i))⁻¹ = (Xᵀ * X)⁻¹ + (1 - lev X i)⁻¹ • vecMulVec u u`
where `u = (Xᵀ * X)⁻¹ *ᵥ X i`. -/
theorem sherman_morrison_gram_sub {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {X : Matrix ι κ ℝ} (hX : (Xᵀ * X).PosDef) {i : ι} (hi : lev X i < 1) :
    let G := Xᵀ * X
    let u := G⁻¹ *ᵥ X i
    (G - Matrix.vecMulVec (X i) (X i))⁻¹ =
      G⁻¹ + (1 - lev X i)⁻¹ • Matrix.vecMulVec u u := by
  intro G u
  have hudet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det _).mp hX.isUnit
  have hG_inv_symm : (G⁻¹)ᵀ = G⁻¹ := by
    rw [Matrix.transpose_nonsing_inv]; simp [G, Matrix.transpose_mul]
  have hGu : G *ᵥ u = X i := by
    dsimp [u]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hudet, Matrix.one_mulVec]
  have hxu : X i ⬝ᵥ u = lev X i := (lev_eq_quadForm X i).symm
  have h1h : 1 - lev X i ≠ 0 := sub_ne_zero.mpr hi.ne'
  let B := G⁻¹ + (1 - lev X i)⁻¹ • Matrix.vecMulVec u u
  refine Matrix.inv_eq_right_inv ?_
  have hmulVec : ∀ v : κ → ℝ, (G - Matrix.vecMulVec (X i) (X i)) *ᵥ (B *ᵥ v) = v := by
    intro v
    have hBv : B *ᵥ v = G⁻¹ *ᵥ v + ((1 - lev X i)⁻¹ * (u ⬝ᵥ v)) • u := by
      dsimp [B]; rw [Matrix.add_mulVec, Matrix.smul_mulVec, vecMulVec_mulVec_real, smul_smul]
    have hxv : X i ⬝ᵥ (G⁻¹ *ᵥ v) = u ⬝ᵥ v := by
      rw [dotProduct_comm, mulVec_dotProduct_eq, hG_inv_symm, dotProduct_comm]
    have hxBv : X i ⬝ᵥ (B *ᵥ v) = (1 - lev X i)⁻¹ * (u ⬝ᵥ v) := by
      rw [hBv, dotProduct_add, hxv, dotProduct_smul, smul_eq_mul, hxu]; field_simp [h1h]; ring
    have hGBv : G *ᵥ (B *ᵥ v) = v + ((1 - lev X i)⁻¹ * (u ⬝ᵥ v)) • X i := by
      rw [hBv, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hudet,
        Matrix.one_mulVec, Matrix.mulVec_smul, hGu]
    rw [Matrix.sub_mulVec, hGBv, vecMulVec_mulVec_real, hxBv, add_sub_cancel_right]
  ext a b
  let e_b : κ → ℝ := Pi.single b 1
  have hcol := congr_fun (hmulVec e_b) a
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_single_one] at hcol
  change ((G - Matrix.vecMulVec (X i) (X i)) * B) a b = e_b a at hcol
  rw [hcol, Matrix.one_apply]; dsimp [e_b]; by_cases hab : a = b <;> simp [hab]

/-- ECON Theorem 3.7.
Leave-one-out coefficient and prediction-error formulas (3.43) and (3.44): under `(Xᵀ * X).PosDef`
and `lev X i < 1`,
`looCoef X Y i = olsCoef X Y - looError X Y i • ((Xᵀ * X)⁻¹ *ᵥ X i)` and
`looError X Y i = (1 - lev X i)⁻¹ * olsResid X Y i`. -/
theorem theorem_3_7 {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {X : Matrix ι κ ℝ} (hX : (Xᵀ * X).PosDef) {i : ι} (hi : lev X i < 1) (Y : ι → ℝ) :
    looCoef X Y i = olsCoef X Y - looError X Y i • ((Xᵀ * X)⁻¹ *ᵥ X i) ∧
      looError X Y i = (1 - lev X i)⁻¹ * olsResid X Y i := by
  let G := Xᵀ * X
  let u := G⁻¹ *ᵥ X i
  have hG_inv_symm : (G⁻¹)ᵀ = G⁻¹ := by
    rw [Matrix.transpose_nonsing_inv]; simp [G, Matrix.transpose_mul]
  have hxu : X i ⬝ᵥ u = lev X i := (lev_eq_quadForm X i).symm
  have h1h : 1 - lev X i ≠ 0 := sub_ne_zero.mpr hi.ne'
  have hSM : (G - Matrix.vecMulVec (X i) (X i))⁻¹ =
      G⁻¹ + (1 - lev X i)⁻¹ • Matrix.vecMulVec u u := sherman_morrison_gram_sub hX hi
  let v := Xᵀ *ᵥ Y - Y i • X i
  have hGv : G⁻¹ *ᵥ v = olsCoef X Y - Y i • u := by
    dsimp [v, u, G, olsCoef]; rw [Matrix.mulVec_sub, Matrix.mulVec_smul]
  have huv : u ⬝ᵥ v = X i ⬝ᵥ olsCoef X Y - Y i * lev X i := by
    have h1 : u ⬝ᵥ (Xᵀ *ᵥ Y) = X i ⬝ᵥ olsCoef X Y := by
      dsimp [u, olsCoef, G]; rw [mulVec_dotProduct_eq, hG_inv_symm]
    have h2 : u ⬝ᵥ (Y i • X i) = Y i * lev X i := by
      rw [dotProduct_smul, smul_eq_mul, dotProduct_comm, hxu]
    dsimp [v]; rw [dotProduct_sub, h1, h2]
  have hresid_i : olsResid X Y i = Y i - X i ⬝ᵥ olsCoef X Y := by
    simp [olsResid, olsFitted, Matrix.mulVec]
  have hloo_raw : looCoef X Y i = olsCoef X Y - ((1 - lev X i)⁻¹ * olsResid X Y i) • u := by
    change (G - Matrix.vecMulVec (X i) (X i))⁻¹ *ᵥ v = _
    rw [hSM, Matrix.add_mulVec, Matrix.smul_mulVec, vecMulVec_mulVec_real, hGv, huv, smul_smul,
      hresid_i]
    have hscalar : -Y i + (1 - lev X i)⁻¹ * (X i ⬝ᵥ olsCoef X Y - Y i * lev X i) =
        -((1 - lev X i)⁻¹ * (Y i - X i ⬝ᵥ olsCoef X Y)) := by field_simp [h1h]; ring
    ext j; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination u j * hscalar
  have herr : looError X Y i = (1 - lev X i)⁻¹ * olsResid X Y i := by
    rw [looError, hloo_raw, dotProduct_sub, dotProduct_smul, smul_eq_mul, hxu, ← sub_add,
      ← hresid_i]; field_simp [h1h]; ring
  exact ⟨by rwa [← herr] at hloo_raw, herr⟩

/-- ECON Theorem 3.7.
`looCoef` is the least squares coefficient of the deleted sample (3.42): with `Xd`, `Yd` the data
with row `i` removed, `Xᵀ * X - X_i X_iᵀ = Xdᵀ * Xd`, `Xᵀ *ᵥ Y - Y_i • X_i = Xdᵀ *ᵥ Yd`, and
`looCoef X Y i = olsCoef Xd Yd` (no hypotheses). -/
theorem theorem_3_7_looCoef_eq_olsCoef_deleted {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (X : Matrix ι κ ℝ) (Y : ι → ℝ) (i : ι) :
    let Xd : Matrix {j // j ≠ i} κ ℝ := fun j => X j.1
    let Yd : {j // j ≠ i} → ℝ := fun j => Y j.1
    Xᵀ * X - Matrix.vecMulVec (X i) (X i) = Xdᵀ * Xd ∧
      Xᵀ *ᵥ Y - Y i • X i = Xdᵀ *ᵥ Yd ∧
      looCoef X Y i = olsCoef Xd Yd := by
  intro Xd Yd
  have h1 : Xᵀ * X - Matrix.vecMulVec (X i) (X i) = Xdᵀ * Xd := by
    rw [transpose_mul_self_eq_sum_vecMulVec X, transpose_mul_self_eq_sum_vecMulVec Xd,
      Fintype.sum_eq_add_sum_subtype_ne _ i, add_sub_cancel_left]
  have h2 : Xᵀ *ᵥ Y - Y i • X i = Xdᵀ *ᵥ Yd := by
    rw [transpose_mulVec_eq_sum_smul X, transpose_mulVec_eq_sum_smul Xd,
      Fintype.sum_eq_add_sum_subtype_ne _ i, add_sub_cancel_left]
  exact ⟨h1, h2, by rw [looCoef, olsCoef, h1, h2]⟩

/-- ECON Theorem 3.7.
Regime equivalence: under `(Xᵀ * X).PosDef`, the deleted-sample Gram
matrix `Xᵀ * X - X_i X_iᵀ` is positive definite iff `lev X i < 1`. So the hypothesis
`lev X i < 1` of `theorem_3_7` is exactly the book's "deleted-sample cross-product invertible". -/
theorem theorem_3_7_posDef_deleted_iff {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {X : Matrix ι κ ℝ} (hX : (Xᵀ * X).PosDef) (i : ι) :
    (Xᵀ * X - Matrix.vecMulVec (X i) (X i)).PosDef ↔ lev X i < 1 := by
  have hudet : IsUnit (Xᵀ * X).det := (Matrix.isUnit_iff_isUnit_det _).mp hX.isUnit
  have hGu : (Xᵀ * X) *ᵥ ((Xᵀ * X)⁻¹ *ᵥ X i) = X i := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hudet, Matrix.one_mulVec]
  have hxu : X i ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ X i) = lev X i := (lev_eq_quadForm X i).symm
  have hvmv : ∀ v : κ → ℝ, Matrix.vecMulVec (X i) (X i) *ᵥ v = (X i ⬝ᵥ v) • X i := fun v => by
    rw [Matrix.vecMulVec_mulVec, op_smul_eq_smul]
  constructor
  · intro hPD
    by_contra hge0
    have hge := not_lt.mp hge0
    have h1' : lev X i = 1 := le_antisymm ((theorem_3_6 hX).1 i).2 hge
    have hu0 : (Xᵀ * X)⁻¹ *ᵥ X i ≠ 0 := by
      intro h0
      have h00 : X i ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ X i) = 0 := by rw [h0, dotProduct_zero]
      rw [hxu, h1'] at h00; exact one_ne_zero h00
    have hpos := hPD.dotProduct_mulVec_pos hu0
    rw [star_trivial, Matrix.sub_mulVec, hvmv, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      hGu, dotProduct_comm _ (X i), hxu, h1'] at hpos
    norm_num at hpos
  · intro hlt
    let Xd : Matrix {j // j ≠ i} κ ℝ := fun j => X j.1
    have h1 : Xᵀ * X - Matrix.vecMulVec (X i) (X i) = Xdᵀ * Xd :=
      (theorem_3_7_looCoef_eq_olsCoef_deleted X (fun _ => (0 : ℝ)) i).1
    rw [h1, posDef_transpose_mul_self_iff]
    intro a b hab
    have hv : Xd *ᵥ (a - b) = 0 := by
      rw [Matrix.mulVec_sub, hab, sub_self]
    have hGv : (Xᵀ * X - Matrix.vecMulVec (X i) (X i)) *ᵥ (a - b) = 0 := by
      rw [h1, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
    rw [Matrix.sub_mulVec, hvmv, sub_eq_zero] at hGv
    have hvu : a - b = (X i ⬝ᵥ (a - b)) • ((Xᵀ * X)⁻¹ *ᵥ X i) := by
      calc a - b = (Xᵀ * X)⁻¹ *ᵥ ((Xᵀ * X) *ᵥ (a - b)) := by
            rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hudet, Matrix.one_mulVec]
        _ = (X i ⬝ᵥ (a - b)) • ((Xᵀ * X)⁻¹ *ᵥ X i) := by rw [hGv, Matrix.mulVec_smul]
    have hs : X i ⬝ᵥ (a - b) = 0 := by
      have h2 : X i ⬝ᵥ (a - b) = (X i ⬝ᵥ (a - b)) * lev X i := by
        conv_lhs => rw [hvu]
        rw [dotProduct_smul, smul_eq_mul, hxu]
      have h3 : (X i ⬝ᵥ (a - b)) * (1 - lev X i) = 0 := by rw [mul_sub, mul_one]; linarith
      rcases mul_eq_zero.mp h3 with h | h
      · exact h
      · exact absurd h (by linarith)
    rw [hs, zero_smul] at hvu
    exact sub_eq_zero.mp hvu

/-- ECON Result (3.20 vector of prediction errors).
Under `(Xᵀ * X).PosDef` and `∀ i, lev X i < 1`, the leave-one-out prediction-error vector satisfies
`looError X Y = diagonal (fun i => (1 - lev X i)⁻¹) *ᵥ olsResid X Y`. -/
theorem result_3_20_vector_prediction_errors {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {X : Matrix ι κ ℝ} (hX : (Xᵀ * X).PosDef) (hlev : ∀ i : ι, lev X i < 1) (Y : ι → ℝ) :
    looError X Y = Matrix.diagonal (fun i => (1 - lev X i)⁻¹) *ᵥ olsResid X Y := by
  ext i; rw [Matrix.mulVec_diagonal]; exact (theorem_3_7 hX (hlev i) Y).2

/-- ECON Result (3.21 case deletion and fitted values).
Under `(Xᵀ * X).PosDef` and `lev X i < 1`, deleting observation `i` shifts the OLS coefficient by
`olsCoef X Y - looCoef X Y i = looError X Y i • ((Xᵀ * X)⁻¹ *ᵥ X i)` and shifts the `i`-th fitted
value by `X i ⬝ᵥ olsCoef X Y - X i ⬝ᵥ looCoef X Y i = lev X i * looError X Y i`. -/
theorem result_3_21_case_deletion_fitted_values {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    {X : Matrix ι κ ℝ} (hX : (Xᵀ * X).PosDef) {i : ι} (hi : lev X i < 1) (Y : ι → ℝ) :
    olsCoef X Y - looCoef X Y i = looError X Y i • ((Xᵀ * X)⁻¹ *ᵥ X i) ∧
      X i ⬝ᵥ olsCoef X Y - X i ⬝ᵥ looCoef X Y i = lev X i * looError X Y i := by
  have hdiff : olsCoef X Y - looCoef X Y i = looError X Y i • ((Xᵀ * X)⁻¹ *ᵥ X i) := by
    rw [(theorem_3_7 hX hi Y).1, sub_sub_cancel]
  refine ⟨hdiff, ?_⟩
  calc
    X i ⬝ᵥ olsCoef X Y - X i ⬝ᵥ looCoef X Y i
      = X i ⬝ᵥ (olsCoef X Y - looCoef X Y i) := (dotProduct_sub _ _ _).symm
    _ = X i ⬝ᵥ (looError X Y i • ((Xᵀ * X)⁻¹ *ᵥ X i)) := by rw [hdiff]
    _ = lev X i * looError X Y i := by
      rw [dotProduct_smul, smul_eq_mul, ← lev_eq_quadForm, mul_comm]

/-! ### Collinearity and Nonuniqueness (Section 3.24) -/

/-- ECON Result (3.24 collinearity and nonuniqueness).
Sufficient triggers for regressor linear dependence `∃ c ≠ 0, X *ᵥ c = 0` corresponding to the six
collinearity cases in Section 3.24, together with singularity `(Xᵀ * X).det = 0` and affine-line
nonuniqueness `IsMinOn (olsSSE X Y) Set.univ (b + t • c)` of every least squares minimizer `b`. -/
theorem result_3_24_collinearity_nonuniqueness {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ] (X : Matrix ι κ ℝ) :
    ((∃ c : κ → ℝ, c ≠ 0 ∧ X *ᵥ c = 0) →
      (Xᵀ * X).det = 0 ∧
        ∀ (Y : ι → ℝ) (c : κ → ℝ), c ≠ 0 → X *ᵥ c = 0 →
          ∀ b : κ → ℝ, IsMinOn (olsSSE X Y) Set.univ b →
            (∀ t : ℝ, IsMinOn (olsSSE X Y) Set.univ (b + t • c)) ∧
              ∃ b' : κ → ℝ, b' ≠ b ∧ IsMinOn (olsSSE X Y) Set.univ b') ∧
    ((∃ j₁ j₂ : κ, j₁ ≠ j₂ ∧ ∀ i : ι, X i j₁ = X i j₂) →
      ∃ c : κ → ℝ, c ≠ 0 ∧ X *ᵥ c = 0) ∧
    ((∃ (j₀ : κ) (w : κ → ℝ), w j₀ = 0 ∧ ∀ i : ι, X i j₀ = ∑ j, w j * X i j) →
      ∃ c : κ → ℝ, c ≠ 0 ∧ X *ᵥ c = 0) ∧
    ((∃ j₀ : κ, ∀ i : ι, X i j₀ = 0) →
      ∃ c : κ → ℝ, c ≠ 0 ∧ X *ᵥ c = 0) ∧
    ((∃ (j₀ : κ) (w : κ → ℝ), (∀ i : ι, X i j₀ = 1) ∧ w j₀ = 0 ∧ ∀ i : ι, ∑ j, w j * X i j = 1) →
      ∃ c : κ → ℝ, c ≠ 0 ∧ X *ᵥ c = 0) ∧
    (Fintype.card ι < Fintype.card κ →
      ∃ c : κ → ℝ, c ≠ 0 ∧ X *ᵥ c = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨c₀, hc₀_ne, hc₀_ker⟩
    have hdet : (Xᵀ * X).det = 0 := by
      rw [← Matrix.exists_mulVec_eq_zero_iff]
      exact ⟨c₀, hc₀_ne, by rw [← Matrix.mulVec_mulVec, hc₀_ker, Matrix.mulVec_zero]⟩
    refine ⟨hdet, fun Y c hc_ne hc_ker b hb => ?_⟩
    have hline : ∀ t : ℝ, IsMinOn (olsSSE X Y) Set.univ (b + t • c) := by
      intro t d hd
      change olsSSE X Y (b + t • c) ≤ olsSSE X Y d
      have heq : olsSSE X Y (b + t • c) = olsSSE X Y b := by
        simp [olsSSE, Matrix.mulVec_add, Matrix.mulVec_smul, hc_ker]
      rw [heq]; exact hb hd
    refine ⟨hline, ⟨b + (1 : ℝ) • c, ?_, hline 1⟩⟩
    rw [one_smul]; intro heq; exact hc_ne (add_eq_left.mp heq)
  · rintro ⟨j₁, j₂, hne, heq⟩
    refine ⟨Pi.single j₁ 1 - Pi.single j₂ 1, fun h0 => ?_, by ext i; simp [Matrix.mulVec_sub, heq i]⟩
    have h1 := congr_fun h0 j₁; simp [Pi.single_eq_of_ne hne] at h1
  · rintro ⟨j₀, w, hw0, hcomb⟩
    refine ⟨Pi.single j₀ 1 - w, fun h0 => ?_, ?_⟩
    · have h1 := congr_fun h0 j₀; simp [hw0] at h1
    · ext i
      have hmul : (X *ᵥ w) i = ∑ j, w j * X i j := by simp [Matrix.mulVec, dotProduct, mul_comm]
      simp [Matrix.mulVec_sub, hmul, hcomb i]
  · rintro ⟨j₀, hzero⟩
    refine ⟨Pi.single j₀ 1, fun h0 => ?_, by ext i; simp [hzero i]⟩
    have h1 := congr_fun h0 j₀; simp at h1
  · rintro ⟨j₀, w, h1, hw0, hspan⟩
    refine ⟨Pi.single j₀ 1 - w, fun h0 => ?_, ?_⟩
    · have h := congr_fun h0 j₀; simp [hw0] at h
    · ext i
      have hmul : (X *ᵥ w) i = ∑ j, w j * X i j := by simp [Matrix.mulVec, dotProduct, mul_comm]
      simp [Matrix.mulVec_sub, hmul, h1 i, hspan i]
  · intro hlt
    by_contra hno
    push Not at hno
    have hinj : Function.Injective X.mulVecLin := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro c hc; by_contra hc_ne; exact hno c hc_ne hc
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_pi (R := ℝ)] at hle; omega

/-- ECON Result (3.24 collinearity and nonuniqueness).
Existence half of nonuniqueness: if `X *ᵥ c = 0` with `c ≠ 0`, then for every `Y` a least squares
minimizer `b` exists, every point `b + t • c` of the line through it is a minimizer, and there is a
minimizer different from `b`. -/
theorem result_3_24_collinearity_nonuniqueness_exists {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ] (X : Matrix ι κ ℝ) (Y : ι → ℝ)
    {c : κ → ℝ} (hc0 : c ≠ 0) (hc : X *ᵥ c = 0) :
    ∃ b : κ → ℝ, IsMinOn (olsSSE X Y) Set.univ b ∧
      (∀ t : ℝ, IsMinOn (olsSSE X Y) Set.univ (b + t • c)) ∧
      ∃ b' : κ → ℝ, b' ≠ b ∧ IsMinOn (olsSSE X Y) Set.univ b' := by
  obtain ⟨b, hb⟩ := (theorem_3_1_rank_free X Y).2.2.2.1
  exact ⟨b, hb, ((result_3_24_collinearity_nonuniqueness X).1 ⟨c, hc0, hc⟩).2 Y c hc0 hc b hb⟩

end Hansen_METRICS.Ch03
