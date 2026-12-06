import Hansen_METRICS.AppA
import Hansen_METRICS.Ch03
import Hansen_METRICS.Ch07
import Hansen_PSE.Common.MultivariateGaussian
import Hansen_PSE.Common.StudentT
import Hansen_PSE.Ch05.MultivariateNormal
import Hansen_PSE.Ch05.QuadraticFormsAndRatios
import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
ECON Chapter 8, Part 1: Finite-Sample Constrained Least Squares and Minimum Distance.

Formalizes Sections 8.1-8.5 of Bruce E. Hansen (2022), *Econometrics*.
Core constrained least squares and minimum distance definitions (`mdProj`, `mdBeta`,
  `mdCriterion`, `clsBeta`, `clsA`, `clsResidMaker`, `clsResid`, `clsSSq`, `clsVarHomo`,
  `clsVarHatHomo`, `mdAsympVar`, `emdAsympVar`, `exclSelector`).
`result_8_2_closed_form_cls_estimator` (`Result (8.2 closed-form CLS estimator)`).
`result_8_3_cls_exclusion_restriction` (`Result (8.3 CLS under an exclusion restriction)`).
`theorem_8_1` (`Theorem 8.1`), `theorem_8_2` (+ `theorem_8_2_condExp`, `Theorem 8.2`),
  `theorem_8_3` (`Theorem 8.3`), `theorem_8_4` (`Theorem 8.4`), `theorem_8_5` (`Theorem 8.5`).
`result_8_4_finite_sample_hausman_equality` (`Result (8.4 finite-sample Hausman Equality)`).
`result_8_5_cls_minimum_distance` (`Result (8.5 CLS as minimum distance)`).
`result_8_5_minimum_distance_solution` (`Result (8.5 minimum distance solution)`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal NNReal Topology RealInnerProductSpace Matrix.Norms.Frobenius MatrixOrder

namespace Hansen_METRICS.Ch08

open Hansen_PSE.Common

/-! ### Core Constrained Least Squares and Minimum Distance Definitions -/

/-- ECON Definition (8.5 minimum distance estimator).
Oblique minimum-distance projection matrix `Π(W) = I - W⁻¹ R (Rᵀ W⁻¹ R)⁻¹ Rᵀ`. -/
def mdProj {κ ρ : Type*} [Fintype κ] [DecidableEq κ] [Fintype ρ] [DecidableEq ρ]
    (W : Matrix κ κ ℝ) (R : Matrix κ ρ ℝ) : Matrix κ κ ℝ :=
  1 - W⁻¹ * R * (Rᵀ * W⁻¹ * R)⁻¹ * Rᵀ

/-- ECON Definition (8.5 minimum distance estimator).
Closed-form linear minimum distance estimator `β̃_md(W, b) = b - W⁻¹ R (Rᵀ W⁻¹ R)⁻¹ (Rᵀ b - c)`. -/
def mdBeta {κ ρ : Type*} [Fintype κ] [DecidableEq κ] [Fintype ρ] [DecidableEq ρ]
    (W : Matrix κ κ ℝ) (R : Matrix κ ρ ℝ) (c : ρ → ℝ) (b : κ → ℝ) : κ → ℝ :=
  b - (W⁻¹ * R * (Rᵀ * W⁻¹ * R)⁻¹) *ᵥ (Rᵀ *ᵥ b - c)

/-- ECON Definition (8.5 minimum distance estimator).
Weighted quadratic minimum-distance criterion `J(b) = n (b̂ - b)ᵀ W (b̂ - b)`. -/
def mdCriterion {κ : Type*} [Fintype κ] (n : ℕ) (W : Matrix κ κ ℝ) (bhat b : κ → ℝ) : ℝ :=
  (n : ℝ) * ((bhat - b) ⬝ᵥ (W *ᵥ (bhat - b)))

/-- ECON Definition (8.2 constrained least squares).
Closed-form constrained least squares estimator `β̃_cls = mdBeta (Xᵀ * X) R c (olsCoef X Y)`. -/
def clsBeta {ι κ ρ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype ρ] [DecidableEq ρ]
    (X : Matrix ι κ ℝ) (Y : ι → ℝ) (R : Matrix κ ρ ℝ) (c : ρ → ℝ) : κ → ℝ :=
  mdBeta (Xᵀ * X) R c (Ch03.olsCoef X Y)

/-- ECON Theorem 8.1.
Auxiliary CLS variance-reduction matrix `A = (Xᵀ X)⁻¹ R (Rᵀ (Xᵀ X)⁻¹ R)⁻¹ Rᵀ (Xᵀ X)⁻¹`. -/
def clsA {ι κ ρ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype ρ] [DecidableEq ρ]
    (X : Matrix ι κ ℝ) (R : Matrix κ ρ ℝ) : Matrix κ κ ℝ :=
  (Xᵀ * X)⁻¹ * R * (Rᵀ * (Xᵀ * X)⁻¹ * R)⁻¹ * Rᵀ * (Xᵀ * X)⁻¹

/-- ECON Theorem 8.1.
Constrained least squares residual-maker matrix `M_cls = I - P + X A Xᵀ`. -/
def clsResidMaker {ι κ ρ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype ρ] [DecidableEq ρ]
    (X : Matrix ι κ ℝ) (R : Matrix κ ρ ℝ) : Matrix ι ι ℝ :=
  1 - Ch03.hat X + X * clsA X R * Xᵀ

/-- ECON Definition (8.2 CLS residuals).
Constrained least squares residual vector `ẽ = Y - X *ᵥ β̃_cls`. -/
def clsResid {ι κ ρ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype ρ] [DecidableEq ρ]
    (X : Matrix ι κ ℝ) (Y : ι → ℝ) (R : Matrix κ ρ ℝ) (c : ρ → ℝ) : ι → ℝ :=
  Y - X *ᵥ clsBeta X Y R c

/-- ECON Definition (8.4 homoskedastic CLS variance estimator).
Degrees-of-freedom adjusted CLS error variance estimator `s²_cls = (n - k + q)⁻¹ ∑_i ẽ_i²`. -/
def clsSSq {n k q : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (Y : Fin n → ℝ)
    (R : Matrix (Fin k) (Fin q) ℝ) (c : Fin q → ℝ) : ℝ :=
  (∑ i : Fin n, (clsResid X Y R c i) ^ 2) / ((n : ℝ) - (k : ℝ) + (q : ℝ))

/-- ECON Theorem 8.3.
Homoskedastic conditional covariance matrix `V⁰_β̃ = σ² ((Xᵀ X)⁻¹ - A)` of `β̃_cls`. -/
def clsVarHomo {ι κ ρ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype ρ] [DecidableEq ρ]
    (X : Matrix ι κ ℝ) (R : Matrix κ ρ ℝ) (σ2 : ℝ) : Matrix κ κ ℝ :=
  σ2 • ((Xᵀ * X)⁻¹ - clsA X R)

/-- ECON Definition (8.4 homoskedastic CLS variance estimator).
Plug-in homoskedastic CLS covariance matrix estimator `V̂⁰_β̃ = s²_cls ((Xᵀ X)⁻¹ - A)`. -/
def clsVarHatHomo {n k q : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (Y : Fin n → ℝ)
    (R : Matrix (Fin k) (Fin q) ℝ) (c : Fin q → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  clsSSq X Y R c • ((Xᵀ * X)⁻¹ - clsA X R)

/-- ECON Theorem 8.7.
Asymptotic covariance matrix `V_β(W) = Π(W) V Π(W)ᵀ` of the minimum distance estimator. -/
def mdAsympVar {κ ρ : Type*} [Fintype κ] [DecidableEq κ] [Fintype ρ] [DecidableEq ρ]
    (V W : Matrix κ κ ℝ) (R : Matrix κ ρ ℝ) : Matrix κ κ ℝ :=
  mdProj W R * V * (mdProj W R)ᵀ

/-- ECON Theorem 8.9.
Efficient minimum distance asymptotic covariance matrix `V_{β,emd} = V - V R (Rᵀ V R)⁻¹ Rᵀ V`. -/
def emdAsympVar {κ ρ : Type*} [Fintype κ] [DecidableEq κ] [Fintype ρ] [DecidableEq ρ]
    (V : Matrix κ κ ℝ) (R : Matrix κ ρ ℝ) : Matrix κ κ ℝ :=
  V - V * R * (Rᵀ * V * R)⁻¹ * Rᵀ * V

/-- ECON Definition (8.1 exclusion restriction).
Block exclusion-restriction selector matrix `R = [0; I_{k₂}] : Matrix (Fin k₁ ⊕ Fin k₂) (Fin k₂) ℝ`
imposing `β₂ = 0`. -/
def exclSelector (k₁ k₂ : ℕ) : Matrix (Fin k₁ ⊕ Fin k₂) (Fin k₂) ℝ :=
  Matrix.of fun x j =>
    match x with
    | Sum.inl _ => 0
    | Sum.inr b => if b = j then 1 else 0

/-! ### Internal Algebraic and Moment Helpers -/

private lemma mulVec_dotProduct_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (u : κ → ℝ) (w : ι → ℝ) :
    (A *ᵥ u) ⬝ᵥ w = u ⬝ᵥ (Aᵀ *ᵥ w) := by
  rw [← Matrix.transpose_transpose A, Matrix.mulVec_transpose,
    Matrix.dotProduct_mulVec, Matrix.transpose_transpose]

private lemma posDef_sandwich_of_posDef {κ ρ : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ρ] [DecidableEq ρ] {W : Matrix κ κ ℝ} {R : Matrix κ ρ ℝ}
    (hW : W.PosDef) (hR : Function.Injective R.mulVec) :
    (Rᵀ * W⁻¹ * R).PosDef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    hW.inv.conjTranspose_mul_mul_same hR

private lemma transpose_eq_of_posDef {κ : Type*} [Fintype κ] {W : Matrix κ κ ℝ} (hW : W.PosDef) :
    Wᵀ = W :=
  hW.isHermitian.isSymm.eq

private lemma inv_transpose_eq_of_posDef {κ : Type*} [Fintype κ] [DecidableEq κ]
    {W : Matrix κ κ ℝ} (hW : W.PosDef) :
    (W⁻¹)ᵀ = W⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, transpose_eq_of_posDef hW]

/-- ECON Definition (8.5 minimum distance estimator).
Exact algebraic identity `mdBeta W R c b - β = mdProj W R *ᵥ (b - β)` whenever `Rᵀ *ᵥ β = c`
(valid unconditionally for any square matrix `W`, even when singular). -/
theorem mdBeta_sub_eq_mdProj_mulVec {κ ρ : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ρ] [DecidableEq ρ] (W : Matrix κ κ ℝ) (R : Matrix κ ρ ℝ)
    {c : ρ → ℝ} {β : κ → ℝ} (hβ : Rᵀ *ᵥ β = c) (b : κ → ℝ) :
    mdBeta W R c b - β = mdProj W R *ᵥ (b - β) := by
  have hRc : Rᵀ *ᵥ b - c = Rᵀ *ᵥ (b - β) := by
    rw [← hβ, Matrix.mulVec_sub]
  dsimp only [mdBeta, mdProj]
  rw [hRc, Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
  abel

private lemma mdBeta_feasible {κ ρ : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ρ] [DecidableEq ρ] {W : Matrix κ κ ℝ} {R : Matrix κ ρ ℝ}
    (hW : W.PosDef) (hR : Function.Injective R.mulVec) (c : ρ → ℝ) (bhat : κ → ℝ) :
    Rᵀ *ᵥ mdBeta W R c bhat = c := by
  have hH : (Rᵀ * W⁻¹ * R).PosDef := posDef_sandwich_of_posDef hW hR
  have hdH : IsUnit (Rᵀ * W⁻¹ * R).det := (Matrix.isUnit_iff_isUnit_det _).mp hH.isUnit
  dsimp only [mdBeta]
  rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hdH, Matrix.one_mulVec, sub_sub_cancel]

private lemma quadForm_pythagoras_mdBeta {κ ρ : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ρ] [DecidableEq ρ] {W : Matrix κ κ ℝ} {R : Matrix κ ρ ℝ}
    (hW : W.PosDef) (hR : Function.Injective R.mulVec) (c : ρ → ℝ) (bhat b : κ → ℝ)
    (hb : Rᵀ *ᵥ b = c) :
    let βtilde := mdBeta W R c bhat
    (bhat - b) ⬝ᵥ (W *ᵥ (bhat - b)) =
      (bhat - βtilde) ⬝ᵥ (W *ᵥ (bhat - βtilde)) +
        (b - βtilde) ⬝ᵥ (W *ᵥ (b - βtilde)) := by
  dsimp only
  set βtilde := mdBeta W R c bhat
  set lam := (Rᵀ * W⁻¹ * R)⁻¹ *ᵥ (Rᵀ *ᵥ bhat - c)
  have hdW : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det W).mp hW.isUnit
  have hfoc : W *ᵥ (bhat - βtilde) = R *ᵥ lam := by
    have hdiff : bhat - βtilde = W⁻¹ *ᵥ (R *ᵥ lam) := by
      dsimp only [βtilde, mdBeta, lam]
      rw [sub_sub_cancel, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hdiff, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv W hdW, Matrix.one_mulVec]
  have horth_R : Rᵀ *ᵥ (b - βtilde) = 0 := by
    rw [Matrix.mulVec_sub, hb, mdBeta_feasible hW hR c bhat, sub_self]
  have hcross1 : (b - βtilde) ⬝ᵥ (W *ᵥ (bhat - βtilde)) = 0 := by
    rw [hfoc, dotProduct_comm, mulVec_dotProduct_eq, horth_R, dotProduct_zero]
  have hcross2 : (bhat - βtilde) ⬝ᵥ (W *ᵥ (b - βtilde)) = 0 := by
    rw [dotProduct_comm, mulVec_dotProduct_eq, transpose_eq_of_posDef hW, hcross1]
  have hsplit : bhat - b = (bhat - βtilde) - (b - βtilde) := by abel
  rw [hsplit, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    hcross1, hcross2]
  ring

private lemma smul_inv_mdBeta_eq {k q : ℕ} {s : ℝ} (hs : s ≠ 0)
    (W : Matrix (Fin k) (Fin k) ℝ) (R : Matrix (Fin k) (Fin q) ℝ)
    (c : Fin q → ℝ) (b : Fin k → ℝ) :
    mdBeta (s • W) R c b = mdBeta W R c b := by
  dsimp only [mdBeta]
  rw [Ch07.matrix_smul_inv hs W]
  have h1 : s⁻¹ • W⁻¹ * R = s⁻¹ • (W⁻¹ * R) := Matrix.smul_mul s⁻¹ W⁻¹ R
  have h2 : Rᵀ * (s⁻¹ • W⁻¹) * R = s⁻¹ • (Rᵀ * W⁻¹ * R) := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [h1, h2, Ch07.matrix_smul_inv (inv_ne_zero hs) (Rᵀ * W⁻¹ * R), inv_inv,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hs, one_smul]

private lemma card_le_of_injective_mulVec {m k : ℕ} {M : Matrix (Fin m) (Fin k) ℝ}
    (hM : Function.Injective M.mulVec) : k ≤ m := by
  have h := LinearMap.finrank_le_finrank_of_injective (show Function.Injective M.mulVecLin from hM)
  simpa [Module.finrank_fin_fun] using h

/-! ### Result (8.2 closed-form CLS estimator) -/

/-- ECON Result (8.2 closed-form CLS estimator).
Under full column rank of `X` (`Function.Injective X.mulVec`) and `R`
(`Function.Injective R.mulVec`), `β̃_cls = clsBeta X Y R c` satisfies `Rᵀ *ᵥ β̃_cls = c`,
satisfies the exact Pythagoras identity
`olsSSE X Y b = olsSSE X Y β̃_cls + (b - β̃_cls) ⬝ᵥ ((Xᵀ * X) *ᵥ (b - β̃_cls))` on `{b | Rᵀ *ᵥ b = c}`,
uniquely minimizes `olsSSE X Y b = ‖Y - X *ᵥ b‖₂²` over `{b | Rᵀ *ᵥ b = c}`, and equals the
sample-moment form `mdBeta (n⁻¹ • (Xᵀ * X)) R c (olsCoef X Y)` whenever `0 < n` (8.8)-(8.9). -/
theorem result_8_2_closed_form_cls_estimator {n k q : ℕ}
    (X : Matrix (Fin n) (Fin k) ℝ) (Y : Fin n → ℝ)
    (R : Matrix (Fin k) (Fin q) ℝ) (c : Fin q → ℝ)
    (hX : Function.Injective X.mulVec) (hR : Function.Injective R.mulVec) :
    let βcls := clsBeta X Y R c
    Rᵀ *ᵥ βcls = c ∧
      (∀ b : Fin k → ℝ, Rᵀ *ᵥ b = c →
        Ch03.olsSSE X Y b =
          Ch03.olsSSE X Y βcls + (b - βcls) ⬝ᵥ ((Xᵀ * X) *ᵥ (b - βcls))) ∧
      (∀ b : Fin k → ℝ, Rᵀ *ᵥ b = c → Ch03.olsSSE X Y βcls ≤ Ch03.olsSSE X Y b) ∧
      (∀ b : Fin k → ℝ, Rᵀ *ᵥ b = c →
        (Ch03.olsSSE X Y b = Ch03.olsSSE X Y βcls ↔ b = βcls)) ∧
      (0 < n → βcls = mdBeta ((n : ℝ)⁻¹ • (Xᵀ * X)) R c (Ch03.olsCoef X Y)) := by
  dsimp only
  have hG : (Xᵀ * X).PosDef := (Ch03.posDef_transpose_mul_self_iff X).mpr hX
  have hfeas : Rᵀ *ᵥ clsBeta X Y R c = c := mdBeta_feasible hG hR c (Ch03.olsCoef X Y)
  have hpyth : ∀ b : Fin k → ℝ, Rᵀ *ᵥ b = c →
      Ch03.olsSSE X Y b =
        Ch03.olsSSE X Y (clsBeta X Y R c) +
          (b - clsBeta X Y R c) ⬝ᵥ ((Xᵀ * X) *ᵥ (b - clsBeta X Y R c)) := by
    intro b hb
    have h1 := Ch03.olsSSE_eq_olsSSE_olsCoef_add hG Y b
    have h2 := Ch03.olsSSE_eq_olsSSE_olsCoef_add hG Y (clsBeta X Y R c)
    have hsym : ∀ u : Fin k → ℝ,
        (u - Ch03.olsCoef X Y) ⬝ᵥ ((Xᵀ * X) *ᵥ (u - Ch03.olsCoef X Y)) =
          (Ch03.olsCoef X Y - u) ⬝ᵥ ((Xᵀ * X) *ᵥ (Ch03.olsCoef X Y - u)) := by
      intro u
      have hneg : u - Ch03.olsCoef X Y = -(Ch03.olsCoef X Y - u) := by abel
      rw [hneg, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
    rw [hsym b] at h1
    rw [hsym (clsBeta X Y R c)] at h2
    have hq := quadForm_pythagoras_mdBeta hG hR c (Ch03.olsCoef X Y) b hb
    dsimp only [clsBeta] at h2 ⊢
    dsimp only at hq
    linarith [h1, h2, hq]
  refine ⟨hfeas, hpyth, ?_, ?_, ?_⟩
  · intro b hb
    rw [hpyth b hb]
    have hnn : 0 ≤ (b - clsBeta X Y R c) ⬝ᵥ ((Xᵀ * X) *ᵥ (b - clsBeta X Y R c)) := by
      simpa only [star_trivial] using hG.posSemidef.dotProduct_mulVec_nonneg (b - clsBeta X Y R c)
    linarith
  · intro b hb
    constructor
    · intro heq
      rw [hpyth b hb] at heq
      have h0 : (b - clsBeta X Y R c) ⬝ᵥ ((Xᵀ * X) *ᵥ (b - clsBeta X Y R c)) = 0 := by linarith
      by_contra hne
      have hpos := hG.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
      rw [star_trivial] at hpos
      linarith
    · rintro rfl
      rfl
  · intro hn
    have hn0 : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
    exact (smul_inv_mdBeta_eq hn0 (Xᵀ * X) R c (Ch03.olsCoef X Y)).symm

/-! ### Result (8.3 CLS under an exclusion restriction) -/

/-- ECON Result (8.3 CLS under an exclusion restriction).
For partitioned design `X = [X₁, X₂] : Matrix (Fin n) (Fin k₁ ⊕ Fin k₂) ℝ` and exclusion selector
`R = exclSelector k₁ k₂` imposing `β₂ = 0`:
(1) Under `Function.Injective X₁.mulVec` alone, `β̃ = Sum.elim (olsCoef X₁ Y) 0` satisfies
    `Rᵀ *ᵥ β̃ = 0` and uniquely minimizes `olsSSE X Y` on `{b | Rᵀ *ᵥ b = 0}`.
(2) Under full design rank `Function.Injective X.mulVec`, the closed-form CLS estimator (8.8)
    satisfies `clsBeta X Y R 0 = Sum.elim (olsCoef X₁ Y) 0` (8.12)-(8.13). -/
theorem result_8_3_cls_exclusion_restriction {n k₁ k₂ : ℕ}
    (X₁ : Matrix (Fin n) (Fin k₁) ℝ) (X₂ : Matrix (Fin n) (Fin k₂) ℝ) (Y : Fin n → ℝ) :
    let X : Matrix (Fin n) (Fin k₁ ⊕ Fin k₂) ℝ := Matrix.of fun i => Sum.elim (X₁ i) (X₂ i)
    let R := exclSelector k₁ k₂
    let βshort : Fin k₁ ⊕ Fin k₂ → ℝ := Sum.elim (Ch03.olsCoef X₁ Y) 0
    (Function.Injective X₁.mulVec →
      Rᵀ *ᵥ βshort = 0 ∧
        (∀ b : Fin k₁ ⊕ Fin k₂ → ℝ, Rᵀ *ᵥ b = 0 →
          Ch03.olsSSE X Y βshort ≤ Ch03.olsSSE X Y b) ∧
        (∀ b : Fin k₁ ⊕ Fin k₂ → ℝ, Rᵀ *ᵥ b = 0 →
          (Ch03.olsSSE X Y b = Ch03.olsSSE X Y βshort ↔ b = βshort))) ∧
      (Function.Injective X.mulVec → clsBeta X Y R 0 = βshort) := by
  dsimp only
  set X : Matrix (Fin n) (Fin k₁ ⊕ Fin k₂) ℝ := Matrix.of fun i => Sum.elim (X₁ i) (X₂ i)
  set R := exclSelector k₁ k₂
  set βshort : Fin k₁ ⊕ Fin k₂ → ℝ := Sum.elim (Ch03.olsCoef X₁ Y) 0
  have hR_apply : ∀ b : Fin k₁ ⊕ Fin k₂ → ℝ, Rᵀ *ᵥ b = b ∘ Sum.inr := by
    intro b
    ext j
    simp [R, exclSelector, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hsse_red : ∀ b₁ : Fin k₁ → ℝ,
      Ch03.olsSSE X Y (Sum.elim b₁ 0) = Ch03.olsSSE X₁ Y b₁ := by
    intro b₁
    simp [Ch03.olsSSE, X, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hpart1 : Function.Injective X₁.mulVec →
      Rᵀ *ᵥ βshort = 0 ∧
        (∀ b : Fin k₁ ⊕ Fin k₂ → ℝ, Rᵀ *ᵥ b = 0 →
          Ch03.olsSSE X Y βshort ≤ Ch03.olsSSE X Y b) ∧
        (∀ b : Fin k₁ ⊕ Fin k₂ → ℝ, Rᵀ *ᵥ b = 0 →
          (Ch03.olsSSE X Y b = Ch03.olsSSE X Y βshort ↔ b = βshort)) := by
    intro hX₁
    have hG₁ : (X₁ᵀ * X₁).PosDef := (Ch03.posDef_transpose_mul_self_iff X₁).mpr hX₁
    have hfeas : Rᵀ *ᵥ βshort = 0 := by
      rw [hR_apply]; rfl
    have hb_eq : ∀ b : Fin k₁ ⊕ Fin k₂ → ℝ, Rᵀ *ᵥ b = 0 → b = Sum.elim (b ∘ Sum.inl) 0 := by
      intro b hb
      rw [hR_apply] at hb
      ext x
      cases x with
      | inl i => rfl
      | inr j => exact congrFun hb j
    refine ⟨hfeas, ?_, ?_⟩
    · intro b hb
      rw [hb_eq b hb, hsse_red, hsse_red]
      exact Ch03.isMinOn_olsSSE_olsCoef hG₁ Y (Set.mem_univ _)
    · intro b hb
      constructor
      · intro heq
        have hb0 := hb_eq b hb
        rw [hb0, hsse_red, hsse_red, Ch03.olsSSE_eq_olsSSE_olsCoef_add hG₁ Y (b ∘ Sum.inl)] at heq
        have hq0 : (b ∘ Sum.inl - Ch03.olsCoef X₁ Y) ⬝ᵥ
            ((X₁ᵀ * X₁) *ᵥ (b ∘ Sum.inl - Ch03.olsCoef X₁ Y)) = 0 := by linarith
        have hb1 : b ∘ Sum.inl = Ch03.olsCoef X₁ Y := by
          by_contra hne
          have hpos := hG₁.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
          rw [star_trivial] at hpos
          linarith
        rw [hb0, hb1]
      · rintro rfl; rfl
  refine ⟨hpart1, fun hX => ?_⟩
  have hX₁ : Function.Injective X₁.mulVec := by
    intro u v huv
    have hinj : Sum.elim u (0 : Fin k₂ → ℝ) = Sum.elim v 0 := by
      apply hX
      ext i
      simpa [X, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using congrFun huv i
    ext a
    exact congrFun hinj (Sum.inl a)
  have hR_inj : Function.Injective R.mulVec := by
    intro u v huv
    ext j
    have hj := congrFun huv (Sum.inr j)
    simpa [R, exclSelector, Matrix.mulVec, dotProduct] using hj
  have hG : (Xᵀ * X).PosDef := (Ch03.posDef_transpose_mul_self_iff X).mpr hX
  have hcls_feas : Rᵀ *ᵥ clsBeta X Y R 0 = 0 := mdBeta_feasible hG hR_inj 0 (Ch03.olsCoef X Y)
  have hcls_le : Ch03.olsSSE X Y (clsBeta X Y R 0) ≤ Ch03.olsSSE X Y βshort := by
    have h1 := Ch03.olsSSE_eq_olsSSE_olsCoef_add hG Y βshort
    have h2 := Ch03.olsSSE_eq_olsSSE_olsCoef_add hG Y (clsBeta X Y R 0)
    have hsym : ∀ u : Fin k₁ ⊕ Fin k₂ → ℝ,
        (u - Ch03.olsCoef X Y) ⬝ᵥ ((Xᵀ * X) *ᵥ (u - Ch03.olsCoef X Y)) =
          (Ch03.olsCoef X Y - u) ⬝ᵥ ((Xᵀ * X) *ᵥ (Ch03.olsCoef X Y - u)) := by
      intro u
      have hneg : u - Ch03.olsCoef X Y = -(Ch03.olsCoef X Y - u) := by abel
      rw [hneg, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
    rw [hsym βshort] at h1
    rw [hsym (clsBeta X Y R 0)] at h2
    have hq := quadForm_pythagoras_mdBeta hG hR_inj 0 (Ch03.olsCoef X Y) βshort (hpart1 hX₁).1
    have hnn : 0 ≤ (βshort - clsBeta X Y R 0) ⬝ᵥ ((Xᵀ * X) *ᵥ (βshort - clsBeta X Y R 0)) := by
      simpa only [star_trivial] using hG.posSemidef.dotProduct_mulVec_nonneg _
    dsimp only [clsBeta] at h2 hnn ⊢
    dsimp only at hq
    linarith [h1, h2, hq, hnn]
  have hshort_le : Ch03.olsSSE X Y βshort ≤ Ch03.olsSSE X Y (clsBeta X Y R 0) :=
    (hpart1 hX₁).2.1 (clsBeta X Y R 0) hcls_feas
  exact ((hpart1 hX₁).2.2 (clsBeta X Y R 0) hcls_feas).mp (le_antisymm hcls_le hshort_le)

/-! ### Theorem 8.1 -/

private lemma clsA_transpose {ι κ ρ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Fintype ρ] [DecidableEq ρ] {X : Matrix ι κ ℝ} {R : Matrix κ ρ ℝ}
    (hX : Function.Injective X.mulVec) (hR : Function.Injective R.mulVec) :
    (clsA X R)ᵀ = clsA X R := by
  have hG : (Xᵀ * X).PosDef := (Ch03.posDef_transpose_mul_self_iff X).mpr hX
  have hH : (Rᵀ * (Xᵀ * X)⁻¹ * R).PosDef := posDef_sandwich_of_posDef hG hR
  dsimp only [clsA]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, inv_transpose_eq_of_posDef hG]
  have hH_tr : ((Rᵀ * ((Xᵀ * X)⁻¹ * R))⁻¹)ᵀ = (Rᵀ * (Xᵀ * X)⁻¹ * R)⁻¹ := by
    rw [← Matrix.mul_assoc Rᵀ, inv_transpose_eq_of_posDef hH]
  simp only [Matrix.mul_assoc] at hH_tr ⊢
  rw [hH_tr]

private lemma clsA_mul_gram_mul_clsA {ι κ ρ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Fintype ρ] [DecidableEq ρ] {X : Matrix ι κ ℝ} {R : Matrix κ ρ ℝ}
    (hX : Function.Injective X.mulVec) (hR : Function.Injective R.mulVec) :
    clsA X R * (Xᵀ * X) * clsA X R = clsA X R := by
  have hG : (Xᵀ * X).PosDef := (Ch03.posDef_transpose_mul_self_iff X).mpr hX
  have hH : (Rᵀ * (Xᵀ * X)⁻¹ * R).PosDef := posDef_sandwich_of_posDef hG hR
  have hdG : IsUnit (Xᵀ * X).det := (Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit
  have hdH : IsUnit (Rᵀ * (Xᵀ * X)⁻¹ * R).det := (Matrix.isUnit_iff_isUnit_det _).mp hH.isUnit
  set G := Xᵀ * X
  set H := Rᵀ * G⁻¹ * R
  calc ((G⁻¹ * R * H⁻¹ * Rᵀ * G⁻¹) * G) * (G⁻¹ * R * H⁻¹ * Rᵀ * G⁻¹)
      = G⁻¹ * R * H⁻¹ * Rᵀ * (G⁻¹ * G) * G⁻¹ * R * H⁻¹ * Rᵀ * G⁻¹ := by
          simp only [Matrix.mul_assoc]
    _ = G⁻¹ * R * H⁻¹ * (Rᵀ * G⁻¹ * R) * H⁻¹ * Rᵀ * G⁻¹ := by
          rw [Matrix.nonsing_inv_mul G hdG, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = G⁻¹ * R * (H⁻¹ * H) * H⁻¹ * Rᵀ * G⁻¹ := by
          simp only [H, Matrix.mul_assoc]
    _ = G⁻¹ * R * H⁻¹ * Rᵀ * G⁻¹ := by
          rw [Matrix.nonsing_inv_mul H hdH, Matrix.mul_one]

/-- ECON Theorem 8.1.
Finite-sample algebraic properties of the CLS estimator and residual-maker matrix under
`Function.Injective X.mulVec`, `Function.Injective R.mulVec`, `Y = X *ᵥ β + e`, and `Rᵀ *ᵥ β = c`:
(1) `Rᵀ *ᵥ olsCoef X Y - c = (Rᵀ * (Xᵀ * X)⁻¹ * Xᵀ) *ᵥ e`,
(2) `clsBeta X Y R c - β = ((Xᵀ * X)⁻¹ * Xᵀ - clsA X R * Xᵀ) *ᵥ e`,
(3) `clsResid X Y R c = clsResidMaker X R *ᵥ e`,
(4) `(clsResidMaker X R)ᵀ = clsResidMaker X R ∧ clsResidMaker X R * clsResidMaker X R = clsResidMaker X R`,
(5) `(clsResidMaker X R).trace = n - k + q`. -/
theorem theorem_8_1 {n k q : ℕ}
    (X : Matrix (Fin n) (Fin k) ℝ) (R : Matrix (Fin k) (Fin q) ℝ)
    (β : Fin k → ℝ) (c : Fin q → ℝ) (e Y : Fin n → ℝ)
    (hX : Function.Injective X.mulVec) (hR : Function.Injective R.mulVec)
    (hY : Y = X *ᵥ β + e) (hβ : Rᵀ *ᵥ β = c) :
    Rᵀ *ᵥ Ch03.olsCoef X Y - c = (Rᵀ * (Xᵀ * X)⁻¹ * Xᵀ) *ᵥ e ∧
      clsBeta X Y R c - β = ((Xᵀ * X)⁻¹ * Xᵀ - clsA X R * Xᵀ) *ᵥ e ∧
      clsResid X Y R c = clsResidMaker X R *ᵥ e ∧
      ((clsResidMaker X R)ᵀ = clsResidMaker X R ∧
        clsResidMaker X R * clsResidMaker X R = clsResidMaker X R) ∧
      (clsResidMaker X R).trace = (n : ℝ) - (k : ℝ) + (q : ℝ) := by
  have hG : (Xᵀ * X).PosDef := (Ch03.posDef_transpose_mul_self_iff X).mpr hX
  have hH : (Rᵀ * (Xᵀ * X)⁻¹ * R).PosDef := posDef_sandwich_of_posDef hG hR
  have hdG : IsUnit (Xᵀ * X).det := (Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit
  have hdH : IsUnit (Rᵀ * (Xᵀ * X)⁻¹ * R).det := (Matrix.isUnit_iff_isUnit_det _).mp hH.isUnit
  have hols_err : Ch03.olsCoef X Y - β = ((Xᵀ * X)⁻¹ * Xᵀ) *ᵥ e := by
    rw [hY, Ch03.olsCoef_linear_model hG β e, add_sub_cancel_left, Matrix.mulVec_mulVec]
  -- Part 1
  have hp1 : Rᵀ *ᵥ Ch03.olsCoef X Y - c = (Rᵀ * (Xᵀ * X)⁻¹ * Xᵀ) *ᵥ e := by
    rw [← hβ, ← Matrix.mulVec_sub, hols_err, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  -- Part 2
  have hp2 : clsBeta X Y R c - β = ((Xᵀ * X)⁻¹ * Xᵀ - clsA X R * Xᵀ) *ᵥ e := by
    dsimp only [clsBeta, mdBeta, clsA]
    rw [hp1, sub_right_comm, hols_err, Matrix.mulVec_mulVec, ← Matrix.sub_mulVec]
    congr 1
    simp only [Matrix.mul_assoc]
  -- Part 3
  have hp3 : clsResid X Y R c = clsResidMaker X R *ᵥ e := by
    dsimp only [clsResid, clsResidMaker, Ch03.hat]
    have hrew : Y - X *ᵥ clsBeta X Y R c = e - X *ᵥ (clsBeta X Y R c - β) := by
      rw [hY, Matrix.mulVec_sub]; abel
    rw [hrew, hp2, Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.sub_mulVec,
      Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
    simp only [Matrix.mul_assoc]
    abel
  -- Part 4
  have hP_symm : (Ch03.hat X)ᵀ = Ch03.hat X := by
    dsimp only [Ch03.hat]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      inv_transpose_eq_of_posDef hG, Matrix.mul_assoc]
  have hPR_symm : (X * clsA X R * Xᵀ)ᵀ = X * clsA X R * Xᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      clsA_transpose hX hR, Matrix.mul_assoc]
  have hp4_symm : (clsResidMaker X R)ᵀ = clsResidMaker X R := by
    dsimp only [clsResidMaker]
    rw [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_one, hP_symm, hPR_symm]
  have hPX : Ch03.hat X * X = X := by
    dsimp only [Ch03.hat]
    calc (X * (Xᵀ * X)⁻¹ * Xᵀ) * X
        = X * ((Xᵀ * X)⁻¹ * (Xᵀ * X)) := by simp only [Matrix.mul_assoc]
      _ = X := by rw [Matrix.nonsing_inv_mul _ hdG, Matrix.mul_one]
  have hXtP : Xᵀ * Ch03.hat X = Xᵀ := by
    dsimp only [Ch03.hat]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdG, Matrix.one_mul]
  have hPP : Ch03.hat X * Ch03.hat X = Ch03.hat X := by
    calc Ch03.hat X * (X * (Xᵀ * X)⁻¹ * Xᵀ)
        = (Ch03.hat X * X) * (Xᵀ * X)⁻¹ * Xᵀ := by simp only [Matrix.mul_assoc]
      _ = Ch03.hat X := by rw [hPX]; rfl
  have hMP_idem : (1 - Ch03.hat X) * (1 - Ch03.hat X) = 1 - Ch03.hat X := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hPP, sub_self, sub_zero]
  have hcross_lr : (1 - Ch03.hat X) * (X * clsA X R * Xᵀ) = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul]
    have h1 : Ch03.hat X * (X * clsA X R * Xᵀ) = (Ch03.hat X * X) * clsA X R * Xᵀ := by
      simp only [Matrix.mul_assoc]
    rw [h1, hPX, sub_self]
  have hcross_rl : (X * clsA X R * Xᵀ) * (1 - Ch03.hat X) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one]
    have h1 : (X * clsA X R * Xᵀ) * Ch03.hat X = X * clsA X R * (Xᵀ * Ch03.hat X) := by
      simp only [Matrix.mul_assoc]
    rw [h1, hXtP, sub_self]
  have hPR_idem : (X * clsA X R * Xᵀ) * (X * clsA X R * Xᵀ) = X * clsA X R * Xᵀ := by
    calc (X * clsA X R * Xᵀ) * (X * clsA X R * Xᵀ)
        = X * (clsA X R * (Xᵀ * X) * clsA X R) * Xᵀ := by simp only [Matrix.mul_assoc]
      _ = X * clsA X R * Xᵀ := by rw [clsA_mul_gram_mul_clsA hX hR]
  have hp4_idem : clsResidMaker X R * clsResidMaker X R = clsResidMaker X R := by
    dsimp only [clsResidMaker]
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      hMP_idem, hcross_lr, hcross_rl, hPR_idem, add_zero, zero_add]
  -- Part 5
  have htr_P : (Ch03.hat X).trace = (k : ℝ) := by
    dsimp only [Ch03.hat]
    rw [Matrix.trace_mul_comm (X * (Xᵀ * X)⁻¹) Xᵀ, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hdG, Matrix.trace_one, Fintype.card_fin]
  have htr_PR : (X * clsA X R * Xᵀ).trace = (q : ℝ) := by
    rw [Matrix.trace_mul_comm (X * clsA X R) Xᵀ, ← Matrix.mul_assoc,
      Matrix.trace_mul_comm (Xᵀ * X) (clsA X R)]
    have hAG : clsA X R * (Xᵀ * X) =
        ((Xᵀ * X)⁻¹ * R * (Rᵀ * (Xᵀ * X)⁻¹ * R)⁻¹) * Rᵀ := by
      dsimp only [clsA]
      rw [Matrix.mul_assoc _ _ (Xᵀ * X), Matrix.nonsing_inv_mul _ hdG, Matrix.mul_one]
    rw [hAG, Matrix.trace_mul_comm _ Rᵀ]
    have hHH : Rᵀ * ((Xᵀ * X)⁻¹ * R * (Rᵀ * (Xᵀ * X)⁻¹ * R)⁻¹) =
        (Rᵀ * (Xᵀ * X)⁻¹ * R) * (Rᵀ * (Xᵀ * X)⁻¹ * R)⁻¹ := by
      simp only [Matrix.mul_assoc]
    rw [hHH, Matrix.mul_nonsing_inv _ hdH, Matrix.trace_one, Fintype.card_fin]
  have hp5 : (clsResidMaker X R).trace = (n : ℝ) - (k : ℝ) + (q : ℝ) := by
    dsimp only [clsResidMaker]
    rw [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, htr_P, htr_PR]
  exact ⟨hp1, hp2, hp3, ⟨hp4_symm, hp4_idem⟩, hp5⟩

/-! ### Theorems 8.2, 8.3, 8.4 & Result 8.4 (Moments and Hausman) -/

private lemma covMatrix_affine_mulVec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n k : ℕ} (a : Fin k → ℝ) (L : Matrix (Fin k) (Fin n) ℝ)
    {e : Ω → EuclideanSpace ℝ (Fin n)} (he : MemLp e 2 P) :
    covMatrix (fun ω => WithLp.toLp 2 (a + L *ᵥ (e ω).ofLp)) P =
      L * covMatrix e P * Lᵀ := by
  have he_i : ∀ r : Fin n, MemLp (fun ω => e ω r) 2 P := he.eval_piLp
  ext i j
  have hLi : ∀ r : Fin n, MemLp (fun ω => L i r * e ω r) 2 P :=
    fun r => (he_i r).const_mul (L i r)
  have hLj : ∀ s : Fin n, MemLp (fun ω => L j s * e ω s) 2 P :=
    fun s => (he_i s).const_mul (L j s)
  have hsum_i_int : Integrable (fun ω => ∑ r : Fin n, L i r * e ω r) P :=
    integrable_finsetSum Finset.univ fun r _ => (hLi r).integrable one_le_two
  have hsum_j_int : Integrable (fun ω => ∑ s : Fin n, L j s * e ω s) P :=
    integrable_finsetSum Finset.univ fun s _ => (hLj s).integrable one_le_two
  have hmean_shift : ∀ (c₀ : ℝ) (f : Ω → ℝ), Integrable f P →
      ∀ ω, (c₀ + f ω) - (∫ ω', (c₀ + f ω') ∂P) = f ω - (∫ ω', f ω' ∂P) := by
    intro c₀ f hf ω
    rw [integral_add (integrable_const c₀) hf, integral_const, probReal_univ, smul_eq_mul, one_mul]
    ring
  have hcov_shift : cov[fun ω => a i + ∑ r : Fin n, L i r * e ω r,
        fun ω => a j + ∑ s : Fin n, L j s * e ω s; P] =
      cov[fun ω => ∑ r : Fin n, L i r * e ω r, fun ω => ∑ s : Fin n, L j s * e ω s; P] := by
    simp only [covariance]
    refine integral_congr_ae (ae_of_all P fun ω => ?_)
    dsimp only
    rw [hmean_shift (a i) (fun ω' => ∑ r : Fin n, L i r * e ω' r) hsum_i_int ω,
      hmean_shift (a j) (fun ω' => ∑ s : Fin n, L j s * e ω' s) hsum_j_int ω]
  simp only [covMatrix, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Pi.add_apply, Matrix.mulVec, dotProduct]
  change cov[fun ω => a i + ∑ r : Fin n, L i r * e ω r,
      fun ω => a j + ∑ s : Fin n, L j s * e ω s; P] = _
  rw [hcov_shift, covariance_fun_sum_fun_sum hLi hLj]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => ?_
  rw [covariance_const_mul_left, covariance_const_mul_right]
  ring

private lemma cls_linear_factor_cov {n k q : ℕ}
    {X : Matrix (Fin n) (Fin k) ℝ} {R : Matrix (Fin k) (Fin q) ℝ}
    (hX : Function.Injective X.mulVec) (hR : Function.Injective R.mulVec) :
    let L := ((Xᵀ * X)⁻¹ - clsA X R) * Xᵀ
    L * Lᵀ = (Xᵀ * X)⁻¹ - clsA X R := by
  dsimp only
  have hG : (Xᵀ * X).PosDef := (Ch03.posDef_transpose_mul_self_iff X).mpr hX
  have hdG : IsUnit (Xᵀ * X).det := (Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit
  have hGA : ((Xᵀ * X)⁻¹ - clsA X R)ᵀ = (Xᵀ * X)⁻¹ - clsA X R := by
    rw [Matrix.transpose_sub, inv_transpose_eq_of_posDef hG, clsA_transpose hX hR]
  calc (((Xᵀ * X)⁻¹ - clsA X R) * Xᵀ) * (((Xᵀ * X)⁻¹ - clsA X R) * Xᵀ)ᵀ
      = ((Xᵀ * X)⁻¹ - clsA X R) * (Xᵀ * X) * ((Xᵀ * X)⁻¹ - clsA X R) := by
          rw [Matrix.transpose_mul, Matrix.transpose_transpose, hGA]
          simp only [Matrix.mul_assoc]
    _ = ((Xᵀ * X)⁻¹ * (Xᵀ * X) - clsA X R * (Xᵀ * X)) * ((Xᵀ * X)⁻¹ - clsA X R) := by
          rw [Matrix.sub_mul]
    _ = (1 - clsA X R * (Xᵀ * X)) * ((Xᵀ * X)⁻¹ - clsA X R) := by
          rw [Matrix.nonsing_inv_mul _ hdG]
    _ = (Xᵀ * X)⁻¹ - clsA X R - clsA X R * ((Xᵀ * X) * (Xᵀ * X)⁻¹) +
          clsA X R * (Xᵀ * X) * clsA X R := by
          rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_assoc (clsA X R)]
          abel
    _ = (Xᵀ * X)⁻¹ - clsA X R := by
          rw [Matrix.mul_nonsing_inv _ hdG, Matrix.mul_one, clsA_mul_gram_mul_clsA hX hR]
          abel

private lemma integral_quadForm_of_spherical {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    {e : Ω → EuclideanSpace ℝ (Fin n)} {σ2 : ℝ}
    (he_L2 : MemLp e 2 P) (he_mean : ∫ ω, e ω ∂P = 0)
    (he_cov : covMatrix e P = σ2 • 1) :
    (∫ ω, (e ω).ofLp ⬝ᵥ (M *ᵥ (e ω).ofLp) ∂P) = σ2 * M.trace := by
  have he_i : ∀ i : Fin n, MemLp (fun ω => e ω i) 2 P := he_L2.eval_piLp
  have hmean_i : ∀ i : Fin n, ∫ ω, e ω i ∂P = 0 := by
    intro i
    have hi := eval_integral_piLp (fun j => (he_i j).integrable one_le_two) i
    rw [he_mean, PiLp.zero_apply] at hi
    exact hi.symm
  have hexp_ij : ∀ i j : Fin n, ∫ ω, e ω i * e ω j ∂P = if i = j then σ2 else 0 := by
    intro i j
    have hc := congrArg (fun C => C i j) he_cov
    rw [covMatrix_eq_integral_outer] at hc
    simp only [Matrix.of_apply, hmean_i i, hmean_i j, sub_zero, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at hc
    exact hc
  have hquad_eq : (fun ω => (e ω).ofLp ⬝ᵥ (M *ᵥ (e ω).ofLp)) =
      fun ω => ∑ i : Fin n, ∑ j : Fin n, M i j * (e ω i * e ω j) := by
    ext ω
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hterm_ij_int : ∀ i j : Fin n,
      Integrable (fun ω => M i j * (e ω i * e ω j)) P :=
    fun i j => ((he_i i).integrable_mul (he_i j)).const_mul (M i j)
  rw [hquad_eq, integral_finsetSum Finset.univ fun i _ =>
    integrable_finsetSum Finset.univ fun j _ => hterm_ij_int i j]
  have hinner : ∀ i : Fin n,
      (∫ ω, ∑ j : Fin n, M i j * (e ω i * e ω j) ∂P) = M i i * σ2 := by
    intro i
    rw [integral_finsetSum Finset.univ fun j _ => hterm_ij_int i j]
    simp only [integral_const_mul, hexp_ij i, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  simp_rw [hinner]
  simp [Matrix.trace, Matrix.diag, Finset.mul_sum, mul_comm]

/-- ECON Theorem 8.2.
Unbiasedness of CLS (fixed design): under `Function.Injective X.mulVec`,
`Function.Injective R.mulVec`, `Y ω = X *ᵥ β + e ω`, `Rᵀ *ᵥ β = c`, `Integrable e P`, and
`∫ ω, e ω ∂P = 0` (`[IsProbabilityMeasure P]`), `∫ ω, clsBeta X (Y ω) R c ∂P = β`. -/
theorem theorem_8_2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n k q : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (R : Matrix (Fin k) (Fin q) ℝ)
    (β : EuclideanSpace ℝ (Fin k)) (c : Fin q → ℝ)
    (e : Ω → EuclideanSpace ℝ (Fin n)) (Y : Ω → (Fin n → ℝ))
    (hX : Function.Injective X.mulVec) (hR : Function.Injective R.mulVec)
    (hY : ∀ ω, Y ω = X *ᵥ β.ofLp + (e ω).ofLp) (hβ : Rᵀ *ᵥ β.ofLp = c)
    (he_int : Integrable e P) (he_mean : ∫ ω, e ω ∂P = 0) :
    (∫ ω, WithLp.toLp 2 (clsBeta X (Y ω) R c) ∂P) = β := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    matrixToEuclideanCLMRect (((Xᵀ * X)⁻¹ - clsA X R) * Xᵀ)
  have hrep : ∀ ω, WithLp.toLp 2 (clsBeta X (Y ω) R c) = β + L (e ω) := by
    intro ω
    have hp2 := (theorem_8_1 X R β.ofLp c (e ω).ofLp (Y ω) hX hR (hY ω) hβ).2.1
    ext j
    have hj := congrFun hp2 j
    rw [Pi.sub_apply, sub_eq_iff_eq_add'] at hj
    simpa [L, ProbabilityTheory.ofLp_matrixToEuclideanCLMRect, Matrix.sub_mul] using hj
  simp_rw [hrep]
  rw [integral_add (integrable_const β) (L.integrable_comp he_int),
    integral_const, probReal_univ, one_smul, L.integral_comp_comm he_int, he_mean, map_zero,
    add_zero]

private lemma matrix_entry_measurable {α : Type*} [MeasurableSpace α] {d₁ d₂ : ℕ}
    {A : α → Matrix (Fin d₁) (Fin d₂) ℝ} (hA : Measurable A) (a : Fin d₁) (b : Fin d₂) :
    Measurable (fun x => A x a b) :=
  (measurable_pi_apply b).comp ((measurable_pi_apply a).comp hA)

/-- ECON Theorem 8.2.
Random-design conditional unbiasedness of CLS: for measurable `X : Ω → Matrix (Fin n) (Fin k) ℝ`
with `∀ᵐ ω ∂P, Function.Injective (X ω).mulVec`, `Function.Injective R.mulVec`, `Rᵀ *ᵥ β = c`,
`Integrable e P`, `Integrable βcls P`, and strict exogeneity `P[e | σ(X)] =ᵐ[P] 0`,
`P[βcls | σ(X)] =ᵐ[P] fun _ => β`. -/
theorem theorem_8_2_condExp {Ω : Type*} [m₀ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n k q : ℕ}
    (X : Ω → Matrix (Fin n) (Fin k) ℝ) (hX_meas : Measurable X)
    (R : Matrix (Fin k) (Fin q) ℝ) (β : EuclideanSpace ℝ (Fin k)) (c : Fin q → ℝ)
    (e : Ω → EuclideanSpace ℝ (Fin n)) (Y : Ω → (Fin n → ℝ))
    (hX_rank : ∀ᵐ ω ∂P, Function.Injective (X ω).mulVec)
    (hR : Function.Injective R.mulVec)
    (hY : ∀ ω, Y ω = (X ω) *ᵥ β.ofLp + (e ω).ofLp)
    (hβ : Rᵀ *ᵥ β.ofLp = c)
    (he_int : Integrable e P)
    (hcls_int : Integrable (fun ω => WithLp.toLp 2 (clsBeta (X ω) (Y ω) R c)) P)
    (hcef : P[e | MeasurableSpace.comap X inferInstance] =ᵐ[P] 0) :
    P[fun ω => WithLp.toLp 2 (clsBeta (X ω) (Y ω) R c) |
      MeasurableSpace.comap X inferInstance] =ᵐ[P] fun _ => β := by
  have hmX : MeasurableSpace.comap X inferInstance ≤ m₀ := hX_meas.comap_le
  have : SigmaFinite (P.trim hmX) := inferInstance
  let Lmat : Matrix (Fin n) (Fin k) ℝ → Matrix (Fin k) (Fin n) ℝ :=
    fun M => ((Mᵀ * M)⁻¹ - clsA M R) * Mᵀ
  let vecToMatNM : EuclideanSpace ℝ (Fin n × Fin k) → Matrix (Fin n) (Fin k) ℝ :=
    fun v => Matrix.of fun a b => v (a, b)
  have hvm_cont : Continuous vecToMatNM :=
    continuous_pi fun a => continuous_pi fun b => PiLp.continuous_apply 2 _ (a, b)
  let matToVecNM : Matrix (Fin n) (Fin k) ℝ → EuclideanSpace ℝ (Fin n × Fin k) :=
    fun M => WithLp.toLp 2 fun p => M p.1 p.2
  have hmv_meas : Measurable matToVecNM :=
    (PiLp.continuous_toLp 2 _).measurable.comp
      (Measurable.of_eval fun p => matrix_entry_measurable measurable_id p.1 p.2)
  have hinv_cont_meas : ∀ {d : ℕ} (F : EuclideanSpace ℝ (Fin n × Fin k) → Matrix (Fin d) (Fin d) ℝ),
      Continuous F → Measurable (fun v => (F v)⁻¹) := by
    intro d F hF
    refine Measurable.of_eval fun a => Measurable.of_eval fun b => ?_
    have heq : (fun v => (F v)⁻¹ a b) = fun v => ((F v).det)⁻¹ * (F v).adjugate a b := by
      ext v; simp [Matrix.inv_def, Ring.inverse_eq_inv]
    rw [heq]
    exact hF.matrix_det.measurable.inv.mul
      (((continuous_apply b).comp ((continuous_apply a).comp hF.matrix_adjugate)).measurable)
  have hL_on_vec : Measurable (fun v => Lmat (vecToMatNM v)) := by
    have hG_cont : Continuous (fun v => (vecToMatNM v)ᵀ * vecToMatNM v) :=
      hvm_cont.matrix_transpose.matrix_mul hvm_cont
    have hGinv_meas : Measurable (fun v => ((vecToMatNM v)ᵀ * vecToMatNM v)⁻¹) :=
      hinv_cont_meas _ hG_cont
    let vecToMatKK : EuclideanSpace ℝ (Fin k × Fin k) → Matrix (Fin k) (Fin k) ℝ :=
      fun w => Matrix.of fun a b => w (a, b)
    have hvkk_cont : Continuous vecToMatKK :=
      continuous_pi fun a => continuous_pi fun b => PiLp.continuous_apply 2 _ (a, b)
    let Ginv_vec : EuclideanSpace ℝ (Fin n × Fin k) → EuclideanSpace ℝ (Fin k × Fin k) :=
      fun v => WithLp.toLp 2 fun p => ((vecToMatNM v)ᵀ * vecToMatNM v)⁻¹ p.1 p.2
    have hGinv_vec_meas : Measurable Ginv_vec :=
      (PiLp.continuous_toLp 2 _).measurable.comp
        (Measurable.of_eval fun p => matrix_entry_measurable hGinv_meas p.1 p.2)
    have hH_cont : Continuous (fun w => Rᵀ * vecToMatKK w * R) :=
      (continuous_const.matrix_mul hvkk_cont).matrix_mul continuous_const
    have hHinv_entry : ∀ a b : Fin q,
        Measurable (fun w : EuclideanSpace ℝ (Fin k × Fin k) => (Rᵀ * vecToMatKK w * R)⁻¹ a b) := by
      intro a b
      have heq : (fun w => (Rᵀ * vecToMatKK w * R)⁻¹ a b) =
          fun w => ((Rᵀ * vecToMatKK w * R).det)⁻¹ * (Rᵀ * vecToMatKK w * R).adjugate a b := by
        ext w; simp [Matrix.inv_def, Ring.inverse_eq_inv]
      rw [heq]
      exact hH_cont.matrix_det.measurable.inv.mul
        (((continuous_apply b).comp ((continuous_apply a).comp hH_cont.matrix_adjugate)).measurable)
    have hHinv_meas : Measurable (fun v => (Rᵀ * ((vecToMatNM v)ᵀ * vecToMatNM v)⁻¹ * R)⁻¹) := by
      refine Measurable.of_eval fun a => Measurable.of_eval fun b => ?_
      have heq : (fun v => (Rᵀ * ((vecToMatNM v)ᵀ * vecToMatNM v)⁻¹ * R)⁻¹ a b) =
          (fun w => (Rᵀ * vecToMatKK w * R)⁻¹ a b) ∘ Ginv_vec := by
        ext v; dsimp only [Function.comp_apply]
        have h1 : vecToMatKK (Ginv_vec v) = ((vecToMatNM v)ᵀ * vecToMatNM v)⁻¹ := by ext r s; rfl
        rw [h1]
      rw [heq]
      exact (hHinv_entry a b).comp hGinv_vec_meas
    refine Measurable.of_eval fun j => Measurable.of_eval fun i => ?_
    -- Express Lmat (vecToMatNM v) j i explicitly as finite sums/products of measurable real functions
    have ginv : ∀ a b : Fin k, Measurable (fun v => ((vecToMatNM v)ᵀ * vecToMatNM v)⁻¹ a b) :=
      fun a b => matrix_entry_measurable hGinv_meas a b
    have hinv : ∀ a b : Fin q,
        Measurable (fun v => (Rᵀ * ((vecToMatNM v)ᵀ * vecToMatNM v)⁻¹ * R)⁻¹ a b) :=
      fun a b => matrix_entry_measurable hHinv_meas a b
    have hA_entry : ∀ a b : Fin k, Measurable (fun v => clsA (vecToMatNM v) R a b) := by
      intro a b
      dsimp only [clsA]
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.measurable_sum Finset.univ fun c₄ _ =>
        (Finset.measurable_sum Finset.univ fun c₃ _ =>
          (Finset.measurable_sum Finset.univ fun c₂ _ =>
            (Finset.measurable_sum Finset.univ fun c₁ _ =>
              (ginv a c₁).mul measurable_const).mul (hinv c₂ c₃)).mul
            measurable_const).mul (ginv c₄ b)
    dsimp only [Lmat]
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.transpose_apply]
    exact Finset.measurable_sum Finset.univ fun c₁ _ =>
      ((ginv j c₁).sub (hA_entry j c₁)).mul
        ((PiLp.continuous_apply 2 _ (i, c₁)).measurable)
  have hL_meas : Measurable Lmat := by
    have heq : Lmat = (fun v => Lmat (vecToMatNM v)) ∘ matToVecNM := by
      ext M j i
      dsimp only [Function.comp_apply]
      have h1 : vecToMatNM (matToVecNM M) = M := by ext r s; rfl
      rw [h1]
    rw [heq]
    exact hL_on_vec.comp hmv_meas
  let l1Bound : Matrix (Fin k) (Fin n) ℝ → ℝ :=
    fun A => ∑ a : Fin k, ∑ b : Fin n, |A a b|
  have hl1_meas : Measurable l1Bound :=
    Finset.measurable_sum Finset.univ fun a _ =>
      Finset.measurable_sum Finset.univ fun b _ =>
        (matrix_entry_measurable measurable_id a b).abs
  have hl1_entry_le : ∀ (A : Matrix (Fin k) (Fin n) ℝ) (j : Fin k) (i : Fin n),
      |A j i| ≤ l1Bound A := by
    intro A j i
    calc |A j i|
        ≤ ∑ b : Fin n, |A j b| :=
          Finset.single_le_sum (fun b _ => abs_nonneg (A j b)) (Finset.mem_univ i)
      _ ≤ ∑ a : Fin k, ∑ b : Fin n, |A a b| :=
          Finset.single_le_sum
            (fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg (A a b)) (Finset.mem_univ j)
  have he_coord_int : ∀ i : Fin n, Integrable (fun ω => e ω i) P :=
    fun i => (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).integrable_comp he_int
  have he_coord_cef : ∀ i : Fin n,
      P[fun ω => e ω i | MeasurableSpace.comap X inferInstance] =ᵐ[P] 0 := by
    intro i
    let πi : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i
    have hcomp := πi.comp_condExp_comm he_int (m := MeasurableSpace.comap X inferInstance)
    have hcomp' : P[fun ω => e ω i | MeasurableSpace.comap X inferInstance] =ᵐ[P]
        fun ω => πi (P[e | MeasurableSpace.comap X inferInstance] ω) := hcomp.symm
    refine hcomp'.trans ?_
    filter_upwards [hcef] with ω hω
    change πi (P[e | MeasurableSpace.comap X inferInstance] ω) = 0
    have h0 : P[e | MeasurableSpace.comap X inferInstance] ω = 0 := hω
    rw [h0, map_zero]
  have hdiff_int : Integrable (fun ω => WithLp.toLp 2 (clsBeta (X ω) (Y ω) R c) - β) P :=
    hcls_int.sub (integrable_const β)
  have hcoord : ∀ j : Fin k,
      P[fun ω => clsBeta (X ω) (Y ω) R c j - β j | MeasurableSpace.comap X inferInstance] =ᵐ[P]
        0 := by
    intro j
    have hj_int : Integrable (fun ω => clsBeta (X ω) (Y ω) R c j - β j) P :=
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ).integrable_comp hdiff_int
    have hj_ae : (fun ω => clsBeta (X ω) (Y ω) R c j - β j) =ᵐ[P]
        fun ω => ∑ i : Fin n, Lmat (X ω) j i * e ω i := by
      filter_upwards [hX_rank] with ω hω
      have hp2 := (theorem_8_1 (X ω) R β.ofLp c (e ω).ofLp (Y ω) hω hR (hY ω) hβ).2.1
      simpa [Lmat, Matrix.sub_mul, Matrix.mulVec, dotProduct] using congrFun hp2 j
    have hsum_int : Integrable (fun ω => ∑ i : Fin n, Lmat (X ω) j i * e ω i) P :=
      hj_int.congr hj_ae
    refine (condExp_congr_ae hj_ae).trans ?_
    refine (ae_eq_condExp_of_forall_setIntegral_eq hmX hsum_int
      (fun _ _ _ => integrableOn_zero) (fun A hA _ => ?_) aestronglyMeasurable_const).symm
    rw [integral_zero]
    obtain ⟨B, hB_meas, rfl⟩ := hA
    let g : Ω → ℝ := (X ⁻¹' B).indicator (fun ω => ∑ i : Fin n, Lmat (X ω) j i * e ω i)
    have hg_int : Integrable g P := hsum_int.indicator (hX_meas hB_meas)
    let S_ω : ℕ → Set Ω := fun M => {ω : Ω | l1Bound (Lmat (X ω)) ≤ (M : ℝ)}
    let trunc : ℕ → Ω → ℝ := fun M => (S_ω M).indicator g
    have htrunc_zero : ∀ M : ℕ, ∫ ω, trunc M ω ∂P = 0 := by
      intro M
      let S_M : Set (Matrix (Fin n) (Fin k) ℝ) :=
        {Mat | l1Bound (Lmat Mat) ≤ (M : ℝ)} ∩ B
      let coeff : Fin n → Matrix (Fin n) (Fin k) ℝ → ℝ :=
        fun i => S_M.indicator (fun Mat => Lmat Mat j i)
      have hcoeff_meas : ∀ i : Fin n, Measurable (coeff i) := by
        intro i
        have hs : MeasurableSet S_M :=
          ((isClosed_le continuous_id continuous_const).measurableSet.preimage
            (hl1_meas.comp hL_meas)).inter hB_meas
        exact (matrix_entry_measurable hL_meas j i).indicator hs
      have hcoeff_bdd : ∀ (i : Fin n) (ω : Ω), ‖coeff i (X ω)‖ ≤ (M : ℝ) := by
        intro i ω
        dsimp only [coeff, S_M]
        by_cases hcond : X ω ∈ {Mat | l1Bound (Lmat Mat) ≤ (M : ℝ)} ∩ B
        · rw [Set.indicator_of_mem hcond, Real.norm_eq_abs]
          exact (hl1_entry_le (Lmat (X ω)) j i).trans hcond.1
        · rw [Set.indicator_of_notMem hcond]
          simp
      have hterm_int : ∀ i : Fin n, Integrable (fun ω => coeff i (X ω) * e ω i) P := by
        intro i
        exact Integrable.bdd_mul (he_coord_int i)
          ((hcoeff_meas i).comp hX_meas).aestronglyMeasurable
          (ae_of_all P (hcoeff_bdd i))
      have htrunc_eq : trunc M = fun ω => ∑ i : Fin n, coeff i (X ω) * e ω i := by
        ext ω
        dsimp only [trunc, S_ω, g, coeff, S_M]
        by_cases h1 : l1Bound (Lmat (X ω)) ≤ (M : ℝ) <;> by_cases h2 : X ω ∈ B
        · have hm : X ω ∈ {Mat | l1Bound (Lmat Mat) ≤ (M : ℝ)} ∩ B := ⟨h1, h2⟩
          have hw1 : ω ∈ {ω : Ω | l1Bound (Lmat (X ω)) ≤ (M : ℝ)} := h1
          have hw2 : ω ∈ X ⁻¹' B := h2
          rw [Set.indicator_of_mem hw1, Set.indicator_of_mem hw2]
          exact Finset.sum_congr rfl fun i _ => by rw [Set.indicator_of_mem hm]
        · have hm : X ω ∉ {Mat | l1Bound (Lmat Mat) ≤ (M : ℝ)} ∩ B := fun h => h2 h.2
          have hw1 : ω ∈ {ω : Ω | l1Bound (Lmat (X ω)) ≤ (M : ℝ)} := h1
          have hw2 : ω ∉ X ⁻¹' B := h2
          rw [Set.indicator_of_mem hw1, Set.indicator_of_notMem hw2]
          symm
          exact Finset.sum_eq_zero fun i _ => by rw [Set.indicator_of_notMem hm, zero_mul]
        · have hm : X ω ∉ {Mat | l1Bound (Lmat Mat) ≤ (M : ℝ)} ∩ B := fun h => h1 h.1
          have hw1 : ω ∉ {ω : Ω | l1Bound (Lmat (X ω)) ≤ (M : ℝ)} := h1
          rw [Set.indicator_of_notMem hw1]
          symm
          exact Finset.sum_eq_zero fun i _ => by rw [Set.indicator_of_notMem hm, zero_mul]
        · have hm : X ω ∉ {Mat | l1Bound (Lmat Mat) ≤ (M : ℝ)} ∩ B := fun h => h1 h.1
          have hw1 : ω ∉ {ω : Ω | l1Bound (Lmat (X ω)) ≤ (M : ℝ)} := h1
          rw [Set.indicator_of_notMem hw1]
          symm
          exact Finset.sum_eq_zero fun i _ => by rw [Set.indicator_of_notMem hm, zero_mul]
      rw [htrunc_eq, integral_finsetSum Finset.univ fun i _ => hterm_int i]
      have hterm_zero : ∀ i : Fin n, ∫ ω, coeff i (X ω) * e ω i ∂P = 0 := by
        intro i
        have hf_sm : StronglyMeasurable[MeasurableSpace.comap X inferInstance]
            (fun ω => coeff i (X ω)) :=
          ((hcoeff_meas i).comp
            (@Measurable.of_comap_le Ω (Matrix (Fin n) (Fin k) ℝ)
              (MeasurableSpace.comap X inferInstance) _ X le_rfl)).stronglyMeasurable
        have hpull := condExp_mul_of_stronglyMeasurable_left
          (m := MeasurableSpace.comap X inferInstance)
          hf_sm (hterm_int i) (he_coord_int i)
        have hce0 : P[fun ω => coeff i (X ω) * e ω i |
            MeasurableSpace.comap X inferInstance] =ᵐ[P] fun _ => 0 := by
          filter_upwards [hpull, he_coord_cef i] with ω h1 h2
          simp only [Pi.mul_apply, Pi.zero_apply] at h1 h2 ⊢
          exact h1.trans (by rw [h2, mul_zero])
        rw [← integral_condExp hmX, integral_congr_ae hce0, integral_zero]
      simp [hterm_zero]
    have htrunc_aem : ∀ M : ℕ, AEStronglyMeasurable (trunc M) P := by
      intro M
      have hs : MeasurableSet (S_ω M) :=
        (isClosed_le continuous_id continuous_const).measurableSet.preimage
          ((hl1_meas.comp hL_meas).comp hX_meas)
      exact hg_int.aestronglyMeasurable.indicator hs
    have htrunc_le : ∀ M : ℕ, ∀ᵐ ω ∂P, ‖trunc M ω‖ ≤ ‖g ω‖ :=
      fun M => ae_of_all P fun ω => norm_indicator_le_norm_self g ω
    have htrunc_lim : ∀ᵐ ω ∂P, Tendsto (fun M : ℕ => trunc M ω) atTop (𝓝 (g ω)) := by
      refine ae_of_all P fun ω => ?_
      obtain ⟨M₀, hM₀⟩ := exists_nat_ge (l1Bound (Lmat (X ω)))
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop M₀] with M hM
      have hle : ω ∈ S_ω M := hM₀.trans (Nat.cast_le.mpr hM)
      exact (Set.indicator_of_mem hle g).symm
    have hdct := tendsto_integral_of_dominated_convergence (fun ω => ‖g ω‖)
      htrunc_aem hg_int.norm htrunc_le htrunc_lim
    have hconst0 : Tendsto (fun M : ℕ => ∫ ω, trunc M ω ∂P) atTop (𝓝 0) := by
      simp [htrunc_zero]
    have hint_g0 : ∫ ω, g ω ∂P = 0 := tendsto_nhds_unique hdct hconst0
    simpa [g, integral_indicator (hX_meas hB_meas)] using hint_g0.symm
  -- Reassemble coordinates in EuclideanSpace ℝ (Fin k)
  have hdiff_zero : P[fun ω => WithLp.toLp 2 (clsBeta (X ω) (Y ω) R c) - β |
      MeasurableSpace.comap X inferInstance] =ᵐ[P] 0 := by
    have hproj : ∀ j : Fin k,
        (fun ω => P[fun ω' => WithLp.toLp 2 (clsBeta (X ω') (Y ω') R c) - β |
          MeasurableSpace.comap X inferInstance] ω j) =ᵐ[P] 0 := by
      intro j
      let πj : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ := EuclideanSpace.proj j
      have hc : (fun ω => πj (P[fun ω' => WithLp.toLp 2 (clsBeta (X ω') (Y ω') R c) - β |
          MeasurableSpace.comap X inferInstance] ω)) =ᵐ[P]
          P[fun ω' => clsBeta (X ω') (Y ω') R c j - β j |
            MeasurableSpace.comap X inferInstance] :=
        πj.comp_condExp_comm hdiff_int (m := MeasurableSpace.comap X inferInstance)
      exact hc.trans (hcoord j)
    filter_upwards [ae_all_iff.mpr hproj] with ω hω
    ext j
    exact hω j
  have hsub := condExp_sub hcls_int (integrable_const β) (MeasurableSpace.comap X inferInstance)
  have hconst_ce : P[fun _ : Ω => β | MeasurableSpace.comap X inferInstance] = fun _ => β :=
    condExp_const hmX β
  filter_upwards [hsub, hdiff_zero] with ω h1 h2
  have h3 : P[fun ω' => WithLp.toLp 2 (clsBeta (X ω') (Y ω') R c) |
      MeasurableSpace.comap X inferInstance] ω - β = 0 := by
    have h1' := h1
    rw [hconst_ce] at h1'
    simpa [Pi.sub_apply] using h1'.symm.trans h2
  exact sub_eq_zero.mp h3

/-- ECON Theorem 8.3.
Homoskedastic covariance matrix of CLS (fixed design): under the hypotheses of `Theorem 8.2`
together with `MemLp e 2 P` and `covMatrix e P = σ2 • 1`,
`covMatrix β̃_cls P = σ2 • ((Xᵀ * X)⁻¹ - clsA X R) = clsVarHomo X R σ2`. -/
theorem theorem_8_3 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n k q : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (R : Matrix (Fin k) (Fin q) ℝ)
    (β : EuclideanSpace ℝ (Fin k)) (c : Fin q → ℝ)
    (e : Ω → EuclideanSpace ℝ (Fin n)) (Y : Ω → (Fin n → ℝ)) {σ2 : ℝ}
    (hX : Function.Injective X.mulVec) (hR : Function.Injective R.mulVec)
    (hY : ∀ ω, Y ω = X *ᵥ β.ofLp + (e ω).ofLp) (hβ : Rᵀ *ᵥ β.ofLp = c)
    (he_L2 : MemLp e 2 P) (_he_mean : ∫ ω, e ω ∂P = 0)
    (he_cov : covMatrix e P = σ2 • 1) :
    covMatrix (fun ω => WithLp.toLp 2 (clsBeta X (Y ω) R c)) P = clsVarHomo X R σ2 := by
  let L : Matrix (Fin k) (Fin n) ℝ := ((Xᵀ * X)⁻¹ - clsA X R) * Xᵀ
  have hrep : (fun ω => WithLp.toLp 2 (clsBeta X (Y ω) R c)) =
      fun ω => WithLp.toLp 2 (β.ofLp + L *ᵥ (e ω).ofLp) := by
    ext ω j
    have hp2 := (theorem_8_1 X R β.ofLp c (e ω).ofLp (Y ω) hX hR (hY ω) hβ).2.1
    have hj := congrFun hp2 j
    rw [Pi.sub_apply, sub_eq_iff_eq_add'] at hj
    simpa [L, Matrix.sub_mul] using hj
  rw [hrep, covMatrix_affine_mulVec β.ofLp L he_L2, he_cov, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, cls_linear_factor_cov hX hR]
  rfl

/-- ECON Theorem 8.3.
`(Xᵀ X)⁻¹ - A` is positive semidefinite (so `V⁰_β̃ = σ² ((Xᵀ X)⁻¹ - A) ≥ 0` for `σ² ≥ 0`),
via `(Xᵀ X)⁻¹ - A = ((Xᵀ X)⁻¹ - A)ᵀ (Xᵀ X) ((Xᵀ X)⁻¹ - A)`. -/
theorem theorem_8_3_posSemidef {n k q : ℕ}
    (X : Matrix (Fin n) (Fin k) ℝ) (R : Matrix (Fin k) (Fin q) ℝ)
    (hX : Function.Injective X.mulVec) (hR : Function.Injective R.mulVec) :
    ((Xᵀ * X)⁻¹ - clsA X R).PosSemidef := by
  have hG : (Xᵀ * X).PosDef := (Ch03.posDef_transpose_mul_self_iff X).mpr hX
  have hH : (Rᵀ * (Xᵀ * X)⁻¹ * R).PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hG.inv.conjTranspose_mul_mul_same hR
  have hdG : IsUnit (Xᵀ * X).det := (Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit
  have hdH : IsUnit (Rᵀ * (Xᵀ * X)⁻¹ * R).det := (Matrix.isUnit_iff_isUnit_det _).mp hH.isUnit
  have hGinvT : ((Xᵀ * X)⁻¹)ᵀ = (Xᵀ * X)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hG.isHermitian.isSymm.eq]
  have hHinvT : ((Rᵀ * (Xᵀ * X)⁻¹ * R)⁻¹)ᵀ = (Rᵀ * (Xᵀ * X)⁻¹ * R)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hH.isHermitian.isSymm.eq]
  have hA_symm : (clsA X R)ᵀ = clsA X R := by
    dsimp only [clsA]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hGinvT]
    have hH_tr : ((Rᵀ * ((Xᵀ * X)⁻¹ * R))⁻¹)ᵀ = (Rᵀ * (Xᵀ * X)⁻¹ * R)⁻¹ := by
      rw [← Matrix.mul_assoc Rᵀ, hHinvT]
    simp only [Matrix.mul_assoc] at hH_tr ⊢
    rw [hH_tr]
  have hAGA : clsA X R * (Xᵀ * X) * clsA X R = clsA X R := by
    dsimp only [clsA]
    set G := Xᵀ * X
    set H := Rᵀ * G⁻¹ * R
    calc ((G⁻¹ * R * H⁻¹ * Rᵀ * G⁻¹) * G) * (G⁻¹ * R * H⁻¹ * Rᵀ * G⁻¹)
        = G⁻¹ * R * H⁻¹ * Rᵀ * (G⁻¹ * G) * G⁻¹ * R * H⁻¹ * Rᵀ * G⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = G⁻¹ * R * H⁻¹ * (Rᵀ * G⁻¹ * R) * H⁻¹ * Rᵀ * G⁻¹ := by
            rw [Matrix.nonsing_inv_mul G hdG, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = G⁻¹ * R * (H⁻¹ * H) * H⁻¹ * Rᵀ * G⁻¹ := by
            simp only [H, Matrix.mul_assoc]
      _ = G⁻¹ * R * H⁻¹ * Rᵀ * G⁻¹ := by
            rw [Matrix.nonsing_inv_mul H hdH, Matrix.mul_one]
  have hsymm : ((Xᵀ * X)⁻¹ - clsA X R)ᵀ = (Xᵀ * X)⁻¹ - clsA X R := by
    rw [Matrix.transpose_sub, hGinvT, hA_symm]
  have hid : ((Xᵀ * X)⁻¹ - clsA X R) * (Xᵀ * X) * ((Xᵀ * X)⁻¹ - clsA X R) =
      (Xᵀ * X)⁻¹ - clsA X R := by
    calc ((Xᵀ * X)⁻¹ - clsA X R) * (Xᵀ * X) * ((Xᵀ * X)⁻¹ - clsA X R)
        = ((Xᵀ * X)⁻¹ * (Xᵀ * X) - clsA X R * (Xᵀ * X)) * ((Xᵀ * X)⁻¹ - clsA X R) := by
            rw [Matrix.sub_mul]
      _ = (1 - clsA X R * (Xᵀ * X)) * ((Xᵀ * X)⁻¹ - clsA X R) := by
            rw [Matrix.nonsing_inv_mul _ hdG]
      _ = (Xᵀ * X)⁻¹ - clsA X R - clsA X R * ((Xᵀ * X) * (Xᵀ * X)⁻¹) +
            clsA X R * (Xᵀ * X) * clsA X R := by
            rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_assoc (clsA X R)]
            abel
      _ = (Xᵀ * X)⁻¹ - clsA X R := by
            rw [Matrix.mul_nonsing_inv _ hdG, Matrix.mul_one, hAGA]
            abel
  have hpsd := hG.posSemidef.conjTranspose_mul_mul_same ((Xᵀ * X)⁻¹ - clsA X R)
  rw [conjTranspose_eq_transpose_of_trivial, hsymm, hid] at hpsd
  exact hpsd

/-- ECON Theorem 8.3.
The null space of `(Xᵀ X)⁻¹ - A` is exactly `col(R)`. -/
theorem theorem_8_3_mulVec_eq_zero_iff {n k q : ℕ}
    (X : Matrix (Fin n) (Fin k) ℝ) (R : Matrix (Fin k) (Fin q) ℝ)
    (hX : Function.Injective X.mulVec) (hR : Function.Injective R.mulVec) (v : Fin k → ℝ) :
    ((Xᵀ * X)⁻¹ - clsA X R) *ᵥ v = 0 ↔ ∃ w : Fin q → ℝ, v = R *ᵥ w := by
  have hG : (Xᵀ * X).PosDef := (Ch03.posDef_transpose_mul_self_iff X).mpr hX
  have hH : (Rᵀ * (Xᵀ * X)⁻¹ * R).PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hG.inv.conjTranspose_mul_mul_same hR
  have hdG : IsUnit (Xᵀ * X).det := (Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit
  have hdH : IsUnit (Rᵀ * (Xᵀ * X)⁻¹ * R).det := (Matrix.isUnit_iff_isUnit_det _).mp hH.isUnit
  constructor
  · intro h
    refine ⟨((Rᵀ * (Xᵀ * X)⁻¹ * R)⁻¹ * Rᵀ * (Xᵀ * X)⁻¹) *ᵥ v, ?_⟩
    have h1 : (Xᵀ * X)⁻¹ *ᵥ v = clsA X R *ᵥ v := by
      rw [Matrix.sub_mulVec, sub_eq_zero] at h
      exact h
    have h2 := congrArg (fun z => (Xᵀ * X) *ᵥ z) h1
    simp only [Matrix.mulVec_mulVec, clsA, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdG,
      Matrix.one_mulVec, Matrix.one_mul] at h2
    rw [Matrix.mulVec_mulVec]
    simpa only [← Matrix.mul_assoc] using h2
  · rintro ⟨w, rfl⟩
    have hzero : ((Xᵀ * X)⁻¹ - clsA X R) * R = 0 := by
      dsimp only [clsA]
      rw [Matrix.sub_mul]
      have hc : (Xᵀ * X)⁻¹ * R * (Rᵀ * (Xᵀ * X)⁻¹ * R)⁻¹ * Rᵀ * (Xᵀ * X)⁻¹ * R =
          (Xᵀ * X)⁻¹ * R := by
        calc (Xᵀ * X)⁻¹ * R * (Rᵀ * (Xᵀ * X)⁻¹ * R)⁻¹ * Rᵀ * (Xᵀ * X)⁻¹ * R
            = (Xᵀ * X)⁻¹ * R * ((Rᵀ * (Xᵀ * X)⁻¹ * R)⁻¹ * (Rᵀ * (Xᵀ * X)⁻¹ * R)) := by
              simp only [Matrix.mul_assoc]
          _ = (Xᵀ * X)⁻¹ * R := by
              rw [Matrix.nonsing_inv_mul _ hdH, Matrix.mul_one]
      rw [hc, sub_self]
    rw [Matrix.mulVec_mulVec, hzero, Matrix.zero_mulVec]

/-- ECON Theorem 8.4.
Unbiasedness of `s²_cls` and `V̂⁰_β̃` (fixed design): under the hypotheses of `Theorem 8.3`
and `1 ≤ n - k + q`, `∫ ω, clsSSq X (Y ω) R c ∂P = σ2` and
`∫ ω, clsVarHatHomo X (Y ω) R c ∂P = clsVarHomo X R σ2`. -/
theorem theorem_8_4 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n k q : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (R : Matrix (Fin k) (Fin q) ℝ)
    (β : EuclideanSpace ℝ (Fin k)) (c : Fin q → ℝ)
    (e : Ω → EuclideanSpace ℝ (Fin n)) (Y : Ω → (Fin n → ℝ)) {σ2 : ℝ}
    (hX : Function.Injective X.mulVec) (hR : Function.Injective R.mulVec)
    (hY : ∀ ω, Y ω = X *ᵥ β.ofLp + (e ω).ofLp) (hβ : Rᵀ *ᵥ β.ofLp = c)
    (he_L2 : MemLp e 2 P) (he_mean : ∫ ω, e ω ∂P = 0)
    (he_cov : covMatrix e P = σ2 • 1)
    (hdof : 1 ≤ n - k + q) :
    (∫ ω, clsSSq X (Y ω) R c ∂P) = σ2 ∧
      (∫ ω, clsVarHatHomo X (Y ω) R c ∂P) = clsVarHomo X R σ2 := by
  have hkn : k ≤ n := card_le_of_injective_mulVec hX
  have hdof_cast : (n : ℝ) - (k : ℝ) + (q : ℝ) = ((n - k + q : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_sub hkn]
  have hdof_pos : (0 : ℝ) < (n : ℝ) - (k : ℝ) + (q : ℝ) := by
    rw [hdof_cast]
    exact_mod_cast (show 0 < n - k + q by omega)
  set M := clsResidMaker X R
  have h81_45 : (Mᵀ = M ∧ M * M = M) ∧ M.trace = (n : ℝ) - (k : ℝ) + (q : ℝ) := by
    have ht := theorem_8_1 X R β.ofLp c 0 (X *ᵥ β.ofLp + 0) hX hR rfl hβ
    exact ⟨ht.2.2.2.1, ht.2.2.2.2⟩
  have hssq_eq : ∀ ω, clsSSq X (Y ω) R c =
      ((e ω).ofLp ⬝ᵥ (M *ᵥ (e ω).ofLp)) / ((n : ℝ) - (k : ℝ) + (q : ℝ)) := by
    intro ω
    have hp3 := (theorem_8_1 X R β.ofLp c (e ω).ofLp (Y ω) hX hR (hY ω) hβ).2.2.1
    dsimp only [clsSSq]
    congr 1
    calc (∑ i : Fin n, (clsResid X (Y ω) R c i) ^ 2)
        = clsResid X (Y ω) R c ⬝ᵥ clsResid X (Y ω) R c := by simp [dotProduct, sq]
      _ = (M *ᵥ (e ω).ofLp) ⬝ᵥ (M *ᵥ (e ω).ofLp) := by rw [hp3]
      _ = (e ω).ofLp ⬝ᵥ ((Mᵀ * M) *ᵥ (e ω).ofLp) := by
          rw [mulVec_dotProduct_eq, Matrix.mulVec_mulVec]
      _ = (e ω).ofLp ⬝ᵥ (M *ᵥ (e ω).ofLp) := by rw [h81_45.1.1, h81_45.1.2]
  have hssq_mean : (∫ ω, clsSSq X (Y ω) R c ∂P) = σ2 := by
    simp_rw [hssq_eq, div_eq_mul_inv]
    rw [integral_mul_const, integral_quadForm_of_spherical M he_L2 he_mean he_cov, h81_45.2,
      mul_assoc, mul_inv_cancel₀ hdof_pos.ne', mul_one]
  refine ⟨hssq_mean, ?_⟩
  dsimp only [clsVarHatHomo, clsVarHomo]
  rw [integral_smul_const, hssq_mean]

/-- ECON Result (8.4 finite-sample Hausman Equality).
Under the hypotheses of `Theorem 8.3`, the covariance of the OLS-CLS difference equals the
difference of their covariance matrices (`σ2 • clsA X R`), which is positive semidefinite, so
`clsVarHomo X R σ2 ≤ σ2 • (Xᵀ * X)⁻¹` in the Loewner partial order (no normality required). -/
theorem result_8_4_finite_sample_hausman_equality {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n k q : ℕ}
    (X : Matrix (Fin n) (Fin k) ℝ) (R : Matrix (Fin k) (Fin q) ℝ)
    (β : EuclideanSpace ℝ (Fin k)) (c : Fin q → ℝ)
    (e : Ω → EuclideanSpace ℝ (Fin n)) (Y : Ω → (Fin n → ℝ)) {σ2 : ℝ}
    (hX : Function.Injective X.mulVec) (hR : Function.Injective R.mulVec)
    (hY : ∀ ω, Y ω = X *ᵥ β.ofLp + (e ω).ofLp) (hβ : Rᵀ *ᵥ β.ofLp = c)
    (he_L2 : MemLp e 2 P) (he_mean : ∫ ω, e ω ∂P = 0)
    (he_cov : covMatrix e P = σ2 • 1) :
    let βols := fun ω => WithLp.toLp 2 (Ch03.olsCoef X (Y ω))
    let βcls := fun ω => WithLp.toLp 2 (clsBeta X (Y ω) R c)
    covMatrix (fun ω => βols ω - βcls ω) P = covMatrix βols P - covMatrix βcls P ∧
      covMatrix (fun ω => βols ω - βcls ω) P = σ2 • clsA X R ∧
      (σ2 • clsA X R).PosSemidef ∧
      clsVarHomo X R σ2 ≤ σ2 • (Xᵀ * X)⁻¹ := by
  dsimp only
  have hG : (Xᵀ * X).PosDef := (Ch03.posDef_transpose_mul_self_iff X).mpr hX
  have hdG : IsUnit (Xᵀ * X).det := (Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit
  have hols_rep : (fun ω => WithLp.toLp 2 (Ch03.olsCoef X (Y ω))) =
      fun ω => WithLp.toLp 2 (β.ofLp + ((Xᵀ * X)⁻¹ * Xᵀ) *ᵥ (e ω).ofLp) := by
    ext ω j
    rw [hY ω, Ch03.olsCoef_linear_model hG β.ofLp (e ω).ofLp, Matrix.mulVec_mulVec]
  have hols_cov : covMatrix (fun ω => WithLp.toLp 2 (Ch03.olsCoef X (Y ω))) P =
      σ2 • (Xᵀ * X)⁻¹ := by
    rw [hols_rep, covMatrix_affine_mulVec β.ofLp ((Xᵀ * X)⁻¹ * Xᵀ) he_L2, he_cov,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.transpose_mul,
      Matrix.transpose_transpose, inv_transpose_eq_of_posDef hG]
    have h1 : (Xᵀ * X)⁻¹ * Xᵀ * (X * (Xᵀ * X)⁻¹) =
        ((Xᵀ * X)⁻¹ * (Xᵀ * X)) * (Xᵀ * X)⁻¹ := by simp only [Matrix.mul_assoc]
    rw [h1, Matrix.nonsing_inv_mul _ hdG, Matrix.one_mul]
  have hcls_cov := theorem_8_3 X R β c e Y hX hR hY hβ he_L2 he_mean he_cov
  have hdiff_rep : (fun ω => WithLp.toLp 2 (Ch03.olsCoef X (Y ω)) -
        WithLp.toLp 2 (clsBeta X (Y ω) R c)) =
      fun ω => WithLp.toLp 2 (0 + (clsA X R * Xᵀ) *ᵥ (e ω).ofLp) := by
    ext ω j
    have hols_j : Ch03.olsCoef X (Y ω) - β.ofLp = ((Xᵀ * X)⁻¹ * Xᵀ) *ᵥ (e ω).ofLp := by
      rw [hY ω, Ch03.olsCoef_linear_model hG β.ofLp (e ω).ofLp, add_sub_cancel_left,
        Matrix.mulVec_mulVec]
    have hp2 := (theorem_8_1 X R β.ofLp c (e ω).ofLp (Y ω) hX hR (hY ω) hβ).2.1
    have hsub : Ch03.olsCoef X (Y ω) - clsBeta X (Y ω) R c =
        (Ch03.olsCoef X (Y ω) - β.ofLp) - (clsBeta X (Y ω) R c - β.ofLp) := by abel
    have hj := congrFun hsub j
    rw [hols_j, hp2, ← Matrix.sub_mulVec] at hj
    have hmat : (Xᵀ * X)⁻¹ * Xᵀ - ((Xᵀ * X)⁻¹ * Xᵀ - clsA X R * Xᵀ) = clsA X R * Xᵀ := by abel
    rw [hmat] at hj
    simpa using hj
  have hdiff_cov : covMatrix (fun ω => WithLp.toLp 2 (Ch03.olsCoef X (Y ω)) -
        WithLp.toLp 2 (clsBeta X (Y ω) R c)) P = σ2 • clsA X R := by
    rw [hdiff_rep, covMatrix_affine_mulVec 0 (clsA X R * Xᵀ) he_L2, he_cov,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.transpose_mul,
      Matrix.transpose_transpose, clsA_transpose hX hR]
    have h1 : clsA X R * Xᵀ * (X * clsA X R) = clsA X R * (Xᵀ * X) * clsA X R := by
      simp only [Matrix.mul_assoc]
    rw [h1, clsA_mul_gram_mul_clsA hX hR]
  have hcov_eq : covMatrix (fun ω => WithLp.toLp 2 (Ch03.olsCoef X (Y ω))) P -
      covMatrix (fun ω => WithLp.toLp 2 (clsBeta X (Y ω) R c)) P = σ2 • clsA X R := by
    rw [hols_cov, hcls_cov]
    dsimp only [clsVarHomo]
    rw [← smul_sub, sub_sub_cancel]
  have hA_psd : (σ2 • clsA X R).PosSemidef := by
    rw [← hdiff_cov]
    have hmem : MemLp (fun ω => WithLp.toLp 2 (0 + (clsA X R * Xᵀ) *ᵥ (e ω).ofLp)) 2 P := by
      have heq : (fun ω => WithLp.toLp 2 (0 + (clsA X R * Xᵀ) *ᵥ (e ω).ofLp)) =
          fun ω => matrixToEuclideanCLMRect (clsA X R * Xᵀ) (e ω) := by
        ext ω j; simp [ProbabilityTheory.ofLp_matrixToEuclideanCLMRect]
      rw [heq]
      exact (matrixToEuclideanCLMRect (clsA X R * Xᵀ)).comp_memLp' he_L2
    rw [hdiff_rep]
    exact covMatrix_posSemidef hmem
  have hloewner : clsVarHomo X R σ2 ≤ σ2 • (Xᵀ * X)⁻¹ := by
    rw [Matrix.le_iff]
    have hsub_eq : σ2 • (Xᵀ * X)⁻¹ - clsVarHomo X R σ2 = σ2 • clsA X R := by
      dsimp only [clsVarHomo]
      rw [← smul_sub, sub_sub_cancel]
    rwa [hsub_eq]
  exact ⟨hdiff_cov.trans hcov_eq.symm, hdiff_cov, hA_psd, hloewner⟩

/-! ### Theorem 8.5 (Exact Normal Sampling Distributions & Cochran) -/

private lemma cls_orthog_cross {n k q : ℕ}
    {X : Matrix (Fin n) (Fin k) ℝ} {R : Matrix (Fin k) (Fin q) ℝ}
    (hX : Function.Injective X.mulVec) (hR : Function.Injective R.mulVec) :
    (((Xᵀ * X)⁻¹ - clsA X R) * Xᵀ) * (clsResidMaker X R)ᵀ = 0 := by
  have hG : (Xᵀ * X).PosDef := (Ch03.posDef_transpose_mul_self_iff X).mpr hX
  have hdG : IsUnit (Xᵀ * X).det := (Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit
  have hM_symm : (clsResidMaker X R)ᵀ = clsResidMaker X R :=
    (theorem_8_1 X R 0 0 0 (X *ᵥ 0 + 0) hX hR rfl (Matrix.mulVec_zero _)).2.2.2.1.1
  rw [hM_symm]
  dsimp only [clsResidMaker, Ch03.hat]
  have hXtM : Xᵀ * (1 - X * (Xᵀ * X)⁻¹ * Xᵀ + X * clsA X R * Xᵀ) =
      (Xᵀ * X) * clsA X R * Xᵀ := by
    rw [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one]
    have h1 : Xᵀ * (X * (Xᵀ * X)⁻¹ * Xᵀ) = ((Xᵀ * X) * (Xᵀ * X)⁻¹) * Xᵀ := by
      simp only [Matrix.mul_assoc]
    rw [h1, Matrix.mul_nonsing_inv _ hdG, Matrix.one_mul, sub_self, zero_add]
    simp only [Matrix.mul_assoc]
  calc (((Xᵀ * X)⁻¹ - clsA X R) * Xᵀ) * (1 - X * (Xᵀ * X)⁻¹ * Xᵀ + X * clsA X R * Xᵀ)
      = ((Xᵀ * X)⁻¹ - clsA X R) * (Xᵀ * (1 - X * (Xᵀ * X)⁻¹ * Xᵀ + X * clsA X R * Xᵀ)) := by
          simp only [Matrix.mul_assoc]
    _ = ((Xᵀ * X)⁻¹ - clsA X R) * ((Xᵀ * X) * clsA X R * Xᵀ) := by rw [hXtM]
    _ = (((Xᵀ * X)⁻¹ * (Xᵀ * X)) * clsA X R - (clsA X R * (Xᵀ * X) * clsA X R)) * Xᵀ := by
          rw [Matrix.sub_mul]
          simp only [Matrix.mul_assoc, Matrix.sub_mul]
    _ = 0 := by
          rw [Matrix.nonsing_inv_mul _ hdG, Matrix.one_mul, clsA_mul_gram_mul_clsA hX hR,
            sub_self, Matrix.zero_mul]

/-- ECON Theorem 8.5.
Exact finite-sample normal, chi-square, and Student-`t` distributions in the normal regression
model under `HasLaw e (multivariateGaussian 0 (σ2 • 1)) P`, `0 < σ2`, `Function.Injective X.mulVec`,
`Function.Injective R.mulVec`, `Y ω = X *ᵥ β + e ω`, `Rᵀ *ᵥ β = c`, and `1 ≤ n - k + q`:
(1) `HasLaw β̃_cls (multivariateGaussian β (clsVarHomo X R σ2)) P`,
(2) `HasLaw (fun ω => (n - k + q) * clsSSq X (Y ω) R c / σ2) (chiSquared (n - k + q)) P`,
(3) for every `j : Fin k` with `0 < ((Xᵀ * X)⁻¹ - clsA X R) j j`,
    `T_j = (β̃_cls j - β j) / √(s²_cls * ((Xᵀ * X)⁻¹ - clsA X R) j j)` has law
    `studentT (n - k + q)`. -/
theorem theorem_8_5 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n k q : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (R : Matrix (Fin k) (Fin q) ℝ)
    (β : EuclideanSpace ℝ (Fin k)) (c : Fin q → ℝ)
    (e : Ω → EuclideanSpace ℝ (Fin n)) (Y : Ω → (Fin n → ℝ)) {σ2 : ℝ}
    (he : HasLaw e (multivariateGaussian 0 (σ2 • 1)) P)
    (hσ2 : 0 < σ2)
    (hX : Function.Injective X.mulVec) (hR : Function.Injective R.mulVec)
    (hY : ∀ ω, Y ω = X *ᵥ β.ofLp + (e ω).ofLp) (hβ : Rᵀ *ᵥ β.ofLp = c)
    (hdof : 1 ≤ n - k + q) :
    HasLaw (fun ω => WithLp.toLp 2 (clsBeta X (Y ω) R c))
        (multivariateGaussian β (clsVarHomo X R σ2)) P ∧
      HasLaw (fun ω => ((n - k + q : ℕ) : ℝ) * clsSSq X (Y ω) R c / σ2)
        (Hansen_PSE.Common.chiSquared (n - k + q)) P ∧
      (∀ j : Fin k, 0 < ((Xᵀ * X)⁻¹ - clsA X R) j j →
        HasLaw
          (fun ω => (clsBeta X (Y ω) R c j - β j) /
            Real.sqrt (clsSSq X (Y ω) R c * ((Xᵀ * X)⁻¹ - clsA X R) j j))
          (Hansen_PSE.Common.studentT ((n - k + q : ℕ) : ℝ)) P) := by
  have hkn : k ≤ n := card_le_of_injective_mulVec hX
  have hqk : q ≤ k := card_le_of_injective_mulVec hR
  set r : ℕ := n - k + q
  have hr_pos : 0 < r := by omega
  have hr_le_n : r ≤ n := by omega
  have hr_cast : (r : ℝ) = (n : ℝ) - (k : ℝ) + (q : ℝ) := by
    dsimp [r]
    rw [Nat.cast_add, Nat.cast_sub hkn]
  have hS_psd : (σ2 • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul hσ2.le
  -- Part 1: β̃_cls ~ N(β, σ2 • ((Xᵀ * X)⁻¹ - clsA X R))
  let L : Matrix (Fin k) (Fin n) ℝ := ((Xᵀ * X)⁻¹ - clsA X R) * Xᵀ
  have hL_cov : L * (σ2 • (1 : Matrix (Fin n) (Fin n) ℝ)) * Lᵀ = clsVarHomo X R σ2 := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, cls_linear_factor_cov hX hR]
    rfl
  have hβ_law_raw := Hansen_PSE.Ch05.theorem_5_15_hasLaw β L hS_psd he
  rw [map_zero, add_zero, hL_cov] at hβ_law_raw
  have hβ_eq : (fun ω => WithLp.toLp 2 (clsBeta X (Y ω) R c)) =
      fun ω => β + matrixToEuclideanCLMRect L (e ω) := by
    ext ω j
    have hp2 := (theorem_8_1 X R β.ofLp c (e ω).ofLp (Y ω) hX hR (hY ω) hβ).2.1
    have hj := congrFun hp2 j
    rw [Pi.sub_apply, sub_eq_iff_eq_add'] at hj
    simpa [L, ProbabilityTheory.ofLp_matrixToEuclideanCLMRect, Matrix.sub_mul] using hj
  have hp1 : HasLaw (fun ω => WithLp.toLp 2 (clsBeta X (Y ω) R c))
      (multivariateGaussian β (clsVarHomo X R σ2)) P := by
    rwa [hβ_eq]
  -- Part 2: Cochran χ²_{n - k + q} via spectral decomposition of M = clsResidMaker X R
  set M := clsResidMaker X R
  have hM_props := theorem_8_1 X R β.ofLp c 0 (X *ᵥ β.ofLp + 0) hX hR rfl hβ
  have hM_symm : M.IsSymm := hM_props.2.2.2.1.1
  have hM_idem : M * M = M := hM_props.2.2.2.1.2
  have hM_tr : M.trace = (r : ℝ) := hM_props.2.2.2.2.trans hr_cast.symm
  obtain ⟨_, htr_rank, H, lam, hHtH, hM_spec, hlam_def⟩ :=
    AppA.result_A_11_spectral_decomposition_trace_symmetric.{0}.2 hM_symm hM_idem
  have hM_rank : M.rank = r := Nat.cast_injective (htr_rank.symm.trans hM_tr)
  let B_r : Matrix (Fin r) (Fin n) ℝ :=
    (Real.sqrt σ2)⁻¹ • Matrix.of fun (i : Fin r) (a : Fin n) => H a ⟨i.1, lt_of_lt_of_le i.2 hr_le_n⟩
  have hBr_cov : B_r * (σ2 • (1 : Matrix (Fin n) (Fin n) ℝ)) * B_rᵀ = 1 := by
    have hsc : σ2 * (Real.sqrt σ2)⁻¹ ^ 2 = 1 := by
      rw [inv_pow, Real.sq_sqrt hσ2.le, mul_inv_cancel₀ hσ2.ne']
    ext i₁ i₂
    have hentry := congrArg (fun C => C ⟨i₁.1, lt_of_lt_of_le i₁.2 hr_le_n⟩
      ⟨i₂.1, lt_of_lt_of_le i₂.2 hr_le_n⟩) hHtH
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.ext_iff] at hentry
    have hlhs : (B_r * (σ2 • (1 : Matrix (Fin n) (Fin n) ℝ)) * B_rᵀ) i₁ i₂ =
        (σ2 * (Real.sqrt σ2)⁻¹ ^ 2) *
          ∑ a : Fin n, H a ⟨i₁.1, lt_of_lt_of_le i₁.2 hr_le_n⟩ *
            H a ⟨i₂.1, lt_of_lt_of_le i₂.2 hr_le_n⟩ := by
      simp only [B_r, Matrix.mul_smul, Matrix.transpose_smul, Matrix.mul_one,
        Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, smul_eq_mul]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [hlhs, hsc, one_mul, hentry]
    simp only [Matrix.one_apply, Fin.ext_iff]
  have hw_law_raw := Hansen_PSE.Ch05.theorem_5_15_hasLaw (0 : EuclideanSpace ℝ (Fin r)) B_r hS_psd he
  have hw_law : HasLaw (fun ω => matrixToEuclideanCLMRect B_r (e ω))
      (multivariateGaussian 0 1) P := by
    simpa only [map_zero, zero_add, hBr_cov] using hw_law_raw
  have hchi_w := Hansen_PSE.Ch05.theorem_5_18_multivariate hr_pos hw_law
  have hQ_eq_norm_w : ∀ ω,
      (r : ℝ) * clsSSq X (Y ω) R c / σ2 =
        ‖matrixToEuclideanCLMRect B_r (e ω)‖ ^ 2 := by
    intro ω
    have hp3 := (theorem_8_1 X R β.ofLp c (e ω).ofLp (Y ω) hX hR (hY ω) hβ).2.2.1
    have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr_pos.ne'
    have hnum : (r : ℝ) * clsSSq X (Y ω) R c = (e ω).ofLp ⬝ᵥ (M *ᵥ (e ω).ofLp) := by
      dsimp only [clsSSq]
      rw [← hr_cast, mul_div_cancel₀ _ hr_ne]
      calc (∑ a : Fin n, (clsResid X (Y ω) R c a) ^ 2)
          = clsResid X (Y ω) R c ⬝ᵥ clsResid X (Y ω) R c := by simp [dotProduct, sq]
        _ = (M *ᵥ (e ω).ofLp) ⬝ᵥ (M *ᵥ (e ω).ofLp) := by rw [hp3]
        _ = (e ω).ofLp ⬝ᵥ ((Mᵀ * M) *ᵥ (e ω).ofLp) := by
            rw [mulVec_dotProduct_eq, Matrix.mulVec_mulVec]
        _ = (e ω).ofLp ⬝ᵥ (M *ᵥ (e ω).ofLp) := by rw [hM_symm.eq, hM_idem]
    rw [hnum]
    set u := Hᵀ *ᵥ (e ω).ofLp
    have hquad_u : (e ω).ofLp ⬝ᵥ (M *ᵥ (e ω).ofLp) = ∑ idx : Fin n, lam idx * (u idx) ^ 2 := by
      rw [hM_spec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have h1 : (e ω).ofLp ⬝ᵥ (H *ᵥ (Matrix.diagonal lam *ᵥ u)) =
          u ⬝ᵥ (Matrix.diagonal lam *ᵥ u) := by
        rw [dotProduct_comm, mulVec_dotProduct_eq, dotProduct_comm]
      rw [h1]
      simp only [dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun idx _ => by ring
    have hsum_r : (∑ idx : Fin n, lam idx * (u idx) ^ 2) =
        ∑ i : Fin r, (u ⟨i.1, lt_of_lt_of_le i.2 hr_le_n⟩) ^ 2 := by
      simp_rw [hlam_def, hM_rank, ite_mul, one_mul, zero_mul]
      let emb : Fin r ↪ Fin n :=
        ⟨fun i => ⟨i.1, lt_of_lt_of_le i.2 hr_le_n⟩,
          fun i₁ i₂ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
      rw [← Finset.sum_filter]
      have hfilt : (Finset.univ.filter fun idx : Fin n => (idx : ℕ) < r) =
          Finset.univ.map emb := by
        ext idx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
        exact ⟨fun hlt => ⟨⟨idx.1, hlt⟩, rfl⟩, fun ⟨i, hi⟩ => hi ▸ i.2⟩
      rw [hfilt, Finset.sum_map]
      rfl
    rw [hquad_u, hsum_r, PiLp.norm_sq_eq_of_L2]
    have hterm : ∀ i : Fin r,
        ‖(matrixToEuclideanCLMRect B_r (e ω)) i‖ ^ 2 =
          (u ⟨i.1, lt_of_lt_of_le i.2 hr_le_n⟩) ^ 2 / σ2 := by
      intro i
      have hap : (matrixToEuclideanCLMRect B_r (e ω)) i =
          (Real.sqrt σ2)⁻¹ * u ⟨i.1, lt_of_lt_of_le i.2 hr_le_n⟩ := by
        simp only [B_r, u, ProbabilityTheory.ofLp_matrixToEuclideanCLMRect, Matrix.mulVec,
          dotProduct, Matrix.smul_apply, Matrix.of_apply, Matrix.transpose_apply, smul_eq_mul]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hap, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow, Real.sq_sqrt hσ2.le, div_eq_inv_mul]
    simp_rw [hterm]
    rw [Finset.sum_div]
  have hp2 : HasLaw (fun ω => (r : ℝ) * clsSSq X (Y ω) R c / σ2)
      (Hansen_PSE.Common.chiSquared r) P := by
    refine ⟨?_, ?_⟩
    · exact hchi_w.aemeasurable.congr (ae_of_all P fun ω => (hQ_eq_norm_w ω).symm)
    · rw [Measure.map_congr (ae_of_all P hQ_eq_norm_w)]
      exact hchi_w.map_eq
  -- Part 3: Independence of U_β = L e and U_e = M e, then Student-t ratio
  refine ⟨hp1, hp2, ?_⟩
  intro j hjj
  let U_β : Ω → EuclideanSpace ℝ (Fin k) := fun ω => matrixToEuclideanCLMRect L (e ω)
  let U_e : Ω → EuclideanSpace ℝ (Fin n) := fun ω => matrixToEuclideanCLMRect M (e ω)
  have he_gauss : HasGaussianLaw e P := ⟨he.aemeasurable, by rw [he.map_eq]; infer_instance⟩
  have hpair_gauss : HasGaussianLaw (fun ω => (U_β ω, U_e ω)) P :=
    he_gauss.map (ContinuousLinearMap.prod (matrixToEuclideanCLMRect L) (matrixToEuclideanCLMRect M))
  have he_L2 : MemLp e 2 P := by
    have hid_L2 : MemLp (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) 2
        (multivariateGaussian 0 (σ2 • 1)) := ProbabilityTheory.IsGaussian.memLp_two_id
    rw [← he.map_eq] at hid_L2
    exact (memLp_map_measure_iff hid_L2.aestronglyMeasurable he.aemeasurable).mp hid_L2
  have he_cov_ij : ∀ a b : Fin n,
      cov[fun ω => e ω a, fun ω => e ω b; P] = (σ2 • (1 : Matrix (Fin n) (Fin n) ℝ)) a b := by
    intro a b
    have hcov_map := covariance_map
      (X := fun x : EuclideanSpace ℝ (Fin n) => x a)
      (Y := fun x : EuclideanSpace ℝ (Fin n) => x b)
      (PiLp.continuous_apply 2 _ a).aestronglyMeasurable
      (PiLp.continuous_apply 2 _ b).aestronglyMeasurable he.aemeasurable
    exact hcov_map.symm.trans (by rw [he.map_eq]; exact (Hansen_PSE.Ch05.theorem_5_12 0 hS_psd).2 a b)
  have hcross_cov : ∀ (a : Fin k) (b : Fin n),
      cov[fun ω => U_β ω a, fun ω => U_e ω b; P] = 0 := by
    intro a b
    have he_c : ∀ idx : Fin n, MemLp (fun ω => e ω idx) 2 P := he_L2.eval_piLp
    have hLa : ∀ s₁ : Fin n, MemLp (fun ω => L a s₁ * e ω s₁) 2 P :=
      fun s₁ => (he_c s₁).const_mul _
    have hMb : ∀ s₂ : Fin n, MemLp (fun ω => M b s₂ * e ω s₂) 2 P :=
      fun s₂ => (he_c s₂).const_mul _
    have hUa_eq : (fun ω => U_β ω a) = fun ω => ∑ s₁ : Fin n, L a s₁ * e ω s₁ := by
      ext ω; simp [U_β, ProbabilityTheory.ofLp_matrixToEuclideanCLMRect, Matrix.mulVec, dotProduct]
    have hUb_eq : (fun ω => U_e ω b) = fun ω => ∑ s₂ : Fin n, M b s₂ * e ω s₂ := by
      ext ω; simp [U_e, ProbabilityTheory.ofLp_matrixToEuclideanCLMRect, Matrix.mulVec, dotProduct]
    rw [hUa_eq, hUb_eq, covariance_fun_sum_fun_sum hLa hMb]
    have hinner : ∀ s₁ : Fin n,
        (∑ s₂ : Fin n, cov[fun ω => L a s₁ * e ω s₁, fun ω => M b s₂ * e ω s₂; P]) =
          σ2 * (L a s₁ * M b s₁) := by
      intro s₁
      have hs : ∀ s₂ : Fin n,
          cov[fun ω => L a s₁ * e ω s₁, fun ω => M b s₂ * e ω s₂; P] =
            if s₁ = s₂ then σ2 * (L a s₁ * M b s₂) else 0 := by
        intro s₂
        rw [covariance_const_mul_left, covariance_const_mul_right, he_cov_ij s₁ s₂]
        simp [Matrix.smul_apply, Matrix.one_apply, mul_ite]
        split_ifs <;> ring
      simp only [hs, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simp_rw [hinner, ← Finset.mul_sum]
    have hzero_mat : (L * Mᵀ) a b = 0 :=
      congrArg (fun C => C a b) (cls_orthog_cross hX hR)
    have hsum_eq : ∑ s₁ : Fin n, L a s₁ * M b s₁ = (L * Mᵀ) a b := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
    rw [hsum_eq, hzero_mat, mul_zero]
  have hind_U : IndepFun U_β U_e P :=
    Hansen_PSE.Ch05.theorem_5_13_euclidean hpair_gauss hcross_cov
  set vj : ℝ := σ2 * ((Xᵀ * X)⁻¹ - clsA X R) j j
  have hvj_pos : 0 < vj := mul_pos hσ2 hjj
  let Zj : Ω → ℝ := fun ω => U_β ω j / Real.sqrt vj
  let Qstat : Ω → ℝ := fun ω => ‖U_e ω‖ ^ 2 / σ2
  have hQstat_eq : Qstat = fun ω => (r : ℝ) * clsSSq X (Y ω) R c / σ2 := by
    ext ω
    dsimp only [Qstat, U_e]
    have hp3 := (theorem_8_1 X R β.ofLp c (e ω).ofLp (Y ω) hX hR (hY ω) hβ).2.2.1
    have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr_pos.ne'
    have hnorm : ‖matrixToEuclideanCLMRect M (e ω)‖ ^ 2 =
        ∑ a : Fin n, (clsResid X (Y ω) R c a) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Real.norm_eq_abs, sq_abs, hp3]
      rfl
    rw [hnorm]
    dsimp only [clsSSq]
    rw [← hr_cast, mul_div_cancel₀ _ hr_ne]
  have hind_ZQ : IndepFun Zj Qstat P :=
    hind_U.comp ((PiLp.continuous_apply 2 _ j).measurable.div_const _)
      ((continuous_norm.pow 2).measurable.div_const _)
  -- Zj ~ N(0, 1)
  have hUβ_law : HasLaw U_β (multivariateGaussian 0 (clsVarHomo X R σ2)) P := by
    have hm := Hansen_PSE.Ch05.theorem_5_15_hasLaw (0 : EuclideanSpace ℝ (Fin k)) L hS_psd he
    simpa only [map_zero, zero_add, hL_cov] using hm
  have hV0_psd : (clsVarHomo X R σ2).PosSemidef := by
    have hc := hS_psd.mul_mul_conjTranspose_same L
    rwa [conjTranspose_eq_transpose_of_trivial, hL_cov] at hc
  have hUβj_law : HasLaw (fun ω => U_β ω j) (gaussianReal 0 vj.toNNReal) P := by
    have hmp := measurePreserving_eval_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ (Fin k))) hV0_psd (i := j)
    have h1 : HasLaw ((fun y : EuclideanSpace ℝ (Fin k) => y j) ∘ U_β)
        (gaussianReal 0 ((clsVarHomo X R σ2) j j).toNNReal) P :=
      HasLaw.comp ⟨hmp.measurable.aemeasurable, by simpa using hmp.map_eq⟩ hUβ_law
    exact h1
  have hZj_law : HasLaw Zj (gaussianReal 0 1) P := by
    have hg_div := gaussianReal_div_const hUβj_law (Real.sqrt vj)
    have hm0 : (0 : ℝ) / Real.sqrt vj = 0 := zero_div _
    have hv1 : vj.toNNReal / NNReal.mk (Real.sqrt vj ^ 2) (sq_nonneg _) = 1 := by
      apply NNReal.eq
      simp only [NNReal.coe_div, Real.coe_toNNReal _ hvj_pos.le, NNReal.coe_mk, NNReal.coe_one,
        Real.sq_sqrt hvj_pos.le, div_self hvj_pos.ne']
    rwa [hm0, hv1] at hg_div
  have hQstat_law : HasLaw Qstat (Hansen_PSE.Common.chiSquared r) P := by
    rwa [hQstat_eq]
  have ht_raw := Hansen_PSE.Ch05.theorem_5_20_nat hr_pos hind_ZQ hZj_law hQstat_law
  have ht_pt : (fun ω => Zj ω / Real.sqrt (Qstat ω / (r : ℝ))) =
      fun ω => (clsBeta X (Y ω) R c j - β j) /
        Real.sqrt (clsSSq X (Y ω) R c * ((Xᵀ * X)⁻¹ - clsA X R) j j) := by
    ext ω
    have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr_pos.ne'
    have hnum_j : U_β ω j = clsBeta X (Y ω) R c j - β j := by
      have hj := congrArg (fun v => v j) (congrFun hβ_eq ω)
      dsimp only [U_β] at hj ⊢
      linarith [show (β + matrixToEuclideanCLMRect L (e ω)) j =
        β j + (matrixToEuclideanCLMRect L (e ω)) j from rfl]
    have hQ_div : Qstat ω / (r : ℝ) = clsSSq X (Y ω) R c / σ2 := by
      rw [hQstat_eq]
      dsimp only
      field_simp [hr_ne, hσ2.ne']
    have hssq_nn : 0 ≤ clsSSq X (Y ω) R c := by
      dsimp only [clsSSq]
      rw [← hr_cast]
      exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg r)
    dsimp only [Zj, vj]
    rw [hnum_j, hQ_div, Real.sqrt_mul hσ2.le, Real.sqrt_div hssq_nn,
      Real.sqrt_mul hssq_nn]
    set s_sig := Real.sqrt σ2
    set s_g := Real.sqrt (((Xᵀ * X)⁻¹ - clsA X R) j j)
    set s_q := Real.sqrt (clsSSq X (Y ω) R c)
    have hs_sig : s_sig ≠ 0 := (Real.sqrt_pos.mpr hσ2).ne'
    have hs_g : s_g ≠ 0 := (Real.sqrt_pos.mpr hjj).ne'
    by_cases hq0 : s_q = 0
    · simp [hq0]
    · field_simp [hs_sig, hs_g, hq0]
  rwa [ht_pt] at ht_raw

/-- ECON Theorem 8.5.
The side condition of part 3 is the book's `e_j ∉ col(R)`:
`0 < ((Xᵀ X)⁻¹ - A)_{jj}` iff the `j`-th unit vector is not in the column space of `R`. -/
theorem theorem_8_5_diag_pos_iff {n k q : ℕ}
    (X : Matrix (Fin n) (Fin k) ℝ) (R : Matrix (Fin k) (Fin q) ℝ)
    (hX : Function.Injective X.mulVec) (hR : Function.Injective R.mulVec) (j : Fin k) :
    0 < ((Xᵀ * X)⁻¹ - clsA X R) j j ↔
      ¬ ∃ w : Fin q → ℝ, (Pi.single j (1 : ℝ) : Fin k → ℝ) = R *ᵥ w := by
  have hpsd := theorem_8_3_posSemidef X R hX hR
  rw [← theorem_8_3_mulVec_eq_zero_iff X R hX hR, ← hpsd.dotProduct_mulVec_zero_iff]
  have hdiag : star (Pi.single j (1 : ℝ) : Fin k → ℝ) ⬝ᵥ
      (((Xᵀ * X)⁻¹ - clsA X R) *ᵥ (Pi.single j (1 : ℝ) : Fin k → ℝ)) =
      ((Xᵀ * X)⁻¹ - clsA X R) j j := by
    simp [Matrix.mulVec_single]
  rw [hdiag]
  exact ⟨fun h => h.ne', fun h => lt_of_le_of_ne (hpsd.diag_nonneg) (Ne.symm h)⟩

/-! ### Result 8.5 (CLS as Minimum Distance & Minimum Distance Solution) -/

/-- ECON Result (8.5 CLS as minimum distance).
Under `Function.Injective X.mulVec` and `0 < n`, setting `Q̂ = n⁻¹ • (Xᵀ * X)` gives
`olsSSE X Y b = olsSSE X Y (olsCoef X Y) + mdCriterion n Q̂ (olsCoef X Y) b` for all `b`,
and `clsBeta X Y R c = mdBeta Q̂ R c (olsCoef X Y)` (8.20)-(8.21). -/
theorem result_8_5_cls_minimum_distance {n k q : ℕ}
    (X : Matrix (Fin n) (Fin k) ℝ) (Y : Fin n → ℝ)
    (R : Matrix (Fin k) (Fin q) ℝ) (c : Fin q → ℝ)
    (hX : Function.Injective X.mulVec) (hn : 0 < n) :
    let Qhat := (n : ℝ)⁻¹ • (Xᵀ * X)
    let βols := Ch03.olsCoef X Y
    (∀ b : Fin k → ℝ,
      Ch03.olsSSE X Y b = Ch03.olsSSE X Y βols + mdCriterion n Qhat βols b) ∧
      clsBeta X Y R c = mdBeta Qhat R c βols := by
  dsimp only
  have hG : (Xᵀ * X).PosDef := (Ch03.posDef_transpose_mul_self_iff X).mpr hX
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  refine ⟨?_, ?_⟩
  · intro b
    rw [Ch03.olsSSE_eq_olsSSE_olsCoef_add hG Y b]
    congr 1
    dsimp only [mdCriterion]
    have hneg : b - Ch03.olsCoef X Y = -(Ch03.olsCoef X Y - b) := by abel
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hn0,
      one_mul, hneg, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
  · exact (smul_inv_mdBeta_eq (inv_ne_zero hn0) (Xᵀ * X) R c (Ch03.olsCoef X Y)).symm

/-- ECON Result (8.5 minimum distance solution).
Under `0 < n`, `What.PosDef`, and `Function.Injective R.mulVec`, setting
`λ̃_md = n • (Rᵀ * What⁻¹ * R)⁻¹ *ᵥ (Rᵀ *ᵥ bhat - c)` and `β̃_md = mdBeta What R c bhat`:
(1) `Rᵀ *ᵥ β̃_md = c`,
(2) `n • (What *ᵥ (β̃_md - bhat)) + R *ᵥ λ̃_md = 0`,
(3) `mdCriterion n What bhat b = mdCriterion n What bhat β̃_md + n * ((b - β̃_md) ⬝ᵥ (What *ᵥ (b - β̃_md)))`
    for every feasible `b` with `Rᵀ *ᵥ b = c`, and
(4) `β̃_md` uniquely minimizes `mdCriterion n What bhat` on `{b | Rᵀ *ᵥ b = c}` (8.22)-(8.23). -/
theorem result_8_5_minimum_distance_solution {k q : ℕ}
    {n : ℕ} (hn : 0 < n) {What : Matrix (Fin k) (Fin k) ℝ} (hW : What.PosDef)
    {R : Matrix (Fin k) (Fin q) ℝ} (hR : Function.Injective R.mulVec)
    (c : Fin q → ℝ) (bhat : Fin k → ℝ) :
    let βtilde := mdBeta What R c bhat
    let lamTilde := (n : ℝ) • ((Rᵀ * What⁻¹ * R)⁻¹ *ᵥ (Rᵀ *ᵥ bhat - c))
    Rᵀ *ᵥ βtilde = c ∧
      (n : ℝ) • (What *ᵥ (βtilde - bhat)) + R *ᵥ lamTilde = 0 ∧
      (∀ b : Fin k → ℝ, Rᵀ *ᵥ b = c →
        mdCriterion n What bhat b =
          mdCriterion n What bhat βtilde +
            (n : ℝ) * ((b - βtilde) ⬝ᵥ (What *ᵥ (b - βtilde)))) ∧
      (∀ b : Fin k → ℝ, Rᵀ *ᵥ b = c →
        mdCriterion n What bhat βtilde ≤ mdCriterion n What bhat b) ∧
      (∀ b : Fin k → ℝ, Rᵀ *ᵥ b = c →
        (mdCriterion n What bhat b = mdCriterion n What bhat βtilde ↔ b = βtilde)) := by
  dsimp only
  set βtilde := mdBeta What R c bhat
  set lam0 := (Rᵀ * What⁻¹ * R)⁻¹ *ᵥ (Rᵀ *ᵥ bhat - c)
  have hdW : IsUnit What.det := (Matrix.isUnit_iff_isUnit_det What).mp hW.isUnit
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hfeas : Rᵀ *ᵥ βtilde = c := mdBeta_feasible hW hR c bhat
  have hfoc0 : What *ᵥ (βtilde - bhat) = -(R *ᵥ lam0) := by
    have hdiff : βtilde - bhat = -(What⁻¹ *ᵥ (R *ᵥ lam0)) := by
      dsimp only [βtilde, mdBeta, lam0]
      rw [sub_sub_cancel_left, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hdiff, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv What hdW,
      Matrix.one_mulVec]
  have hfoc : (n : ℝ) • (What *ᵥ (βtilde - bhat)) + R *ᵥ ((n : ℝ) • lam0) = 0 := by
    rw [hfoc0, smul_neg, Matrix.mulVec_smul, neg_add_cancel]
  have hpyth : ∀ b : Fin k → ℝ, Rᵀ *ᵥ b = c →
      mdCriterion n What bhat b =
        mdCriterion n What bhat βtilde +
          (n : ℝ) * ((b - βtilde) ⬝ᵥ (What *ᵥ (b - βtilde))) := by
    intro b hb
    dsimp only [mdCriterion]
    rw [quadForm_pythagoras_mdBeta hW hR c bhat b hb, mul_add]
  refine ⟨hfeas, hfoc, hpyth, ?_, ?_⟩
  · intro b hb
    rw [hpyth b hb]
    have hnn : 0 ≤ (b - βtilde) ⬝ᵥ (What *ᵥ (b - βtilde)) := by
      simpa only [star_trivial] using hW.posSemidef.dotProduct_mulVec_nonneg (b - βtilde)
    linarith [mul_nonneg hn_pos.le hnn]
  · intro b hb
    constructor
    · intro heq
      rw [hpyth b hb] at heq
      have hprod0 : (n : ℝ) * ((b - βtilde) ⬝ᵥ (What *ᵥ (b - βtilde))) = 0 := by linarith
      have hq0 : (b - βtilde) ⬝ᵥ (What *ᵥ (b - βtilde)) = 0 :=
        (mul_eq_zero.mp hprod0).resolve_left hn_pos.ne'
      by_contra hne
      have hpos := hW.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
      rw [star_trivial] at hpos
      linarith
    · rintro rfl; rfl

/-- ECON Result (8.5 minimum distance solution).
Minimized criterion value `J(β̃_md) = n (Rᵀ b̂ - c)ᵀ (Rᵀ Ŵ⁻¹ R)⁻¹ (Rᵀ b̂ - c)`. -/
theorem result_8_5_minimum_distance_solution_value {k q : ℕ} (n : ℕ)
    {What : Matrix (Fin k) (Fin k) ℝ} (hW : What.PosDef)
    {R : Matrix (Fin k) (Fin q) ℝ} (hR : Function.Injective R.mulVec)
    (c : Fin q → ℝ) (bhat : Fin k → ℝ) :
    mdCriterion n What bhat (mdBeta What R c bhat) =
      (n : ℝ) * ((Rᵀ *ᵥ bhat - c) ⬝ᵥ ((Rᵀ * What⁻¹ * R)⁻¹ *ᵥ (Rᵀ *ᵥ bhat - c))) := by
  have hH : (Rᵀ * What⁻¹ * R).PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hW.inv.conjTranspose_mul_mul_same hR
  have hdW : IsUnit What.det := (Matrix.isUnit_iff_isUnit_det What).mp hW.isUnit
  have hdH : IsUnit (Rᵀ * What⁻¹ * R).det := (Matrix.isUnit_iff_isUnit_det _).mp hH.isUnit
  have hsw : ∀ (x : Fin q → ℝ) (y : Fin k → ℝ), (R *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Rᵀ *ᵥ y) := by
    intro x y
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  set H := Rᵀ * What⁻¹ * R with hHdef
  set d := Rᵀ *ᵥ bhat - c with hddef
  set u := H⁻¹ *ᵥ d with hudef
  have hdiff : bhat - mdBeta What R c bhat = What⁻¹ *ᵥ (R *ᵥ u) := by
    rw [hudef, hddef, hHdef]
    simp only [mdBeta, sub_sub_cancel, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hWW : What *ᵥ (What⁻¹ *ᵥ (R *ᵥ u)) = R *ᵥ u := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdW, Matrix.one_mulVec]
  have hHu : H *ᵥ u = d := by
    rw [hudef, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdH, Matrix.one_mulVec]
  have hquad : (What⁻¹ *ᵥ (R *ᵥ u)) ⬝ᵥ (R *ᵥ u) = u ⬝ᵥ (H *ᵥ u) := by
    rw [dotProduct_comm, hsw, hHdef]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [mdCriterion, hdiff, hWW, hquad, hHu, dotProduct_comm]

/-- ECON Result (8.2 closed-form CLS estimator).
Exact SSE increase from imposing the restriction:
`SSE(β̃_cls) - SSE(β̂_ols) = (Rᵀ β̂ - c)ᵀ [Rᵀ (Xᵀ X)⁻¹ R]⁻¹ (Rᵀ β̂ - c)`. -/
theorem result_8_2_closed_form_cls_estimator_sse_gap {n k q : ℕ}
    (X : Matrix (Fin n) (Fin k) ℝ) (Y : Fin n → ℝ)
    (R : Matrix (Fin k) (Fin q) ℝ) (c : Fin q → ℝ)
    (hX : Function.Injective X.mulVec) (hR : Function.Injective R.mulVec) :
    Ch03.olsSSE X Y (clsBeta X Y R c) - Ch03.olsSSE X Y (Ch03.olsCoef X Y) =
      (Rᵀ *ᵥ Ch03.olsCoef X Y - c) ⬝ᵥ
        ((Rᵀ * (Xᵀ * X)⁻¹ * R)⁻¹ *ᵥ (Rᵀ *ᵥ Ch03.olsCoef X Y - c)) := by
  have hG : (Xᵀ * X).PosDef := (Ch03.posDef_transpose_mul_self_iff X).mpr hX
  have h1 := Ch03.olsSSE_eq_olsSSE_olsCoef_add hG Y (clsBeta X Y R c)
  have h2 := result_8_5_minimum_distance_solution_value 1 hG hR c (Ch03.olsCoef X Y)
  have hneg : clsBeta X Y R c - Ch03.olsCoef X Y =
      -(Ch03.olsCoef X Y - clsBeta X Y R c) := by abel
  rw [h1, hneg, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg,
    add_sub_cancel_left]
  simpa only [mdCriterion, clsBeta, Nat.cast_one, one_mul] using h2

end Hansen_METRICS.Ch08
