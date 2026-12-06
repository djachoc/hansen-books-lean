import Hansen_METRICS.Ch03.LeastSquaresAlgebra
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Tactic

noncomputable section

open Matrix Set

namespace Hansen_METRICS.Ch29

/-- ECON Result (29.5 full rank of ridge inverse). The Gram matrix with a
scalar positive ridge penalty. -/
def ridgeGram {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (X : Matrix ι κ ℝ) (lam : ℝ) : Matrix κ κ ℝ :=
  Xᵀ * X + lam • 1

/-- ECON Result (29.5 full rank of ridge inverse). The penalized Gram is
positive definite and invertible, with its quadratic form bounded below by the penalty. -/
theorem result_29_5_full_rank_ridge_inverse {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (X : Matrix ι κ ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (ridgeGram X lam).PosDef ∧ IsUnit (ridgeGram X lam) ∧
      ∀ v : κ → ℝ, lam * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((ridgeGram X lam) *ᵥ v) := by
  have hX : (Xᵀ * X).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self X
  have hB : (ridgeGram X lam).PosDef := Matrix.PosDef.posSemidef_add hX (Matrix.PosDef.one.smul hlam)
  refine ⟨hB, hB.isUnit, fun v => ?_⟩
  have h := hX.dotProduct_mulVec_nonneg v
  rw [star_trivial] at h
  rw [ridgeGram, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  linarith

/-- ECON Result (29.5 ridge as penalized least squares). The ridge coefficient
computed from the penalized normal equations. -/
def ridgeCoef {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (X : Matrix ι κ ℝ) (Y : ι → ℝ) (lam : ℝ) : κ → ℝ :=
  (ridgeGram X lam)⁻¹ *ᵥ (Xᵀ *ᵥ Y)

/-- ECON Result (29.5 ridge as penalized least squares). Adding the quadratic
penalty to the sum of squared residuals. -/
def ridgeObjective {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) (Y : ι → ℝ) (lam : ℝ) (b : κ → ℝ) : ℝ :=
  Ch03.olsSSE X Y b + lam * (b ⬝ᵥ b)

/-- ECON Result (29.5 ridge as penalized least squares). A positive penalty
makes the explicit ridge coefficient the unique penalized least-squares minimizer. -/
theorem result_29_5_ridge_penalized_least_squares {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (X : Matrix ι κ ℝ) (Y : ι → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    IsMinOn (ridgeObjective X Y lam) univ (ridgeCoef X Y lam) ∧
      ∀ b : κ → ℝ, IsMinOn (ridgeObjective X Y lam) univ b → b = ridgeCoef X Y lam := by
  let U := Real.sqrt lam • (1 : Matrix κ κ ℝ)
  let Z := fromRows X U
  let W : ι ⊕ κ → ℝ := Sum.elim Y 0
  have hsq : Real.sqrt lam * Real.sqrt lam = lam := Real.mul_self_sqrt hlam.le
  have hZ : Zᵀ * Z = ridgeGram X lam := by
    change (fromRows X U)ᵀ * fromRows X U = _
    rw [transpose_fromRows, fromCols_mul_fromRows, ridgeGram]
    simp [U, smul_smul, hsq]
  have hZT : Zᵀ *ᵥ W = Xᵀ *ᵥ Y := by
    change (fromRows X U)ᵀ *ᵥ Sum.elim Y (0 : κ → ℝ) = _
    rw [mulVec_transpose, sumElim_vecMul_fromRows]
    simp only [← mulVec_transpose, mulVec_zero, add_zero]
  have hCoef : Ch03.olsCoef Z W = ridgeCoef X Y lam := by rw [Ch03.olsCoef, hZ, hZT, ridgeCoef]
  have hObj : Ch03.olsSSE Z W = ridgeObjective X Y lam := by
    funext b
    rw [Ch03.olsSSE_eq_dotProduct, ridgeObjective, Ch03.olsSSE_eq_dotProduct]
    have hres : W - Z *ᵥ b = Sum.elim (Y - X *ᵥ b) (-(U *ᵥ b)) := by
      funext i
      cases i <;> simp [W, Z, Pi.sub_apply, Pi.neg_apply]
    rw [hres, sumElim_dotProduct_sumElim]
    simp only [U, neg_dotProduct, dotProduct_neg, smul_mulVec, one_mulVec,
      smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [mul_neg, neg_neg, ← mul_assoc, hsq]
  have hpd : (Zᵀ * Z).PosDef := hZ.symm ▸ (result_29_5_full_rank_ridge_inverse X hlam).1
  have hm := Ch03.isMinOn_olsSSE_olsCoef hpd W
  rw [hObj, hCoef] at hm
  refine ⟨hm, fun b hb => ?_⟩
  rw [← hObj] at hb
  exact (Ch03.eq_olsCoef_of_isMinOn_olsSSE hpd hb).trans hCoef

private theorem mulVec_dotProduct_transpose {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (u : κ → ℝ) (v : ι → ℝ) :
    (A *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (Aᵀ *ᵥ v) := by
  rw [dotProduct_comm (A *ᵥ u) v, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]

/-- ECON Result (29.5 dual constrained ridge minimization). The ridge estimate
also minimizes the unpenalized residual sum subject to the bound given by its squared norm. -/
theorem result_29_5_dual_constrained_ridge_minimization {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (X : Matrix ι κ ℝ) (Y : ι → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    let b := ridgeCoef X Y lam
    let B := ridgeGram X lam
    let τ := b ⬝ᵥ b
    τ = Y ⬝ᵥ ((X * (B⁻¹ * B⁻¹) * Xᵀ) *ᵥ Y) ∧
      IsMinOn (Ch03.olsSSE X Y) {v : κ → ℝ | v ⬝ᵥ v ≤ τ} b := by
  let b := ridgeCoef X Y lam
  let B := ridgeGram X lam
  have hSymm : Bᵀ = B := by simp [B, ridgeGram, transpose_mul]
  have hInvSymm : B⁻¹ᵀ = B⁻¹ := by rw [transpose_nonsing_inv, hSymm]
  constructor
  · change b ⬝ᵥ b = Y ⬝ᵥ ((X * (B⁻¹ * B⁻¹) * Xᵀ) *ᵥ Y)
    calc
      b ⬝ᵥ b = (Xᵀ *ᵥ Y) ⬝ᵥ (B⁻¹ *ᵥ b) := by
        change (B⁻¹ *ᵥ (Xᵀ *ᵥ Y)) ⬝ᵥ b = _
        rw [mulVec_dotProduct_transpose, hInvSymm]
      _ = _ := by
        rw [mulVec_dotProduct_transpose, transpose_transpose]
        congr 1
        simp only [b, ridgeCoef, B, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  · intro v hv
    change v ⬝ᵥ v ≤ b ⬝ᵥ b at hv
    have hm := (result_29_5_ridge_penalized_least_squares X Y hlam).1 (mem_univ v)
    change ridgeObjective X Y lam b ≤ ridgeObjective X Y lam v at hm
    change Ch03.olsSSE X Y b ≤ Ch03.olsSSE X Y v
    unfold ridgeObjective at hm
    linarith [mul_le_mul_of_nonneg_left hv hlam.le]

end Hansen_METRICS.Ch29

