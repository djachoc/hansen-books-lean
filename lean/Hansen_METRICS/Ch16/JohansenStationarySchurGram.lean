import Hansen_METRICS.Ch16.JohansenSampleBlocks
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! Positive population Grams after stationary nuisance projection. -/

noncomputable section

open Matrix
open scoped Matrix

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.22. The stationary Schur Gram after short-run residualization is positive
definite whenever the joint population stationary Gram is positive definite. -/
theorem johansen_stationary_schur_posDef {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (S : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (Z : Matrix κ κ ℝ)
    (h : (Matrix.fromBlocks S B Bᵀ Z).PosDef) :
    (S-B*Z⁻¹*Bᵀ).PosDef := by
  let G := Matrix.fromBlocks S B Bᵀ Z
  have hZ : Z.PosDef := by
    have hz := h.submatrix (Sum.inr_injective : Function.Injective (Sum.inr : κ → ι ⊕ κ))
    exact hz
  let D := -(Z⁻¹*Bᵀ)
  let L : Matrix (ι ⊕ κ) ι ℝ := Matrix.fromRows 1 D
  have hInjective : Function.Injective L.mulVec := by
    intro v w he
    funext i
    have h := congrFun he (Sum.inl i)
    change (Matrix.fromRows (1 : Matrix ι ι ℝ) D *ᵥ v) (Sum.inl i) =
      (Matrix.fromRows (1 : Matrix ι ι ℝ) D *ᵥ w) (Sum.inl i) at h
    simpa only [Matrix.fromRows_mulVec,Sum.elim_inl,Matrix.one_mulVec] using h
  have hBlock : G*L = Matrix.fromRows (S-B*Z⁻¹*Bᵀ) (0 : Matrix κ ι ℝ) := by
    dsimp only [G,L,D]
    rw [Matrix.fromBlocks_mul_fromRows,Matrix.mul_one,Matrix.mul_one,Matrix.mul_neg,Matrix.mul_neg]
    have hInv : Z*(Z⁻¹*Bᵀ) = Bᵀ := by
      rw [← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hZ.isUnit),
        Matrix.one_mul]
    rw [hInv,add_neg_cancel,← sub_eq_add_neg,← Matrix.mul_assoc]
  have hP := h.conjTranspose_mul_mul_same hInjective
  change (Lᴴ*G*L).PosDef at hP
  rw [Matrix.conjTranspose_eq_transpose_of_trivial,Matrix.mul_assoc,hBlock] at hP
  dsimp only [L] at hP
  rw [Matrix.transpose_fromRows,Matrix.transpose_one,Matrix.fromCols_mul_fromRows,Matrix.one_mul,
    Matrix.mul_zero,add_zero] at hP
  exact hP

end Hansen_METRICS.Ch16
