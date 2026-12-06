import Hansen_METRICS.Ch16.GrangerRepresentation
import Hansen_METRICS.Ch03.LeastSquaresAlgebra
import Hansen_METRICS.Ch07.DeltaWaldAndLeverage
import Mathlib.Data.Matrix.ColumnRowPartitioned

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Matrix
open scoped Matrix

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.18. A full-column-rank matrix has a left inverse obtained from its Gram matrix. -/
def grangerDual {m r : ℕ} (B : Matrix (Fin m) (Fin r) ℝ) :
    Matrix (Fin r) (Fin m) ℝ :=
  (Bᵀ * B)⁻¹ * Bᵀ

theorem granger_gram_inv {m r : ℕ} (B : Matrix (Fin m) (Fin r) ℝ) (hB : B.rank = r) :
    IsUnit (Bᵀ * B).det :=
  (Matrix.isUnit_iff_isUnit_det _).1
    (((Ch03.posDef_transpose_mul_self_iff B).mpr
      ((Ch07.matrix_rank_eq_iff_injective_mulVec B).mp hB)).isUnit)

theorem granger_dual_mul {m r : ℕ} (B : Matrix (Fin m) (Fin r) ℝ) (hB : B.rank = r) :
    grangerDual B * B = 1 := by
  rw [grangerDual, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (granger_gram_inv B hB)]

theorem granger_dual_orthogonal {m r q : ℕ} (B : Matrix (Fin m) (Fin r) ℝ)
    (D : Matrix (Fin m) (Fin q) ℝ) (h : Bᵀ * D = 0) :
    grangerDual B * D = 0 := by
  rw [grangerDual, Matrix.mul_assoc, h, Matrix.mul_zero]

theorem granger_transpose_orthogonal {m r q : ℕ} (B : Matrix (Fin m) (Fin r) ℝ)
    (D : Matrix (Fin m) (Fin q) ℝ) (h : Bᵀ * D = 0) : Dᵀ * B = 0 := by
  simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using
    congrArg Matrix.transpose h

theorem granger_complement_resolution {m r : ℕ} (hr : r ≤ m)
    (B : Matrix (Fin m) (Fin r) ℝ) (Bp : Matrix (Fin m) (Fin (m-r)) ℝ)
    (hB : B.rank = r) (hBp : Bp.rank = m-r) (hOrth : Bᵀ * Bp = 0) :
    B * grangerDual B + Bp * grangerDual Bp = 1 := by
  let e : Fin m ≃ Fin r ⊕ Fin (m-r) :=
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr))).symm
  let S := Matrix.fromCols B Bp
  let D := Matrix.fromRows (grangerDual B) (grangerDual Bp)
  have hDS : D * S = 1 := by
    dsimp only [D, S]
    rw [Matrix.fromRows_mul_fromCols, granger_dual_mul B hB,
      granger_dual_mul Bp hBp, granger_dual_orthogonal B Bp hOrth,
      granger_dual_orthogonal Bp B (granger_transpose_orthogonal B Bp hOrth),
      Matrix.fromBlocks_one]
  have hSD : S * D = 1 := (Matrix.mul_eq_one_comm_of_equiv e).mpr hDS
  dsimp only [S, D] at hSD
  rw [Matrix.fromCols_mul_fromRows] at hSD
  exact hSD

/-- ECON Theorem 16.18. The two packed rows use the exact ordering of the cointegration block definition. -/
def grangerRowStack {m r : ℕ} (hr : r ≤ m)
    (B : Matrix (Fin m) (Fin r) ℝ) (Bp : Matrix (Fin m) (Fin (m-r)) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => if hi : i.val < r then B j ⟨i.val,hi⟩ else Bp j ⟨i.val-r,by omega⟩

private theorem granger_rowStack_first {m r : ℕ} (hr : r ≤ m)
    (B : Matrix (Fin m) (Fin r) ℝ) (Bp : Matrix (Fin m) (Fin (m-r)) ℝ)
    (i : Fin r) (j : Fin m) :
    grangerRowStack hr B Bp (Fin.castLE hr i) j = B j i := by
  simp [grangerRowStack, i.isLt]

private theorem granger_rowStack_second {m r : ℕ} (hr : r ≤ m)
    (B : Matrix (Fin m) (Fin r) ℝ) (Bp : Matrix (Fin m) (Fin (m-r)) ℝ)
    (i : Fin (m-r)) (j : Fin m) :
    grangerRowStack hr B Bp (⟨r+i.val, by omega⟩ : Fin m) j = Bp j i := by
  simp [grangerRowStack]

theorem granger_rowStack_isUnit {m r : ℕ} (hr : r ≤ m)
    (B : Matrix (Fin m) (Fin r) ℝ) (Bp : Matrix (Fin m) (Fin (m-r)) ℝ)
    (hB : B.rank = r) (hBp : Bp.rank = m-r) (hOrth : Bᵀ * Bp = 0) :
    IsUnit (grangerRowStack hr B Bp) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  apply (injective_iff_map_eq_zero (f := (grangerRowStack hr B Bp).mulVecLin)).mpr
  intro x hx
  have htop : Bᵀ *ᵥ x = 0 := by
    ext i
    have hi := congrFun hx (Fin.castLE hr i)
    simpa only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, granger_rowStack_first,
      Matrix.transpose_apply, Pi.zero_apply] using hi
  have hbottom : Bpᵀ *ᵥ x = 0 := by
    ext i
    have hi := congrFun hx (⟨r+i.val, by omega⟩ : Fin m)
    simpa only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, granger_rowStack_second,
      Matrix.transpose_apply, Pi.zero_apply] using hi
  have hres := congrArg (fun M : Matrix (Fin m) (Fin m) ℝ => M *ᵥ x)
    (granger_complement_resolution hr B Bp hB hBp hOrth)
  simpa only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, grangerDual, htop, hbottom,
    Matrix.mulVec_zero, add_zero, Matrix.one_mulVec] using hres.symm

/-- ECON Theorem 16.18. The unit-root value of the rotated VECM transfer is invertible. -/
theorem granger_rotated_at_one {m r : ℕ} (hr : r ≤ m)
    (A B : Matrix (Fin m) (Fin r) ℝ) (Ap Bp : Matrix (Fin m) (Fin (m-r)) ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ)
    (hA : A.rank = r) (hB : B.rank = r) (hBp : Bp.rank = m-r)
    (hOrthA : Apᵀ * A = 0) (hOrthB : Bᵀ * Bp = 0)
    (hC : IsUnit (Apᵀ * M * Bp)) :
    IsUnit (M * (Bp * grangerDual Bp) - A * Bᵀ) := by
  let Q := Bp * grangerDual Bp
  let H := M * Q - A * Bᵀ
  apply Matrix.mulVec_injective_iff_isUnit.mp
  apply (injective_iff_map_eq_zero (f := H.mulVecLin)).mpr
  intro x hx
  change H *ᵥ x = 0 at hx
  have hd : (Apᵀ * M * Bp) *ᵥ (grangerDual Bp *ᵥ x) = 0 := by
    have heq : Apᵀ * H = (Apᵀ * M * Bp) * grangerDual Bp := by
      dsimp only [H, Q]
      rw [Matrix.mul_sub, ← Matrix.mul_assoc Apᵀ A, hOrthA, Matrix.zero_mul, sub_zero]
      simp only [Matrix.mul_assoc]
    rw [Matrix.mulVec_mulVec, ← heq, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
  have hq : grangerDual Bp *ᵥ x = 0 :=
    (Matrix.mulVec_injective_iff_isUnit.mpr hC) (hd.trans (Matrix.mulVec_zero _).symm)
  have hBt : Bᵀ *ᵥ x = 0 := by
    apply (Ch07.matrix_rank_eq_iff_injective_mulVec A).mp hA
    have hx' := hx
    dsimp only [H, Q] at hx'
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hq,
      Matrix.mulVec_zero, Matrix.mulVec_zero, zero_sub, neg_eq_zero] at hx'
    rw [Matrix.mulVec_mulVec, hx', Matrix.mulVec_zero]
  have hres := congrArg (fun N : Matrix (Fin m) (Fin m) ℝ => N *ᵥ x)
    (granger_complement_resolution hr B Bp hB hBp hOrthB)
  have hp : grangerDual B *ᵥ x = 0 := by
    rw [grangerDual, ← Matrix.mulVec_mulVec, hBt, Matrix.mulVec_zero]
  simpa only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hp, hq,
    Matrix.mulVec_zero, add_zero, Matrix.one_mulVec] using hres.symm

end Hansen_METRICS.Ch16
