import Hansen_METRICS.Ch16.JohansenAugmentedStackLaw
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! The unrestricted intercept factors out of the stationary Schur Gram. -/

noncomputable section

open Matrix
open scoped Matrix

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.22. A centered population stack has the same cointegrating Schur Gram
after an unrestricted intercept is appended to its nuisance block. -/
theorem johansen_augmented_stationary_schur {s q r : ℕ}
    (C : Matrix (Fin s) (Fin s) ℝ) (R : Matrix (Fin s) (Fin q) ℝ)
    (L : Matrix (Fin s) (Fin r) ℝ) (hR : IsUnit (Rᵀ*C*R)) :
    let G := johansenInterceptAugmentedGram C
    let R' := johansenLagSelectorWithIntercept R
    let L' := johansenCointegrationSelectorWithIntercept L
    IsUnit (R'ᵀ*G*R') ∧
      (L'ᵀ*G*L'-(L'ᵀ*G*R')*(R'ᵀ*G*R')⁻¹*(R'ᵀ*G*L')) =
        Lᵀ*C*L-(Lᵀ*C*R)*(Rᵀ*C*R)⁻¹*(Rᵀ*C*L) := by
  intro G R' L'
  let e : Fin (s+1) ≃ (Fin s ⊕ Fin 1) := finSumFinEquiv.symm
  let f : Fin (q+1) ≃ (Fin q ⊕ Fin 1) := finSumFinEquiv.symm
  let O : Matrix (Fin 1) (Fin 1) ℝ := 1
  let G₀ := Matrix.fromBlocks C 0 0 O
  let R₀ := Matrix.fromBlocks R 0 0 O
  let L₀ := Matrix.fromRows L (0 : Matrix (Fin 1) (Fin r) ℝ)
  let D := Rᵀ*C*R
  have hG : G=G₀.submatrix e e := rfl
  have hR₀ : R'=R₀.submatrix e f := rfl
  have hL₀ : L'=L₀.submatrix e id := rfl
  have hA : R'ᵀ*G*R' = (Matrix.fromBlocks D 0 0 O).submatrix f f := by
    rw [hR₀,hG]
    change R₀ᵀ.submatrix f e*G₀.submatrix e e*R₀.submatrix e f = _
    rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]
    dsimp only [R₀,G₀,O,D]
    simp only [Matrix.fromBlocks_transpose,Matrix.transpose_zero,Matrix.transpose_one,
      Matrix.fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,Matrix.mul_one,add_zero,zero_add]
  have hB : L'ᵀ*G*L' = Lᵀ*C*L := by
    rw [hL₀,hG]
    change L₀ᵀ.submatrix id e*G₀.submatrix e e*L₀.submatrix e id = _
    rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,Matrix.submatrix_id_id]
    dsimp only [L₀,G₀]
    simp only [Matrix.transpose_fromRows,Matrix.transpose_zero,Matrix.fromCols_mul_fromBlocks,
      Matrix.fromCols_mul_fromRows,Matrix.mul_zero,Matrix.zero_mul,add_zero]
  have hBF : L'ᵀ*G*R' =
      (Matrix.fromCols (Lᵀ*C*R) (0 : Matrix (Fin r) (Fin 1) ℝ)).submatrix id f := by
    rw [hL₀,hG,hR₀]
    change L₀ᵀ.submatrix id e*G₀.submatrix e e*R₀.submatrix e f = _
    rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]
    dsimp only [L₀,G₀,R₀]
    simp only [Matrix.transpose_fromRows,Matrix.transpose_zero,Matrix.fromCols_mul_fromBlocks,
      Matrix.mul_zero,Matrix.zero_mul,add_zero]
  have hBR : R'ᵀ*G*L' =
      (Matrix.fromRows (Rᵀ*C*L) (0 : Matrix (Fin 1) (Fin r) ℝ)).submatrix f id := by
    rw [hL₀,hG,hR₀]
    change R₀ᵀ.submatrix f e*G₀.submatrix e e*L₀.submatrix e id = _
    rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]
    dsimp only [L₀,G₀,R₀,O]
    simp only [Matrix.fromBlocks_transpose,Matrix.transpose_zero,Matrix.transpose_one,
      Matrix.fromBlocks_multiply,Matrix.fromBlocks_mul_fromRows,Matrix.mul_zero,Matrix.zero_mul,
      Matrix.mul_one,add_zero,zero_add]
  have hUnit : IsUnit (Matrix.fromBlocks D 0 0 O) := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    have hO : O.det=1 := Matrix.det_one
    rw [Matrix.det_fromBlocks_zero₁₂,hO,mul_one]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hR
  refine ⟨hA.symm ▸ (Matrix.isUnit_submatrix_equiv _ _).mpr hUnit,?_⟩
  rw [hA,hB,hBF,hBR,Matrix.inv_submatrix_equiv,
    Matrix.inv_fromBlocks_zero₁₂_of_isUnit_iff D 0 O (iff_of_true hR (show IsUnit O from isUnit_one)),
    Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,Matrix.submatrix_id_id]
  simp only [Matrix.fromCols_mul_fromBlocks,Matrix.fromCols_mul_fromRows,Matrix.mul_zero,
    Matrix.zero_mul,neg_zero,add_zero,D]

end Hansen_METRICS.Ch16
