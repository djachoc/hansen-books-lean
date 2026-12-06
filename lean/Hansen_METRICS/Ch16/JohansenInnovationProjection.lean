import Hansen_METRICS.Ch16.GrangerComplements

noncomputable section

open Matrix
open scoped Matrix

namespace Hansen_METRICS.Ch16

/-- Eliminating the stationary loading block from the inverse covariance
leaves the inverse covariance restricted to its orthogonal complement. -/
theorem johansen_innovation_projection {m r : ℕ} (hr : r ≤ m)
    (H : Matrix (Fin m) (Fin m) ℝ) (hH : H.PosDef)
    (A : Matrix (Fin m) (Fin r) ℝ) (Ap : Matrix (Fin m) (Fin (m-r)) ℝ)
    (hA : A.rank = r) (hAp : Ap.rank = m-r) (hOrth : Apᵀ * A = 0) :
    H⁻¹ - H⁻¹ * A * (Aᵀ * H⁻¹ * A)⁻¹ * Aᵀ * H⁻¹ = Ap * (Apᵀ * H * Ap)⁻¹ * Apᵀ := by
  let K := Apᵀ * H * Ap
  let Q := Aᵀ * H⁻¹ * A
  let L := H⁻¹ - H⁻¹ * A * Q⁻¹ * Aᵀ * H⁻¹
  let R := Ap * K⁻¹ * Apᵀ
  have hK : K.PosDef := by
    simpa only [K, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hH.conjTranspose_mul_mul_same ((Ch07.matrix_rank_eq_iff_injective_mulVec _).mp hAp)
  have hQ : Q.PosDef := by
    simpa only [Q, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hH.inv.conjTranspose_mul_mul_same ((Ch07.matrix_rank_eq_iff_injective_mulVec _).mp hA)
  have hHdet := (Matrix.isUnit_iff_isUnit_det _).mp hH.isUnit
  have hKdet := (Matrix.isUnit_iff_isUnit_det _).mp hK.isUnit
  have hQdet := (Matrix.isUnit_iff_isUnit_det _).mp hQ.isUnit
  have hOrth' : Aᵀ * Ap = 0 := granger_transpose_orthogonal _ _ hOrth
  have hLA : L * A = 0 := by
    have heq : H⁻¹ * A * Q⁻¹ * Aᵀ * H⁻¹ * A = (H⁻¹ * A) * (Q⁻¹ * Q) := by
      simp only [Q, Matrix.mul_assoc]
    simp only [L, Matrix.sub_mul, heq, Matrix.nonsing_inv_mul _ hQdet, Matrix.mul_one, sub_self]
  have hRA : R * A = 0 := by
    dsimp only [R]
    rw [Matrix.mul_assoc _ Apᵀ A, hOrth, Matrix.mul_zero]
  have hLH : L * (H * Ap) = Ap := by
    have h1 : H⁻¹ * (H * Ap) = Ap := by
      rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hHdet, Matrix.one_mul]
    have h2 : H⁻¹ * A * Q⁻¹ * Aᵀ * H⁻¹ * (H * Ap) = 0 := by
      rw [Matrix.mul_assoc, h1, Matrix.mul_assoc _ Aᵀ Ap, hOrth', Matrix.mul_zero]
    dsimp only [L]
    rw [Matrix.sub_mul, h1, h2, sub_zero]
  have hRH : R * (H * Ap) = Ap := by
    have heq : R * (H * Ap) = Ap * (K⁻¹ * K) := by simp only [R, K, Matrix.mul_assoc]
    rw [heq, Matrix.nonsing_inv_mul _ hKdet, Matrix.mul_one]
  let D₂ := K⁻¹ * Apᵀ
  let D₁ := grangerDual A - grangerDual A * (H * Ap) * D₂
  have h₂A : D₂ * A = 0 := by
    dsimp only [D₂]
    rw [Matrix.mul_assoc, hOrth, Matrix.mul_zero]
  have h₂H : D₂ * (H * Ap) = 1 := by
    have heq : D₂ * (H * Ap) = K⁻¹ * K := by simp only [D₂, K, Matrix.mul_assoc]
    rw [heq, Matrix.nonsing_inv_mul _ hKdet]
  have h₁A : D₁ * A = 1 := by
    dsimp only [D₁]
    rw [Matrix.sub_mul, granger_dual_mul A hA, Matrix.mul_assoc _ D₂ A,
      h₂A, Matrix.mul_zero, sub_zero]
  have h₁H : D₁ * (H * Ap) = 0 := by
    dsimp only [D₁]
    rw [Matrix.sub_mul, Matrix.mul_assoc _ D₂ (H * Ap), h₂H, Matrix.mul_one, sub_self]
  let basis := Matrix.fromCols A (H * Ap)
  let dual := Matrix.fromRows D₁ D₂
  have hDB : dual * basis = 1 := by
    dsimp only [dual, basis]
    rw [Matrix.fromRows_mul_fromCols, h₁A, h₁H, h₂A, h₂H, Matrix.fromBlocks_one]
  let e : Fin m ≃ Fin r ⊕ Fin (m-r) :=
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr))).symm
  have hBD : basis * dual = 1 := (Matrix.mul_eq_one_comm_of_equiv e).mpr hDB
  have hSame : L * basis = R * basis := by
    simp only [basis, Matrix.mul_fromCols, hLA, hRA, hLH, hRH]
  change L = R
  calc
    L = L * basis * dual := by rw [Matrix.mul_assoc, hBD, Matrix.mul_one]
    _ = R * basis * dual := by rw [hSame]
    _ = R := by rw [Matrix.mul_assoc, hBD, Matrix.mul_one]

/-- The stationary cross term disappears from the projected Johansen
score, and the complementary covariance is the innovation covariance. -/
theorem johansen_projected_score {m r k : ℕ} (hr : r ≤ m)
    (H Sigma : Matrix (Fin m) (Fin m) ℝ) (hH : H.PosDef)
    (A : Matrix (Fin m) (Fin r) ℝ) (Ap : Matrix (Fin m) (Fin (m-r)) ℝ)
    (hA : A.rank = r) (hAp : Ap.rank = m-r) (hOrth : Apᵀ * A = 0)
    (C : Matrix (Fin r) (Fin r) ℝ) (hCov : H = Sigma + A * C * Aᵀ)
    (U : Matrix (Fin k) (Fin m) ℝ) (ζ : Matrix (Fin k) (Fin r) ℝ) :
    let V := ζ * Aᵀ + U
    V * (H⁻¹ - H⁻¹ * A * (Aᵀ * H⁻¹ * A)⁻¹ * Aᵀ * H⁻¹) * Vᵀ =
      (U * Ap) * (Apᵀ * Sigma * Ap)⁻¹ * (U * Ap)ᵀ := by
  intro V
  rw [johansen_innovation_projection hr H hH A Ap hA hAp hOrth]
  have hOrth' : Aᵀ * Ap = 0 := granger_transpose_orthogonal _ _ hOrth
  have hComp : Apᵀ * H * Ap = Apᵀ * Sigma * Ap := by
    rw [hCov, Matrix.mul_add, Matrix.add_mul]
    have h0 : Apᵀ * (A * C * Aᵀ) = 0 := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hOrth, Matrix.zero_mul, Matrix.zero_mul]
    rw [h0, Matrix.zero_mul, add_zero]
  have hV : V * Ap = U * Ap := by
    dsimp only [V]
    rw [Matrix.add_mul, Matrix.mul_assoc _ Aᵀ Ap, hOrth', Matrix.mul_zero, zero_add]
  rw [hComp]
  simpa only [Matrix.mul_assoc, Matrix.transpose_mul] using
    (congrArg (fun M : Matrix (Fin k) (Fin (m-r)) ℝ =>
      M * (Apᵀ * Sigma * Ap)⁻¹ * Mᵀ) hV)

end Hansen_METRICS.Ch16
