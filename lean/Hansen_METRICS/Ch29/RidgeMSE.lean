import Hansen_METRICS.Ch29.Ridge
import Mathlib.Tactic

noncomputable section

open Matrix

namespace Hansen_METRICS.Ch29

private theorem ridgeMiddle_pos {k : ℕ} {Q : Matrix (Fin k) (Fin k) ℝ}
    (hQ : Q.PosDef) (β : Fin k → ℝ) {lam σ : ℝ} (hlam : 0 < lam) (hσ : 0 < σ)
    (hsize : lam * (β ⬝ᵥ β) < 2 * σ) :
    (((2 * σ) • (1 : Matrix (Fin k) (Fin k) ℝ) - lam • vecMulVec β β) +
      (lam * σ) • Q⁻¹).PosDef := by
  have hA : ((2 * σ) • (1 : Matrix (Fin k) (Fin k) ℝ) - lam • vecMulVec β β).PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos ?_ (fun x hx => ?_)
    · change ((2 * σ) • (1 : Matrix (Fin k) (Fin k) ℝ) - lam • vecMulVec β β)ᴴ = _
      rw [conjTranspose_eq_transpose_of_trivial]
      simp [transpose_sub, transpose_vecMulVec]
    · rw [star_trivial, sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec,
        vecMulVec_mulVec, dotProduct_sub, dotProduct_smul, dotProduct_smul]
      have hquad := Matrix.PosDef.one.dotProduct_mulVec_pos hx
      rw [star_trivial, one_mulVec] at hquad
      have hcs : (β ⬝ᵥ x) ^ 2 ≤ (β ⬝ᵥ β) * (x ⬝ᵥ x) := by
        simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ β x
      have hPos := mul_pos (sub_pos.mpr hsize) hquad
      have hbd := mul_le_mul_of_nonneg_left hcs hlam.le
      have hmul : (MulOpposite.op (β ⬝ᵥ x) • β) = (β ⬝ᵥ x) • β := by
        ext i
        simp [Pi.smul_apply, mul_comm]
      rw [hmul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, dotProduct_comm x β]
      nlinarith only [hPos, hbd]
  exact hA.add_posSemidef (hQ.inv.smul (mul_pos hlam hσ)).posSemidef

/-- ECON Theorem 29.2. Under homoskedasticity and the stated bound on the
positive ridge penalty, the OLS mean-squared-error matrix minus the ridge
mean-squared-error matrix is positive definite. -/
theorem theorem_29_2 {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (β : Fin k → ℝ)
    (hX : (Xᵀ * X).PosDef) {lam σ : ℝ} (hlam : 0 < lam) (hσ : 0 < σ)
    (hsize : lam * (β ⬝ᵥ β) < 2 * σ) :
    let Q := Xᵀ * X
    let B := ridgeGram X lam
    (σ • Q⁻¹ - σ • (B⁻¹ * Q * B⁻¹) - lam ^ 2 •
      (B⁻¹ * vecMulVec β β * B⁻¹)).PosDef := by
  let Q := Xᵀ * X
  let B := ridgeGram X lam
  let M := σ • Q⁻¹ - σ • (B⁻¹ * Q * B⁻¹) - lam ^ 2 •
    (B⁻¹ * vecMulVec β β * B⁻¹)
  let W := (2 * σ) • (1 : Matrix (Fin k) (Fin k) ℝ) - lam • vecMulVec β β +
    (lam * σ) • Q⁻¹
  have hB : B.PosDef := (result_29_5_full_rank_ridge_inverse X hlam).1
  have hBdet := (Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit
  have hQdet := (Matrix.isUnit_iff_isUnit_det Q).mp hX.isUnit
  have hBB : B * B⁻¹ = 1 := mul_nonsing_inv _ hBdet
  have hIB : B⁻¹ * B = 1 := nonsing_inv_mul _ hBdet
  have hQQ : Q * Q⁻¹ = 1 := mul_nonsing_inv _ hQdet
  have hIQ : Q⁻¹ * Q = 1 := nonsing_inv_mul _ hQdet
  have hBdef : B = Q + lam • 1 := rfl
  have hMid : B * Q⁻¹ * B = Q + (2 * lam) • 1 + lam ^ 2 • Q⁻¹ := by
    have h₁ : B * Q⁻¹ = 1 + lam • Q⁻¹ := by
      rw [hBdef, add_mul, smul_mul, hQQ, one_mul]
    rw [h₁, hBdef, add_mul, one_mul, mul_add, smul_mul, hIQ,
      smul_mul, Matrix.mul_smul, mul_one, smul_smul, pow_two]
    module
  have cancelB (A : Matrix (Fin k) (Fin k) ℝ) : B * (B⁻¹ * A * B⁻¹) * B = A := by
    calc
      _ = (B * B⁻¹) * A * (B⁻¹ * B) := by noncomm_ring
      _ = A := by simp [hBB, hIB]
  have hCong : B * M * B = lam • W := by
    calc
      B * M * B =
          σ • (B * Q⁻¹ * B) - σ • Q - lam ^ 2 • vecMulVec β β := by
        simp only [M, mul_sub, sub_mul, Matrix.mul_smul, smul_mul, cancelB]
      _ = _ := by
        rw [hMid]
        dsimp [W]
        module
  have hSymm : B⁻¹ᴴ = B⁻¹ := hB.inv.1
  have hi : Function.Injective (B⁻¹).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr (Matrix.isUnit_nonsing_inv_iff.mpr hB.isUnit)
  have hPD := ((ridgeMiddle_pos hX β hlam hσ hsize).smul hlam).conjTranspose_mul_mul_same hi
  change M.PosDef
  rw [hSymm] at hPD
  have hEqual : B⁻¹ * (lam • W) * B⁻¹ = M := by
    rw [← hCong]
    calc
      _ = (B⁻¹ * B) * M * (B * B⁻¹) := by noncomm_ring
      _ = M := by simp [hIB, hBB]
  exact hEqual ▸ hPD

end Hansen_METRICS.Ch29
