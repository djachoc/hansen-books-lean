import Hansen_METRICS.Ch03.LeastSquaresAlgebra

noncomputable section

open Matrix
open scoped Matrix

namespace Hansen_METRICS.Ch16

open Hansen_METRICS.Ch03

/-- Rescaling columns and the response gives exact transformations of the
inverse Gram, coefficient, and residual of a full-rank least-squares fit. -/
theorem leastSquares_rescale_columns {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (X : Matrix ι κ ℝ) (hX : IsUnit (Xᵀ * X).det) (y : ι → ℝ)
    (v : κ → ℝ) (hv : ∀ j, v j ≠ 0) (u : ℝ) :
    let D := Matrix.diagonal v
    let E := Matrix.diagonal (fun j => (v j)⁻¹)
    let W := X * D
    (Wᵀ * W)⁻¹ = E * (Xᵀ * X)⁻¹ * E ∧
    olsCoef W (u • y) = u • E *ᵥ olsCoef X y ∧
    olsResid W (u • y) = u • olsResid X y := by
  dsimp only
  let D := Matrix.diagonal v
  let E := Matrix.diagonal (fun j => (v j)⁻¹)
  let Q := Xᵀ * X
  let W := X * D
  have hED : E * D = 1 := by
    simp [E, D, hv]
  have hDE : D * E = 1 := by
    simp [D, E, hv]
  have hW : Wᵀ * W = D * Q * D := by
    dsimp [W, Q]
    rw [Matrix.transpose_mul, Matrix.diagonal_transpose]
    simp only [D, Matrix.mul_assoc]
  have hInv : (Wᵀ * W)⁻¹ = E * Q⁻¹ * E := by
    apply Matrix.inv_eq_left_inv
    rw [hW]
    calc
      E * Q⁻¹ * E * (D * Q * D) = E * Q⁻¹ * (E * D) * Q * D := by
        simp only [Matrix.mul_assoc]
      _ = E * (Q⁻¹ * Q) * D := by rw [hED, mul_one, ← Matrix.mul_assoc E Q⁻¹ Q]
      _ = 1 := by rw [Matrix.nonsing_inv_mul Q hX, mul_one, hED]
  have hScore : Wᵀ *ᵥ (u • y) = u • D *ᵥ (Xᵀ *ᵥ y) := by
    dsimp [W]
    rw [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec]
  have hcoef : olsCoef W (u • y) = u • E *ᵥ olsCoef X y := by
    rw [olsCoef, hInv, hScore, Matrix.mulVec_smul]
    have h : (E * Q⁻¹ * E) *ᵥ (D *ᵥ (Xᵀ *ᵥ y)) = E *ᵥ olsCoef X y := by
      rw [olsCoef]
      have hEDvec (z : κ → ℝ) : E *ᵥ (D *ᵥ z) = z := by
        rw [Matrix.mulVec_mulVec, hED, Matrix.one_mulVec]
      simp only [← Matrix.mulVec_mulVec, hEDvec, Q]
    rw [h]
  refine ⟨hInv, hcoef, ?_⟩
  rw [olsResid, olsFitted, hcoef, Matrix.mulVec_smul]
  rw [show W *ᵥ (E *ᵥ olsCoef X y) = X *ᵥ olsCoef X y by
    rw [Matrix.mulVec_mulVec]
    rw [show W * E = X by dsimp [W]; rw [Matrix.mul_assoc, hDE, Matrix.mul_one]]]
  rw [olsResid, olsFitted, smul_sub]

end Hansen_METRICS.Ch16


