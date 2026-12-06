import Hansen_METRICS.Ch16.EngleGrangerFittedFirstStage
import Mathlib.LinearAlgebra.Matrix.Block

noncomputable section

open Matrix
open scoped Matrix

namespace Hansen_METRICS.Ch16

/-- The block corresponding to a change of regressor coordinates leaves
the deterministic first-stage columns fixed. -/
theorem engleGranger_deterministic_regressor_recode_isUnit {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (T : Matrix κ κ ℝ) (hT : IsUnit T) :
    IsUnit (Matrix.fromBlocks (1 : Matrix ι ι ℝ) 0 0 T) := by
  let A := Matrix.fromBlocks (1 : Matrix ι ι ℝ) 0 0 T
  let B := Matrix.fromBlocks (1 : Matrix ι ι ℝ) 0 0 T⁻¹
  have h : A*B = 1 := by
    simp only [A,B,Matrix.fromBlocks_multiply,Matrix.one_mul,Matrix.mul_nonsing_inv _ 
      ((Matrix.isUnit_iff_isUnit_det _).mp hT),Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,
      Matrix.fromBlocks_one]
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  have hd := congrArg Matrix.det h
  rw [Matrix.det_mul,Matrix.det_one] at hd
  exact IsUnit.of_mul_eq_one _ hd

/-- Projection normal equations are invariant under an invertible change
of regressors and under an outcome shift along the regressor span. -/
theorem engleGranger_projection_recode {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G A : Matrix ι ι ℝ) (hG : IsUnit G.det) (hA : IsUnit A.det)
    (v w : ι → ℝ) (s : ℝ) :
    let β := G⁻¹ *ᵥ v
    let β' := (A*G*Aᵀ)⁻¹ *ᵥ (A *ᵥ (s • v+G *ᵥ w))
    Aᵀ *ᵥ β' = s • β+w := by
  intro β β'
  have hNew : IsUnit (A*G*Aᵀ).det := by
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
    exact (hA.mul hG).mul hA
  have hOld : G *ᵥ β = v := by
    unfold β
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hG,Matrix.one_mulVec]
  have hNewEq : (A*G*Aᵀ) *ᵥ β' = A *ᵥ (s • v+G *ᵥ w) := by
    unfold β'
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hNew,Matrix.one_mulVec]
  have hAG : IsUnit (A*G).det := by rw [Matrix.det_mul]; exact hA.mul hG
  apply (Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hAG))
  have hInner : G *ᵥ (s • β+w) = s • v+G *ᵥ w := by
    rw [Matrix.mulVec_add,Matrix.mulVec_smul,hOld]
  rw [Matrix.mulVec_mulVec,hNewEq,← Matrix.mulVec_mulVec,hInner]

/-- The fitted residual after a nonsingular fixed linear recoding of
features and an outcome change along their span. -/
theorem engleGranger_recoded_residual_value {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G A : Matrix ι ι ℝ) (hG : IsUnit G.det) (hA : IsUnit A.det)
    (v w x : ι → ℝ) (s y : ℝ) :
    let β := G⁻¹ *ᵥ v
    let β' := (A*G*Aᵀ)⁻¹ *ᵥ (A *ᵥ (s • v+G *ᵥ w))
    (s*y+w ⬝ᵥ x)-β' ⬝ᵥ (A *ᵥ x) = s*(y-β ⬝ᵥ x) := by
  intro β β'
  have hb : Aᵀ *ᵥ β' = s • β+w := engleGranger_projection_recode G A hG hA v w s
  rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose, hb,add_dotProduct,smul_dotProduct,smul_eq_mul]
  ring

end Hansen_METRICS.Ch16
