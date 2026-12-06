import Hansen_METRICS.Ch16.JohansenSplitFit

/-! Level-coordinate recoding with deterministic columns retained. -/

noncomputable section

open Matrix Finset
open scoped Matrix

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.22. An invertible recoding of the stochastic level coordinates extends
to the complete long design by fixing its deterministic columns. -/
def johansenLongCoordinateRecode {m : ℕ} (model : JohansenDeterministic)
    (C : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin (m+model.longColumns)) (Fin (m+model.longColumns)) ℝ :=
  (Matrix.fromBlocks C 0 0 (1 : Matrix (Fin model.longColumns) (Fin model.longColumns) ℝ)).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm

theorem johansen_long_coordinate_recode_unit {m : ℕ} (model : JohansenDeterministic)
    {C : Matrix (Fin m) (Fin m) ℝ} (hC : IsUnit C) :
    IsUnit (johansenLongCoordinateRecode model C) := by
  apply (Matrix.isUnit_submatrix_equiv _ _).mpr
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,mul_one]
  exact (Matrix.isUnit_iff_isUnit_det _).mp hC

/-- ECON Theorem 16.22. The recoded long design consists of transformed level columns and
the original deterministic columns in their original order. -/
theorem johansen_long_coordinate_recode_sample {n m p : ℕ} (model : JohansenDeterministic)
    (Y : ℤ → EuclideanSpace ℝ (Fin m)) (C : Matrix (Fin m) (Fin m) ℝ) :
    let L := johansenLongDesign n p model Y
    let X : Matrix (Fin n) (Fin m) ℝ := fun t j => (Y ((t.val:ℤ)+p) ).ofLp j
    let D := L.submatrix id (Fin.natAdd m)
    (L*(johansenLongCoordinateRecode model C)).submatrix id finSumFinEquiv =
      Matrix.fromCols (X*C) D := by
  intro L X D
  let R := Matrix.fromBlocks C 0 0 (1 : Matrix (Fin model.longColumns) (Fin model.longColumns) ℝ)
  let e : (Fin m ⊕ Fin model.longColumns) ≃ Fin (m+model.longColumns) := finSumFinEquiv
  have hL : L.submatrix id e = Matrix.fromCols X D := by
    funext i j
    rcases j with j|j
    · have htime : (i.val:ℤ)+p+1-1 = (i.val:ℤ)+p := by ring
      change L i (Fin.castAdd model.longColumns j) = X i j
      simp only [L,johansenLongDesign,Fin.val_castAdd,j.isLt,dite_true,htime,X]
    · rfl
  have hR : (johansenLongCoordinateRecode model C).submatrix e e = R := by
    funext i j
    simp only [johansenLongCoordinateRecode,Matrix.submatrix_apply,e,Equiv.symm_apply_apply,R]
  have hSub : (L*(johansenLongCoordinateRecode model C)).submatrix id e =
      (L.submatrix id e)*((johansenLongCoordinateRecode model C).submatrix e e) :=
    (Matrix.submatrix_mul_equiv _ _ _ e e).symm
  rw [hSub,hL,hR]
  simp only [R,Matrix.fromCols_mul_fromBlocks,Matrix.mul_zero,Matrix.mul_one,add_zero,zero_add]

end Hansen_METRICS.Ch16
