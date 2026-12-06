import Hansen_METRICS.Ch16.JohansenLongRecoding

/-! The exact long design with its deterministic columns scaled. -/

noncomputable section

open Matrix Finset
open scoped Matrix

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.22. Scaling the deterministic columns by a nonzero factor and recoding
the stochastic levels are simultaneously invertible on the long design. -/
theorem johansen_scaled_long_recode {n m p : ℕ} (model : JohansenDeterministic)
    (Y : ℤ → EuclideanSpace ℝ (Fin m)) (C : Matrix (Fin m) (Fin m) ℝ) (hC : IsUnit C)
    (a : ℝ) (ha : a ≠ 0) :
    let L := johansenLongDesign n p model Y
    let X : Matrix (Fin n) (Fin m) ℝ := fun i j => (Y ((i.val:ℤ)+p)).ofLp j
    let D := L.submatrix id (Fin.natAdd m)
    ∃ U : Matrix (Fin (m+model.longColumns)) (Fin (m+model.longColumns)) ℝ,
      IsUnit U ∧ (L*U).submatrix id finSumFinEquiv = Matrix.fromCols (X*C) (a • D) := by
  intro L X D
  let k := model.longColumns
  let e : (Fin m ⊕ Fin k) ≃ Fin (m+k) := finSumFinEquiv
  let g (j : Fin m ⊕ Fin k) : ℝ := Sum.elim (fun _ => 1) (fun _ => a) j
  let R := (Matrix.diagonal g).submatrix e.symm e.symm
  let F := johansenLongCoordinateRecode model C
  have hR : IsUnit R := by
    apply (Matrix.isUnit_submatrix_equiv _ _).mpr
    apply Matrix.isUnit_diagonal.mpr
    apply Pi.isUnit_iff.mpr
    intro i
    cases i with
    | inl j => exact isUnit_one
    | inr j => exact ha.isUnit
  refine ⟨F*R,(johansen_long_coordinate_recode_unit model hC).mul hR,?_⟩
  have hR' : R.submatrix e e = Matrix.diagonal g := by
    funext i j
    simp only [R,Matrix.submatrix_apply,Equiv.symm_apply_apply]
  change (L*(F*R)).submatrix id e = _
  rw [← Matrix.mul_assoc,← Matrix.submatrix_mul_equiv _ _ _ e e,hR',
    johansen_long_coordinate_recode_sample model Y C]
  funext i j
  rw [Matrix.mul_diagonal]
  cases j with
  | inl j =>
    change (X*C) i j*1 = (X*C) i j
    exact mul_one _
  | inr j =>
    change D i j*a = a*D i j
    exact mul_comm _ _

end Hansen_METRICS.Ch16
