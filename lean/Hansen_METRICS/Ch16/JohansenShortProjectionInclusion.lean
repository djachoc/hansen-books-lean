import Hansen_METRICS.Ch16.JohansenCorrectionInLags

/-! Projection onto the full short-run design absorbs each selected subdesign. -/

noncomputable section

open Matrix
open scoped Matrix

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.22. The residualizer of a nonsingular design kills every linear
combination of its columns. -/
theorem johansen_short_annihilates_selected_design {n q : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (Z : Matrix (Fin n) I ℝ) (R : Matrix I (Fin q) ℝ) (hZ : IsUnit (Zᵀ*Z)) :
    johansenResidualizer Z*(Z*R) = 0 := by
  have h := johansen_short_residualize_sub_lag_span Z (0 : Matrix (Fin n) (Fin q) ℝ) R hZ
  simpa only [zero_sub,Matrix.mul_neg,Matrix.mul_zero,neg_eq_zero] using h

/-- ECON Theorem 16.22. Residualizing again against a fixed selection of the same design
does not change the full short-run residualizer. -/
theorem johansen_short_subprojection_absorbed {n q : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (Z : Matrix (Fin n) I ℝ) (R : Matrix I (Fin q) ℝ) (hZ : IsUnit (Zᵀ*Z)) :
    johansenResidualizer Z*johansenResidualizer (Z*R) = johansenResidualizer Z := by
  have hz := johansen_short_annihilates_selected_design Z R hZ
  let N := Z*R
  let M := johansenResidualizer Z
  change M*(1-N*(Nᵀ*N)⁻¹*Nᵀ) = M
  rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,← Matrix.mul_assoc]
  change M-(M*N)*(Nᵀ*N)⁻¹*Nᵀ = M
  rw [hz,Matrix.zero_mul,Matrix.zero_mul,sub_zero]

/-- ECON Theorem 16.22. An injective column selection of a full-rank short design still has
a nonsingular sample Gram. -/
theorem johansen_unit_selected_short_gram {n q : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (Z : Matrix (Fin n) I ℝ) (R : Matrix I (Fin q) ℝ)
    (hZ : IsUnit (Zᵀ*Z)) (hR : Function.Injective R.mulVec) :
    IsUnit ((Z*R)ᵀ*(Z*R)) := by
  have hPSD : (Zᵀ*Z).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_conjTranspose_mul_self Z
  have hPD := hPSD.posDef_iff_isUnit.mpr hZ
  have h := hPD.conjTranspose_mul_mul_same hR
  apply Matrix.PosDef.isUnit
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial,Matrix.transpose_mul,Matrix.mul_assoc] using h

end Hansen_METRICS.Ch16
