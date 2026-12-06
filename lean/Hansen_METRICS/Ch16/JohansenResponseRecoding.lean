import Hansen_METRICS.Ch16.JohansenNormalizedPencil

/-! Invertible response recoding in the Johansen sample pencil. -/

noncomputable section

open Matrix
open scoped Matrix

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.22. Any invertible response recoding leaves the Johansen sample pencil
unchanged. The identity holds for a singular response Gram as well. -/
theorem johansen_gram_pencil_response_recode {n m : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (U : Matrix (Fin n) (Fin m) ℝ) (X : Matrix (Fin n) I ℝ)
    (D : Matrix (Fin m) (Fin m) ℝ) (hD : IsUnit D) :
    johansenGramPencil (U*D) X = johansenGramPencil U X := by
  have hd : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det _).mp hD
  have hdt : IsUnit (Dᵀ).det := by simpa only [Matrix.det_transpose] using hd
  have hGr : ((U*D)ᵀ*(U*D)) = Dᵀ*(Uᵀ*U)*D := by
    simp only [Matrix.transpose_mul,Matrix.mul_assoc]
  apply Prod.ext
  swap
  · rfl
  dsimp only [johansenGramPencil]
  rw [hGr,Matrix.mul_inv_rev,Matrix.mul_inv_rev,Matrix.transpose_mul]
  calc
    _ = Xᵀ*U*(D*D⁻¹)*(Uᵀ*U)⁻¹*((Dᵀ)⁻¹*Dᵀ)*Uᵀ*X := by
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [Matrix.mul_nonsing_inv _ hd,Matrix.nonsing_inv_mul _ hdt,
        Matrix.mul_one,Matrix.mul_one]

end Hansen_METRICS.Ch16
