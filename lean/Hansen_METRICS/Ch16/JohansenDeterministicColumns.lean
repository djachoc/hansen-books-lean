import Hansen_METRICS.Ch16.JohansenNormalizedPencil

/-! Deterministic column shifts in the residualized sample pencil. -/

noncomputable section

open Matrix Finset
open scoped Matrix

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.22. An invertible change of nuisance coordinates leaves its residualizer
identical, even if the sample Gram is singular. -/
theorem johansen_residualizer_recode {n : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (Z : Matrix (Fin n) ι ℝ) (R : Matrix ι ι ℝ)
    (hR : IsUnit R) : johansenResidualizer (Z*R) = johansenResidualizer Z := by
  have hd : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det _).mp hR
  have hdt : IsUnit Rᵀ.det := by simpa only [Matrix.det_transpose] using hd
  unfold johansenResidualizer
  rw [Matrix.transpose_mul,
    show (Rᵀ*Zᵀ)*(Z*R) = (Rᵀ*(Zᵀ*Z))*R by simp only [Matrix.mul_assoc],
    Matrix.mul_inv_rev,Matrix.mul_inv_rev]
  trans 1 - Z*(R*R⁻¹)*(Zᵀ*Z)⁻¹*(Rᵀ⁻¹*Rᵀ)*Zᵀ
  · congr 1
    simp only [Matrix.mul_assoc]
  · rw [Matrix.mul_nonsing_inv _ hd,Matrix.nonsing_inv_mul _ hdt,Matrix.mul_one,Matrix.mul_one]

private theorem johansen_shift_residual_eq {n : ℕ} {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] (Z : Matrix (Fin n) ι ℝ)
    (hZ : IsUnit (Zᵀ*Z)) (X : Matrix (Fin n) κ ℝ) (B : Matrix ι κ ℝ) :
    johansenResidualizer Z*(X+Z*B) = johansenResidualizer Z*X := by
  have hc : Z*(Zᵀ*Z)⁻¹*Zᵀ*Z = Z := by
    calc
      _ = Z*((Zᵀ*Z)⁻¹*(Zᵀ*Z)) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hZ),Matrix.mul_one]
  have hM : johansenResidualizer Z*Z = 0 := by
    rw [johansenResidualizer,Matrix.sub_mul,Matrix.one_mul,hc,sub_self]
  rw [Matrix.mul_add,← Matrix.mul_assoc,hM,Matrix.zero_mul,add_zero]

/-- ECON Theorem 16.22. Nuisance-span shifts of the response and level regressors, accompanied
by a change of nuisance basis, leave only the level congruence in the pencil. -/
theorem johansen_shift_sample_pencil {n m : ℕ} {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (Z : Matrix (Fin n) ι ℝ) (hZ : IsUnit (Zᵀ*Z)) (R : Matrix ι ι ℝ) (hR : IsUnit R)
    (U : Matrix (Fin n) (Fin m) ℝ) (X : Matrix (Fin n) κ ℝ)
    (W : Matrix κ κ ℝ) (C : Matrix ι (Fin m) ℝ) (D : Matrix ι κ ℝ) :
    let M := johansenResidualizer Z
    let M' := johansenResidualizer (Z*R)
    let Q := johansenGramPencil (M*U) (M*X)
    johansenGramPencil (M'*(U+Z*C)) (M'*(X*W+Z*D)) =
      (Wᵀ*Q.1*W,Wᵀ*Q.2*W) := by
  intro M M' Q
  change johansenGramPencil (johansenResidualizer (Z*R)*(U+Z*C))
    (johansenResidualizer (Z*R)*(X*W+Z*D)) = _
  rw [johansen_residualizer_recode Z R hR,
    johansen_shift_residual_eq Z hZ U C,johansen_shift_residual_eq Z hZ (X*W) D,
    ← Matrix.mul_assoc]
  exact johansen_gram_pencil_recoding (M*U) (M*X) W

/-- ECON Theorem 16.22. A regressor augmented with a deterministic column can absorb arbitrary
multiples of that column by an invertible triangular change of basis. -/
theorem johansen_deterministic_column_change {n m : ℕ}
    (Y : Matrix (Fin n) (Fin m) ℝ) (u : Fin n → ℝ) (v : Fin m → ℝ) :
    let U : Matrix (Fin n) Unit ℝ := fun i _ => u i
    let V : Matrix Unit (Fin m) ℝ := Matrix.of (fun _ j => v j)
    let T := Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℝ) 0 V (1 : Matrix Unit Unit ℝ)
    IsUnit T ∧ Matrix.fromCols (Y+Matrix.vecMulVec u v) U = (Matrix.fromCols Y U)*T := by
  intro U V T
  have hT : T.det = 1 := by
    dsimp only [T]
    rw [Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,Matrix.det_one,one_mul]
  refine ⟨(Matrix.isUnit_iff_isUnit_det _).mpr (hT ▸ isUnit_one),?_⟩
  have hUV : U*V = Matrix.vecMulVec u v := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_unique]
    rfl
  dsimp only [T]
  rw [Matrix.fromCols_mul_fromBlocks,Matrix.mul_one,Matrix.mul_zero,zero_add,Matrix.mul_one,hUV]

end Hansen_METRICS.Ch16
