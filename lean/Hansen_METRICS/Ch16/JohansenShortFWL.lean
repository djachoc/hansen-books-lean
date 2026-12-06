import Hansen_METRICS.Ch16.JohansenSampleBlocks

/-! Joint short-run FWL updates in their actual sample scales. -/

noncomputable section

open Matrix
open scoped Matrix

namespace Hansen_METRICS.Ch16

private theorem johansen_short_inverse_scale {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ℝ}
    (hc : c ≠ 0) (A : Matrix ι ι ℝ) : (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  by_cases h : IsUnit A.det
  · refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,inv_mul_cancel₀ hc,one_smul,
      Matrix.nonsing_inv_mul _ h]
  · have h' : ¬ IsUnit (c • A).det := by
      rw [Matrix.det_smul]
      exact fun hu => h (isUnit_of_mul_isUnit_right hu)
    rw [Matrix.nonsing_inv_apply_not_isUnit _ h,Matrix.nonsing_inv_apply_not_isUnit _ h',
      smul_zero]


private theorem johansen_short_residualizer_projector {n : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (Z : Matrix (Fin n) ι ℝ) :
    (johansenResidualizer Z)ᵀ = johansenResidualizer Z ∧
      johansenResidualizer Z*johansenResidualizer Z = johansenResidualizer Z := by
  let M := johansenResidualizer Z
  have hG : (Zᵀ*Z)ᵀ = Zᵀ*Z := by rw [Matrix.transpose_mul,Matrix.transpose_transpose]
  have ht : Mᵀ = M := by
    simp only [M,johansenResidualizer,Matrix.transpose_sub,Matrix.transpose_one,
      Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_nonsing_inv,hG,
      Matrix.mul_assoc]
  refine ⟨ht,?_⟩
  change M*M = M
  by_cases h : IsUnit (Zᵀ*Z).det
  · have hZ : M*Z = 0 := by
      have hz : Z*(Zᵀ*Z)⁻¹*Zᵀ*Z = Z := by
        calc
          _ = Z*((Zᵀ*Z)⁻¹*(Zᵀ*Z)) := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [Matrix.nonsing_inv_mul _ h,Matrix.mul_one]
      dsimp only [M,johansenResidualizer]
      rw [Matrix.sub_mul,Matrix.one_mul,hz,sub_self]
    change M*(1-Z*(Zᵀ*Z)⁻¹*Zᵀ) = M
    rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,← Matrix.mul_assoc,hZ,
      Matrix.zero_mul,Matrix.zero_mul,sub_zero]
  · have hM : M = 1 := by
      dsimp only [M,johansenResidualizer]
      rw [Matrix.nonsing_inv_apply_not_isUnit _ h, Matrix.mul_zero,Matrix.zero_mul,sub_zero]
    rw [hM,Matrix.mul_one]

/-- ECON Theorem 16.22. The short-run projection updates a sample cross moment by the
normalized nuisance Gram and its two cross blocks. This remains exact
for the totalized inverse at singular finite-sample Grams. -/
theorem johansen_short_fwl_sample_cross {n : ℕ} {ι κ μ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype μ]
    (Z : Matrix (Fin n) ι ℝ) (X : Matrix (Fin n) κ ℝ) (Y : Matrix (Fin n) μ ℝ)
    {c : ℝ} (hc : c ≠ 0) :
    let M := johansenResidualizer Z
    c • ((M*X)ᵀ*(M*Y)) =
      c • (Xᵀ*Y) - (c • (Xᵀ*Z))*(c • (Zᵀ*Z))⁻¹*(c • (Zᵀ*Y)) := by
  intro M
  obtain ⟨ht,hi⟩ := johansen_short_residualizer_projector Z
  have h : (M*X)ᵀ*(M*Y) = Xᵀ*(M*Y) := by
    rw [Matrix.transpose_mul]
    change (Xᵀ*Mᵀ)*(M*Y) = _
    rw [show Mᵀ = M from ht]
    calc
      _ = Xᵀ*(M*M)*Y := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [show M*M = M from hi, Matrix.mul_assoc]
  rw [h]
  change c • (Xᵀ*((1-Z*(Zᵀ*Z)⁻¹*Zᵀ)*Y)) = _
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,smul_sub,johansen_short_inverse_scale hc]
  simp only [Matrix.mul_assoc,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    inv_mul_cancel₀ hc,one_smul]

end Hansen_METRICS.Ch16
