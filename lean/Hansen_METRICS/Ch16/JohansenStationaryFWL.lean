import Hansen_METRICS.Ch16.JohansenSampleBlocks
import Hansen_METRICS.Ch07.ConsistencyAndCLT

/-! Orthogonal removal of the stationary Johansen regressors. -/

noncomputable section

open Matrix
open scoped Matrix
namespace Hansen_METRICS.Ch16

private theorem johansen_residualizer_transpose {n : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (Z : Matrix (Fin n) ι ℝ) :
    (johansenResidualizer Z)ᵀ = johansenResidualizer Z := by
  have hG : (Zᵀ*Z)ᵀ = Zᵀ*Z := by rw [Matrix.transpose_mul,Matrix.transpose_transpose]
  simp only [johansenResidualizer,Matrix.transpose_sub,Matrix.transpose_one,Matrix.transpose_mul,
    Matrix.transpose_transpose,Matrix.transpose_nonsing_inv,hG,Matrix.mul_assoc]

private theorem johansen_residualizer_mul_design {n : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (S : Matrix (Fin n) ι ℝ) (hS : IsUnit (Sᵀ*S)) :
    johansenResidualizer S * S = 0 := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).1 hS
  rw [johansenResidualizer, Matrix.sub_mul, Matrix.one_mul]
  have hX : S*(Sᵀ*S)⁻¹*Sᵀ*S = S*((Sᵀ*S)⁻¹*(Sᵀ*S)) := by simp only [Matrix.mul_assoc]
  rw [hX,Matrix.nonsing_inv_mul _ hd,Matrix.mul_one,sub_self]

/-- ECON Theorem 16.22. After residualizing the integrated design against the stationary design,
its cross moment with the response contains only the innovation term.
The normalization shows which three sample moments enter the correction. -/
theorem johansen_stationary_fwl_normalized_cross {n m r k : ℕ}
    (hn : 0 < n) (S : Matrix (Fin n) (Fin r) ℝ) (X : Matrix (Fin n) (Fin k) ℝ)
    (A : Matrix (Fin m) (Fin r) ℝ) (E U : Matrix (Fin n) (Fin m) ℝ)
    (hS : IsUnit (Sᵀ*S)) (hU : U = S*Aᵀ + E) :
    let c := (n:ℝ)⁻¹
    let M := johansenResidualizer S
    Sᵀ*(M*X) = 0 ∧
      c • ((M*X)ᵀ*U) =
        c • (Xᵀ*E) - (c • (Xᵀ*S))*(c • (Sᵀ*S))⁻¹*(c • (Sᵀ*E)) := by
  intro c M
  have hMt : Mᵀ = M := johansen_residualizer_transpose S
  have hMS : M*S = 0 := johansen_residualizer_mul_design S hS
  have hSM : Sᵀ*M = 0 := by
    have he := congrArg Matrix.transpose hMS
    simpa only [Matrix.transpose_mul,hMt,Matrix.transpose_zero] using he
  refine ⟨by rw [← Matrix.mul_assoc,hSM,Matrix.zero_mul],?_⟩
  have hCancel : (M*X)ᵀ*S = 0 := by
    rw [Matrix.transpose_mul,hMt,Matrix.mul_assoc,hMS,Matrix.mul_zero]
  have hE : (M*X)ᵀ*U = Xᵀ*E - Xᵀ*S*(Sᵀ*S)⁻¹*Sᵀ*E := by
    rw [hU,Matrix.mul_add,← Matrix.mul_assoc (M*X)ᵀ S Aᵀ,hCancel,Matrix.zero_mul,zero_add,
      Matrix.transpose_mul,hMt]
    dsimp only [M,johansenResidualizer]
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  have hc : c ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
  have hcoef : c * (c⁻¹*c) = c := by rw [inv_mul_cancel₀ hc, mul_one]
  rw [hE,smul_sub,Hansen_METRICS.Ch07.matrix_smul_inv hc]
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,hcoef,Matrix.mul_assoc]

end Hansen_METRICS.Ch16
