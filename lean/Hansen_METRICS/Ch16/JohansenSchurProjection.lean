import Hansen_METRICS.Ch16.JohansenInnovationProjection
import Hansen_METRICS.Ch16.JohansenMomentTrace

/-! The Johansen trace on the orthogonal complement of the adjustment space. -/

noncomputable section

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch16

set_option maxHeartbeats 500000 in
/-- ECON Theorem 16.22. In the limit, the stationary Gram factors out of the Schur complement.
The remaining trace depends on the innovation score and the covariance
in the complement of the adjustment space. -/
theorem johansen_moment_schur_trace_projected {m r d : ℕ} (hr : r ≤ m)
    (Sigma H : Matrix (Fin m) (Fin m) ℝ) (hH : H.PosDef)
    (A : Matrix (Fin m) (Fin r) ℝ) (Ap : Matrix (Fin m) (Fin (m-r)) ℝ)
    (hA : A.rank = r) (hAp : Ap.rank = m-r) (hOrth : Apᵀ*A = 0)
    (C : Matrix (Fin r) (Fin r) ℝ) (hC : C.PosDef)
    (hResponseGram : H = Sigma + A*C*Aᵀ)
    (Q : Matrix (Fin d) (Fin d) ℝ)
    (J : Matrix (Fin d) (Fin m) ℝ) (D : Matrix (Fin d) (Fin r) ℝ) :
    let z : JohansenMomentBlocks r d m := (((C,Q),(C*Aᵀ,D*Aᵀ+J)), H)
    IsUnit (z.1.2.1*z.2⁻¹*z.1.2.1ᵀ) ∧
      johansenMomentSchurTrace z =
        (Q⁻¹*((J*Ap)*(Apᵀ*Sigma*Ap)⁻¹*(J*Ap)ᵀ)).trace := by
  intro z
  let S := C*Aᵀ
  let V := D*Aᵀ+J
  let W := Aᵀ*H⁻¹*A
  have hW : W.PosDef := by
    simpa only [W,Matrix.conjTranspose_eq_transpose_of_trivial] using
      hH.inv.conjTranspose_mul_mul_same ((Ch07.matrix_rank_eq_iff_injective_mulVec _).mp hA)
  have hSt : Sᵀ = A*Cᵀ := by
    dsimp only [S]
    rw [Matrix.transpose_mul,Matrix.transpose_transpose]
  have hFactor : S*H⁻¹*Sᵀ = C*W*Cᵀ := by
    rw [hSt]
    simp only [S,W,Matrix.mul_assoc]
  have hu : IsUnit (S*H⁻¹*Sᵀ) := by
    rw [hFactor]
    exact (hC.isUnit.mul hW.isUnit).mul ((Matrix.isUnit_iff_isUnit_det _).mpr (by rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).mp hC.isUnit))
  have hc : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det _).mp hC.isUnit
  have hct : IsUnit Cᵀ.det := by simpa only [Matrix.det_transpose] using hc
  have hCancel : Cᵀ*(S*H⁻¹*Sᵀ)⁻¹*C = W⁻¹ := by
    rw [hFactor,Matrix.mul_inv_rev,Matrix.mul_inv_rev]
    calc
      Cᵀ*(Cᵀ⁻¹*(W⁻¹*C⁻¹))*C = ((Cᵀ*Cᵀ⁻¹)*W⁻¹)*(C⁻¹*C) := by
        simp only [Matrix.mul_assoc]
      _ = W⁻¹ := by
        rw [Matrix.mul_nonsing_inv _ hct,Matrix.nonsing_inv_mul _ hc,Matrix.one_mul,Matrix.mul_one]
  have hCross : (V*H⁻¹*Sᵀ)*(S*H⁻¹*Sᵀ)⁻¹*(S*H⁻¹*Vᵀ) =
      V*(H⁻¹*A*W⁻¹*Aᵀ*H⁻¹)*Vᵀ := by
    calc
      _ = V*(H⁻¹*A*(Cᵀ*(S*H⁻¹*Sᵀ)⁻¹*C)*Aᵀ*H⁻¹)*Vᵀ := by
        simp only [S,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc]
      _ = _ := by rw [hCancel]
  have hSchur : V*H⁻¹*Vᵀ - (V*H⁻¹*Sᵀ)*(S*H⁻¹*Sᵀ)⁻¹*(S*H⁻¹*Vᵀ) =
      V*(H⁻¹ - H⁻¹*A*W⁻¹*Aᵀ*H⁻¹)*Vᵀ := by
    rw [hCross,Matrix.mul_sub,Matrix.sub_mul]
  refine ⟨hu,?_⟩
  change (Q⁻¹*(V*H⁻¹*Vᵀ-(V*H⁻¹*Sᵀ)*(S*H⁻¹*Sᵀ)⁻¹*(S*H⁻¹*Vᵀ))).trace = _
  rw [hSchur, johansen_projected_score hr H Sigma hH A Ap hA hAp hOrth C hResponseGram J D]

end Hansen_METRICS.Ch16
