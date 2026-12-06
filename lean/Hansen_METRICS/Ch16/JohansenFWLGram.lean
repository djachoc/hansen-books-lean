import Hansen_METRICS.Ch16.JohansenStationaryFWL

/-! The normalized integrated Gram after removing finitely many stationary controls. -/

noncomputable section

open Matrix
open scoped Matrix

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.22. The integrated Gram loses the stationary projection at one smaller scale
than the original Gram. The scaled design moments display the extra factor. -/
theorem johansen_stationary_fwl_normalized_gram {n r k : ℕ}
    (hn : 0 < n) (S : Matrix (Fin n) (Fin r) ℝ) (X : Matrix (Fin n) (Fin k) ℝ)
    (hS : IsUnit (Sᵀ*S)) :
    let c := (n:ℝ)⁻¹
    let R := johansenResidualizer S*X
    c^2 • (Rᵀ*R) =
      c^2 • (Xᵀ*X) - c • ((c • (Xᵀ*S))*(c • (Sᵀ*S))⁻¹*(c • (Sᵀ*X))) := by
  intro c R
  let A : Matrix (Fin k) (Fin r) ℝ := 0
  have hResponse : X = S*Aᵀ + X := by simp [A]
  have hScore := (johansen_stationary_fwl_normalized_cross hn S X A X X hS hResponse).2
  change c • (Rᵀ*X) =
    c • (Xᵀ*X) - (c • (Xᵀ*S))*(c • (Sᵀ*S))⁻¹*(c • (Sᵀ*X)) at hScore
  have hOrth :=
    (johansen_stationary_fwl_normalized_cross hn S X A X X hS hResponse).1
  change Sᵀ*R = 0 at hOrth
  have hOrth' : Rᵀ*S = 0 := by
    have ht := congrArg Matrix.transpose hOrth
    simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_zero] using ht
  have hGram : Rᵀ*R = Rᵀ*X := by
    conv_lhs =>
      arg 2
      dsimp only [R,johansenResidualizer]
      rw [Matrix.sub_mul,Matrix.one_mul]
    rw [Matrix.mul_sub]
    have hz : Rᵀ*(S*(Sᵀ*S)⁻¹*Sᵀ*X) = 0 := by
      simp only [← Matrix.mul_assoc,hOrth',Matrix.zero_mul]
    rw [hz,sub_zero]
  rw [hGram,pow_two,← smul_smul,hScore,smul_sub,smul_smul]

end Hansen_METRICS.Ch16
