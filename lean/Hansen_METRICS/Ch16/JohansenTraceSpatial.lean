import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Nonsingular spatial changes of the integrated Gram and score. -/

noncomputable section

open Matrix
open scoped Matrix

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.22. Simultaneous spatial recoding of the integrated path and innovation
score leaves the Johansen trace invariant. -/
theorem johansen_trace_spatial_invariant {R : Type*} [Field R] {d k : ℕ}
    (Q C : Matrix (Fin d) (Fin d) R) (Sigma H : Matrix (Fin k) (Fin k) R)
    (J : Matrix (Fin d) (Fin k) R)
    (hC : IsUnit C) (hH : IsUnit H) :
    ((C*Q*Cᵀ)⁻¹*((C*J*Hᵀ)*(H*Sigma*Hᵀ)⁻¹*(C*J*Hᵀ)ᵀ)).trace =
      (Q⁻¹*(J*Sigma⁻¹*Jᵀ)).trace := by
  have hCd : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det _).mp hC
  have hCtd : IsUnit Cᵀ.det := by simpa only [Matrix.det_transpose] using hCd
  have hHd : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det _).mp hH
  have hHtd : IsUnit Hᵀ.det := by simpa only [Matrix.det_transpose] using hHd
  have hScore : (C*J*Hᵀ)*(H*Sigma*Hᵀ)⁻¹*(C*J*Hᵀ)ᵀ = C*(J*Sigma⁻¹*Jᵀ)*Cᵀ := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose]
    calc
      _ = C*J*(Hᵀ*Hᵀ⁻¹)*Sigma⁻¹*(H⁻¹*H)*Jᵀ*Cᵀ := by
        simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [Matrix.mul_nonsing_inv _ hHtd,Matrix.nonsing_inv_mul _ hHd,Matrix.mul_one,Matrix.mul_one]
        simp only [Matrix.mul_assoc]
  have hAll : (C*Q*Cᵀ)⁻¹*(C*(J*Sigma⁻¹*Jᵀ)*Cᵀ) =
      (Cᵀ⁻¹ * (Q⁻¹*(J*Sigma⁻¹*Jᵀ))) * Cᵀ := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev]
    calc
      _ = Cᵀ⁻¹*Q⁻¹*(C⁻¹*C)*(J*Sigma⁻¹*Jᵀ)*Cᵀ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [Matrix.nonsing_inv_mul _ hCd,Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hScore,hAll,Matrix.trace_mul_comm,← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hCtd,Matrix.one_mul]

end Hansen_METRICS.Ch16
