import Hansen_METRICS.Ch16.EngleGrangerSieveLimit

noncomputable section

open Matrix
open scoped Matrix

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.20. Exact scalar Schur complements expressed through
level-lag scores, feasible predictor coefficients, and response moments. -/
theorem engleGranger_scalar_moments_score_readout {q N : ℕ} (R : ℤ → ℝ) (s : ℝ) :
    let X := engleGrangerLagDesign q N R
    let y := adfResponse q N R
    let z (i : Fin N) := s*R ((i.val:ℤ)+q)
    let v := Xᵀ *ᵥ z
    let d := Xᵀ *ᵥ y
    let H := (Xᵀ*X)⁻¹
    let a := H *ᵥ d
    engleGrangerScalarMoments (n := N) (q := q) R s =
      (z ⬝ᵥ z-v ⬝ᵥ (H *ᵥ v),z ⬝ᵥ y-v ⬝ᵥ a,(N:ℝ)⁻¹*(y ⬝ᵥ y)-(N:ℝ)⁻¹*(d ⬝ᵥ a)) := by
  intro X y z v d H a
  let Z : Matrix (Fin N) (Fin 1) ℝ := fun i _ => z i
  have hZ (i : Fin N) : Z i 0 = z i := rfl
  have hV (j : Fin q) : (Zᵀ*X) 0 j = v j := by
    simp only [Matrix.mul_apply,Matrix.transpose_apply,hZ,v,Matrix.mulVec,dotProduct]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hV' (j : Fin q) : (Xᵀ*Z) j 0 = v j := by
    simp only [Matrix.mul_apply,Matrix.transpose_apply,hZ,v,Matrix.mulVec,dotProduct]
  have hInner : ((Zᵀ * Z) 0 0) = z ⬝ᵥ z := by
    simp only [Matrix.mul_apply,Matrix.transpose_apply,hZ,dotProduct]
  have hProj : ((Zᵀ*X*H*(Xᵀ*Z)) 0 0) = v ⬝ᵥ (H *ᵥ v) := by
    rw [Matrix.mul_assoc (Zᵀ*X)]
    simp only [Matrix.mul_apply,hV,hV',Matrix.mulVec,dotProduct]
  have hScore : ((Zᵀ *ᵥ y) 0) = z ⬝ᵥ y := by simp only [Matrix.mulVec,Matrix.transpose_apply,hZ,dotProduct]
  have hScoreProj : ((Zᵀ*X*H) *ᵥ d) 0 = v ⬝ᵥ a := by
    rw [← Matrix.mulVec_mulVec]
    simp only [a,Matrix.mulVec,dotProduct,hV]
  change (((Zᵀ * Z-Zᵀ*X*H*(Xᵀ*Z)) 0 0),
      ((Zᵀ *ᵥ y - (Zᵀ*X*H) *ᵥ d) 0),_) = _
  simp only [Matrix.sub_apply,Pi.sub_apply,hInner,hProj,hScore,hScoreProj]
  rfl

end Hansen_METRICS.Ch16
