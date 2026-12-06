import Hansen_METRICS.Ch16.EngleGrangerDeterministicRecoding

noncomputable section

open Matrix
open scoped Matrix

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.20. Under the original drift restriction, subtracting the
deterministic drift from the levels leaves every fitted residual unchanged. -/
theorem engleGranger_residual_remove_drift {n m : ℕ} (trend : Bool)
    (Y : ℤ → EuclideanSpace ℝ (Fin (m+1))) (d : EuclideanSpace ℝ (Fin (m+1)))
    (hd : trend = false → d = 0)
    (hA : let Z (t : ℤ) := Y t - (t : ℝ) • d
      let A : Matrix (Fin n) (Fin (if trend then 2 else 1) ⊕ Fin m) ℝ :=
        fun i => cointegratingDesign trend Z ((i.val : ℤ)+1)
      IsUnit (Aᵀ * A).det) :
    cointegratingResidual n trend Y =
      cointegratingResidual n trend (fun t => Y t - (t : ℝ) • d) := by
  cases trend
  · simp [hd rfl]
  let Z (t : ℤ) := Y t - (t : ℝ) • d
  let C (a : Fin 2) (j : Fin (m+1)) := if a.val = 0 then 0 else d.ofLp j
  have hEq : (fun t : ℤ => Z t + WithLp.toLp 2 (fun j : Fin (m+1) =>
      ∑ a : Fin 2, (if a.val = 0 then 1 else (t : ℝ)) * C a j)) = Y := by
    funext t
    ext j
    simp [C, Z, Fin.sum_univ_two]
  have h := engleGranger_residual_add_deterministic true Z C hA
  exact (congrArg (cointegratingResidual n true) hEq).symm.trans h

end Hansen_METRICS.Ch16
