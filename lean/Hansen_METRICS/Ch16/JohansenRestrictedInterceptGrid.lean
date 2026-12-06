import Hansen_METRICS.Ch16.JohansenTrailingDesignLaw
import Hansen_METRICS.Ch16.JohansenLinearInnovations

/-! Finite innovation walk for the restricted-intercept design. -/

noncomputable section

open Matrix Finset
open scoped Matrix

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.22. The exact restricted-intercept sample grid contains the recoded
integrated innovation walk and the square-root scaled constant column. -/
theorem johansen_restricted_intercept_walk_design {Ω : Type*} {m r n : ℕ} (hr : r ≤ m) (hn : 0 < n)
    (H : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin (m-r)) (Fin m) ℝ)
    (hH : H.submatrix (johansenTrailingIndex hr 0) id = B) (e : VectorSeries Ω m) (ω : Ω) :
    let e' (t : ℤ) (u : Ω) := (Matrix.toEuclideanLin H).toContinuousLinearMap (e t u)
    let path : UnitPath (m-r) := selectPathCoordinates (johansenTrailingIndex hr 0) (normalizedPartialSumPath e' n ω)
    let Q : Matrix (Fin n) (Fin (m-r+1)) ℝ := fun t j =>
      Real.sqrt (n:ℝ)*johansenLimitRegressor .restrictedIntercept false path (unitTimeGrid n t.castSucc,j)
    let W : Matrix (Fin n) (Fin (m-r)) ℝ := fun t j => (B *ᵥ (vectorPartialSum e t.val ω).ofLp) j
    let Z : Matrix (Fin n) (Fin 1) ℝ := fun _ _ => Real.sqrt (n:ℝ)
    Q = (Matrix.fromCols W Z).submatrix id finSumFinEquiv.symm := by
  intro e' path Q W Z
  let f : Fin (m-r) → Fin m := johansenTrailingIndex hr 0
  let q : Fin (m-r) ⊕ Fin 1 ≃ Fin (m-r+1) := finSumFinEquiv
  have hSum (k : ℕ) :
      vectorPartialSum e' k ω = (Matrix.toEuclideanLin H).toContinuousLinearMap (vectorPartialSum e k ω) := by
    simp only [vectorPartialSum,e',map_sum]
  have hs : Real.sqrt (n:ℝ) ≠ 0 := (Real.sqrt_pos.2 (Nat.cast_pos.mpr hn)).ne'
  funext t j
  obtain ⟨j,rfl⟩ := q.surjective j
  cases j with
  | inl j =>
    have hj : (q (Sum.inl j)).val < m-r := j.isLt
    change Q t (q _) = (Matrix.fromCols W Z) t (q.symm (q _))
    rw [q.symm_apply_apply]
    change Real.sqrt (n:ℝ)*johansenLimitRegressor .restrictedIntercept false path
      (unitTimeGrid n t.castSucc,q (Sum.inl j)) = W t j
    have h := johansenLimitRegressor_apply (d:=m-r) .restrictedIntercept false path
      (unitTimeGrid n t.castSucc) (q (Sum.inl j))
    simp only [dite_eq_left hj] at h
    rw [h]
    change Real.sqrt (n:ℝ)*((Real.sqrt (n:ℝ))⁻¹ •
      vectorPartialSum e' (seriesGridIndex n (unitTimeGrid n t.castSucc)).val ω).ofLp (f j) = W t j
    rw [seriesGridIndex_unitTimeGrid]
    change Real.sqrt (n:ℝ)*((Real.sqrt (n:ℝ))⁻¹ • vectorPartialSum e' t.val ω).ofLp (f j) = W t j
    rw [hSum]
    simp only [WithLp.ofLp_smul,Pi.smul_apply,smul_eq_mul,← mul_assoc,mul_inv_cancel₀ hs,one_mul]
    change (H *ᵥ (vectorPartialSum e t.val ω).ofLp) (f j) =
      (B *ᵥ (vectorPartialSum e t.val ω).ofLp) j
    rw [← hH]
    rfl
  | inr j =>
    have hj : ¬(q (Sum.inr j)).val < m-r := by
      change ¬ ((m-r)+j.val < (m-r))
      omega
    change Q t (q _) = (Matrix.fromCols W Z) t (q.symm (q _))
    rw [q.symm_apply_apply]
    change Real.sqrt (n:ℝ)*johansenLimitRegressor .restrictedIntercept false path
      (unitTimeGrid n t.castSucc,q (Sum.inr j)) = Z t j
    have h := johansenLimitRegressor_apply (d:=m-r) .restrictedIntercept false path
      (unitTimeGrid n t.castSucc) (q (Sum.inr j))
    simp only [dite_eq_right hj] at h
    rw [h]
    exact mul_one _

end Hansen_METRICS.Ch16
