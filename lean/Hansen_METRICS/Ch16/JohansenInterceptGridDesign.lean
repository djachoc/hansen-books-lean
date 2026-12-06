import Hansen_METRICS.Ch16.JohansenDemeanedGrid
import Hansen_METRICS.Ch16.JohansenTrailingDesignLaw
import Hansen_METRICS.Ch16.JohansenStationaryStack

/-! Exact demeaning and clock normalizations for models with a short intercept. -/

noncomputable section

open Matrix Finset
open scoped Matrix

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.22. Grid values of the retained deterministic designs are exactly demeaned
innovation sums, except for the drift or restricted-trend coordinate. -/
theorem johansen_intercept_grid_design {Ω : Type*} {m r n : ℕ}
    (hr : r ≤ m) (hn : 0 < n) (e : VectorSeries Ω m) (ω : Ω)
    (H : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin (m-r)) (Fin m) ℝ)
    (hH : H.submatrix (johansenTrailingIndex hr 0) id = B)
    (model : JohansenDeterministic) (hModel : model.shortColumns = 1) (drift : Bool)
    (t : Fin n) (j : Fin (m-r+model.longColumns)) :
    let d := m-r
    let e' (k : ℤ) (u : Ω) := (Matrix.toEuclideanLin H).toContinuousLinearMap (e k u)
    let path : UnitPath d := selectPathCoordinates (johansenTrailingIndex hr 0) (normalizedPartialSumPath e' n ω)
    let W (k : ℕ) (i : Fin d) := (B *ᵥ (vectorPartialSum e k ω).ofLp) i
    let T := Real.sqrt (n:ℝ)*((t.val:ℝ)/(n:ℝ)-1/2)
    Real.sqrt (n:ℝ)*johansenLimitRegressor model drift path (unitTimeGrid n t.castSucc,j) =
      if hj : j.val < d then
        if model.shortColumns = model.longColumns ∨ (drift && decide (j.val+1=d)) = false then
          W t.val ⟨j.val,hj⟩-(n:ℝ)⁻¹*∑ k : Fin n,W k.val ⟨j.val,hj⟩
        else T
      else T := by
  intro d e' path W T
  let f := johansenTrailingIndex hr 0
  let X (k : ℕ) := johansenRectangularCLM B (vectorPartialSum e k ω)
  have hSum (k : ℕ) :
      vectorPartialSum e' k ω = (Matrix.toEuclideanLin H).toContinuousLinearMap (vectorPartialSum e k ω) := by
    simp only [vectorPartialSum,e',map_sum]
  have hP : path = seriesStepPath n (fun k => (Real.sqrt (n:ℝ))⁻¹ • X k) := by
    apply lp.ext
    funext x
    obtain ⟨s,i⟩ := x
    let k := (seriesGridIndex n s).val
    change ((Real.sqrt (n:ℝ))⁻¹ • vectorPartialSum e' k ω).ofLp (f i) =
      ((Real.sqrt (n:ℝ))⁻¹ • X k).ofLp i
    rw [hSum]
    simp only [WithLp.ofLp_smul,Pi.smul_apply,smul_eq_mul,X,johansen_rectangular_CLM_apply]
    change (Real.sqrt (n:ℝ))⁻¹*(H *ᵥ (vectorPartialSum e k ω).ofLp) (f i) =
      (Real.sqrt (n:ℝ))⁻¹*(B *ᵥ (vectorPartialSum e k ω).ofLp) i
    rw [← hH]
    rfl
  have hW (k : ℕ) (i : Fin d) : (X k).ofLp i = W k i := by
    simp only [X,W,johansen_rectangular_CLM_apply]
  have hCenter (i : Fin d) : Real.sqrt (n:ℝ)*demeanedBrownianPath path (unitTimeGrid n t.castSucc,i) =
      W t.val i-(n:ℝ)⁻¹*∑ a : Fin n,W a.val i := by
    rw [hP]
    simpa only [hW] using johansen_scaled_demeaned_step_value hn X i t
  have hClock : Real.sqrt (n:ℝ)*(((unitTimeGrid n t.castSucc : UnitTime) : ℝ)-1/2) = T := rfl
  rw [johansenLimitRegressor_apply]
  cases model with
  | none => simp [JohansenDeterministic.shortColumns] at hModel
  | restrictedIntercept => simp [JohansenDeterministic.shortColumns] at hModel
  | intercept =>
    have hj : j.val < d := j.isLt
    rcases hD : drift && decide (j.val+1=d) with _|_
    · simp only [hj,dite_true,JohansenDeterministic.shortColumns,JohansenDeterministic.longColumns,
        hD,Bool.false_eq_true,ite_false,one_ne_zero,or_true,ite_true,hCenter]
    · simp only [hj,dite_true,JohansenDeterministic.shortColumns,JohansenDeterministic.longColumns,
        hD,ite_true,Bool.true_eq_false,one_ne_zero,or_self,ite_false,hClock]
  | restrictedTrend =>
    by_cases hj : j.val < d
    · simp only [hj,dite_true,JohansenDeterministic.shortColumns,JohansenDeterministic.longColumns,
        true_or,ite_true,hCenter]
    · simp only [hj,dite_false,hClock]

end Hansen_METRICS.Ch16
