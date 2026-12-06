import Hansen_METRICS.Ch16.GrangerFiniteVECM
import Hansen_METRICS.Ch16.GrangerCointegration

/-! The finite observed VECM recurrence as a stationary-state input. -/

noncomputable section

open Matrix Finset MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.22. Extend the finite lag coefficients by zeros without changing their sum. -/
theorem johansen_finite_lag_extension {m p : ℕ} (G : Fin p → Matrix (Fin m) (Fin m) ℝ) :
    let G' (j : ℕ) := if hj : j < p then G ⟨j,hj⟩ else 0
    (∀ j, p ≤ j → G' j = 0) ∧ (∑' j, G' j) = ∑ j, G j := by
  intro G'
  have hG' (j : ℕ) (hj : p ≤ j) : G' j = 0 := dite_eq_right hj.not_gt
  refine ⟨hG',?_⟩
  have hT : (∑' j, G' j) = ∑ j ∈ range p, G' j := by
    apply tsum_eq_sum
    intro j hj
    exact hG' j (not_lt.mp (mem_range.not.mp hj))
  rw [hT,← Fin.sum_univ_eq_sum_range G']
  apply sum_congr rfl
  intro j _
  exact dite_eq_left j.isLt

/-- ECON Theorem 16.22. A finite-lag model with a time-independent intercept gives the exact
finite recurrence used by the causal-state solver. -/
theorem johansen_satisfies_finite_vecm {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m r p : ℕ}
    (Y E : ℤ → TimeSeriesL2 P m) (A B : Matrix (Fin m) (Fin r) ℝ)
    (G : Fin p → Matrix (Fin m) (Fin m) ℝ) (a : EuclideanSpace ℝ (Fin m))
    (hRec : ∀ t : ℤ, Y t - Y (t-1) =
      woldApply (A*Bᵀ) (Y (t-1)) + constantTimeSeriesL2 P a + E t +
        ∑ j, woldApply (G j) (Y (t-j.val-1)-Y (t-j.val-2))) :
    satisfiesVECM P Y E A B (fun j => if hj : j < p then G ⟨j,hj⟩ else 0) a := by
  intro t
  let G' (j : ℕ) : Matrix (Fin m) (Fin m) ℝ := if hj : j < p then G ⟨j,hj⟩ else 0
  let h (j : ℕ) := woldApply (G' j) (Y (t-j-1)-Y (t-j-2))
  have hs : HasSum h (∑ j ∈ range p, h j) := by
    apply hasSum_sum_of_ne_finset_zero
    intro j hj
    change woldApply (G' j) (Y (t-j-1)-Y (t-j-2)) = 0
    rw [show G' j = 0 from dite_eq_right (mem_range.not.mp hj), granger_wold_zero]
  have hS : (∑ j ∈ range p, h j) =
      ∑ j : Fin p, woldApply (G j) (Y (t-j.val-1)-Y (t-j.val-2)) := by
    rw [← Fin.sum_univ_eq_sum_range h]
    exact sum_congr rfl fun j _ => by
      dsimp only [h,G']
      rw [dite_eq_left j.isLt]
  rw [hS] at hs
  change HasSum h _
  convert hs using 1
  rw [hRec t]
  abel

end Hansen_METRICS.Ch16
