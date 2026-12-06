import Hansen_METRICS.Ch16.JohansenBrownianScore
import Hansen_METRICS.Ch16.VARGridMoments

/-! Coordinate selection commutes with the deterministic Johansen designs. -/

noncomputable section

open Matrix Finset
open scoped Matrix

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.22. The trailing integrated coordinate block, with any deterministic
columns kept at its end. -/
def johansenTrailingIndex {m r : ℕ} (hr : r ≤ m) (k : ℕ) (i : Fin (m-r+k)) : Fin (m+k) :=
  ⟨r+i.val,by have hi := i.isLt; omega⟩

private theorem johansen_select_demeaned_path {m d : ℕ} (f : Fin d → Fin m) (w : UnitPath m) :
    selectPathCoordinates f (demeanedBrownianPath w) =
      demeanedBrownianPath (selectPathCoordinates f w) := by
  apply lp.ext
  funext z
  rcases z with ⟨t,i⟩
  rfl

/-- ECON Theorem 16.22. Selecting the trailing integrated block commutes with every
deterministic regressor, including the last-coordinate linear drift. -/
theorem johansen_select_trailing_deterministic {m r : ℕ} (hr : r ≤ m)
    (model : JohansenDeterministic) (drift : Bool) (w : UnitPath m) :
    selectPathCoordinates (johansenTrailingIndex hr model.longColumns)
        (johansenLimitRegressor model drift w) =
      johansenLimitRegressor model drift (selectPathCoordinates (johansenTrailingIndex hr 0) w) := by
  apply lp.ext
  funext z
  rcases z with ⟨t,i⟩
  let d := m-r
  let f : Fin d → Fin m := johansenTrailingIndex hr 0
  let j := johansenTrailingIndex hr model.longColumns i
  have hj : j.val = r+i.val := rfl
  have hd : r+d = m := Nat.add_sub_of_le hr
  change johansenLimitRegressor model drift w (t,j) =
    johansenLimitRegressor model drift (selectPathCoordinates f w) (t,i)
  rw [johansenLimitRegressor_apply,johansenLimitRegressor_apply]
  by_cases hi : i.val < d
  · have hji : j.val < m := by omega
    have he : f ⟨i.val,hi⟩ = ⟨j.val,hji⟩ := by apply Fin.ext; rfl
    have hh : (j.val+1=m) = (i.val+1=d) := by
      apply propext
      omega
    simp only [dite_eq_left hi,dite_eq_left hji,← johansen_select_demeaned_path]
    cases model with
    | none => rfl
    | restrictedIntercept => rfl
    | restrictedTrend => rfl
    | intercept =>
      change (if drift && decide (j.val+1=m) then (t:ℝ)-1/2 else
        demeanedBrownianPath w (t,⟨j.val,hji⟩)) =
        (if drift && decide (i.val+1=d) then (t:ℝ)-1/2 else
          demeanedBrownianPath w (t,f ⟨i.val,hi⟩))
      simp only [hh,he]
  · have hji : ¬j.val < m := by omega
    simp only [dite_eq_right hi,dite_eq_right hji]
    cases model <;> rfl

/-- ECON Theorem 16.22. The selected Gram is the corresponding submatrix of the original
left-grid Gram, and its limit has the same identity. -/
theorem johansen_select_grid_and_integral_grams {m d : ℕ} (f : Fin d → Fin m)
    (n : ℕ) (w : UnitPath m) :
    vectorVARLeftGridGram n (selectPathCoordinates f w) =
        (vectorVARLeftGridGram n w).submatrix f f ∧
      unitPathCrossMoment (selectPathCoordinates f w) (selectPathCoordinates f w) =
        (unitPathCrossMoment w w).submatrix f f := by
  constructor <;> rfl

/-- ECON Theorem 16.22. Selection of the integrand coordinates of the score leaves the full
innovation response coordinates available. -/
theorem johansen_select_grid_score {d m b : ℕ} (f : Fin d → Fin m) (n : ℕ)
    (x : UnitPath m) (w : UnitPath b) :
    unitForwardSum n (selectPathCoordinates f x) w = (unitForwardSum n x w).submatrix f id := rfl

end Hansen_METRICS.Ch16
