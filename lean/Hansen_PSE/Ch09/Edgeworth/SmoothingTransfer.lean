import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith

open Set MeasureTheory

namespace Hansen_PSE.Ch09.SmoothEdgeworth

/-- PSE Theorem 9.11. Transferring smoothed sublevel probabilities to the
unsmoothed statistic costs only the exceptional probability and the local
oscillation of the signed Edgeworth comparator. -/
theorem edgeworth_sublevel_remove_smoothing
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (X Y : Ω → ℝ) (A : ℝ → ℝ) (B : Set Ω) {r e m : ℝ} (hr : 0 ≤ r)
    (hClose : ∀ ω ∉ B, |X ω-Y ω| ≤ r)
    (hY : ∀ x : ℝ, |P.real {ω | Y ω ≤ x} - A x| ≤ e)
    (hMod : ∀ u v : ℝ, |u-v| ≤ r → |A u-A v| ≤ m) :
    ∀ x : ℝ, |P.real {ω | X ω ≤ x} - A x| ≤ e+m+P.real B := by
  intro x
  have hLeft : {ω | Y ω ≤ x-r} ⊆ {ω | X ω ≤ x} ∪ B := by
    intro ω hω
    by_cases hb : ω ∈ B
    · exact Or.inr hb
    · have h := (abs_le.mp (hClose ω hb)).2
      left
      change X ω ≤ x
      change Y ω ≤ x-r at hω
      linarith
  have hRight : {ω | X ω ≤ x} ⊆ {ω | Y ω ≤ x+r} ∪ B := by
    intro ω hω
    by_cases hb : ω ∈ B
    · exact Or.inr hb
    · have h := (abs_le.mp (hClose ω hb)).1
      left
      change Y ω ≤ x+r
      change X ω ≤ x at hω
      linarith
  have hPL := (measureReal_mono hLeft (μ := P)).trans (measureReal_union_le _ _)
  have hPR := (measureReal_mono hRight (μ := P)).trans (measureReal_union_le _ _)
  have hML : |A (x-r)-A x| ≤ m := hMod _ _ (by
    rw [show x-r-x = -r by ring, abs_neg, abs_of_nonneg hr])
  have hMR : |A (x+r)-A x| ≤ m := hMod _ _ (by
    rw [show x+r-x = r by ring, abs_of_nonneg hr])
  apply abs_le.mpr
  constructor
  · linarith [hPL, (abs_le.mp (hY (x-r))).1, (abs_le.mp hML).1]
  · linarith [hPR, (abs_le.mp (hY (x+r))).2, (abs_le.mp hMR).2]

end Hansen_PSE.Ch09.SmoothEdgeworth
