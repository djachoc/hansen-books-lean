import Hansen_METRICS.Ch29.HonestForestGeometry
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section

open scoped Classical

namespace Hansen_METRICS.Ch29

/-- ECON Result (29.17 Wager and Athey asymptotic normality of honest random forests).
The minimum retained proportion and maximum leaf count give a logarithmic
lower bound on the query path length. -/
theorem AxisTree.regular_log_path_depth {d s k : ℕ} (hk : 0 < k)
    (data : Fin s → (Fin d → ℝ) × ℝ) {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1)
    (tree : AxisTree d) {I : Finset (Fin s)} (hreg : tree.regular data α k I)
    (x : Fin d → ℝ) :
    Real.log ((I.card : ℝ) / ((2*k-1 : ℕ) : ℝ)) ≤
      (tree.predictPath x).length * Real.log (α⁻¹) := by
  let depth := (tree.predictPath x).length
  let maxLeaf : ℝ := (2*k-1 : ℕ)
  have hmax : 0 < maxLeaf := by
    exact Nat.cast_pos.mpr (show 0 < 2*k-1 by omega)
  have hCount := tree.regular_predictPath_card data hreg x
  have hI : 0 < I.card := hk.trans_le (hCount.1.trans (Finset.card_filter_le _ _))
  have hPow : 0 < α^depth := pow_pos hα _
  have hOcc : α^depth * (I.card : ℝ) ≤ maxLeaf :=
    (tree.regular_path_count_bounds data hα.le hα₁ hreg x).1.trans (Nat.cast_le.mpr hCount.2)
  have hRat : (I.card : ℝ) / maxLeaf ≤ (α⁻¹)^depth := calc
    _ = (α^depth * (I.card : ℝ)) / maxLeaf / α^depth := by
      field_simp
    _ ≤ 1 / α^depth := div_le_div_of_nonneg_right ((div_le_one hmax).2 hOcc) hPow.le
    _ = _ := by rw [one_div, inv_pow]
  have hLog := Real.log_le_log (div_pos (Nat.cast_pos.mpr hI) hmax) hRat
  simpa only [Real.log_pow] using hLog

end Hansen_METRICS.Ch29
