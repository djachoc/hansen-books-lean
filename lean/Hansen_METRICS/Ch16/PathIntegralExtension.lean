import Hansen_METRICS.Ch16.TrendAndKPSS
import Mathlib.Topology.MetricSpace.Lipschitz

noncomputable section

open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal

namespace Hansen_METRICS.Ch16

/-- Paths whose coordinates are Borel measurable as functions of time. -/
def measurableUnitPaths (m : ℕ) : Set (UnitPath m) :=
  {p | ∀ j : Fin m, Measurable (fun t : UnitTime => p (t,j))}

/-- The coordinate extension is measurable for a measurable path. -/
theorem measurable_unitPathCoordinate {m : ℕ} {p : UnitPath m}
    (hp : p ∈ measurableUnitPaths m) (j : Fin m) : Measurable (unitPathCoordinate p j) :=
  (hp j).dite (measurable_const (a := (0 : ℝ))) measurableSet_Icc

private theorem norm_unitPathCoordinate_le {m : ℕ} (p : UnitPath m) (j : Fin m) (t : ℝ) :
    ‖unitPathCoordinate p j t‖ ≤ ‖p‖ := by
  unfold unitPathCoordinate
  split
  · exact lp.norm_apply_le_norm ENNReal.top_ne_zero p _
  · simp

private theorem norm_unitPathCoordinate_sub_le {m : ℕ} (p q : UnitPath m) (j : Fin m) (t : ℝ) :
    ‖unitPathCoordinate p j t - unitPathCoordinate q j t‖ ≤ ‖p-q‖ := by
  unfold unitPathCoordinate
  by_cases ht : t ∈ UnitTime
  · simp only [dite_eq_left ht]
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero (p-q) (⟨t,ht⟩,j)
  · simp only [dite_eq_right ht, sub_self, norm_zero, norm_nonneg]

private theorem intervalIntegrable_weightedUnitPath {m : ℕ} {p : UnitPath m}
    (hp : p ∈ measurableUnitPaths m) (j : Fin m) {w : ℝ → ℝ} (hw : Measurable w)
    {a b W : ℝ} (hab : a ≤ b) (hW : ∀ t ∈ Icc a b, ‖w t‖ ≤ W) :
    IntervalIntegrable (fun t => w t * unitPathCoordinate p j t) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  have : IsFiniteMeasure (volume.restrict (Icc a b)) :=
    isFiniteMeasure_restrict.2 (isCompact_Icc.measure_lt_top.ne)
  apply Integrable.of_bound (hw.mul (measurable_unitPathCoordinate hp j)).aestronglyMeasurable
    (W * ‖p‖)
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards with t ht
  change ‖w t * unitPathCoordinate p j t‖ ≤ W * ‖p‖
  rw [norm_mul]
  exact mul_le_mul (hW t ht) (norm_unitPathCoordinate_le p j t) (norm_nonneg _)
    ((norm_nonneg (w t)).trans (hW t ht))

/-- Weighted integrals of bounded measurable paths have a continuous
extension to the uniform path space. -/
theorem exists_continuous_unitPathIntegral_extension {m : ℕ}
    {w : ℝ → ℝ} (hw : Measurable w) {a b W : ℝ} (hab : a ≤ b) (hW₀ : 0 ≤ W)
    (hW : ∀ t ∈ Icc a b, ‖w t‖ ≤ W) :
    ∃ F : UnitPath m → EuclideanSpace ℝ (Fin m),
      (∃ L : ℝ≥0, LipschitzWith L F) ∧ EqOn F (unitPathIntegral w a b) (measurableUnitPaths m) := by
  let f (p : UnitPath m) (j : Fin m) := ∫ t in a..b, w t * unitPathCoordinate p j t
  let K : ℝ≥0 := ⟨W * (b-a), mul_nonneg hW₀ (sub_nonneg.mpr hab)⟩
  have hf : LipschitzOnWith K f (measurableUnitPaths m) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro p hp q hq
    apply (dist_pi_le_iff (mul_nonneg K.property dist_nonneg)).2
    intro i
    rw [Real.dist_eq, ← Real.norm_eq_abs]
    change ‖(∫ t in a..b, w t * unitPathCoordinate p i t) -
      (∫ t in a..b, w t * unitPathCoordinate q i t)‖ ≤ W * (b-a) * dist p q
    rw [← intervalIntegral.integral_sub (intervalIntegrable_weightedUnitPath hp i hw hab hW)
      (intervalIntegrable_weightedUnitPath hq i hw hab hW)]
    have hBound : ‖∫ t in a..b, w t * unitPathCoordinate p i t - w t * unitPathCoordinate q i t‖ ≤
        W * ‖p-q‖ * |b-a| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro t ht
      rw [uIoc_of_le hab] at ht
      rw [← mul_sub, norm_mul]
      exact mul_le_mul (hW t ⟨ht.1.le, ht.2⟩) (norm_unitPathCoordinate_sub_le p q i t)
        (norm_nonneg _) hW₀
    rw [dist_eq_norm, abs_of_nonneg (sub_nonneg.mpr hab)] at *
    convert hBound using 1
    ring
  obtain ⟨g, hg, heq⟩ := hf.extend_pi
  let pack := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).symm.toContinuousLinearMap
  refine ⟨pack ∘ g, ⟨_, pack.lipschitzWith.comp hg⟩, ?_⟩
  intro p hp
  change WithLp.toLp 2 (g p) = WithLp.toLp 2 (f p)
  rw [heq hp]

end Hansen_METRICS.Ch16

