import Hansen_METRICS.Ch23.ThresholdBrownianScoreLimit
import StatLean.AsymptoticStatistics.ForMathlib.WeakConvergence.OuterMapping

noncomputable section

open MeasureTheory Set AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped ENNReal NNReal Topology

namespace Hansen_METRICS.Ch23

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). Profile-type supremum constructed from the increment of a bounded
score and a fixed deterministic drift. -/
def thresholdCompactSup {T : Type*} (a : T) (drift : T → ℝ) (z : LinfT T) : ℝ :=
  sSup (range fun t => 2 * (z t - z a) - drift t)

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). The compact supremum is Lipschitz in the bounded score path. -/
theorem thresholdCompactSup_lipschitz {T : Type*}
    (a : T) (drift : T → ℝ) (hLower : BddBelow (range drift)) :
    LipschitzWith 4 (thresholdCompactSup a drift) := by
  obtain ⟨M, hM⟩ := hLower
  have hEval (z : LinfT T) (t : T) : |z t| ≤ ‖z‖ := by
    simpa only [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero z t
  have hBound (z : LinfT T) : BddAbove (range fun t => 2 * (z t - z a) - drift t) := by
    refine ⟨4 * ‖z‖ - M, ?_⟩
    rintro _ ⟨t, rfl⟩
    have hm := hM (mem_range_self t)
    have h1 := (abs_le.1 (hEval z t)).2
    have h2 := (abs_le.1 (hEval z a)).1
    linarith
  have hCompare (x y : LinfT T) :
      thresholdCompactSup a drift x ≤ thresholdCompactSup a drift y + 4 * ‖x-y‖ := by
    apply csSup_le ⟨_, mem_range_self a⟩
    rintro _ ⟨t, rfl⟩
    have ht := le_csSup (hBound y) (mem_range_self t)
    have h1 : x t - y t ≤ ‖x-y‖ := (le_abs_self _).trans (hEval (x-y) t)
    have h2 : -‖x-y‖ ≤ x a - y a := (abs_le.1 (hEval (x-y) a)).1
    change _ ≤ sSup (range fun t => 2 * (y t - y a) - drift t) + 4 * ‖x-y‖
    linarith
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [dist_eq_norm, NNReal.coe_ofNat, Real.norm_eq_abs, abs_le]
  have hXY := hCompare x y
  have hYX := hCompare y x
  rw [norm_sub_rev] at hYX
  constructor <;> linarith

set_option maxHeartbeats 1000000 in
/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). An outer weak limit of the bounded score paths gives the corresponding
compact-supremum law. -/
theorem thresholdCompactSup_weakLimit {T Ξ : Type*} [MeasurableSpace Ξ]
    {μ : Measure Ξ} [IsProbabilityMeasure μ] {ν : Measure (LinfT T)} [IsProbabilityMeasure ν]
    {Y : ℕ → Ξ → LinfT T} (hY : WeakConvergesOuter (fun _ => μ) Y ν)
    (a : T) (drift : T → ℝ) (hLower : BddBelow (range drift)) :
    WeakConvergesOuter (fun _ => μ) (fun n ω => thresholdCompactSup a drift (Y n ω))
      (ν.map (thresholdCompactSup a drift)) := by
  let g : LinfT T → ℝ := thresholdCompactSup a drift
  have hg : Continuous g := (thresholdCompactSup_lipschitz a drift hLower).continuous
  have h := WeakConvergesOuter.continuous_comp (μ := fun _ => μ) (X := Y) (ν := ν) (g := g) hY hg
  exact h

end Hansen_METRICS.Ch23
