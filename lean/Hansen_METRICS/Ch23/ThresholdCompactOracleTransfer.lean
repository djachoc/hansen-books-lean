import Hansen_METRICS.Ch23.ThresholdCompactSupremum
import StatLean.AsymptoticStatistics.ForMathlib.WeakConvergence.OuterSlutsky

noncomputable section

open Filter MeasureTheory Set AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped ENNReal Topology

namespace Hansen_METRICS.Ch23

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). A uniform approximation to the compact criterion transfers the
score process limit to the optimized criterion. -/
theorem threshold_compactSup_weakLimit_of_criterion_approx {Ξ T : Type*} [MeasurableSpace Ξ]
    {μ : Measure Ξ} [IsProbabilityMeasure μ] {ν : Measure (LinfT T)} [IsProbabilityMeasure ν]
    (Y : ℕ → Ξ → LinfT T) (hY : WeakConvergesOuter (fun _ => μ) Y ν)
    (a : T) (drift : T → ℝ) (hLower : BddBelow (range drift)) (F : ℕ → Ξ → T → ℝ)
    (hBound : ∀ n ξ, BddAbove (range (F n ξ)))
    (hApprox : ∀ ε > 0, Tendsto (fun n => μ.real {ξ | ∃ t, ε ≤
      |F n ξ t - (2*(Y n ξ t-Y n ξ a)-drift t)|}) atTop (𝓝 0)) :
    WeakConvergesOuter (fun _ => μ) (fun n ξ => sSup (range (F n ξ)))
      (ν.map (thresholdCompactSup a drift)) := by
  let φ (n : ℕ) (ξ : Ξ) (t : T) := 2*(Y n ξ t-Y n ξ a)-drift t
  have hSup (n : ℕ) (ξ : Ξ) : BddAbove (range (φ n ξ)) := by
    obtain ⟨M,hM⟩ := hLower
    have hEval (t : T) : |Y n ξ t| ≤ ‖Y n ξ‖ := by
      simpa only [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero (Y n ξ) t
    refine ⟨4*‖Y n ξ‖-M, ?_⟩
    rintro _ ⟨t,rfl⟩
    have hm := hM (mem_range_self t)
    change 2*(Y n ξ t-Y n ξ a)-drift t ≤ _
    linarith only [hm,(abs_le.1 (hEval t)).2,(abs_le.1 (hEval a)).1]
  have hL := thresholdCompactSup_weakLimit hY a drift hLower
  refine hL.slutsky_of_tendstoInOuterProbability_dist ?_
  intro ε hε
  have hA := hApprox (ε/2) (half_pos hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hA
    (Eventually.of_forall fun _ => measureReal_nonneg) (Eventually.of_forall fun n => ?_)
  refine measureReal_mono ?_ (measure_ne_top μ _)
  intro ξ h
  by_contra hbad
  have hNear (t : T) : |F n ξ t - φ n ξ t| < ε/2 := lt_of_not_ge fun h => hbad ⟨t,h⟩
  have h₁ : sSup (range (F n ξ)) ≤ sSup (range (φ n ξ)) + ε/2 := by
    apply csSup_le ⟨_,mem_range_self a⟩
    rintro _ ⟨t,rfl⟩
    linarith only [(abs_lt.1 (hNear t)).2, le_csSup (hSup n ξ) (mem_range_self t)]
  have h₂ : sSup (range (φ n ξ)) ≤ sSup (range (F n ξ)) + ε/2 := by
    apply csSup_le ⟨_,mem_range_self a⟩
    rintro _ ⟨t,rfl⟩
    linarith only [(abs_lt.1 (hNear t)).1, le_csSup (hBound n ξ) (mem_range_self t)]
  change ε ≤ dist (sSup (range (φ n ξ))) (sSup (range (F n ξ))) at h
  rw [Real.dist_eq] at h
  have hDist : |sSup (range (φ n ξ)) - sSup (range (F n ξ))| ≤ ε/2 :=
    abs_le.2 ⟨by linarith only [h₁], by linarith only [h₂]⟩
  linarith only [hDist,h,hε]

end Hansen_METRICS.Ch23
