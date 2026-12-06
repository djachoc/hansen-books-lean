import Hansen_METRICS.Ch16.ForwardProbabilityTransfer

/-! Convergence in distribution through probability-one limiting sample events. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open AsymptoticStatistics
open scoped Topology ENNReal

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.22. A limiting weak law is unchanged by altering a statistic only on
events whose probabilities tend to zero. -/
theorem johansen_weak_agree_outside_vanishing_events {Ω D : Type*} [MeasurableSpace Ω]
    [MeasurableSpace D] [PseudoMetricSpace D] [OpensMeasurableSpace D]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure D} [IsProbabilityMeasure ν]
    {X Y : ℕ → Ω → D} (hX : WeakConvergesOuter (fun _ => P) X ν)
    (B : ℕ → Set Ω) (hB : Tendsto (fun n => P.real (B n)) atTop (𝓝 0))
    (hXY : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, ω ∉ B n → X n ω = Y n ω) :
    WeakConvergesOuter (fun _ => P) Y ν := by
  apply hX.slutsky_of_tendstoInOuterProbability_dist
  intro δ hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB
    (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_
  filter_upwards [hXY] with n hn
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [hn] with ω hω
  intro hdist
  by_contra hωB
  exact hδ.not_ge (by simpa only [Set.mem_ofPred_eq,hω hωB,dist_self] using hdist)

end Hansen_METRICS.Ch16
