import Hansen_METRICS.Ch16.JohansenVanishingEvents

noncomputable section

open Set Filter MeasureTheory AsymptoticStatistics
open scoped Topology

namespace Hansen_METRICS.Ch16

/-- The outer probability that the stated sample property fails tends to zero. -/
def JohansenFitInProbability {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (fit : ℕ → Ω → Prop) : Prop :=
  Tendsto (fun n => P.real {ω | ¬ fit n ω}) atTop (𝓝 0)

theorem JohansenFitInProbability.mono {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {fit next : ℕ → Ω → Prop}
    (hFit : JohansenFitInProbability P fit)
    (h : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, fit n ω → next n ω) :
    JohansenFitInProbability P next := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hFit
    (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_
  filter_upwards [h] with n hn
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [hn] with ω himp hnxt hsrc
  exact hnxt (himp hsrc)

theorem JohansenFitInProbability.of_eventually_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {fit : ℕ → Ω → Prop}
    (h : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, fit n ω) : JohansenFitInProbability P fit := by
  apply tendsto_const_nhds.congr'
  filter_upwards [h] with n hn
  have hzero : P {ω | ¬ fit n ω} = 0 := by
    refine measure_eq_zero_iff_ae_notMem.mpr ?_
    filter_upwards [hn] with ω hw
    exact fun hbad => hbad hw
  simp [Measure.real, hzero]

theorem JohansenFitInProbability.transfer {Ω D : Type*} [MeasurableSpace Ω]
    [MeasurableSpace D] [PseudoMetricSpace D] [OpensMeasurableSpace D]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure D} [IsProbabilityMeasure ν]
    {X Y : ℕ → Ω → D} (hXY : JohansenFitInProbability P (fun n ω => X n ω = Y n ω))
    (hX : WeakConvergesOuter (fun _ => P) X ν) :
    WeakConvergesOuter (fun _ => P) Y ν := by
  refine johansen_weak_agree_outside_vanishing_events hX
    (fun n => {ω | X n ω ≠ Y n ω}) hXY (Eventually.of_forall fun _ => ?_)
  exact ae_of_all _ fun _ h => not_not.mp h

end Hansen_METRICS.Ch16
