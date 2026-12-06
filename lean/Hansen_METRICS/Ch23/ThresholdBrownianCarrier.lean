import StatLean.AsymptoticStatistics.EmpiricalProcess.ChangingClassCore
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Probability.BrownianMotion.Basic

/-!
Continuous paths in the compact threshold-score carrier.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set AsymptoticStatistics.EmpiricalProcess
open scoped ENNReal Topology

namespace Hansen_METRICS.Ch23

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). Embed continuous functions on a compact cutoff set in the bounded-path
space used by the empirical process. -/
def thresholdContinuousToLinf {T : Type*} [TopologicalSpace T] [CompactSpace T]
    (f : C(T, ℝ)) : LinfT T :=
  ⟨(fun t => f t), memℓp_infty ⟨‖f‖, by
    rintro _ ⟨t, rfl⟩
    exact f.norm_coe_le_norm t⟩⟩

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). The continuous-path embedding preserves the uniform distance. -/
theorem isometry_thresholdContinuousToLinf {T : Type*} [TopologicalSpace T] [CompactSpace T] :
    Isometry (thresholdContinuousToLinf (T := T)) := by
  apply Isometry.of_dist_eq
  intro f g
  simp only [dist_eq_norm]
  apply le_antisymm
  · apply lp.norm_le_of_forall_le (norm_nonneg _)
    intro t
    change ‖f t - g t‖ ≤ ‖f-g‖
    exact (f-g).norm_coe_le_norm t
  · apply (ContinuousMap.norm_le _ (norm_nonneg _)).2
    intro t
    have h := lp.norm_apply_le_norm ENNReal.top_ne_zero
      (thresholdContinuousToLinf f - thresholdContinuousToLinf g) t
    exact h

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). Coordinatewise a.e. measurability suffices for the compact continuous
path version. Completion is used only to assemble that a.e. measurable map. -/
theorem threshold_aemeasurable_continuousMap {Ω T : Type*} [MeasurableSpace Ω]
    [TopologicalSpace T] [CompactSpace T] [SecondCountableTopology T] [T2Space T]
    {μ : Measure Ω} {Y : Ω → C(T, ℝ)}
    (hY : ∀ t, AEMeasurable (fun ω => Y ω t) μ) :
    AEMeasurable Y μ := by
  apply NullMeasurable.aemeasurable
  change @Measurable (NullMeasurableSpace Ω μ) (C(T, ℝ)) _ _ Y
  apply ContinuousMap.measurable_iff_eval.2
  intro t
  exact (hY t).nullMeasurable

open scoped NNReal in
/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). Realize a scaled Brownian motion on the local cutoff interval in the
bounded-path carrier. A sample-dependent continuous version agrees with
the original Brownian motion simultaneously at every cutoff almost surely. -/
theorem threshold_brownian_carrier {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W μ) (lo hi σ : ℝ) :
    ∃ Y : Ω → LinfT (Icc lo hi), AEMeasurable Y μ ∧
      (∀ᵐ ω ∂μ, ∀ t : Icc lo hi, Y ω t = σ * W (Real.toNNReal (t.val-lo)) ω) ∧
      (∀ᵐ z ∂μ.map Y, UniformContinuous (fun t : Icc lo hi => z t)) := by
  classical
  let T := Icc lo hi
  let time (t : T) := Real.toNNReal (t.val-lo)
  have htime : Continuous time :=
    continuous_real_toNNReal.comp (continuous_subtype_val.sub continuous_const)
  let P (ω : Ω) : C(T, ℝ) :=
    if h : Continuous (fun t : T => σ * W (time t) ω) then ⟨_, h⟩ else 0
  have hAgree : ∀ᵐ ω ∂μ, ∀ t : T, P ω t = σ * W (time t) ω := by
    filter_upwards [hW.cont] with ω hω t
    have hc : Continuous (fun t : T => σ * W (time t) ω) :=
      continuous_const.mul (hω.comp htime)
    simp [P, hc]
  have hP : AEMeasurable P μ := by
    apply threshold_aemeasurable_continuousMap
    intro t
    exact ((hW.toIsPreBrownianReal.aemeasurable (time t)).const_mul σ).congr
      (hAgree.mono fun _ hw => (hw t).symm)
  let E : C(T, ℝ) → LinfT T := thresholdContinuousToLinf
  let Y := E ∘ P
  have hYm : AEMeasurable Y μ :=
    isometry_thresholdContinuousToLinf.continuous.measurable.comp_aemeasurable hP
  refine ⟨Y, hYm, ?_, ?_⟩
  · filter_upwards [hAgree] with ω hω t
    change P ω t = σ * W (time t) ω
    exact hω t
  have hClosed : IsClosed (range E) := isometry_thresholdContinuousToLinf.isClosedEmbedding.isClosed_range
  have hRange : ∀ᵐ z ∂μ.map Y, z ∈ range E :=
    (ae_map_iff hYm hClosed.measurableSet).2 (ae_of_all _ fun ω => mem_range_self (P ω))
  filter_upwards [hRange] with z hz
  obtain ⟨p, rfl⟩ := hz
  exact uniformContinuousOn_univ.1
    (isCompact_univ.uniformContinuousOn_of_continuous p.continuous.continuousOn)

end Hansen_METRICS.Ch23
