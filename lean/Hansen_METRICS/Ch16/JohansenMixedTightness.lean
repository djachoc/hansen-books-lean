import Hansen_METRICS.Ch16.JohansenFWLMomentLimit
import Hansen_METRICS.Ch16.ADFProbabilityTools

/-! Tightness of a mixed moment follows from its joint weak limit. -/

noncomputable section

open Matrix Filter MeasureTheory ProbabilityTheory Set
open AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped Matrix Matrix.Norms.L2Operator Topology ENNReal

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.22. A scalar statistic with a probability weak limit is bounded in
probability, including when its sample readouts are only outer measurable. -/
theorem johansen_bounded_of_outer_weak {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {X : ℕ → Ω → ℝ} (hX : WeakConvergesOuter (fun _ => P) X ν) :
    ADFBoundedInProb P X := by
  intro ε hε
  let C (j : ℕ) := {x : ℝ | (j:ℝ) ≤ |x|}
  have hC (j : ℕ) : IsClosed (C j) := isClosed_le continuous_const continuous_abs
  have hEmpty : (⋂ j, C j) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨j,hj⟩ := exists_nat_gt |x|
    exact hj.not_ge (mem_iInter.mp hx j)
  have hTail : Tendsto (fun j => ν (C j)) atTop (𝓝 0) := by
    rw [← measure_empty (μ:=ν),← hEmpty]
    refine tendsto_measure_iInter_atTop (fun j => (hC j).measurableSet.nullMeasurableSet) ?_ ⟨0,measure_ne_top _ _⟩
    intro a b hab x hx
    change (a:ℝ) ≤ |x|
    change (b:ℝ) ≤ |x| at hx
    exact (Nat.cast_le.mpr hab).trans hx
  obtain ⟨j,hν⟩ := (hTail.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hε))).exists
  have hBound := limsup_outerMeasureStar_preimage_isClosed_le hX (hC j)
  refine ⟨j,?_⟩
  filter_upwards [eventually_lt_of_limsup_lt (hBound.trans_lt hν)] with n hn
  have hsub : {ω | (j:ℝ) < |X n ω|} ⊆ X n ⁻¹' C j := by
    intro ω hω
    exact (show (j:ℝ) < |X n ω| from hω).le
  exact ((measure_mono hsub).trans (measure_le_outerMeasureStar P _)).trans hn.le

/-- ECON Theorem 16.22. A mixed walk-stationary block is entrywise bounded in probability
when the complete primitive moment array has a probability weak limit. -/
theorem johansen_raw_mixed_block_bounded {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m s d : ℕ}
    {ν : Measure (JohansenRawMomentBlocks s d m)} [IsProbabilityMeasure ν]
    (E : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin m) ℝ)
    (W : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin s) ℝ)
    (X : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin d) ℝ)
    (h : WeakConvergesOuter (fun _ => P)
      (fun n ω => johansenRawSampleMoments (E n ω) (W n ω) (X n ω)) ν) :
    ∀ i j, ADFBoundedInProb P (fun (n : ℕ) ω => ((n:ℝ)⁻¹ • ((X n ω)ᵀ*W n ω)) i j) := by
  intro i j
  let f (z : JohansenRawMomentBlocks s d m) : ℝ := z.2 i j
  have hf : Continuous f := (continuous_apply j).comp ((continuous_apply i).comp continuous_snd)
  let _ : IsProbabilityMeasure (ν.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.measurable.aemeasurable).mpr inferInstance
  have hW : WeakConvergesOuter (fun _ => P)
      (fun n ω => f (johansenRawSampleMoments (E n ω) (W n ω) (X n ω))) (ν.map f) :=
    h.map f hf hf.measurable.aemeasurable
  exact johansen_bounded_of_outer_weak (P:=P) (ν:=ν.map f) hW

end Hansen_METRICS.Ch16
