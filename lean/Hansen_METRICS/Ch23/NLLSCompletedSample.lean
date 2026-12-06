import Hansen_METRICS.Ch23.NonlinearLeastSquares
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.Probability.Independence.InfinitePi

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open AsymptoticStatistics.EmpiricalProcess
open scoped ENNReal Topology

namespace Hansen_METRICS.Ch23

/-- ECON Theorem 23.2. The outer measure associated to upper expectation agrees with the measure's
outer-measure evaluation on arbitrary sets. -/
theorem nlls_outerMeasureStar_eq {Ξ : Type*} [MeasurableSpace Ξ]
    (μ : Measure Ξ) (A : Set Ξ) : μ.outerMeasureStar A = μ A := by
  apply le_antisymm
  · let t := toMeasurable μ A
    have ht : MeasurableSet t := measurableSet_toMeasurable _ _
    have hsub : A ⊆ t := subset_toMeasurable _ _
    calc
      μ.outerMeasureStar A ≤ μ.outerMeasureStar t := outerMeasureStar_mono μ hsub
      _ = μ t := outerMeasureStar_eq_measure ht
      _ = μ A := measure_toMeasurable A
  · rw [Measure.outerMeasureStar, outerExpectation]
    refine le_iInf fun U => ?_
    let t := {ξ | (1 : ℝ≥0∞) ≤ U.1 ξ}
    have ht : MeasurableSet t := measurableSet_le measurable_const U.2.1
    have hsub : A ⊆ t := by
      intro ξ hξ
      change (1 : ℝ≥0∞) ≤ U.1 ξ
      simpa only [indicator_of_mem hξ, Pi.one_apply] using U.2.2 ξ
    exact (measure_mono hsub).trans (by
      rw [← lintegral_indicator_one ht]
      apply lintegral_mono
      intro ξ
      by_cases hξ : ξ ∈ t
      · rw [indicator_of_mem hξ]
        exact hξ
      · rw [indicator_of_notMem hξ]
        exact zero_le)

/-- ECON Theorem 23.2. Reusing the sample on its measure completion makes almost-everywhere
measurable observations measurable without changing any mapped laws. -/
def NLLSCompleted (Ξ : Type) [MeasurableSpace Ξ] (_μ : Measure Ξ) := NullMeasurableSpace Ξ _μ

instance {Ξ : Type} [MeasurableSpace Ξ] (μ : Measure Ξ) :
    MeasurableSpace (NLLSCompleted Ξ μ) :=
  inferInstanceAs (MeasurableSpace (NullMeasurableSpace Ξ μ))

/-- ECON Theorem 23.2. The completed sample measure has the same values on all sets. -/
def nllsCompletedMeasure {Ξ : Type} [MeasurableSpace Ξ] (μ : Measure Ξ) :
    Measure (NLLSCompleted Ξ μ) := μ.completion

instance {Ξ : Type} [MeasurableSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (nllsCompletedMeasure μ) := ⟨measure_univ (μ := μ)⟩

/-- ECON Theorem 23.2. Lift an original sample random variable to the completed sample space. -/
def nllsOnCompleted {Ξ : Type} [MeasurableSpace Ξ] (μ : Measure Ξ) {Z : Type*}
    (f : Ξ → Z) : NLLSCompleted Ξ μ → Z := f

theorem nllsOnCompleted_measurable {Ξ : Type} [MeasurableSpace Ξ]
    {μ : Measure Ξ} {Z : Type*} [MeasurableSpace Z] {f : Ξ → Z}
    (hf : AEMeasurable f μ) : Measurable (nllsOnCompleted μ f) :=
  hf.nullMeasurable

theorem nllsOnCompleted_map {Ξ : Type} [MeasurableSpace Ξ]
    {μ : Measure Ξ} {Z : Type*} [MeasurableSpace Z] {f : Ξ → Z}
    (hf : AEMeasurable f μ) :
    (nllsCompletedMeasure μ).map (nllsOnCompleted μ f) = μ.map f := by
  ext A hA
  rw [Measure.map_apply (nllsOnCompleted_measurable hf) hA,
    Measure.map_apply_of_aemeasurable hf hA]
  rfl

theorem nllsOnCompleted_indep {Ξ : Type} [MeasurableSpace Ξ]
    {μ : Measure Ξ} [IsProbabilityMeasure μ] {Z : Type*} [MeasurableSpace Z]
    {X : ℕ → Ξ → Z} (hX : ∀ i, AEMeasurable (X i) μ) (hind : iIndepFun X μ) :
    iIndepFun (fun i => nllsOnCompleted μ (X i)) (nllsCompletedMeasure μ) := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map
    (fun i => nllsOnCompleted_measurable (hX i))]
  have hmap := nllsOnCompleted_map (aemeasurable_pi_iff.mpr hX)
  change (nllsCompletedMeasure μ).map (nllsOnCompleted μ (fun ξ i => X i ξ)) = _
  rw [hmap, (iIndepFun_iff_map_fun_eq_infinitePi_map₀' hX).mp hind]
  congr 1
  funext i
  exact (nllsOnCompleted_map (hX i)).symm

end Hansen_METRICS.Ch23
