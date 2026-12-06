import Hansen_METRICS.Ch16.ADFProbabilityTools
import StatLean.AsymptoticStatistics.ForMathlib.WeakConvergence.OuterSlutsky

noncomputable section

open Filter MeasureTheory Set
open AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped Topology ENNReal

namespace Hansen_METRICS.Ch16

/-- Three coordinate-wise negligible errors preserve the joint weak law
of the three Schur moments. -/
theorem engleGranger_joint_schur_outer_weak_transfer {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure (ℝ × ℝ × ℝ)} [IsProbabilityMeasure ν]
    {X Y : ℕ → Ω → ℝ × ℝ × ℝ} (hX : WeakConvergesOuter (fun _ => P) X ν)
    (h₁ : TendstoInMeasure P (fun n ω => (Y n ω).1-(X n ω).1) atTop (fun _ => 0))
    (h₂ : TendstoInMeasure P (fun n ω => (Y n ω).2.1-(X n ω).2.1) atTop (fun _ => 0))
    (h₃ : TendstoInMeasure P (fun n ω => (Y n ω).2.2-(X n ω).2.2) atTop (fun _ => 0)) :
    WeakConvergesOuter (fun _ => P) Y ν := by
  apply hX.slutsky_of_tendstoInOuterProbability_dist
  intro ε hε
  apply Metric.tendsto_nhds.mpr
  intro η hη
  have hη' : 0 < η/4 := by positivity
  filter_upwards [adf_tendstoInMeasure_zero_iff.mp h₁ ε hε (η/4) hη',
    adf_tendstoInMeasure_zero_iff.mp h₂ ε hε (η/4) hη',
    adf_tendstoInMeasure_zero_iff.mp h₃ ε hε (η/4) hη'] with n hn₁ hn₂ hn₃
  let E₁ := {ω | ε ≤ |(Y n ω).1-(X n ω).1|}
  let E₂ := {ω | ε ≤ |(Y n ω).2.1-(X n ω).2.1|}
  let E₃ := {ω | ε ≤ |(Y n ω).2.2-(X n ω).2.2|}
  have hsub : {ω | ε ≤ dist (X n ω) (Y n ω)} ⊆ E₁ ∪ (E₂ ∪ E₃) := by
    intro ω hw
    change ε ≤ dist (X n ω) (Y n ω) at hw
    rw [Prod.dist_eq,Prod.dist_eq,le_max_iff,le_max_iff] at hw
    simpa only [E₁,E₂,E₃,Set.mem_union,Set.mem_ofPred_eq,Real.dist_eq,abs_sub_comm] using hw
  have hMass : P {ω | ε ≤ dist (X n ω) (Y n ω)} ≤
      ENNReal.ofReal (η/4)+ (ENNReal.ofReal (η/4)+ENNReal.ofReal (η/4)) := by
    calc
      _ ≤ P (E₁ ∪ (E₂ ∪ E₃)) := measure_mono hsub
      _ ≤ P E₁ + (P E₂ +P E₃) :=
        (measure_union_le _ _).trans (add_le_add (le_refl _) (measure_union_le _ _))
      _ ≤ _ := add_le_add hn₁ (add_le_add hn₂ hn₃)
  have hMass' : P {ω | ε ≤ dist (X n ω) (Y n ω)} < ENNReal.ofReal η := by
    apply hMass.trans_lt
    rw [← ENNReal.ofReal_add hη'.le hη'.le,← ENNReal.ofReal_add hη'.le (add_nonneg hη'.le hη'.le)]
    exact ENNReal.ofReal_lt_ofReal_iff hη |>.2 (by linarith)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg]
  exact ENNReal.toReal_lt_of_lt_ofReal hMass'

end Hansen_METRICS.Ch16
