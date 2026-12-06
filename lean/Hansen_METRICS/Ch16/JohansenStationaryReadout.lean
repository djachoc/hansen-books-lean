import Hansen_METRICS.Ch16.JohansenFWLMomentLimit
import Hansen_METRICS.Ch16.ForwardProbabilityTransfer

/-! Constant stationary moments can be recombined with a deterministic-design limit. -/

noncomputable section

open Matrix Filter MeasureTheory ProbabilityTheory
open AsymptoticStatistics
open scoped Matrix Matrix.Norms.L2Operator Topology ENNReal

namespace Hansen_METRICS.Ch16

set_option maxHeartbeats 600000 in
/-- ECON Theorem 16.22. A primitive joint outer weak limit with fixed stationary Gram and
innovation score entails convergence in probability of those blocks. -/
theorem johansen_raw_stationary_blocks_inMeasure {Ω D : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure D} [IsProbabilityMeasure ν] {s d m : ℕ}
    (x : ℕ → Ω → JohansenRawMomentBlocks s d m) (f : D → JohansenRawMomentBlocks s d m)
    (hf : AEMeasurable f ν) (C : Matrix (Fin s) (Fin s) ℝ) (F : Matrix (Fin s) (Fin m) ℝ)
    (hC : ∀ᵐ w ∂ν, ((f w).1.1.1.1,(f w).1.1.2.1) = (C,F))
    (hX : WeakConvergesOuter (fun _ => P) x (ν.map f)) :
    TendstoInMeasure P (fun n ω => ((x n ω).1.1.1.1,(x n ω).1.1.2.1))
      atTop (fun _ => (C,F)) := by
  let S := JohansenRawMomentBlocks s d m
  let take (z : S) : Matrix (Fin s) (Fin s) ℝ × Matrix (Fin s) (Fin m) ℝ :=
    (z.1.1.1.1,z.1.1.2.1)
  have hTake : Continuous take := continuous_fst.fst.fst.fst.prodMk continuous_fst.fst.snd.fst
  have h := hX.map take hTake hTake.measurable.aemeasurable
  rw [AEMeasurable.map_map_of_aemeasurable hTake.measurable.aemeasurable hf] at h
  have hMap : ν.map (take ∘ f) = Measure.dirac (C,F) := by
    have ha : take ∘ f =ᵐ[ν] fun _ => (C,F) := hC
    rw [Measure.map_congr ha,Measure.map_const,measure_univ,one_smul]
  rw [hMap] at h
  exact forward_tendstoInMeasure_of_outer_dirac h

set_option maxHeartbeats 600000 in
/-- ECON Theorem 16.22. Join deterministic integrated limits with convergence in probability
of the stationary Gram and innovation score. -/
theorem johansen_join_stationary_and_integrated_core {Ω D : Type*} [MeasurableSpace Ω]
    [MeasurableSpace D] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure D} [IsProbabilityMeasure ν] {s d m : ℕ}
    (x : ℕ → Ω → JohansenMomentBlocks s d m)
    (C : Matrix (Fin s) (Fin s) ℝ) (F : Matrix (Fin s) (Fin m) ℝ)
    (Q : D → Matrix (Fin d) (Fin d) ℝ) (J : D → Matrix (Fin d) (Fin m) ℝ)
    (Sigma : Matrix (Fin m) (Fin m) ℝ)
    (hQ : AEMeasurable Q ν) (hJ : AEMeasurable J ν)
    (hX : WeakConvergesOuter (fun _ => P) (fun n ω => (((x n ω).1.1.2,(x n ω).1.2.2),(x n ω).2))
      (ν.map (fun w => ((Q w,J w),Sigma))))
    (hS : TendstoInMeasure P (fun n ω => ((x n ω).1.1.1,(x n ω).1.2.1))
      atTop (fun _ => (C,F))) :
    WeakConvergesOuter (fun _ => P) x (ν.map (fun w => (((C,Q w),(F,J w)),Sigma))) := by
  let S := Matrix (Fin s) (Fin s) ℝ × Matrix (Fin s) (Fin m) ℝ
  let T := (Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin m) ℝ) × Matrix (Fin m) (Fin m) ℝ
  let seed (w : D) : T := ((Q w,J w),Sigma)
  let c : S := (C,F)
  have hSeed : AEMeasurable seed ν := (hQ.prodMk hJ).prodMk aemeasurable_const
  let _ : IsProbabilityMeasure (ν.map seed) :=
    (Measure.isProbabilityMeasure_map_iff hSeed).mpr inferInstance
  let add (t : T) : T × S := (t,c)
  have hAdd : Measurable add := measurable_id.prodMk measurable_const
  let combine (z : T × S) : JohansenMomentBlocks s d m :=
    (((z.2.1,z.1.1.1),(z.2.2,z.1.1.2)),z.1.2)
  have hCombine : Continuous combine :=
    ((continuous_snd.fst.prodMk continuous_fst.fst.fst).prodMk
      (continuous_snd.snd.prodMk continuous_fst.fst.snd)).prodMk continuous_fst.snd
  have hCombMeas : Measurable combine :=
    ((measurable_snd.fst.prodMk measurable_fst.fst.fst).prodMk
      (measurable_snd.snd.prodMk measurable_fst.fst.snd)).prodMk measurable_fst.snd
  have h := (forward_append_inMeasure hX hS).map combine hCombine hCombMeas.aemeasurable
  change WeakConvergesOuter (fun _ => P) x (((ν.map seed).map add).map combine) at h
  rw [Measure.map_map hCombMeas hAdd,AEMeasurable.map_map_of_aemeasurable
    (hCombMeas.comp hAdd).aemeasurable hSeed] at h
  exact h

end Hansen_METRICS.Ch16
