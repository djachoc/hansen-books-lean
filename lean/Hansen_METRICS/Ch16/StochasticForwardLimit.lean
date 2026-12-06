import Hansen_METRICS.Ch16.ForwardApproximation
import Hansen_METRICS.Ch16.ForwardMeshLimits
import Hansen_METRICS.Ch16.VaryingPathReadout

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped Topology ENNReal Matrix Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch16

set_option maxHeartbeats 2500000 in
/-- ECON Theorem 16.6. Joint weak convergence with a continuous Brownian
integrator gives convergence of predictable matrix forward sums to the probability limit of the left-endpoint sums. -/
theorem theorem_16_6 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {a b : ℕ}
    (F : Filtration ℤ ‹MeasurableSpace Ω›) (e : VectorSeries Ω b)
    (hAd : Adapted F e) (hMom : ∀ t, MemLp (e t) 2 P)
    (hMDS : ∀ t, P[e t | F (t-1)] =ᵐ[P] 0)
    (hBound : ∃ C : ℝ, 0 ≤ C ∧ ∀ t,
      ∀ᵐ ω ∂P, P[(fun w => ‖e t w‖^2) | F (t-1)] ω ≤ C)
    (X : ℕ → VectorSeries Ω a) (hX : ∀ n, Adapted F (X n))
    (S : Matrix (Fin b) (Fin b) ℝ)
    (ν : Measure (UnitPath a × UnitPath b)) [IsProbabilityMeasure ν]
    (_hB : IsVectorBrownianPathLaw S (ν.map Prod.snd))
    (hCont : ∀ᵐ z ∂ν, ∀ j : Fin a, Continuous (fun t : UnitTime => z.1 (t,j)))
    (hF : WeakConvergesOuter (fun _ => P)
      (fun (n : ℕ) ω => (seriesStepPath n (fun t => X n t ω), normalizedPartialSumPath e n ω)) ν) :
    ∃ J : UnitPath a × UnitPath b → Matrix (Fin a) (Fin b) ℝ,
      AEMeasurable J ν ∧
      TendstoInMeasure ν (fun n z => unitForwardSum n z.1 z.2) atTop J ∧
      WeakConvergesOuter (fun _ => P)
        (fun (n : ℕ) ω => fun i j => (Real.sqrt n)⁻¹ * ∑ t : Fin n,
          (X n t.val ω).ofLp i * (e ((t.val : ℤ)+1) ω).ofLp j) (ν.map J) := by
  let U (n : ℕ) (ω : Ω) := seriesStepPath n (fun t => X n t ω)
  let V (n : ℕ) (ω : Ω) := normalizedPartialSumPath e n ω
  let α := ν.map (Prod.fst : UnitPath a × UnitPath b → UnitPath a)
  let _ : IsProbabilityMeasure α := (Measure.isProbabilityMeasure_map_iff
    measurable_fst.aemeasurable).2 inferInstance
  have hU : WeakConvergesOuter (fun _ => P) U α :=
    hF.map Prod.fst continuous_fst measurable_fst.aemeasurable
  have hContU : ∀ᵐ p ∂α, ∀ j : Fin a, Continuous (fun t : UnitTime => p (t,j)) :=
    (ae_map_iff measurable_fst.aemeasurable (isClosed_continuousUnitPaths a).measurableSet).2 hCont
  have hOsc (ε η : ℝ) (hε : 0 < ε) (hη : 0 < η) :=
    outer_path_limit_equicontinuous hU hContU hε hη
  obtain ⟨C, hC, hCov⟩ := hBound
  have hMoment (t : ℤ) : (∫ ω, ‖e t ω‖^2 ∂P) ≤ C := by
    rw [← integral_condExp (F.le (t-1))]
    calc
      _ ≤ ∫ _ : Ω, C ∂P := integral_mono_ae integrable_condExp (integrable_const _) (hCov t)
      _ = _ := by simp
  suffices hLim : ∃ J : UnitPath a × UnitPath b → Matrix (Fin a) (Fin b) ℝ,
      AEMeasurable J ν ∧ TendstoInMeasure ν (fun n z => unitForwardSum n z.1 z.2) atTop J ∧
      WeakConvergesOuter (fun _ => P) (fun n ω => unitForwardSum n (U n ω) (V n ω)) (ν.map J) by
    obtain ⟨J, hJ, hTJ, hW⟩ := hLim
    refine ⟨J, hJ, hTJ, ?_⟩
    have hEq : (fun n ω => unitForwardSum n (U n ω) (V n ω)) =
        (fun (n : ℕ) (ω : Ω) i j => (Real.sqrt n)⁻¹ * ∑ t : Fin n,
          (X n t.val ω).ofLp i * (e ((t.val : ℤ)+1) ω).ofLp j) :=
      funext fun n => funext fun ω => unitForwardSum_sample (X n) e n ω
    exact hEq ▸ hW
  let Y (n : ℕ) (w : Ω) := (U n w, V n w)
  let G (k : ℕ) (z : UnitPath a × UnitPath b) := unitForwardSum k z.1 z.2
  have hGc (k : ℕ) : Continuous (G k) := continuous_unitForwardSum k
  have hGm (k : ℕ) : Measurable (G k) := measurable_unitForwardSum k
  have hGsample (k n : ℕ) : Measurable (fun w => G k (Y n w)) :=
    measurable_coarse_forward_sample (X n) e
      (fun t => (hX n t).mono (F.le t) le_rfl)
      (fun t => (hAd t).mono (F.le t) le_rfl) n k
  have hApprox := forward_mesh_approximation F e hAd hMom hMDS hC hMoment X hX hOsc
  obtain ⟨J,hJ,hLim⟩ := forward_limit_in_measure (Y := Y) (G := G) hF hGc hGm hGsample hApprox
  refine ⟨J,hJ.aemeasurable,hLim,?_⟩
  exact forward_mesh_converges_outer (fun k => (hGm k).aemeasurable) hJ.aemeasurable hLim
    (fun k => hF.map (G k) (hGc k) (hGm k).aemeasurable) hApprox

set_option maxHeartbeats 2500000 in
/-- ECON Theorem 16.6. The forward-sum limit holds for martingale differences
whose unconditional second moments are uniformly bounded. No conditional
variance bound and no Brownian property of the integrator law are needed. -/
theorem theorem_16_6_unconditional {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {a b : ℕ}
    (F : Filtration ℤ ‹MeasurableSpace Ω›) (e : VectorSeries Ω b)
    (hAd : Adapted F e) (hMom : ∀ t, MemLp (e t) 2 P)
    (hMDS : ∀ t, P[e t | F (t-1)] =ᵐ[P] 0)
    (hBound : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, (∫ ω, ‖e t ω‖^2 ∂P) ≤ C)
    (X : ℕ → VectorSeries Ω a) (hX : ∀ n, Adapted F (X n))
    (ν : Measure (UnitPath a × UnitPath b)) [IsProbabilityMeasure ν]
    (hCont : ∀ᵐ z ∂ν, ∀ j : Fin a, Continuous (fun t : UnitTime => z.1 (t,j)))
    (hF : WeakConvergesOuter (fun _ => P)
      (fun (n : ℕ) ω => (seriesStepPath n (fun t => X n t ω), normalizedPartialSumPath e n ω)) ν) :
    ∃ J : UnitPath a × UnitPath b → Matrix (Fin a) (Fin b) ℝ,
      AEMeasurable J ν ∧
      TendstoInMeasure ν (fun n z => unitForwardSum n z.1 z.2) atTop J ∧
      WeakConvergesOuter (fun _ => P)
        (fun (n : ℕ) ω => fun i j => (Real.sqrt n)⁻¹ * ∑ t : Fin n,
          (X n t.val ω).ofLp i * (e ((t.val : ℤ)+1) ω).ofLp j) (ν.map J) := by
  let U (n : ℕ) (ω : Ω) := seriesStepPath n (fun t => X n t ω)
  let V (n : ℕ) (ω : Ω) := normalizedPartialSumPath e n ω
  let α := ν.map (Prod.fst : UnitPath a × UnitPath b → UnitPath a)
  let _ : IsProbabilityMeasure α := (Measure.isProbabilityMeasure_map_iff
    measurable_fst.aemeasurable).2 inferInstance
  have hU : WeakConvergesOuter (fun _ => P) U α :=
    hF.map Prod.fst continuous_fst measurable_fst.aemeasurable
  have hContU : ∀ᵐ p ∂α, ∀ j : Fin a, Continuous (fun t : UnitTime => p (t,j)) :=
    (ae_map_iff measurable_fst.aemeasurable (isClosed_continuousUnitPaths a).measurableSet).2 hCont
  have hOsc (ε η : ℝ) (hε : 0 < ε) (hη : 0 < η) :=
    outer_path_limit_equicontinuous hU hContU hε hη
  obtain ⟨C, hC, hMoment⟩ := hBound
  suffices hLim : ∃ J : UnitPath a × UnitPath b → Matrix (Fin a) (Fin b) ℝ,
      AEMeasurable J ν ∧ TendstoInMeasure ν (fun n z => unitForwardSum n z.1 z.2) atTop J ∧
      WeakConvergesOuter (fun _ => P) (fun n ω => unitForwardSum n (U n ω) (V n ω)) (ν.map J) by
    obtain ⟨J, hJ, hTJ, hW⟩ := hLim
    refine ⟨J, hJ, hTJ, ?_⟩
    have hEq : (fun n ω => unitForwardSum n (U n ω) (V n ω)) =
        (fun (n : ℕ) (ω : Ω) i j => (Real.sqrt n)⁻¹ * ∑ t : Fin n,
          (X n t.val ω).ofLp i * (e ((t.val : ℤ)+1) ω).ofLp j) :=
      funext fun n => funext fun ω => unitForwardSum_sample (X n) e n ω
    exact hEq ▸ hW
  let Y (n : ℕ) (w : Ω) := (U n w, V n w)
  let G (k : ℕ) (z : UnitPath a × UnitPath b) := unitForwardSum k z.1 z.2
  have hGc (k : ℕ) : Continuous (G k) := continuous_unitForwardSum k
  have hGm (k : ℕ) : Measurable (G k) := measurable_unitForwardSum k
  have hGsample (k n : ℕ) : Measurable (fun w => G k (Y n w)) :=
    measurable_coarse_forward_sample (X n) e
      (fun t => (hX n t).mono (F.le t) le_rfl)
      (fun t => (hAd t).mono (F.le t) le_rfl) n k
  have hApprox := forward_mesh_approximation F e hAd hMom hMDS hC hMoment X hX hOsc
  obtain ⟨J,hJ,hLim⟩ := forward_limit_in_measure (Y := Y) (G := G) hF hGc hGm hGsample hApprox
  refine ⟨J,hJ.aemeasurable,hLim,?_⟩
  exact forward_mesh_converges_outer (fun k => (hGm k).aemeasurable) hJ.aemeasurable hLim
    (fun k => hF.map (G k) (hGc k) (hGm k).aemeasurable) hApprox

end Hansen_METRICS.Ch16
