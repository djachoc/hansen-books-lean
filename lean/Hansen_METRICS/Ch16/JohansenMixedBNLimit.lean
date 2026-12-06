import Hansen_METRICS.Ch16.ADFJointLimit
import Hansen_METRICS.Ch16.JohansenInnovationMoments
import Hansen_METRICS.Ch16.JohansenMixedBN
import Hansen_METRICS.Ch16.JohansenMixedTerminal
import Hansen_METRICS.Ch16.JohansenPredictableMoments
import Hansen_PSE.Common.TendstoInMeasure

/-! Joint weak limit for mixed stationary and integrated moment arrays. -/

noncomputable section

open Matrix Finset Filter MeasureTheory ProbabilityTheory Hansen_PSE.Common
open AsymptoticStatistics
open scoped Matrix Matrix.Norms.L2Operator Topology ENNReal

namespace Hansen_METRICS.Ch16

private abbrev JohansenInnovationSeed (m : ℕ) :=
  (UnitPath m × Matrix (Fin m) (Fin m) ℝ) × Matrix (Fin m) (Fin m) ℝ

private abbrev JohansenMixedSeed (m d : ℕ) :=
  (JohansenInnovationSeed m × Matrix (Fin m) (Fin d) ℝ) × Matrix (Fin m) (Fin d) ℝ

set_option maxHeartbeats 750000 in
/-- ECON Theorem 16.22. A predictable stationary coboundary modifies the mixed right-endpoint
random-walk moment only by terms that vanish in probability. The joint
limit and the covariance correction require second moments alone. -/
theorem johansen_mixed_bn_joint_limit {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m d : ℕ} {e : VectorSeries Ω m}
    {F : Filtration ℤ mΩ} (hM : StationaryErgodicMDS P e F)
    (phi : (ℕ → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d))
    (hm : Measurable phi)
    (h₂ : MemLp (fun ω => phi (fun k : ℕ => e (-(k:ℤ)) ω)) 2 P)
    (C : Matrix (Fin d) (Fin m) ℝ) :
    let Sigma := seriesLagCovariance P e 0
    let V (t : ℤ) (ω : Ω) := phi (fun k : ℕ => e (t-k) ω)
    let s (t : ℤ) (ω : Ω) :=
      C *ᵥ (e t ω).ofLp + (V t ω).ofLp - (V (t-1) ω).ofLp
    ∃ ν : Measure (UnitPath m), IsVectorBrownianPathLaw Sigma ν ∧
      ∃ J : UnitPath m → Matrix (Fin m) (Fin m) ℝ, Measurable J ∧
        TendstoInMeasure ν (fun n w => unitForwardSum n w w) atTop J ∧
        WeakConvergesOuter (fun _ => P) (fun n ω =>
          let w := normalizedPartialSumPath e n ω
          (((w,cointegratingContemporaryProduct e n ω),unitForwardSum n w w),
            (n:ℝ)⁻¹ • ∑ t : Fin n,
              Matrix.vecMulVec (vectorPartialSum e (t.val+1) ω).ofLp (s ((t.val:ℤ)+1) ω)))
          (ν.map (fun w => (((w,Sigma),J w),(J w+Sigma)*Cᵀ))) := by
  intro Sigma V s
  obtain ⟨ν,hLaw,J,hJ,hForward,hJoint⟩ := johansen_mds_joint_path_covariance_score hM
  let _ : IsProbabilityMeasure ν := hLaw.probability
  let seed (w : UnitPath m) : JohansenInnovationSeed m := ((w,Sigma),J w)
  have hSeed : Measurable seed := (measurable_id.prodMk measurable_const).prodMk hJ
  let _ : IsProbabilityMeasure (ν.map seed) :=
    (Measure.isProbabilityMeasure_map_iff hSeed.aemeasurable).2 inferInstance
  have hF : WeakConvergesOuter (fun _ => P) (normalizedPartialSumPath e) ν := by
    let f (z : JohansenInnovationSeed m) : UnitPath m := z.1.1
    have hFc : Continuous f := continuous_fst.fst
    have h := hJoint.continuous_comp hFc
    change WeakConvergesOuter (fun _ => P) (normalizedPartialSumPath e) ((ν.map seed).map f) at h
    rw [Measure.map_map hFc.measurable hSeed,show f ∘ seed = id from rfl,Measure.map_id] at h
    exact h
  have hVm (t : ℤ) : Measurable (V t) :=
    hm.comp (measurable_pi_iff.mpr fun j => hM.measurable (t-j))
  have hVErg : Hansen_METRICS.Ch14.ErgodicProcess P V := by
    let x (t : ℤ) (ω : Ω) := (e t ω).ofLp
    have hx (t : ℤ) : Measurable (x t) :=
      (PiLp.continuous_ofLp 2 _).measurable.comp (hM.measurable t)
    have hEx : Hansen_METRICS.Ch14.ErgodicProcess P x := hM.ergodic
    let F (z : ℕ → Fin m → ℝ) := fun j => WithLp.toLp 2 (z j)
    have hmF : Measurable F := measurable_pi_iff.mpr fun j =>
      (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_apply j)
    simpa only [Function.comp_apply,F,x,WithLp.toLp_ofLp,V] using
      (Hansen_METRICS.Ch14.theorem_14_5 hx hEx (hm.comp hmF))
  have hIdent (t : ℤ) : IdentDistrib (V t) (V 0) P P :=
    Hansen_METRICS.Ch14.strictlyStationary_identDistrib hVm hVErg.toMeasurePreserving t
  let B (n : ℕ) (ω : Ω) :=
    (n:ℝ)⁻¹ • Matrix.vecMulVec (vectorPartialSum e n ω).ofLp (V (n:ℤ) ω).ofLp
  have hB : TendstoInMeasure P B atTop (fun _ => 0) :=
    johansen_mixed_terminal_tendstoInMeasure e V hIdent hF
  let R (n : ℕ) (ω : Ω) :=
    (n:ℝ)⁻¹ • ∑ t : Fin n, Matrix.vecMulVec (e ((t.val:ℤ)+1) ω).ofLp (V (t.val:ℤ) ω).ofLp
  have hR : TendstoInMeasure P R atTop (fun _ => 0) := by
    let u : VectorSeries Ω m := fun t => e (t+1)
    have hShift : StationaryErgodicMDS P u (adfShiftedFiltration F 1) :=
      adf_stationaryMDS_shift hM 1
    have hx₂ : MemLp (fun ω => phi (fun k : ℕ => u (-1-(k:ℤ)) ω)) 2 P := by
      simpa only [u,show ∀ k : ℕ, -1 - (k:ℤ) + 1 = - (k:ℤ) by intro k; omega] using h₂
    let Z (n : ℕ) (ω : Ω) : Fin d → Fin m → ℝ := fun i j =>
      (n:ℝ)⁻¹ * ∑ k ∈ range n,
        (phi (fun l : ℕ => u ((k:ℤ)-1-l) ω)).ofLp i * (u (k:ℤ) ω).ofLp j
    have hCross : TendstoInMeasure P Z atTop (fun _ => 0) := by
      simpa only [Z] using johansen_predictable_history_cross_tendsto (e := u) hShift phi hm hx₂
    let tr (M : Fin d → Fin m → ℝ) : Matrix (Fin m) (Fin d) ℝ := Matrix.of fun i j => M j i
    have hTr : Continuous tr := by
      apply continuous_matrix
      intro i j
      exact (continuous_apply i).comp (continuous_apply j)
    have h := tendstoInMeasure_comp_continuousAt_const (h := tr)
      (Z := Z) (c := (0 : Fin d → Fin m → ℝ)) hTr.continuousAt hCross
    refine h.congr (fun n => Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun _ => rfl)
    ext i j
    simp only [tr,Matrix.of_apply,R,Matrix.smul_apply,Matrix.sum_apply,
      Matrix.vecMulVec_apply,smul_eq_mul, Z, u, V,
      show ∀ (k : ℕ) (l : ℕ), (k:ℤ)-1-(l:ℤ)+1 = (k:ℤ)-l by intro k l; omega]
    rw [Fin.sum_univ_eq_sum_range (fun t : ℕ => (e ((t:ℤ)+1) ω).ofLp i *
      (phi (fun l : ℕ => e ((t:ℤ)-l) ω)).ofLp j)]
    apply congrArg ((n:ℝ)⁻¹ * ·)
    exact sum_congr rfl fun k _ => mul_comm _ _
  let seed₁ (w : UnitPath m) : JohansenInnovationSeed m × Matrix (Fin m) (Fin d) ℝ := (seed w,0)
  have hSeed₁ : Measurable seed₁ := hSeed.prodMk measurable_const
  let _ : IsProbabilityMeasure (ν.map seed₁) :=
    (Measure.isProbabilityMeasure_map_iff hSeed₁.aemeasurable).2 inferInstance
  let Z (n : ℕ) (ω : Ω) : JohansenInnovationSeed m :=
    let w := normalizedPartialSumPath e n ω
    ((w,cointegratingContemporaryProduct e n ω),unitForwardSum n w w)
  have hFirst : WeakConvergesOuter (fun _ => P) (fun n ω => (Z n ω,B n ω)) (ν.map seed₁) := by
    have h := forward_append_inMeasure (ν := ν.map seed) hJoint hB
    let ins (z : JohansenInnovationSeed m) : JohansenInnovationSeed m × Matrix (Fin m) (Fin d) ℝ := (z,0)
    have hIns : Measurable ins := measurable_id.prodMk measurable_const
    change WeakConvergesOuter (fun _ => P) (fun n ω => (Z n ω,B n ω)) ((ν.map seed).map ins) at h
    rw [Measure.map_map hIns hSeed] at h
    exact h
  let seed₂ (w : UnitPath m) : JohansenMixedSeed m d := (seed₁ w,0)
  have hSeed₂ : Measurable seed₂ := hSeed₁.prodMk measurable_const
  have hBoth : WeakConvergesOuter (fun _ => P)
      (fun n ω => ((Z n ω,B n ω),R n ω)) (ν.map seed₂) := by
    have h := forward_append_inMeasure hFirst hR
    let ins (z : JohansenInnovationSeed m × Matrix (Fin m) (Fin d) ℝ) :
        JohansenMixedSeed m d := (z,0)
    have hIns : Measurable ins := measurable_id.prodMk measurable_const
    change WeakConvergesOuter (fun _ => P) (fun n ω => ((Z n ω,B n ω),R n ω))
      ((ν.map seed₁).map ins) at h
    rw [Measure.map_map hIns hSeed₁] at h
    exact h
  let g (z : JohansenMixedSeed m d) :=
    (z.1.1,(z.1.1.2+z.1.1.1.2)*Cᵀ+z.1.2-z.2)
  have hg : Continuous g := continuous_fst.fst.prodMk
    ((((continuous_fst.fst.snd.add continuous_fst.fst.fst.snd).matrix_mul
      continuous_const).add continuous_fst.snd).sub continuous_snd)
  have hMix := hBoth.continuous_comp hg
  rw [Measure.map_map hg.measurable hSeed₂] at hMix
  have hLim : g ∘ seed₂ = fun w => (((w,Sigma),J w),(J w+Sigma)*Cᵀ) := by
    funext w
    simp [g,seed₂,seed₁,seed]
  rw [hLim] at hMix
  have hSample (n : ℕ) (ω : Ω) : g ((Z n ω,B n ω),R n ω) =
      (Z n ω,(n:ℝ)⁻¹ • ∑ t : Fin n,
        Matrix.vecMulVec (vectorPartialSum e (t.val+1) ω).ofLp (s ((t.val:ℤ)+1) ω)) := by
    apply Prod.ext
    · rfl
    · have h := (johansen_mixed_bn_cross_sample e V C n ω).symm
      simpa only [g,Z,B,R,s,add_sub_cancel_right] using h
  refine ⟨ν,hLaw,J,hJ,hForward,?_⟩
  intro test
  refine (hMix test).congr fun n => ?_
  simp only [Function.comp_apply,hSample,Z]

end Hansen_METRICS.Ch16
