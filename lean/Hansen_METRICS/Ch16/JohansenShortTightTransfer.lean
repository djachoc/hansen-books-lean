import Hansen_METRICS.Ch16.JohansenShortMomentLimit
import Hansen_METRICS.Ch16.JohansenCenteredShortMoments
import Hansen_METRICS.Ch16.JohansenTightStructuralTransfer

/-! Short-run projection requires only tightness of the walk-lag block. -/

noncomputable section

open Matrix Filter MeasureTheory ProbabilityTheory Hansen_PSE.Common
open AsymptoticStatistics
open scoped Matrix Matrix.Norms.L2Operator Topology ENNReal

namespace Hansen_METRICS.Ch16

private theorem johansen_short_core_omit_mixed {s q r d m : ℕ}
    (R : Matrix (Fin s) (Fin q) ℝ) (L : Matrix (Fin s) (Fin r) ℝ) (c : ℝ)
    (z : JohansenRawMomentBlocks s d m) :
    let G := Rᵀ*z.1.1.1.1*R
    let K := z.2*R
    let F := Rᵀ*z.1.1.2.1
    (johansenRemoveShortReadout R L c z).1 =
      johansenSubtractCorrection ((johansenRemoveShortReadout R L c (z.1,0)).1,
        (c • (K*G⁻¹*Kᵀ),K*G⁻¹*F)) := by
  intro G K F
  simp only [johansenRemoveShortReadout,johansenRemoveShortMoments,johansenSubtractCorrection,G,K,F,
    Matrix.zero_mul,Matrix.transpose_zero,Matrix.mul_zero,smul_zero,sub_zero]

set_option maxHeartbeats 1200000 in
/-- ECON Theorem 16.22. The leading five short-run residualized moments retain their joint
weak limit when the primitive mixed lag-walk moments are only bounded
in probability. The corrections to the integrated Gram and score vanish. -/
theorem johansen_short_fwl_from_tight_mixed {Ω D : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure D} [IsProbabilityMeasure ν] {s q r d m : ℕ}
    (E : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin m) ℝ)
    (W : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin s) ℝ)
    (X : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin d) ℝ)
    (R : Matrix (Fin s) (Fin q) ℝ) (L : Matrix (Fin s) (Fin r) ℝ)
    (C : Matrix (Fin s) (Fin s) ℝ) (hR : IsUnit (Rᵀ*C*R)) (Sigma : Matrix (Fin m) (Fin m) ℝ)
    (Q : D → Matrix (Fin d) (Fin d) ℝ) (J : D → Matrix (Fin d) (Fin m) ℝ)
    (hQ : AEMeasurable Q ν) (hJ : AEMeasurable J ν)
    (hM : ∀ n, Measurable (fun ω => (johansenRawSampleMoments (E n ω) (W n ω) (X n ω)).1))
    (hCore : WeakConvergesOuter (fun _ => P)
      (fun n ω => (johansenRawSampleMoments (E n ω) (W n ω) (X n ω)).1)
      (ν.map (fun w => ((((C,Q w),((0 : Matrix (Fin s) (Fin m) ℝ),J w)),Sigma) :
        JohansenMomentBlocks s d m))))
    (hG : ∀ i j, TendstoInMeasure P (fun (n : ℕ) ω =>
      ((n:ℝ)⁻¹ • (((W n ω)*R)ᵀ*((W n ω)*R))) i j) atTop (fun _ => (Rᵀ*C*R) i j))
    (hK : ∀ i j, ADFBoundedInProb P (fun (n : ℕ) ω =>
      ((n:ℝ)⁻¹ • ((X n ω)ᵀ*((W n ω)*R))) i j))
    (hF : ∀ i j, TendstoInMeasure P (fun (n : ℕ) ω =>
      ((n:ℝ)⁻¹ • (((W n ω)*R)ᵀ*(E n ω))) i j) atTop (fun _ => 0)) :
    let C' := Lᵀ*C*L-(Lᵀ*C*R)*(Rᵀ*C*R)⁻¹*(Rᵀ*C*L)
    WeakConvergesOuter (fun _ => P) (fun n ω =>
      let M := johansenResidualizer (W n ω*R)
      (johansenRawSampleMoments (M*E n ω) (M*(W n ω*L)) (M*X n ω)).1)
      (ν.map (fun w => (((C',Q w),((0 : Matrix (Fin r) (Fin m) ℝ),J w)),Sigma))) := by
  intro C'
  let B := JohansenMomentBlocks s d m
  let B' := JohansenMomentBlocks r d m
  let T := JohansenRawMomentBlocks s d m
  let T' := JohansenRawMomentBlocks r d m
  let seed (w : D) : B := (((C,Q w),(0,J w)),Sigma)
  have hSeed : AEMeasurable seed ν :=
    ((aemeasurable_const.prodMk hQ).prodMk (aemeasurable_const.prodMk hJ)).prodMk aemeasurable_const
  let _ : IsProbabilityMeasure (ν.map seed) :=
    (Measure.isProbabilityMeasure_map_iff hSeed).mpr inferInstance
  let embed (b : B) : T := (b,0)
  have he : Continuous embed := continuous_id.prodMk continuous_const
  let x (n : ℕ) (ω : Ω) : T := johansenRawSampleMoments (E n ω) (W n ω) (X n ω)
  let y (n : ℕ) (ω : Ω) : T := embed (x n ω).1
  have hY (n : ℕ) : Measurable (y n) := he.measurable.comp (hM n)
  let raw (w : D) : T := embed (seed w)
  have hRaw : AEMeasurable raw ν := he.measurable.comp_aemeasurable hSeed
  let _ : IsProbabilityMeasure (ν.map raw) :=
    (Measure.isProbabilityMeasure_map_iff hRaw).mpr inferInstance
  have hy : WeakConvergesOuter (fun _ => P) y (ν.map raw) := by
    have h := hCore.map embed he he.measurable.aemeasurable
    change WeakConvergesOuter (fun _ => P) y ((ν.map seed).map embed) at h
    rw [AEMeasurable.map_map_of_aemeasurable he.measurable.aemeasurable hSeed] at h
    exact h
  have hu : ∀ᵐ z ∂ν.map raw, IsUnit (Rᵀ*z.1.1.1.1*R) :=
    johansen_short_unit_ae_of_centered_seed (ν:=ν) (s:=s) (q:=q) (d:=d) (m:=m) R C hR raw hRaw (fun _ => rfl)
  have hRead := johansen_joint_short_readout_of_moments (s:=s) (q:=q) (r:=r) (d:=d) (m:=m) R L y hY hy hu
  let f (z : T × ℝ) : T' := johansenRemoveShortReadout R L z.2 z.1
  have hf : Measurable f := johansen_short_readout_measurable (d:=d) (m:=m) R L
  let g (z : T) : T × ℝ := (z,0)
  have hg : Measurable g := measurable_id.prodMk measurable_const
  let read : T → T' := f ∘ g
  have hReadM : Measurable read := @Measurable.comp T (T × ℝ) T' _ _ _ f g hf hg
  let seed' (w : D) : B' := (((C',Q w),(0,J w)),Sigma)
  let v (w : D) : T' := (seed' w,0)
  have hV : read ∘ raw = v := funext fun w => by
    change johansenRemoveShortReadout R L 0 (johansenCenteredRawSeed C (Q w) (J w) Sigma 0) =
      johansenCenteredRawSeed C' (Q w) (J w) Sigma 0
    simpa only [Matrix.zero_mul,sub_zero] using johansen_short_centered_seed_readout R L C (Q w) (J w) Sigma 0
  have hMap : (ν.map raw).map read = ν.map v :=
    (AEMeasurable.map_map_of_aemeasurable hReadM.aemeasurable hRaw).trans (congrArg (Measure.map · ν) hV)
  let core (n : ℕ) (ω : Ω) : T' := johansenRemoveShortReadout R L (n:ℝ)⁻¹ (y n ω)
  have hW : WeakConvergesOuter (fun _ => P) core (ν.map v) := by
    intro test
    have hT := hRead test
    change Tendsto _ atTop (𝓝 (∫ z, test z ∂(ν.map raw).map read)) at hT
    rw [hMap] at hT
    exact hT
  have hv : AEMeasurable v ν :=
    (((aemeasurable_const.prodMk hQ).prodMk (aemeasurable_const.prodMk hJ)).prodMk aemeasurable_const).prodMk
      aemeasurable_const
  let _ : IsProbabilityMeasure (ν.map v) :=
    (Measure.isProbabilityMeasure_map_iff hv).mpr inferInstance
  let take (z : T') : B' := z.1
  have hTake : Continuous take := continuous_fst
  have hLimit := hW.map take hTake hTake.measurable.aemeasurable
  have hTakeMap : (ν.map v).map take = ν.map seed' :=
    AEMeasurable.map_map_of_aemeasurable hTake.measurable.aemeasurable hv
  rw [hTakeMap] at hLimit
  let G (n : ℕ) (ω : Ω) := (n:ℝ)⁻¹ • (((W n ω)*R)ᵀ*((W n ω)*R))
  let K (n : ℕ) (ω : Ω) := (n:ℝ)⁻¹ • ((X n ω)ᵀ*((W n ω)*R))
  let F (n : ℕ) (ω : Ω) := (n:ℝ)⁻¹ • (((W n ω)*R)ᵀ*(E n ω))
  let Δ (n : ℕ) (ω : Ω) : JohansenScoreCorrection d m :=
    ((n:ℝ)⁻¹ • (K n ω*(G n ω)⁻¹*(K n ω)ᵀ),K n ω*(G n ω)⁻¹*F n ω)
  have hΔ' := johansen_fwl_perturbation_tendsto (P:=P) (r:=q) (d:=d) (m:=m) (G:=G) (K:=K) (E:=F) hR hG hK hF
  have hΔ : TendstoInMeasure P Δ atTop (fun _ => 0) :=
    tendstoInMeasure_prodMk_const (johansen_correction_inMeasure hΔ'.1) (johansen_correction_inMeasure hΔ'.2)
  let _ : IsProbabilityMeasure (ν.map seed') :=
    (Measure.isProbabilityMeasure_map_iff (hTake.measurable.comp_aemeasurable hv)).mpr inferInstance
  have hMain := johansen_weak_subtract_correction (X:=fun n ω => take (core n ω)) (Δ:=Δ) hLimit hΔ
  intro test
  refine (hMain test).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  apply congrArg (fun c : ℝ≥0∞ => c.toReal-‖test‖*(P Set.univ).toReal)
  apply outerExpectation_congr_ae
  apply ae_of_all
  intro ω
  apply congrArg (fun z : B' => ENNReal.ofReal (test z+‖test‖))
  have hX := johansen_sample_remove_short_moments hn (E n ω) (W n ω) (X n ω) R L
  dsimp only
  rw [congrArg Prod.fst hX]
  have hNZG : Rᵀ*(x n ω).1.1.1.1*R = G n ω := by
    simp only [x,G,johansenRawSampleMoments,Matrix.transpose_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc]
  have hNZK : (x n ω).2*R = K n ω := by
    simp only [x,K,johansenRawSampleMoments,Matrix.smul_mul,Matrix.mul_assoc]
  have hNZF : Rᵀ*(x n ω).1.1.2.1 = F n ω := by
    simp only [x,F,johansenRawSampleMoments,Matrix.transpose_mul,Matrix.mul_smul,Matrix.mul_assoc]
  have hEq := johansen_short_core_omit_mixed R L ((n:ℝ)⁻¹) (x n ω)
  dsimp only at hEq
  rw [hNZG,hNZK,hNZF] at hEq
  exact hEq.symm

end Hansen_METRICS.Ch16
