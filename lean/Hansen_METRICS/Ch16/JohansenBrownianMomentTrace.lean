import Hansen_METRICS.Ch16.JohansenDeterministicGramGrid
import Hansen_METRICS.Ch16.JohansenSchurProjection
import Hansen_METRICS.Ch16.JohansenStandardTrace
import Hansen_METRICS.Ch16.JohansenBrownianGram
import Hansen_METRICS.Ch14.OLSScoreLimit

/-! Reading the standard Brownian trace from the no-deterministic moment law. -/

noncomputable section

open Matrix Filter MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator Topology ENNReal MatrixOrder

namespace Hansen_METRICS.Ch16

private theorem johansen_measurable_schur_mul {T i j k : Type*} [MeasurableSpace T]
    [Fintype i] [Fintype j] [Fintype k]
    {A : T → Matrix i j ℝ} {B : T → Matrix j k ℝ} (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun x => A x * B x) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro k
  simp only [Matrix.mul_apply]
  exact Finset.measurable_fun_sum _ fun j _ =>
    (((measurable_pi_apply j).comp (measurable_pi_apply i)).comp hA).mul
      (((measurable_pi_apply k).comp (measurable_pi_apply j)).comp hB)

private theorem johansen_measurable_schur_trace {r d m : ℕ} :
    Measurable (johansenMomentSchurTrace (r:=r) (d:=d) (m:=m)) := by
  let S := JohansenMomentBlocks r d m
  have hS : Measurable (fun z : S => z.1.2.1) := measurable_fst.snd.fst
  have hJ : Measurable (fun z : S => z.1.2.2) := measurable_fst.snd.snd
  have hI : Measurable (fun z : S => z.2⁻¹) :=
    Ch14.measurable_matrix_total_inverse.comp measurable_snd
  have hQ : Measurable (fun z : S => z.1.1.2⁻¹) :=
    Ch14.measurable_matrix_total_inverse.comp measurable_fst.fst.snd
  have hSt := continuous_id.matrix_transpose.measurable.comp hS
  have hJt := continuous_id.matrix_transpose.measurable.comp hJ
  have hSI := johansen_measurable_schur_mul hS hI
  have hJI := johansen_measurable_schur_mul hJ hI
  have hD := johansen_measurable_schur_mul hJI hJt
  have hA := Ch14.measurable_matrix_total_inverse.comp (johansen_measurable_schur_mul hSI hSt)
  have hB := johansen_measurable_schur_mul hSI hJt
  have hC := johansen_measurable_schur_mul hJI hSt
  have hM := johansen_measurable_schur_mul hQ
    (hD.sub (johansen_measurable_schur_mul (johansen_measurable_schur_mul hC hA) hB))
  unfold johansenMomentSchurTrace Matrix.trace Matrix.diag
  refine Finset.measurable_fun_sum Finset.univ fun (i : Fin d) _ => ?_
  have hi : Measurable (fun M : Matrix (Fin d) (Fin d) ℝ => M i i) :=
    (measurable_pi_apply i).comp (measurable_pi_apply i)
  exact hi.comp hM

private theorem johansen_measurableSet_posDef {n : ℕ} :
    MeasurableSet {M : Matrix (Fin n) (Fin n) ℝ | M.PosDef} := by
  have h : {M : Matrix (Fin n) (Fin n) ℝ | M.PosDef} =
      {M : Matrix (Fin n) (Fin n) ℝ | M.PosSemidef} ∩ {M | M.det ≠ 0} := by
    ext M
    constructor
    · intro h
      exact ⟨h.posSemidef,((Matrix.isUnit_iff_isUnit_det _).mp h.isUnit).ne_zero⟩
    · rintro ⟨h,d⟩
      exact h.posDef_iff_det_ne_zero.mpr d
  rw [h]
  exact Matrix.posSemidef_is_closed.measurableSet.inter
    (measurableSet_eq_fun continuous_id.matrix_det.measurable measurable_const).compl

set_option maxHeartbeats 1000000 in
/-- ECON Theorem 16.22. The projected Brownian limit for the Model 1 sample moments is supported
on the nonsingular Schur domain and reads out the standard Brownian trace. -/
theorem johansen_none_brownian_moment_trace {m r : ℕ} (hr : r ≤ m)
    {ν : Measure (UnitPath m)}
    {Sigma : Matrix (Fin m) (Fin m) ℝ} (hSigma : Sigma.PosDef)
    (hν : IsVectorBrownianPathLaw Sigma ν)
    (A : Matrix (Fin m) (Fin r) ℝ) (Ap : Matrix (Fin m) (Fin (m-r)) ℝ)
    (hA : A.rank = r) (hAp : Ap.rank = m-r) (hOrth : Apᵀ*A = 0)
    (C : Matrix (Fin r) (Fin r) ℝ) (hC : C.PosDef)
    (J : UnitPath m → Matrix (Fin m) (Fin m) ℝ) (hJ : Measurable J)
    (hForward : TendstoInMeasure ν (fun n w => unitForwardSum n w w) atTop J)
    (hGram : AEMeasurable (fun w : UnitPath m => unitPathCrossMoment w w) ν) :
    let H := Sigma+A*C*Aᵀ
    let seed (w : UnitPath m) : JohansenMomentBlocks r (m-r) m :=
      (((C,Apᵀ*unitPathCrossMoment w w*Ap),(C*Aᵀ,Apᵀ*J w)),H)
    IsProbabilityMeasure (ν.map seed) ∧
    (∀ᵐ z ∂ν.map seed, z.2.PosDef ∧ z.1.1.2.PosDef ∧ IsUnit (z.1.2.1*z.2⁻¹*z.1.2.1ᵀ)) ∧
    ∃ ρ : Measure (UnitPath (m-r)), IsVectorBrownianPathLaw 1 ρ ∧
      ∃ K : UnitPath (m-r) → Matrix (Fin (m-r)) (Fin (m-r)) ℝ, Measurable K ∧
        TendstoInMeasure ρ (fun n w => unitForwardSum n w w) atTop K ∧
        (ν.map seed).map johansenMomentSchurTrace =
          ρ.map (fun w => ((K w)ᵀ*(unitPathCrossMoment w w)⁻¹*K w).trace) := by
  intro H seed
  let _ : IsProbabilityMeasure ν := hν.probability
  have hH : H.PosDef :=
    hSigma.add_posSemidef (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hC.posSemidef.mul_mul_conjTranspose_same A)
  have hP : AEMeasurable seed ν := by
    have hG := (((continuous_const (y:=Apᵀ)).matrix_mul continuous_id).matrix_mul
      (continuous_const (y:=Ap))).measurable.comp_aemeasurable hGram
    have hJ' := ((continuous_const (y:=Apᵀ)).matrix_mul continuous_id).measurable.comp hJ
    exact ((aemeasurable_const.prodMk hG).prodMk
      (aemeasurable_const.prodMk hJ'.aemeasurable)).prodMk aemeasurable_const
  have hSchur (w : UnitPath m) :=
    johansen_moment_schur_trace_projected hr Sigma H hH A Ap hA hAp hOrth C hC rfl
      (Apᵀ*unitPathCrossMoment w w*Ap) (Apᵀ*J w) (0 : Matrix (Fin (m-r)) (Fin r) ℝ)
  refine ⟨(Measure.isProbabilityMeasure_map_iff hP).mpr inferInstance,?_,?_⟩
  · let S := JohansenMomentBlocks r (m-r) m
    have hM : MeasurableSet {z : S | z.2.PosDef ∧ z.1.1.2.PosDef ∧
        IsUnit (z.1.2.1*z.2⁻¹*z.1.2.1ᵀ)} := by
      have hA : Measurable (fun z : S => z.1.2.1) := measurable_fst.snd.fst
      have hI := Ch14.measurable_matrix_total_inverse.comp
        (measurable_snd : Measurable (fun z : S => z.2))
      have hAt := continuous_id.matrix_transpose.measurable.comp hA
      have hU := johansen_measurable_schur_mul (johansen_measurable_schur_mul hA hI) hAt
      refine (johansen_measurableSet_posDef.preimage measurable_snd).inter
        ((johansen_measurableSet_posDef.preimage measurable_fst.fst.snd).inter ?_)
      change MeasurableSet {z : S | IsUnit (z.1.2.1*z.2⁻¹*z.1.2.1ᵀ)}
      simp only [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
      exact (measurableSet_eq_fun (continuous_id.matrix_det.measurable.comp hU) measurable_const).compl
    apply (ae_map_iff hP hM).mpr
    filter_upwards [hν.continuous_paths,brownian_ae_no_nonzero_affine_combination hν hSigma] with w hw hRank
    have hRaw : (unitPathCrossMoment w w).PosDef :=
      unitPathCrossMoment_posDef_of_no_linear_combination hw
        (fun c hc => hRank c ⟨0,0,fun t => by simpa using hc t⟩)
    have hApInj := (Ch07.matrix_rank_eq_iff_injective_mulVec Ap).mp hAp
    have hG : (Apᵀ*unitPathCrossMoment w w*Ap).PosDef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hRaw.conjTranspose_mul_mul_same hApInj
    exact ⟨hH,hG,(hSchur w).1⟩
  · obtain ⟨ρ,hρ,K,hK,hLim,hLaw⟩ :=
      johansen_standard_projected_trace hSigma hν Ap hAp (1 : Matrix (Fin (m-r)) (Fin (m-r)) ℝ)
        isUnit_one J hForward
    refine ⟨ρ,hρ,K,hK,hLim,?_⟩
    rw [AEMeasurable.map_map_of_aemeasurable johansen_measurable_schur_trace.aemeasurable hP]
    have he : (johansenMomentSchurTrace ∘ seed) =ᵐ[ν] fun w =>
        ((Apᵀ*unitPathCrossMoment w w*Ap)⁻¹ *
          (((Apᵀ*J w)*Ap)*(Apᵀ*Sigma*Ap)⁻¹*((Apᵀ*J w)*Ap)ᵀ)).trace :=
      ae_of_all ν fun w => by
        simpa only [seed,Matrix.zero_mul,zero_add,Function.comp_apply] using (hSchur w).2
    rw [Measure.map_congr he]
    simpa only [Matrix.one_mul,Matrix.transpose_transpose] using hLaw


set_option maxHeartbeats 1000000 in
/-- ECON Theorem 16.22. The deterministic Johansen trace follows from the Brownian Gram on
the standardized integrated coordinates and the corresponding projected
score. The stationary block factors out under the exact same Schur rule
for all four deterministic designs. -/
theorem johansen_projected_brownian_trace_of_moments {m r : ℕ} (hr : r ≤ m)
    (model : JohansenDeterministic) (drift : Bool) {ν : Measure (UnitPath m)} [IsProbabilityMeasure ν]
    {Sigma : Matrix (Fin m) (Fin m) ℝ} (hSigma : Sigma.PosDef)
    (A : Matrix (Fin m) (Fin r) ℝ) (Ap : Matrix (Fin m) (Fin (m-r)) ℝ)
    (hA : A.rank = r) (hAp : Ap.rank = m-r) (hOrth : Apᵀ*A = 0)
    (hCov : Apᵀ*Sigma*Ap = 1)
    (C : Matrix (Fin r) (Fin r) ℝ) (hC : C.PosDef)
    (T : UnitPath m → UnitPath (m-r)) (hT : Measurable T)
    (hLaw : IsVectorBrownianPathLaw 1 (ν.map T))
    (Q : UnitPath m → Matrix (Fin (m-r+model.longColumns)) (Fin (m-r+model.longColumns)) ℝ)
    (hq : AEMeasurable Q ν)
    (J : UnitPath m → Matrix (Fin (m-r+model.longColumns)) (Fin m) ℝ) (hJ : Measurable J)
    (K : UnitPath (m-r) → Matrix (Fin (m-r+model.longColumns)) (Fin (m-r)) ℝ) (hK : Measurable K)
    (hQ : Q =ᵐ[ν] fun w =>
      unitPathCrossMoment (johansenLimitRegressor model drift (T w)) (johansenLimitRegressor model drift (T w)))
    (hScore : (fun w => J w*Ap) =ᵐ[ν] fun w => K (T w)) :
    let H := Sigma+A*C*Aᵀ
    let seed (w : UnitPath m) : JohansenMomentBlocks r (m-r+model.longColumns) m :=
      (((C,Q w),(C*Aᵀ,J w)),H)
    IsProbabilityMeasure (ν.map seed) ∧
    (∀ᵐ z ∂ν.map seed, z.2.PosDef ∧ z.1.1.2.PosDef ∧ IsUnit (z.1.2.1*z.2⁻¹*z.1.2.1ᵀ)) ∧
      (ν.map seed).map johansenMomentSchurTrace = (ν.map T).map (fun w =>
        let x := johansenLimitRegressor model drift w
        ((K w)ᵀ*(unitPathCrossMoment x x)⁻¹*K w).trace) := by
  intro H seed
  let d := m-r+model.longColumns
  let R := johansenLimitRegressor (d:=m-r) model drift
  have hH : H.PosDef :=
    hSigma.add_posSemidef (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hC.posSemidef.mul_mul_conjTranspose_same A)
  have hSeed : AEMeasurable seed ν :=
    ((aemeasurable_const.prodMk hq).prodMk (aemeasurable_const.prodMk hJ.aemeasurable)).prodMk aemeasurable_const
  have hAt (w : UnitPath m) := johansen_moment_schur_trace_projected hr Sigma H hH A Ap hA hAp hOrth
    C hC rfl (Q w) (J w) (0 : Matrix (Fin d) (Fin r) ℝ)
  refine ⟨(Measure.isProbabilityMeasure_map_iff hSeed).mpr inferInstance,?_,?_⟩
  · let S := JohansenMomentBlocks r d m
    have hSet : MeasurableSet {z : S | z.2.PosDef ∧ z.1.1.2.PosDef ∧
        IsUnit (z.1.2.1*z.2⁻¹*z.1.2.1ᵀ)} := by
      have hA : Measurable (fun z : S => z.1.2.1) := measurable_fst.snd.fst
      have hI := Ch14.measurable_matrix_total_inverse.comp
        (measurable_snd : Measurable (fun z : S => z.2))
      have hAt := continuous_id.matrix_transpose.measurable.comp hA
      have hU := johansen_measurable_schur_mul (johansen_measurable_schur_mul hA hI) hAt
      refine (johansen_measurableSet_posDef.preimage measurable_snd).inter
        ((johansen_measurableSet_posDef.preimage measurable_fst.fst.snd).inter ?_)
      change MeasurableSet {z : S | IsUnit (z.1.2.1*z.2⁻¹*z.1.2.1ᵀ)}
      simp only [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
      exact (measurableSet_eq_fun (continuous_id.matrix_det.measurable.comp hU) measurable_const).compl
    apply (ae_map_iff hSeed hSet).mpr
    have hG := (hT.quasiMeasurePreserving ν).ae (johansen_brownian_gram_posDef hLaw Matrix.PosDef.one model drift)
    filter_upwards [hG,hQ] with w hw he
    have hPosQ : (Q w).PosDef := he.symm ▸ hw
    exact ⟨hH,hPosQ,(hAt w).1⟩
  · let L (w : UnitPath (m-r)) := ((K w)ᵀ*(unitPathCrossMoment (R w) (R w))⁻¹*K w).trace
    obtain ⟨G,hG,hAgree⟩ := johansen_deterministic_gram_extension (d:=m-r) model drift
    let L₀ (w : UnitPath (m-r)) := ((K w)ᵀ*(G w)⁻¹*K w).trace
    have hL₀ : Measurable L₀ := by
      have hKtr := continuous_id.matrix_transpose.measurable.comp hK
      have hGi := Ch14.measurable_matrix_total_inverse.comp hG.measurable
      exact continuous_id.matrix_trace.measurable.comp
        (johansen_measurable_schur_mul (johansen_measurable_schur_mul hKtr hGi) hK)
    have hL : AEMeasurable L (ν.map T) := by
      apply hL₀.aemeasurable.congr
      filter_upwards [hLaw.continuous_paths] with w hw
      change ((K w)ᵀ*(G w)⁻¹*K w).trace = _
      rw [hAgree w (fun j => (hw j).measurable)]
    have hEq : (johansenMomentSchurTrace ∘ seed) =ᵐ[ν] L ∘ T := by
      filter_upwards [hQ,hScore] with w hq hJ
      have ht := (hAt w).2
      rw [hCov,hq,hJ] at ht
      simp only [Matrix.zero_mul,zero_add,inv_one,Matrix.mul_one] at ht
      change johansenMomentSchurTrace (((C,Q w),(C*Aᵀ,J w)),H) = L (T w)
      rw [hq]
      refine ht.trans ?_
      have hCycle := Matrix.trace_mul_cycle'
        ((unitPathCrossMoment (R (T w)) (R (T w)))⁻¹) (K (T w)) (K (T w))ᵀ
      simpa only [L,Matrix.mul_assoc] using hCycle
    change (ν.map seed).map johansenMomentSchurTrace = (ν.map T).map L
    rw [AEMeasurable.map_map_of_aemeasurable johansen_measurable_schur_trace.aemeasurable hSeed,
      AEMeasurable.map_map_of_aemeasurable hL hT.aemeasurable]
    exact Measure.map_congr hEq

end Hansen_METRICS.Ch16
