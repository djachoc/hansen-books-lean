import Hansen_METRICS.Ch16.JohansenMixedLeftGridGram
import Hansen_METRICS.Ch16.JohansenCausalStationarySample
import Hansen_METRICS.Ch16.JohansenFWLMomentLimit
import Hansen_METRICS.Ch16.ForwardGridTimeWeights

/-! The primitive joint sample law for an innovation random walk paired with
a causal stationary state. -/

noncomputable section

open Matrix Finset Filter MeasureTheory ProbabilityTheory
open AsymptoticStatistics
open scoped Matrix Matrix.Norms.L2Operator Topology ENNReal

namespace Hansen_METRICS.Ch16

abbrev Sq (m : ℕ) := Matrix (Fin m) (Fin m) ℝ
private abbrev IntegratedMoments (m r : ℕ) :=
  ((Sq m × Sq m) × Sq m) × Matrix (Fin m) (Fin r) ℝ
private abbrev StationaryMoments (m r : ℕ) := Sq r × Matrix (Fin r) (Fin m) ℝ

private def johansenPrimitiveReadout {m r d : ℕ} (L : Matrix (Fin d) (Fin m) ℝ)
    (z : IntegratedMoments m r × StationaryMoments m r) : JohansenRawMomentBlocks r d m :=
  ((((z.2.1,L*z.1.1.1.1*Lᵀ),(z.2.2,L*z.1.1.2)),z.1.1.1.2),L*z.1.2)

private theorem continuous_johansenPrimitiveReadout {m r d : ℕ} (L : Matrix (Fin d) (Fin m) ℝ) :
    Continuous (johansenPrimitiveReadout (r:=r) L) := by
  let T := IntegratedMoments m r × StationaryMoments m r
  have hG : Continuous (fun z : T => z.1.1.1.1) := continuous_fst.fst.fst.fst
  have hA : Continuous (fun z : T => z.1.1.2) := continuous_fst.fst.snd
  have hJ : Continuous (fun z : T => z.1.2) := continuous_fst.snd
  have hQ := ((continuous_const (y:=L)).matrix_mul hG).matrix_mul (continuous_const (y:=Lᵀ))
  exact (((continuous_snd.fst.prodMk hQ).prodMk
    (continuous_snd.snd.prodMk ((continuous_const (y:=L)).matrix_mul hA))).prodMk
    continuous_fst.fst.fst.snd).prodMk ((continuous_const (y:=L)).matrix_mul hJ)

private theorem johansen_raw_sample_integrated_recoding {n m r d : ℕ}
    (L : Matrix (Fin d) (Fin m) ℝ) (E : Matrix (Fin n) (Fin m) ℝ)
    (S : Matrix (Fin n) (Fin r) ℝ) (X : Matrix (Fin n) (Fin m) ℝ) :
    let c := (n:ℝ)⁻¹
    johansenRawSampleMoments E S (X*Lᵀ) =
      johansenPrimitiveReadout L ((((c^2 • (Xᵀ*X),c • (Eᵀ*E)), c • (Xᵀ*E)),
        c • (Xᵀ*S)), (c • (Sᵀ*S), c • (Sᵀ*E))) := by
  intro c
  simp only [c,johansenRawSampleMoments,johansenPrimitiveReadout,Matrix.transpose_mul,
    Matrix.transpose_transpose,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc]

set_option maxHeartbeats 1200000 in
/-- ECON Theorem 16.22. The simultaneous design moments of a projected innovation random walk
and a causal stationary design follow from its finite Beveridge-Nelson
identity. The covariance, Gram, and both score blocks use a shared path. -/
theorem johansen_projected_random_walk_stationary_moments {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m r d : ℕ} {e : VectorSeries Ω m}
    {F : Filtration ℤ mΩ} (hM : StationaryErgodicMDS P e F)
    (phi psi : (ℕ → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin r))
    (hm : Measurable phi) (hpsi : Measurable psi)
    (hPhi₂ : MemLp (fun ω => phi (fun k : ℕ => e (-(k:ℤ)) ω)) 2 P)
    (hPsi₂ : MemLp (fun ω => psi (fun k : ℕ => e (-(k:ℤ)) ω)) 2 P)
    (K : Matrix (Fin r) (Fin m) ℝ) (L : Matrix (Fin d) (Fin m) ℝ)
    (hBN : ∀ t : ℤ, ∀ᵐ ω ∂P,
      (phi (fun k : ℕ => e (t-k) ω)).ofLp =
        K *ᵥ (e t ω).ofLp + (psi (fun k : ℕ => e (t-k) ω)).ofLp -
          (psi (fun k : ℕ => e (t-1-k) ω)).ofLp) :
    let Sigma := seriesLagCovariance P e 0
    let S (t : ℤ) (ω : Ω) := phi (fun k : ℕ => e (t-k) ω)
    let C : Sq r := fun i j => ∫ ω, (S 0 ω).ofLp i * (S 0 ω).ofLp j ∂P
    let Y (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin r) ℝ := fun t i => (S (t.val:ℤ) ω).ofLp i
    let E (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin m) ℝ := fun t j => (e ((t.val:ℤ)+1) ω).ofLp j
    let X (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin m) ℝ := fun t j => (vectorPartialSum e t.val ω).ofLp j
    ∃ ν : Measure (UnitPath m), IsVectorBrownianPathLaw Sigma ν ∧
      ∃ J : UnitPath m → Sq m, Measurable J ∧
        TendstoInMeasure ν (fun n w => unitForwardSum n w w) atTop J ∧
        WeakConvergesOuter (fun _ => P) (fun n ω => johansenRawSampleMoments
          (E n ω) (Y n ω) (X n ω * Lᵀ))
          (ν.map (fun w => ((((C,L*unitPathCrossMoment w w*Lᵀ),(0,L*J w)),Sigma),
            L*((J w+Sigma)*Kᵀ)))) := by
  intro Sigma S C Y E X
  obtain ⟨ν,hLaw,J,hJ,hForward,hI⟩ := johansen_mixed_left_grid_gram_joint hM psi hpsi hPsi₂ K
  let _ : IsProbabilityMeasure ν := hLaw.probability
  let I (w : UnitPath m) : IntegratedMoments m r :=
    (((unitPathCrossMoment w w,Sigma),J w),(J w+Sigma)*Kᵀ)
  have hIq : AEMeasurable (fun w : UnitPath m => unitPathCrossMoment w w) ν :=
    (aestronglyMeasurable_of_tendsto_ae _
      (fun n => (show Continuous (vectorVARLeftGridGram (m:=m) n) from by
        apply continuous_matrix
        intro i j
        apply continuous_const.mul
        exact continuous_finsetSum _ fun t _ =>
          (lp.evalCLM ℝ (fun _ : UnitTime × Fin m => ℝ) ∞ (unitTimeGrid n t.castSucc,i)).continuous.mul
          (lp.evalCLM ℝ (fun _ : UnitTime × Fin m => ℝ) ∞ (unitTimeGrid n t.castSucc,j)).continuous
      ).measurable.aestronglyMeasurable)
      (hLaw.continuous_paths.mono fun w hw =>
        vectorVAR_left_grid_gram_tendsto tendsto_id tendsto_const_nhds hw)).aemeasurable
  have hIs : AEMeasurable I ν := ((hIq.prodMk aemeasurable_const).prodMk hJ.aemeasurable).prodMk
    ((continuous_id.matrix_mul (continuous_const (y:=Kᵀ))).measurable.comp_aemeasurable
      (hJ.aemeasurable.add aemeasurable_const))
  let _ : IsProbabilityMeasure (ν.map I) := (Measure.isProbabilityMeasure_map_iff hIs).mpr inferInstance
  let Q (n : ℕ) (ω : Ω) : IntegratedMoments m r :=
    let w := normalizedPartialSumPath e n ω
    (((vectorVARLeftGridGram n w,cointegratingContemporaryProduct e n ω),unitForwardSum n w w),
      (n:ℝ)⁻¹ • ∑ t : Fin n, Matrix.vecMulVec (vectorPartialSum e t.val ω).ofLp
        (K *ᵥ (e (t.val:ℤ) ω).ofLp + (psi (fun k : ℕ => e ((t.val:ℤ)-k) ω)).ofLp -
          (psi (fun k : ℕ => e ((t.val:ℤ)-1-k) ω)).ofLp))
  let T (n : ℕ) (ω : Ω) : StationaryMoments m r :=
    ((n:ℝ)⁻¹ • ((Y n ω)ᵀ*(Y n ω)),(n:ℝ)⁻¹ • ((Y n ω)ᵀ*(E n ω)))
  let addMoment (z : IntegratedMoments m r) : IntegratedMoments m r × StationaryMoments m r :=
    (z,(C,0))
  have hAdd : Measurable addMoment := measurable_id.prodMk measurable_const
  have hT : TendstoInMeasure P T atTop (fun _ => (C,0)) :=
    johansen_causal_stationary_sample_moments hM phi hm hPhi₂
  have hQT := forward_append_inMeasure (show WeakConvergesOuter (fun _ => P) Q (ν.map I) from hI) hT
  let R := johansenPrimitiveReadout (r:=r) L
  have hR : Continuous R := continuous_johansenPrimitiveReadout L
  have hReadout := hQT.continuous_comp hR
  change WeakConvergesOuter (fun _ => P) (fun n ω => R (Q n ω,T n ω))
    (((ν.map I).map addMoment).map R) at hReadout
  rw [AEMeasurable.map_map_of_aemeasurable hAdd.aemeasurable hIs,
    AEMeasurable.map_map_of_aemeasurable hR.measurable.aemeasurable (hAdd.comp_aemeasurable hIs)] at hReadout
  have hSample : ∀ n, (fun ω => R (Q n ω,T n ω)) =ᵐ[P]
      (fun ω => johansenRawSampleMoments (E n ω) (Y n ω) (X n ω*Lᵀ)) := by
    intro n
    filter_upwards [ae_all_iff.mpr hBN] with ω hω
    let c := (n:ℝ)⁻¹
    let k := (Real.sqrt (n:ℝ))⁻¹
    have hk : k*k = c := by
      dsimp only [c,k]
      rw [← pow_two,inv_pow,Real.sq_sqrt (Nat.cast_nonneg n)]
    rw [johansen_raw_sample_integrated_recoding]
    congr 2
    change Q n ω = (((c^2 • ((X n ω)ᵀ*(X n ω)), c • ((E n ω)ᵀ*(E n ω))),
      c • ((X n ω)ᵀ*(E n ω))), c • ((X n ω)ᵀ*(Y n ω)))
    apply Prod.ext
    · apply Prod.ext
      · apply Prod.ext
        · ext i j
          simp only [Q,vectorVARLeftGridGram,normalizedPartialSumPath,seriesStepPath,
            seriesGridIndex_unitTimeGrid,Fin.val_castSucc,WithLp.ofLp_smul,Pi.smul_apply,
            smul_eq_mul,Matrix.smul_apply,X]
          change c * ∑ t : Fin n, (k*(vectorPartialSum e t.val ω).ofLp i) *
            (k*(vectorPartialSum e t.val ω).ofLp j) =
            c^2 * ∑ t : Fin n, (vectorPartialSum e t.val ω).ofLp i*(vectorPartialSum e t.val ω).ofLp j
          let a (t : Fin n) := (vectorPartialSum e t.val ω).ofLp i
          let b (t : Fin n) := (vectorPartialSum e t.val ω).ofLp j
          change c * ∑ t : Fin n, (k*a t)*(k*b t) = c^2 * ∑ t : Fin n, a t*b t
          have hEntry : (∑ t : Fin n, (k*a t)*(k*b t)) = ∑ t : Fin n, c*(a t*b t) := by
            exact sum_congr rfl fun t _ => by rw [← hk]; ring
          rw [hEntry,← Finset.mul_sum,pow_two,mul_assoc]
        · rfl
      · have hs := unitForwardSum_sample (fun t ω => k • vectorPartialSum e t.toNat ω) e n ω
        have hpath : seriesStepPath n (fun j => k • vectorPartialSum e j ω) =
            normalizedPartialSumPath e n ω := by
          rfl
        simp only [Int.toNat_natCast] at hs
        rw [hpath] at hs
        change unitForwardSum n (normalizedPartialSumPath e n ω) (normalizedPartialSumPath e n ω) = _
        rw [hs]
        ext i j
        simp only [WithLp.ofLp_smul,Pi.smul_apply,smul_eq_mul,Matrix.smul_apply,X,E]
        let a (t : Fin n) := (vectorPartialSum e t.val ω).ofLp i
        let b (t : Fin n) := (e ((t.val:ℤ)+1) ω).ofLp j
        change k * (∑ t : Fin n, (k*a t)*b t) = c * ∑ t : Fin n, a t*b t
        have hEntry : (∑ t : Fin n, (k*a t)*b t) = ∑ t : Fin n, k*(a t*b t) := by
          exact sum_congr rfl fun t _ => mul_assoc _ _ _
        rw [hEntry,← Finset.mul_sum,← mul_assoc,hk]
    · ext i j
      simp only [Q,Matrix.smul_apply,Matrix.sum_apply,Matrix.vecMulVec_apply,smul_eq_mul]
      change c * (∑ t : Fin n, (vectorPartialSum e t.val ω).ofLp i *
        (K *ᵥ (e (t.val:ℤ) ω).ofLp + (psi (fun k : ℕ => e ((t.val:ℤ)-k) ω)).ofLp -
          (psi (fun k : ℕ => e ((t.val:ℤ)-1-k) ω)).ofLp) j) =
        c * (∑ t : Fin n, (vectorPartialSum e t.val ω).ofLp i * (S (t.val:ℤ) ω).ofLp j)
      congr 1
      exact sum_congr rfl fun t _ => by
        dsimp only [S]
        rw [hω (t.val:ℤ)]
  refine ⟨ν,hLaw,J,hJ,hForward,?_⟩
  intro test
  refine (hReadout test).congr' (Eventually.of_forall fun n => ?_)
  have he := (hSample n).mono fun ω hw => congrArg
    (fun x : JohansenRawMomentBlocks r d m => ENNReal.ofReal (test x + ‖test‖)) hw
  exact congrArg (fun c : ℝ≥0∞ => c.toReal - ‖test‖ * (P Set.univ).toReal)
    (outerExpectation_congr_ae he)

end Hansen_METRICS.Ch16
