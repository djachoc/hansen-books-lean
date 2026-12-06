import Hansen_METRICS.Ch16.VARInputAlgebra
import Hansen_METRICS.Ch16.VARMixedGram
import Hansen_METRICS.Ch16.VARJointForwardMesh
import Hansen_METRICS.Ch16.CointegratingVaryingReadout
import Hansen_METRICS.Ch16.ForwardProbabilityTransfer

noncomputable section

open Filter Function Set MeasureTheory ProbabilityTheory Matrix Hansen_METRICS.Ch14 Hansen_PSE.Common
open AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped Topology ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch16

private abbrev VARPathScore (m p : ℕ) := UnitPath m × EuclideanSpace ℝ (VectorVARShortIndex m p)
private abbrev VARForward (m p : ℕ) := VARPathScore m p × Matrix (Fin m) (Fin m) ℝ
private abbrev VARLagGram (m p : ℕ) := Matrix (Fin p × Fin m) (Fin p × Fin m) ℝ
private abbrev VARMixedGram (m p : ℕ) := Matrix (Fin m) (Fin p × Fin m) ℝ
private abbrev VARControls (m p : ℕ) := (VARLagGram m p × VARMixedGram m p) × EuclideanSpace ℝ (Fin m)
private abbrev VARStateSeed (m p : ℕ) := VARForward m p × EuclideanSpace ℝ (Fin m)
private abbrev VARMomentState (m p : ℕ) := VARStateSeed m p × VARControls m p

private theorem vectorVAR_controls_product {Ω A B : Type*} [MeasurableSpace Ω]
    [PseudoEMetricSpace A] [PseudoEMetricSpace B] {P : Measure Ω}
    {f : ℕ → Ω → A} {g : ℕ → Ω → B} {a : A} {b : B}
    (hf : TendstoInMeasure P f atTop (fun _ => a)) (hg : TendstoInMeasure P g atTop (fun _ => b)) :
    TendstoInMeasure P (fun n ω => (f n ω,g n ω)) atTop (fun _ => (a,b)) := by
  intro η hη
  have h := (hf η hη).add (hg η hη)
  simp only [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) (fun n => ?_)
  exact (measure_mono (show {ω | η ≤ edist (f n ω,g n ω) (a,b)} ⊆
      {ω | η ≤ edist (f n ω) a} ∪ {ω | η ≤ edist (g n ω) b} by
    intro ω hω
    simpa only [Set.mem_ofPred_eq,Set.mem_union,Prod.edist_eq,le_max_iff] using hω)).trans
      (measure_union_le _ _)

private theorem vectorVAR_path_gram_aemeasurable {m : ℕ} {ν : Measure (UnitPath m)}
    (h : ∀ᵐ q ∂ν, ∀ i, Continuous (fun t : UnitTime => q (t,i))) :
    AEMeasurable (fun p => unitPathCrossMoment p p) ν := by
  have hM (n : ℕ) : Continuous (vectorVARLeftGridGram (m := m) n) := by
    apply continuous_matrix
    intro i j
    change Continuous (fun p : UnitPath m => (n:ℝ)⁻¹ * ∑ t : Fin n,
      p (unitTimeGrid n t.castSucc,i)*p (unitTimeGrid n t.castSucc,j))
    apply continuous_const.mul
    exact continuous_finsetSum _ fun t _ =>
      ((lp.evalCLM ℝ (fun _ : UnitTime × Fin m => ℝ) ∞ (unitTimeGrid n t.castSucc,i)).continuous).mul
        ((lp.evalCLM ℝ (fun _ : UnitTime × Fin m => ℝ) ∞ (unitTimeGrid n t.castSucc,j)).continuous)
  let _ : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin m) (Fin m) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin m → Fin m → ℝ))
  exact (aestronglyMeasurable_of_tendsto_ae _
    (fun n => (hM n).measurable.aestronglyMeasurable) (h.mono fun p hp =>
      vectorVAR_left_grid_gram_tendsto (k := id) tendsto_id tendsto_const_nhds hp)).aemeasurable

private def vectorVARLimitNormal {m p : ℕ} (A S : Matrix (Fin m) (Fin m) ℝ) (Q : VARLagGram m p)
    (z : VARForward m p) : VectorVARNormalInput m p :=
  (vectorVARJoinGram (A * unitPathCrossMoment z.1.1 z.1.1 * Aᵀ) 0 Q,
    vectorVARJoinScore (A * z.2 * Sᵀ) z.1.2)

private def vectorVARTerminalPath {m : ℕ} (w : UnitPath m) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i => brownianTerminal i w)

private theorem continuous_vectorVARTerminalPath {m : ℕ} :
    Continuous (vectorVARTerminalPath (m := m)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    (lp.evalCLM ℝ (fun _ : UnitTime × Fin m => ℝ) ∞ (brownianEnd,i)).continuous)

private def vectorVARStateLimit {m p : ℕ} (A S : Matrix (Fin m) (Fin m) ℝ) (Q : VARLagGram m p)
    (z : VARMomentState m p) : VectorVARNormalInput m p :=
  (vectorVARJoinGram (unitPathCrossMoment z.1.1.1.1 z.1.1.1.1) 0 Q,
    vectorVARJoinScore (A * z.1.1.2 * Sᵀ) z.1.1.1.2)

private def vectorVARGridNormal {m p : ℕ} (A S : Matrix (Fin m) (Fin m) ℝ)
    (D : Fin p → Matrix (Fin m) (Fin m) ℝ) (n : ℕ) (z : VARMomentState m p) :
    VectorVARNormalInput m p :=
  let w := z.1.1.1.1
  let r := z.1.1.1.2
  let j := z.1.1.2
  let terminal := z.1.2
  let c := z.2.2
  (vectorVARJoinGram (vectorVARLeftGridGram n w) z.2.1.2 z.2.1.1,
    vectorVARJoinScore
      (A*j*Sᵀ + Matrix.vecMulVec c.ofLp (S *ᵥ terminal.ofLp) -
        (Real.sqrt n)⁻¹ • vectorVARLagCorrectionScore D r) r)
private theorem continuous_vectorVAR_joinGram {m p : ℕ} :
    Continuous (fun z : Matrix (Fin m) (Fin m) ℝ × VARMixedGram m p × VARLagGram m p =>
      (vectorVARJoinGram z.1 z.2.1 z.2.2 :
        (Fin (p+1) × Fin m) → (Fin (p+1) × Fin m) → ℝ)) := by
  refine continuous_pi fun ⟨i,a⟩ => continuous_pi fun ⟨j,b⟩ => ?_
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [vectorVARJoinGram,Fin.cases_zero,Fin.cases_succ]
  · exact (continuous_apply b).comp ((continuous_apply a).comp continuous_fst)
  · exact (continuous_apply (_,b)).comp ((continuous_apply a).comp continuous_snd.fst)
  · exact (continuous_apply (_,a)).comp ((continuous_apply b).comp continuous_snd.fst)
  · exact (continuous_apply (_,b)).comp ((continuous_apply (_,a)).comp continuous_snd.snd)

private theorem continuous_vectorVAR_joinScore {m p : ℕ} :
    Continuous (fun z : Matrix (Fin m) (Fin m) ℝ × EuclideanSpace ℝ (VectorVARShortIndex m p) =>
      (vectorVARJoinScore z.1 z.2 : (Fin (p+1) × Fin m) → Fin m → ℝ)) := by
  refine continuous_pi fun ⟨i,a⟩ => continuous_pi fun j => ?_
  cases i using Fin.cases
  · exact (continuous_apply j).comp ((continuous_apply a).comp continuous_fst)
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (j,(_,a))).continuous.comp continuous_snd

private theorem vectorVAR_limit_normal_aemeasurable {m p : ℕ} (A S : Matrix (Fin m) (Fin m) ℝ)
    (Q : VARLagGram m p) {ν : Measure (VARMomentState m p)}
    (hν : ∀ᵐ z ∂ν, ∀ i, Continuous (fun t : UnitTime => z.1.1.1.1 (t,i))) :
    AEMeasurable (vectorVARStateLimit A S Q) ν := by
  let f : VARMomentState m p → UnitPath m := fun z => z.1.1.1.1
  have hf : Measurable f := measurable_fst.fst.fst.fst
  have hC : ∀ᵐ z ∂ν.map f, ∀ i, Continuous (fun t : UnitTime => z (t,i)) :=
    (ae_map_iff hf.aemeasurable (isClosed_continuousUnitPaths m).measurableSet).2 hν
  have h := (vectorVAR_path_gram_aemeasurable hC).comp_aemeasurable hf.aemeasurable
  have hP : AEMeasurable (fun z : VARMomentState m p =>
      (unitPathCrossMoment (f z) (f z),(0 : VARMixedGram m p),Q)) ν :=
    h.prodMk (aemeasurable_const.prodMk aemeasurable_const)
  have hG := (continuous_vectorVAR_joinGram (m := m) (p := p)).measurable.comp_aemeasurable hP
  have hL : Continuous (fun z : VARMomentState m p => A*z.1.1.2*Sᵀ) :=
    (continuous_const.matrix_mul continuous_fst.fst.snd).matrix_mul continuous_const
  have hS := continuous_vectorVAR_joinScore.measurable.comp (hL.prodMk continuous_fst.fst.fst.snd).measurable
  exact hG.prodMk hS.aemeasurable

private theorem vectorVAR_grid_normal_tendsto {m p : ℕ}
    (A S : Matrix (Fin m) (Fin m) ℝ) (D : Fin p → Matrix (Fin m) (Fin m) ℝ)
    (Q : VARLagGram m p) (z : VARMomentState m p)
    (hp : ∀ i, Continuous (fun t : UnitTime => z.1.1.1.1 (t,i)))
    (hCtrl : z.2 = ((Q,0),0))
    (k : ℕ → ℕ) (q : ℕ → VARMomentState m p)
    (hk : Tendsto k atTop atTop) (hq : Tendsto q atTop (𝓝 z)) :
    Tendsto (fun n => vectorVARGridNormal A S D (k n) (q n)) atTop (𝓝 (vectorVARStateLimit A S Q z)) := by
  have hX : Tendsto (fun n => (q n).1.1.1.1) atTop (𝓝 z.1.1.1.1) :=
    continuous_fst.fst.fst.fst.continuousAt.tendsto.comp hq
  have hGram := vectorVAR_left_grid_gram_tendsto hk hX hp
  have hQ : Tendsto (fun n => (q n).2.1.1) atTop (𝓝 Q) := by
    have h := continuous_snd.fst.fst.continuousAt.tendsto.comp hq
    change Tendsto _ _ (𝓝 z.2.1.1) at h
    simpa only [hCtrl,Function.comp_def] using h
  have hMix : Tendsto (fun n => (q n).2.1.2) atTop (𝓝 (0 : VARMixedGram m p)) := by
    have h := continuous_snd.fst.snd.continuousAt.tendsto.comp hq
    change Tendsto _ _ (𝓝 z.2.1.2) at h
    simpa only [hCtrl,Function.comp_def] using h
  have hJ : Tendsto (fun n => (q n).1.1.2) atTop (𝓝 z.1.1.2) :=
    continuous_fst.fst.snd.continuousAt.tendsto.comp hq
  have hR : Tendsto (fun n => (q n).1.1.1.2) atTop (𝓝 z.1.1.1.2) :=
    continuous_fst.fst.fst.snd.continuousAt.tendsto.comp hq
  have hc : Tendsto (fun n => (q n).2.2) atTop (𝓝 (0 : EuclideanSpace ℝ (Fin m))) := by
    have h := continuous_snd.snd.continuousAt.tendsto.comp hq
    change Tendsto _ _ (𝓝 z.2.2) at h
    simpa only [hCtrl,Function.comp_def] using h
  have hW : Tendsto (fun n => (q n).1.2) atTop (𝓝 z.1.2) :=
    continuous_fst.snd.continuousAt.tendsto.comp hq
  have hT : Tendsto (fun n => (Real.sqrt (k n))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hk))
  have hL₁ : Tendsto (fun n => A*(q n).1.1.2*Sᵀ) atTop (𝓝 (A*z.1.1.2*Sᵀ)) :=
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).continuousAt.tendsto.comp hJ
  have hL₂ : Tendsto (fun n => Matrix.vecMulVec (q n).2.2.ofLp (S *ᵥ (q n).1.2.ofLp))
      atTop (𝓝 (0 : Matrix (Fin m) (Fin m) ℝ)) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    have hE : Continuous (fun u : EuclideanSpace ℝ (Fin m) => (S *ᵥ u.ofLp) j) := by
      simp only [Matrix.mulVec,dotProduct]
      exact continuous_finsetSum _ fun l _ => continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) l).continuous
    have hC := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.tendsto.comp hc
    change Tendsto (fun n => (q n).2.2.ofLp i) atTop (𝓝 ((0 : EuclideanSpace ℝ (Fin m)).ofLp i)) at hC
    simpa only [Matrix.vecMulVec_apply,WithLp.ofLp_zero,Pi.zero_apply,zero_mul,Matrix.zero_apply,Function.comp_def] using
      hC.mul (hE.continuousAt.tendsto.comp hW)
  have hL₃ : Tendsto (fun n => (Real.sqrt (k n))⁻¹ • vectorVARLagCorrectionScore D (q n).1.1.1.2)
      atTop (𝓝 (0 : Matrix (Fin m) (Fin m) ℝ)) := by
    simpa only [zero_smul,Function.comp_def] using hT.smul ((continuous_vectorVARLagCorrectionScore D).continuousAt.tendsto.comp hR)
  have hS := (hL₁.add hL₂).sub hL₃
  simp only [add_zero,sub_zero] at hS
  rw [nhds_prod_eq]
  apply tendsto_prod_iff'.mpr
  constructor
  · exact (continuous_vectorVAR_joinGram.continuousAt.tendsto.comp
      (hGram.prodMk_nhds (hMix.prodMk_nhds hQ)))
  · exact continuous_vectorVAR_joinScore.continuousAt.tendsto.comp (hS.prodMk_nhds hR)
private theorem vectorVAR_lagScore_psd {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m p : ℕ} {Y e : VectorSeries Ω m}
    {D : Fin p → Matrix (Fin m) (Fin m) ℝ} {F : Filtration ℤ mΩ}
    (hM : StationaryErgodicMDS P e F) (hY : ∀ t, Measurable (Y t))
    (hFourth : MemLp (e 0) 4 P) (hAR : stableVectorDifferenceAR P Y e D)
    (hBound : ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ t : ℤ,
      eLpNorm (fun ω => Y t ω - Y (t-1) ω) 2 P ≤ C) :
    (vectorVARLagScoreCovariance P p Y e).PosSemidef := by
  obtain ⟨W,hW,he⟩ := vectorVAR_joint_score_version hM hY hAR hBound hFourth
  let η := Fintype.equivFin (VectorVARScoreIndex m p)
  let f (i : VectorVARShortIndex m p) := η (Sum.inr i)
  have h := (stationaryMDS_lagZero_posSemidef hW).submatrix f
  have hf (ω : Ω) (i : VectorVARShortIndex m p) :
      (vectorVARInnovationScore p Y e 0 ω).ofLp (f i) =
        vectorDifferenceLag Y 0 ω i.2 * (e 0 ω).ofLp i.1 := by
    change Sum.elim (e 0 ω).ofLp (fun j => vectorDifferenceLag Y 0 ω j.2 * (e 0 ω).ofLp j.1)
      (η.symm (η (Sum.inr i))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  convert h using 1
  ext i j
  apply integral_congr_ae
  filter_upwards [he 0] with ω hw
  change _ = (W 0 ω).ofLp (f i) * (W (-0) ω).ofLp (f j)
  rw [neg_zero,hw,hf,hf]

private theorem vectorVAR_solve_level_transform {m : ℕ} {S D G J : Matrix (Fin m) (Fin m) ℝ}
    (hS : IsUnit S) (hD : IsUnit D) (hG : IsUnit G) (hGh : Gᵀ = G) :
    let A := D⁻¹*S
    (((A*G*Aᵀ)⁻¹)*(A*J*Sᵀ))ᵀ = S*Jᵀ*G⁻¹*S⁻¹*D := by
  intro A
  have hSd := (Matrix.isUnit_iff_isUnit_det _).mp hS
  have hDd := (Matrix.isUnit_iff_isUnit_det _).mp hD
  have hGd := (Matrix.isUnit_iff_isUnit_det _).mp hG
  have hU : IsUnit A := (Matrix.isUnit_nonsing_inv_iff.mpr hD).mul hS
  have hAd := (Matrix.isUnit_iff_isUnit_det _).mp hU
  have hAt : IsUnit Aᵀ := by rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_transpose]; exact hAd
  have hAtd := (Matrix.isUnit_iff_isUnit_det _).mp hAt
  have hInvA : A⁻¹ = S⁻¹*D := by
    apply Matrix.inv_eq_left_inv
    calc
      _ = S⁻¹*((D*D⁻¹)*S) := by simp only [A,Matrix.mul_assoc]
      _ = _ := by rw [Matrix.mul_nonsing_inv _ hDd,Matrix.one_mul,Matrix.nonsing_inv_mul _ hSd]
  have hInvG : (A*G*Aᵀ)⁻¹ = Aᵀ⁻¹ * G⁻¹ * A⁻¹ := by
    apply Matrix.inv_eq_left_inv
    calc
      _ = Aᵀ⁻¹ * (G⁻¹ * ((A⁻¹*A)*G)) * Aᵀ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [Matrix.nonsing_inv_mul _ hAd,Matrix.one_mul,Matrix.nonsing_inv_mul _ hGd,
        Matrix.mul_one,Matrix.nonsing_inv_mul _ hAtd]
  rw [hInvG]
  have hReg : Aᵀ⁻¹*G⁻¹*A⁻¹*(A*J*Sᵀ) = Aᵀ⁻¹*G⁻¹*J*Sᵀ := by
    calc
      _ = Aᵀ⁻¹ * G⁻¹ * ((A⁻¹*A)*J) * Sᵀ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [Matrix.nonsing_inv_mul _ hAd,Matrix.one_mul]
  rw [hReg]
  simp only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_nonsing_inv,hInvA]
  simp only [hGh,Matrix.mul_assoc]



/-- ECON Theorem 16.16. The level block has an n-rate Brownian limit and
the stationary autoregression block has a joint Gaussian square-root rate. -/
theorem theorem_16_16 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m p : ℕ} (Y e : VectorSeries Ω m)
    (D : Fin p → Matrix (Fin m) (Fin m) ℝ)
    (F : Filtration ℤ ‹MeasurableSpace Ω›)
    (hM : StationaryErgodicMDS P e F) (hY : ∀ t, Measurable (Y t))
    (hFourth : MemLp (e 0) 4 P) (hAR : stableVectorDifferenceAR P Y e D)
    (hBound : ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ t : ℤ,
      eLpNorm (fun ω => Y t ω - Y (t-1) ω) 2 P ≤ C)
    (hS : (seriesLagCovariance P e 0).PosDef) :
    let S := CFC.sqrt (seriesLagCovariance P e 0)
    let D1 : Matrix (Fin m) (Fin m) ℝ := 1 - ∑ j, D j
    let V := vectorShortRunCovariance P p Y e
    ∃ ν : Measure (UnitPath m × EuclideanSpace ℝ (Fin m × (Fin p × Fin m))),
      IsVectorBrownianPathLaw 1 (ν.map Prod.fst) ∧ ν.map Prod.snd = multivariateGaussian 0 V ∧
      ∃ J : UnitPath m → Matrix (Fin m) (Fin m) ℝ,
        AEMeasurable J (ν.map Prod.fst) ∧
        TendstoInMeasure (ν.map Prod.fst) (fun n w => unitForwardSum n w w) atTop J ∧
        WeakConvergesOuter (fun _ => P) (fun (n : ℕ) ω =>
          let b := vectorUnitRootFit n p (fun t => Y t ω)
          ((n : ℝ) • (fun i j => b (0,j) i : Matrix (Fin m) (Fin m) ℝ),
          WithLp.toLp 2 (fun ij : Fin m × (Fin p × Fin m) =>
            Real.sqrt n * (b (ij.2.1.succ,ij.2.2) ij.1 - D ij.2.1 ij.1 ij.2.2))))
          (ν.map (fun z =>
            (S * (J z.1)ᵀ * (unitPathCrossMoment z.1 z.1)⁻¹ * S⁻¹ * D1,z.2))) := by
  intro S D1 V
  let A := D1⁻¹*S
  let Q := vectorVARLagGram P p Y
  let u := vectorVARStandardInnovation P p e
  have hU : StationaryErgodicMDS P u (adfShiftedFiltration F (p:ℤ)) :=
    vectorVAR_mds_linear_map (adf_stationaryMDS_shift hM (p:ℤ)) S⁻¹
  have hStat : ErgodicProcess P (fun t ω => (u t ω).ofLp) := hU.ergodic
  let C := ∫ ω, ‖u 0 ω‖^2 ∂P
  have hC : 0 ≤ C := integral_nonneg fun _ => sq_nonneg _
  have hBnd (t : ℤ) : (∫ ω, ‖u t ω‖^2 ∂P) ≤ C := by
    have h := ((strictlyStationary_identDistrib (fun s => (PiLp.continuous_ofLp 2 _).measurable.comp
      (hU.measurable s)) hStat.toMeasurePreserving t).comp
      ((PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).measurable.norm.pow_const (2:ℕ))).integral_eq
    exact le_of_eq (by simpa only [Function.comp_def,WithLp.toLp_ofLp] using h)
  obtain ⟨ν,hν,hB,hN,hF⟩ := vectorVAR_joint_innovation_limit hM hY hFourth hAR hBound hS
  let _ : IsProbabilityMeasure ν := hν
  obtain ⟨J,hJ,hJL,hJoint⟩ := vectorVAR_mds_joint_forward_limit hU hB hF hC hBnd
  let φ (z : VARPathScore m p) : VARForward m p := (z,J z.1)
  have hφ : Measurable φ := measurable_id.prodMk (hJ.comp measurable_fst)
  let _ : IsProbabilityMeasure (ν.map φ) := (Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).mpr inferInstance
  let X := normalizedLevelPath (fun t => Y (t+(p:ℤ)))
  let Z (n : ℕ) (ω : Ω) : VARForward m p :=
    let w := normalizedPartialSumPath u n ω
    ((w,vectorVARLagScore p Y e n ω),unitForwardSum n w w)
  let ψ (z : VARForward m p) : VARStateSeed m p :=
    (((brownianSpatialMap A z.1.1,z.1.2),z.2),vectorVARTerminalPath z.1.1)
  have hψ : Continuous ψ := ((((brownianSpatialMap A).continuous.comp continuous_fst.fst).prodMk
    continuous_fst.snd).prodMk continuous_snd).prodMk (continuous_vectorVARTerminalPath.comp continuous_fst.fst)
  let XZ (n : ℕ) (ω : Ω) : VARStateSeed m p :=
    ((((X n ω),(Z n ω).1.2),(Z n ω).2),vectorVARTerminalPath (Z n ω).1.1)
  have hPath : WeakConvergesOuter (fun _ => P) XZ (ν.map (ψ ∘ φ)) := by
    have h := hJoint.continuous_comp hψ
    rw [Measure.map_map hψ.measurable hφ] at h
    apply h.slutsky_of_tendstoInOuterProbability_dist
    intro ε hε
    have hEq (n : ℕ) (ω : Ω) :
        brownianSpatialMap D1⁻¹ (normalizedPartialSumPath (fun t => e (t+(p:ℤ))) n ω) =
          brownianSpatialMap A (normalizedPartialSumPath u n ω) := by
      rw [vectorVAR_raw_innovation_path p n ω hS,vectorVAR_spatial_comp]
    have hClose := vectorVAR_level_paths_close hM hY hFourth hAR hBound (p:ℤ) ε hε
    change Tendsto (fun n => P.real {ω | ε ≤ dist
      (brownianSpatialMap D1⁻¹ (normalizedPartialSumPath (fun t => e (t+(p:ℤ))) n ω))
      (X n ω)}) atTop (𝓝 0) at hClose
    simp only [hEq] at hClose
    simpa only [Z,XZ,ψ,Function.comp_apply,Prod.dist_eq,dist_self,max_eq_left dist_nonneg] using hClose
  let K (n : ℕ) (ω : Ω) := (Real.sqrt n)⁻¹ • vectorVARInitialLevel Y D ω
  have hK : TendstoInMeasure P K atTop (fun _ => 0) := by
    have hk : Measurable (vectorVARInitialLevel Y D) := by
      change Measurable (fun ω => Y (p:ℤ) ω + Matrix.toEuclideanCLM (𝕜 := ℝ) D1⁻¹
        (vectorVARLevelCorrection Y D (p:ℤ) ω))
      simp_rw [vectorVAR_level_correction_eq_lag]
      exact (hY _).add (((Matrix.toEuclideanCLM (𝕜 := ℝ) D1⁻¹).continuous.measurable.comp
        (vectorVARCorrectionCLM D).continuous.measurable).comp
        (measurable_vectorVARLag hY p ((p:ℤ)+1)))
    apply tendstoInMeasure_of_tendsto_ae (fun n => (hk.const_smul ((Real.sqrt n)⁻¹)).aestronglyMeasurable)
    refine Eventually.of_forall fun ω => ?_
    have hN : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    change Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹ • (vectorVARInitialLevel Y D ω)) atTop (𝓝 0)
    simpa only [zero_smul] using hN.smul (tendsto_const_nhds (x := vectorVARInitialLevel Y D ω))
  let G (n : ℕ) (ω : Ω) : VARControls m p :=
    ((vectorVARSampleLagGram p n Y ω,vectorVARSampleMixedGram p n Y ω),K n ω)
  let controlsLimit : VARControls m p := ((Q,0),0)
  have hGL : TendstoInMeasure P G atTop (fun _ => controlsLimit) := vectorVAR_controls_product
    (vectorVAR_controls_product (vectorVAR_sample_lag_gram_tendsto hM hY hAR hBound hFourth)
      (vectorVAR_mixed_gram_tendsto hM hY hFourth hAR hBound)) hK
  let ξ (z : VARPathScore m p) : VARMomentState m p := (ψ (φ z),controlsLimit)
  have hξ : Measurable ξ := (hψ.measurable.comp hφ).prodMk measurable_const
  let _ : IsProbabilityMeasure (ν.map (ψ ∘ φ)) :=
    (Measure.isProbabilityMeasure_map_iff (hψ.measurable.comp hφ).aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure (ν.map ξ) := (Measure.isProbabilityMeasure_map_iff hξ.aemeasurable).mpr inferInstance
  have hAppend : Measurable (fun z : VARStateSeed m p => (z,controlsLimit)) :=
    measurable_id.prodMk measurable_const
  have hAll : WeakConvergesOuter (fun _ => P) (fun n ω => (XZ n ω,G n ω)) (ν.map ξ) := by
    have h := forward_append_inMeasure hPath hGL
    rw [Measure.map_map hAppend (hψ.measurable.comp hφ)] at h
    exact h
  have hBC : ∀ᵐ z ∂ν, ∀ i, Continuous (fun t : UnitTime => z.1 (t,i)) :=
    ae_of_ae_map measurable_fst.aemeasurable hB.continuous_paths
  have hTyp : ∀ᵐ z ∂ν.map ξ, z.2 = controlsLimit ∧
      ∀ i, Continuous (fun t : UnitTime => z.1.1.1.1 (t,i)) := by
    have hm : MeasurableSet {z : VARMomentState m p | z.2 = controlsLimit ∧
        ∀ i, Continuous (fun t : UnitTime => z.1.1.1.1 (t,i))} :=
      (measurableSet_eq_fun measurable_snd measurable_const).inter
        ((isClosed_continuousUnitPaths m).measurableSet.preimage measurable_fst.fst.fst.fst)
    apply (ae_map_iff hξ.aemeasurable hm).2
    filter_upwards [hBC] with z hz
    refine ⟨rfl,fun i => ?_⟩
    change Continuous (fun t : UnitTime => ∑ j : Fin m, A i j * z.1 (t,j))
    exact continuous_finsetSum _ fun j _ => continuous_const.mul (hz j)
  have hΨ : AEMeasurable (vectorVARStateLimit A S Q) (ν.map ξ) :=
    vectorVAR_limit_normal_aemeasurable A S Q (hTyp.mono fun _ hz => hz.2)
  have hBlocks := outer_weakConverges_varying_readout hAll hΨ
    (G := vectorVARGridNormal A S D) (measurable_vectorVARNormalInputs hY hM.measurable p) (by
      filter_upwards [eventually_gt_atTop 0] with n hn
      filter_upwards [vectorVAR_level_sample_score_eq hAR hS] with ω hw
      rw [vectorVAR_normalInputs_eq_blocks,hw n hn]
      rfl) (by
      filter_upwards [hTyp] with z hz k q hk hq
      exact vectorVAR_grid_normal_tendsto A S D Q z hz.2 hz.1 k q hk hq)
  rw [AEMeasurable.map_map_of_aemeasurable hΨ hξ.aemeasurable] at hBlocks
  let g (z : VARPathScore m p) := vectorVARLimitNormal A S Q (φ z)
  have hEq : vectorVARStateLimit A S Q ∘ ξ =ᵐ[ν] g := by
    filter_upwards [hBC] with z hz
    change (vectorVARJoinGram (unitPathCrossMoment (brownianSpatialMap A z.1)
      (brownianSpatialMap A z.1)) 0 Q, _) = (vectorVARJoinGram (A * unitPathCrossMoment z.1 z.1 * Aᵀ) 0 Q, _)
    rw [vectorVAR_path_gram_spatial A hz]
  rw [Measure.map_congr hEq] at hBlocks
  have hg : AEMeasurable g ν := (hΨ.comp_aemeasurable hξ.aemeasurable).congr hEq
  let _ : IsProbabilityMeasure (ν.map g) := (Measure.isProbabilityMeasure_map_iff hg).mpr inferInstance
  have hGu : IsUnit D1 := vectorVAR_longRun_isUnit hAR
  have hSQ := vectorVAR_covariance_whiten hS
  have hAU : IsUnit A := (Matrix.isUnit_nonsing_inv_iff.mpr hGu).mul hSQ.1
  have hQ : Q.PosDef := vectorVAR_lag_gram_posDef hM hAR hBound hFourth hS
  have hPd : ∀ᵐ z ∂ν, (unitPathCrossMoment z.1 z.1).PosDef :=
    ae_of_ae_map measurable_fst.aemeasurable (vectorVAR_brownian_gram_posDef_ae hB)
  have hRank : ∀ᵐ y ∂ν.map g, (show Matrix (Fin (p+1) × Fin m) (Fin (p+1) × Fin m) ℝ from y.1).det ≠ 0 := by
    have hDet : Continuous (fun y : VectorVARNormalInput m p =>
        (show Matrix (Fin (p+1) × Fin m) (Fin (p+1) × Fin m) ℝ from y.1).det) :=
      continuous_fst.matrix_det
    apply (ae_map_iff hg ((isClosed_eq hDet continuous_const).isOpen_compl.measurableSet)).mpr
    filter_upwards [hPd] with z hz
    have hA' : IsUnit Aᵀ := by rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_transpose]; exact
      (Matrix.isUnit_iff_isUnit_det _).mp hAU
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (vectorVAR_blockDiag_isUnit
      ((hAU.mul hz.isUnit).mul hA') hQ.isUnit))
  have hOLS := vectorVAR_limit_from_normalInputs hAR hBlocks
    (measurable_vectorVARNormalInputs hY hM.measurable p) hRank
  let R := vectorVARLagEstimate Q
  have hRM : Measurable R := (Matrix.toEuclideanLin (vectorVARStackedGram (m := m) Q)⁻¹).toContinuousLinearMap.continuous.measurable
  let ϑ (z : VARPathScore m p) := (z.1,R z.2)
  have hϑ : Measurable ϑ := measurable_fst.prodMk (hRM.comp measurable_snd)
  let ν' := ν.map ϑ
  have hMarg : ν'.map Prod.fst = ν.map Prod.fst := by
    rw [Measure.map_map measurable_fst hϑ]
    rfl
  have hGauss : ν'.map Prod.snd = multivariateGaussian 0 V := by
    rw [Measure.map_map measurable_snd hϑ]
    change ν.map (R ∘ Prod.snd) = _
    rw [← Measure.map_map hRM measurable_snd,hN]
    exact vectorVAR_lag_estimate_gaussian hQ (vectorVAR_lagScore_psd hM hY hFourth hAR hBound)
  refine ⟨ν',hMarg ▸ hB,hGauss,J,hMarg ▸ hJ.aemeasurable,hMarg ▸ hJL,?_⟩
  let read (z : VARPathScore m p) :=
    (S*(J z.1)ᵀ*(unitPathCrossMoment z.1 z.1)⁻¹*S⁻¹*D1,z.2)
  have hReadEq : vectorVARReadNormalInputs ∘ g =ᵐ[ν] read ∘ ϑ := by
    filter_upwards [hPd] with z hz
    have hA' : IsUnit Aᵀ := by
      rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_transpose]
      exact (Matrix.isUnit_iff_isUnit_det _).mp hAU
    have he := vectorVAR_solve_blockDiag ((hAU.mul hz.isUnit).mul hA') hQ.isUnit
      (A * J z.1 * Sᵀ) z.2
    change vectorVARReadNormalInputs (g z) = read (ϑ z)
    change vectorVARReadNormalInputs (vectorVARJoinGram (A * unitPathCrossMoment z.1 z.1 * Aᵀ) 0 Q,
      vectorVARJoinScore (A * J z.1 * Sᵀ) z.2) = read (ϑ z)
    rw [he]
    apply Prod.ext
    swap
    · rfl
    have hh : (unitPathCrossMoment z.1 z.1)ᵀ = unitPathCrossMoment z.1 z.1 := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact hz.isHermitian
    exact vectorVAR_solve_level_transform hSQ.1 hGu hz.isUnit hh
  have hReadM : Measurable (vectorVARReadNormalInputs (m := m) (p := p)) := by
    exact vectorVARReadNormalInputs_measurable
  have hReadAe : AEMeasurable read ν' := by
    -- The measurable ingredients of the Brownian readout are available under the marginal law.
    have hCont : ∀ᵐ q ∂ν'.map Prod.fst, ∀ i, Continuous (fun t : UnitTime => q (t,i)) :=
      hMarg ▸ hB.continuous_paths
    have hG := vectorVAR_path_gram_aemeasurable hCont
    have hG' := hG.comp_aemeasurable (measurable_fst : Measurable (Prod.fst : VARPathScore m p → UnitPath m)).aemeasurable
    have hJ' : AEMeasurable (J ∘ Prod.fst) ν' := (hJ.comp measurable_fst).aemeasurable
    have hInv := (Hansen_METRICS.Ch14.measurable_matrix_total_inverse (k := m)).comp_aemeasurable hG'
    have hm : Continuous (fun z : Matrix (Fin m) (Fin m) ℝ × Matrix (Fin m) (Fin m) ℝ =>
        S*z.1ᵀ*z.2*S⁻¹*D1) :=
      ((((continuous_const.matrix_mul continuous_fst.matrix_transpose).matrix_mul continuous_snd).matrix_mul
        continuous_const).matrix_mul continuous_const)
    exact (hm.measurable.comp_aemeasurable (hJ'.prodMk hInv)).prodMk measurable_snd.aemeasurable
  rw [AEMeasurable.map_map_of_aemeasurable hReadM.aemeasurable hg,Measure.map_congr hReadEq] at hOLS
  have hPush : ν.map (read ∘ ϑ) = ν'.map read :=
    (AEMeasurable.map_map_of_aemeasurable hReadAe hϑ.aemeasurable).symm
  change WeakConvergesOuter (fun _ => P) _ (ν'.map read)
  exact hPush ▸ hOLS

end Hansen_METRICS.Ch16
