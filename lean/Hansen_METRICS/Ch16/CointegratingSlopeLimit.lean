import Hansen_METRICS.Ch16.CointegratingSampleScore
import Hansen_METRICS.Ch16.CointegratingVaryingReadout
import Hansen_METRICS.Ch14.OLSScoreLimit

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Matrix
open AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped Topology ENNReal NNReal Matrix Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch16

private abbrev CointegratingAsymptoticInput (m : ℕ) :=
  (UnitPath (m+1) × Matrix (Fin (m+1)) (Fin (m+1)) ℝ) ×
    Matrix (Fin (m+1)) (Fin (m+1)) ℝ

private abbrev CointegratingMoments (m : ℕ) := Matrix (Fin m) (Fin m) ℝ × (Fin m → ℝ)

private def cointegratingLimitGram {m : ℕ} (trend : Bool) (p : UnitPath (m+1)) :=
  unitPathCrossMoment (cointegratingLimitPath trend p) (cointegratingLimitPath trend p)

private def samplePair {Ω : Type*} {m : ℕ} (Y u : VectorSeries Ω (m+1)) (trend : Bool)
    (n : ℕ) (ω : Ω) : CointegratingMoments m :=
  let D := cointegratingDeterministicDesign n trend
  let X := cointegratingStochasticDesign n (fun t => Y t ω)
  let R := Ch03.annih D * X
  let e := fun t : Fin n => (u ((t.val:ℤ)+1) ω).ofLp 0
  (((n:ℝ)^2)⁻¹ • (Rᵀ * R),(n:ℝ)⁻¹ • (Rᵀ *ᵥ e))

private def gridPair {m : ℕ} (trend : Bool) (n : ℕ) (z : CointegratingAsymptoticInput m) :
    CointegratingMoments m :=
  (cointegratingGridGram n trend z.1.1,cointegratingGridScore n trend z.1.1 z.1.2 z.2)

private def pathPair {m : ℕ} (trend : Bool) (z : CointegratingAsymptoticInput m) :
    CointegratingMoments m :=
  (cointegratingLimitGram trend z.1.1,
    fun i => cointegratingProjectedBrownianScore trend z.1.1 z.1.2 i 0 + z.2 i.succ 0)

private theorem measurable_samplePair {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {Y u : VectorSeries Ω (m+1)} (hY : ∀ t, Measurable (Y t)) (hu : ∀ t, Measurable (u t))
    (trend : Bool) (n : ℕ) :
    Measurable (samplePair Y u trend n) := by
  have hR (t : Fin n) (i : Fin m) : Measurable (fun ω =>
      (Ch03.annih (cointegratingDeterministicDesign n trend) *
      cointegratingStochasticDesign n (fun t' => Y t' ω)) t i) := by
    simp only [Matrix.mul_apply,cointegratingStochasticDesign]
    exact Finset.measurable_fun_sum _ fun s _ =>
      ((EuclideanSpace.proj (𝕜 := ℝ) i.succ).continuous.measurable.comp (hY _)).const_mul _
  refine Measurable.prodMk (Measurable.of_eval fun i => Measurable.of_eval fun j => ?_)
    (Measurable.of_eval fun i => ?_)
  · simp only [Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,transpose_apply]
    exact (Finset.measurable_fun_sum _ fun t _ => (hR t i).mul (hR t j)).const_mul _
  · simp only [Pi.smul_apply,smul_eq_mul,mulVec,dotProduct,transpose_apply]
    exact (Finset.measurable_fun_sum _ fun t _ => (hR t i).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.measurable.comp (hu _))).const_mul _

private theorem aemeasurable_cointegratingLimitGram {m : ℕ} {ν : Measure (UnitPath (m+1))}
    (hν : ∀ᵐ p ∂ν, ∀ j, Continuous (fun t : UnitTime => p (t,j))) (trend : Bool) :
    AEMeasurable (cointegratingLimitGram trend) ν := by
  have ha := aemeasurable_cointegratingPathAffine hν trend
  have hM : AEMeasurable (cointegratingLimitPath trend) ν := by
    change AEMeasurable (fun p => cointegratingLimitPath trend p) ν
    simp_rw [cointegratingLimitPath_eq_affine]
    exact (continuous_cointegratingSelectedPath Fin.succ).measurable.comp_aemeasurable
      (continuous_cointegrating_removeAffine.measurable.comp_aemeasurable
        (aemeasurable_id.prodMk ((ha.eval 0).prodMk (ha.eval 1))))
  apply aemeasurable_pi_iff.mpr
  intro i
  apply aemeasurable_pi_iff.mpr
  intro j
  let f (w : UnitPath m) : UnitPath 1 :=
    selectPathCoordinates (fun _ => i) w * selectPathCoordinates (fun _ => j) w
  have hf : Continuous f := (continuous_cointegratingSelectedPath _).mul (continuous_cointegratingSelectedPath _)
  obtain ⟨G,⟨L,hL⟩,hG⟩ := exists_continuous_unitPathIntegral_extension (m := 1)
    (w := fun _ => 1) (a := 0) (b := 1) (W := 1) measurable_const zero_le_one zero_le_one (by simp)
  have hm := (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.measurable.comp
      (hL.continuous.measurable.comp hf.measurable)).comp_aemeasurable hM)
  apply hm.congr
  filter_upwards [hν] with p hp
  let w := cointegratingLimitPath trend p
  have hgc : G (f w) = unitPathIntegral (fun _ => 1) 0 1 (f w) := hG (by
    intro l
    exact ((cointegrating_limit_path_continuous hp trend i).mul
      (cointegrating_limit_path_continuous hp trend j)).measurable)
  change (G (f w)).ofLp 0 = _
  rw [hgc]
  change (∫ t in (0:ℝ)..1, 1 * unitPathCoordinate (f w) 0 t) = _
  simp only [one_mul,cointegratingLimitGram,unitPathCrossMoment]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  simp only [unitPathCoordinate,dite_eq_left ht]
  rfl

private def solvePair {m : ℕ} (z : CointegratingMoments m) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (z.1⁻¹ *ᵥ z.2)

private theorem measurable_solvePair {m : ℕ} : Measurable (solvePair (m := m)) := by
  apply ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).symm.continuous.measurable).comp
  apply Measurable.of_eval
  intro i
  have hInv := (Ch14.measurable_matrix_total_inverse (k := m)).comp
    (measurable_fst : Measurable (Prod.fst : CointegratingMoments m → Matrix (Fin m) (Fin m) ℝ))
  change Measurable (fun z : CointegratingMoments m => ∑ j : Fin m, z.1⁻¹ i j * z.2 j)
  exact Finset.measurable_fun_sum _ fun j _ =>
    ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hInv)).mul
      ((measurable_pi_apply j).comp measurable_snd)

private theorem continuousAt_solvePair {m : ℕ} {z : CointegratingMoments m} (h : IsUnit z.1) :
    ContinuousAt solvePair z := by
  have hinv : ContinuousAt (fun x : CointegratingMoments m => x.1⁻¹) z :=
    (continuousAt_matrix_inv z.1 (by
      rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
      exact continuousAt_inv₀ (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp h)))).comp
      continuous_fst.continuousAt
  apply ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).symm.continuous.continuousAt).comp
  apply continuousAt_pi.mpr
  intro i
  change Tendsto (fun w : CointegratingMoments m => ∑ j : Fin m, w.1⁻¹ i j * w.2 j)
    (𝓝 z) (𝓝 (∑ j : Fin m, z.1⁻¹ i j * z.2 j))
  refine tendsto_finsetSum _ fun j _ => ?_
  have h1 : Continuous (fun M : Matrix (Fin m) (Fin m) ℝ => M i j) :=
    (continuous_apply j).comp (continuous_apply i)
  have h2 : Continuous (fun w : CointegratingMoments m => w.2 j) :=
    (continuous_apply j).comp continuous_snd
  exact (h1.continuousAt.tendsto.comp hinv).mul h2.continuousAt.tendsto

set_option maxHeartbeats 2000000 in
private theorem cointegrating_pair_weak {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} (Y u : VectorSeries Ω (m+1)) (trend : Bool)
    (drift2 : Fin m → ℝ) (hY : ∀ t, Measurable (Y t)) {r : ℝ}
    (hM : StationaryMixingIncrements P u r) (hDrift : trend = false → drift2 = 0)
    (hCommon : ∀ t, ∀ᵐ ω ∂P, ∀ j : Fin m,
      (Y t ω).ofLp j.succ - (Y (t-1) ω).ofLp j.succ = drift2 j + (u t ω).ofLp j.succ)
    {ν : Measure (UnitPath (m+1))} (hB : IsVectorBrownianPathLaw (seriesLongRunCovariance P u) ν)
    {J : UnitPath (m+1) → Matrix (Fin (m+1)) (Fin (m+1)) ℝ} (hJ : AEMeasurable J ν)
    (hF : WeakConvergesOuter (fun _ => P)
      (fun n ω => (normalizedPartialSumPath u n ω,mixingForwardProduct u n ω))
      (ν.map (fun p => (p,J p + ∑' l : ℕ, seriesLagCovariance P u (-(l:ℤ)-1))))) :
    WeakConvergesOuter (fun _ => P) (samplePair Y u trend)
      (ν.map (fun p => (cointegratingLimitGram trend p,
        fun i => cointegratingProjectedBrownianScore trend p (J p) i 0 +
          ∑' l : ℕ, seriesLagCovariance P u (-(l:ℤ)) i.succ 0))) := by
  let _ : IsProbabilityMeasure ν := hB.probability
  let A : Matrix (Fin (m+1)) (Fin (m+1)) ℝ := ∑' l : ℕ, seriesLagCovariance P u (-(l:ℤ)-1)
  let C := seriesLagCovariance P u 0
  let ψ (p : UnitPath (m+1)) := (p,J p + A)
  have hψ : AEMeasurable ψ ν := aemeasurable_id.prodMk (hJ.add_const A)
  let _ : IsProbabilityMeasure (ν.map ψ) := (Measure.isProbabilityMeasure_map_iff hψ).mpr inferInstance
  let φ (p : UnitPath (m+1)) : CointegratingAsymptoticInput m := (ψ p,C)
  have hφ : AEMeasurable φ ν := hψ.prodMk aemeasurable_const
  let _ : IsProbabilityMeasure (ν.map φ) := (Measure.isProbabilityMeasure_map_iff hφ).mpr inferInstance
  have hAll := forward_append_inMeasure hF (cointegrating_contemporary_product_tendsto hM)
  have hMap : (ν.map ψ).map (fun z => (z,C)) = ν.map φ :=
    AEMeasurable.map_map_of_aemeasurable (measurable_id.prodMk measurable_const).aemeasurable hψ
  rw [hMap] at hAll
  have hPM : (ν.map φ).map (fun z => z.1.1) = ν := by
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.fst.aemeasurable hφ]
    exact Measure.map_id
  have hExt : AEMeasurable (pathPair trend) (ν.map φ) := by
    have hG := aemeasurable_cointegratingLimitGram hB.continuous_paths trend
    have hA := aemeasurable_cointegratingPathAffine hB.continuous_paths trend
    have hT := aemeasurable_cointegratingPathTimeScore hB.continuous_paths (0 : Fin (m+1))
    have hpF {T : Type} [MeasurableSpace T] {f : UnitPath (m+1) → T} (hf : AEMeasurable f ν) :
        AEMeasurable (fun z : CointegratingAsymptoticInput m => f z.1.1) (ν.map φ) := by
      rw [← hPM] at hf
      exact hf.comp_aemeasurable measurable_fst.fst.aemeasurable
    change AEMeasurable (fun z : CointegratingAsymptoticInput m => (cointegratingLimitGram trend z.1.1,
      fun i => cointegratingProjectedBrownianScore trend z.1.1 z.1.2 i 0 + z.2 i.succ 0)) (ν.map φ)
    refine (hpF hG).prodMk (aemeasurable_pi_iff.mpr fun i => ?_)
    have hl : Measurable (fun z : CointegratingAsymptoticInput m => z.1.2 i.succ 0) :=
      (measurable_pi_apply 0).comp ((measurable_pi_apply i.succ).comp measurable_fst.snd)
    have hc : Measurable (fun z : CointegratingAsymptoticInput m => z.2 i.succ 0) :=
      (measurable_pi_apply 0).comp ((measurable_pi_apply i.succ).comp measurable_snd)
    have hd : Measurable (fun z : CointegratingAsymptoticInput m => cointegratingEndpointIncrement z.1.1 0) :=
      (continuous_cointegratingEndpointIncrement (0 : Fin (m+1))).measurable.comp measurable_fst.fst
    exact ((hl.aemeasurable.sub (((hpF hA).eval 0).eval i.succ |>.mul hd.aemeasurable)).sub
      (((hpF hA).eval 1).eval i.succ |>.mul (hpF hT))).add hc.aemeasurable
  let D : Set (UnitPath (m+1)) := {p | ∀ j, Continuous (fun t : UnitTime => p (t,j))}
  have hD : MeasurableSet D := (isClosed_continuousUnitPaths (m+1)).measurableSet
  have hC : ∀ᵐ z ∂ν.map φ, z.1.1 ∈ D :=
    (ae_map_iff hφ (hD.preimage (measurable_fst.fst :
      Measurable (fun z : CointegratingAsymptoticInput m => z.1.1)))).2 hB.continuous_paths
  have hW := outer_weakConverges_varying_readout hAll hExt (G := gridPair trend)
    (measurable_samplePair hY hM.measurable trend) (by
      filter_upwards [eventually_ge_atTop 2] with n hn
      filter_upwards [cointegrating_commonLevel_ae Y u drift2 hCommon] with ω hω
      exact Prod.ext (cointegrating_sample_gram_eq hn trend Y u drift2 ω hDrift hω)
        (cointegrating_sample_score_eq hn trend Y u drift2 ω hDrift hω)) (by
      filter_upwards [hC] with z hz n q hn hq
      have hP : Tendsto (fun k => (q k).1.1) atTop (𝓝 z.1.1) :=
        continuous_fst.fst.continuousAt.tendsto.comp hq
      have hT : Tendsto (fun k => (q k).1.2) atTop (𝓝 z.1.2) :=
        continuous_fst.snd.continuousAt.tendsto.comp hq
      have hR : Tendsto (fun k => (q k).2) atTop (𝓝 z.2) :=
        continuous_snd.continuousAt.tendsto.comp hq
      exact (cointegrating_grid_gram_tendsto hn hP hz trend).prodMk_nhds
        (cointegrating_grid_score_tendsto hn hP hz trend hT hR))
  rw [AEMeasurable.map_map_of_aemeasurable hExt hφ] at hW
  have hEq : pathPair trend ∘ φ = fun p => (cointegratingLimitGram trend p,
        fun i => cointegratingProjectedBrownianScore trend p (J p) i 0 +
          ∑' l : ℕ, seriesLagCovariance P u (-(l:ℤ)) i.succ 0) := by
    funext p
    refine Prod.ext rfl (funext fun i => ?_)
    have hΔ := cointegrating_covariance_split hM i.succ 0
    let a := cointegratingPathAffine trend p 0 i.succ * cointegratingEndpointIncrement p 0
    let b := cointegratingPathAffine trend p 1 i.succ * cointegratingPathTimeScore p 0
    change J p i.succ 0 + A i.succ 0 - a - b + C i.succ 0 =
      J p i.succ 0 - a - b + ∑' l : ℕ, seriesLagCovariance P u (-(l:ℤ)) i.succ 0
    change A i.succ 0 + C i.succ 0 = _ at hΔ
    rw [← hΔ]
    ring
  rwa [hEq] at hW


set_option maxHeartbeats 1600000 in
/-- ECON Theorem 16.19. The cointegrating slope has an n-rate and the
stated covariance-corrected Brownian regression limit. -/
theorem theorem_16_19 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} (Y u : VectorSeries Ω (m+1))
    (beta drift2 : Fin m → ℝ) (mu drift1 : ℝ) (trend : Bool)
    {r : ℝ} (hM : StationaryMixingIncrements P u r)
    (hDrift : trend = false → drift1 = 0 ∧ drift2 = 0)
    (hY : ∀ t, Measurable (Y t))
    (hRelation : ∀ t, ∀ᵐ ω ∂P,
      (Y t ω).ofLp 0 = mu+drift1*(t : ℝ) +
        (∑ j : Fin m, beta j * (Y t ω).ofLp j.succ) + (u t ω).ofLp 0)
    (hCommon : ∀ t, ∀ᵐ ω ∂P, ∀ j : Fin m,
      (Y t ω).ofLp j.succ - (Y (t-1) ω).ofLp j.succ = drift2 j + (u t ω).ofLp j.succ)
    (hOmega : (Matrix.of (fun (i j : Fin m) =>
      seriesLongRunCovariance P u i.succ j.succ)).PosDef) :
    let Omega := seriesLongRunCovariance P u
    let Delta : Fin m → ℝ := fun i => ∑' j : ℕ, seriesLagCovariance P u (-(j : ℤ)) i.succ 0
    let X := fun p : UnitPath (m+1) =>
      selectPathCoordinates Fin.succ (if trend then detrendedBrownianPath p else demeanedBrownianPath p)
    let B1 := fun p : UnitPath (m+1) => selectPathCoordinates (fun _ : Fin 1 => 0) p
    ∃ ν : Measure (UnitPath (m+1)), IsVectorBrownianPathLaw Omega ν ∧
      (∀ᵐ p ∂ν, IsUnit (unitPathCrossMoment (X p) (X p))) ∧
      ∃ J : UnitPath (m+1) → Matrix (Fin m) (Fin 1) ℝ, AEMeasurable J ν ∧
      TendstoInMeasure ν (fun n p => unitForwardSum n (X p) (B1 p)) atTop J ∧
      WeakConvergesOuter (fun _ => P)
        (fun (n : ℕ) ω => WithLp.toLp 2 (fun j : Fin m => (n : ℝ) *
          (cointegratingCoefficient n trend (fun t => Y t ω) (Sum.inr j)-beta j)))
        (ν.map (fun p => WithLp.toLp 2 ((unitPathCrossMoment (X p) (X p))⁻¹ *ᵥ
          (fun j => J p j 0 + Delta j)))) := by
  intro Omega Delta X B1
  obtain ⟨ν,hB,J,hJM,hJB,hF⟩ := stationaryMixingIncrements_joint_forward_limit u hM
  let _ : IsProbabilityMeasure ν := hB.probability
  have hRank : ∀ᵐ p ∂ν, IsUnit (cointegratingLimitGram trend p) :=
    cointegratingBrownian_gram_isUnit_ae (stationaryMixingIncrements_endpoint hM).2.1 hB hOmega trend
  let I (p : UnitPath (m+1)) := cointegratingProjectedBrownianScore trend p (J p)
  have hIM : AEMeasurable I ν := aemeasurable_cointegratingProjectedBrownianScore hB.continuous_paths trend hJM
  refine ⟨ν,hB,hRank,I,hIM,cointegrating_projected_brownian_forward_limit hB trend hJM hJB,?_⟩
  let L (p : UnitPath (m+1)) : CointegratingMoments m := (cointegratingLimitGram trend p,fun i => I p i 0 + Delta i)
  have hL : AEMeasurable L ν := (aemeasurable_cointegratingLimitGram hB.continuous_paths trend).prodMk
    (aemeasurable_pi_iff.mpr fun i => ((hIM.eval i).eval 0).add_const _)
  let _ : IsProbabilityMeasure (ν.map L) := (Measure.isProbabilityMeasure_map_iff hL).mpr inferInstance
  let G (n : ℕ) := samplePair Y u trend n
  have hG : WeakConvergesOuter (fun _ => P) G (ν.map L) :=
    cointegrating_pair_weak Y u trend drift2 hY hM (fun h => (hDrift h).2) hCommon hB hJM hF
  let F : Set (CointegratingMoments m) := {z | z.1.det = 0}
  have hFc : IsClosed F := isClosed_eq (continuous_fst.matrix_det) continuous_const
  have hFm : (ν.map L) F = 0 := by
    rw [Measure.map_apply_of_aemeasurable hL hFc.measurableSet]
    have hN : ∀ᵐ p ∂ν, (L p).1.det ≠ 0 := by
      filter_upwards [hRank] with p h
      exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp h)
    simpa [F] using ae_iff.mp hN
  have hQ := limsup_outerMeasureStar_preimage_isClosed_le hG hFc
  rw [hFm] at hQ
  have hAC : ∀ᵐ z ∂ν.map L, ContinuousAt solvePair z := by
    have hN : ∀ᵐ z ∂ν.map L, z.1.det ≠ 0 := ae_iff.mpr (by simpa [F] using hFm)
    filter_upwards [hN] with z hz
    exact continuousAt_solvePair ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hz))
  have hSol := outer_weakConverges_ae_continuous_readout hG measurable_solvePair
    (fun n => measurable_solvePair.comp (measurable_samplePair hY hM.measurable trend n)) hAC
  rw [AEMeasurable.map_map_of_aemeasurable measurable_solvePair.aemeasurable hL] at hSol
  apply hSol.slutsky_of_tendstoInOuterProbability_dist
  intro ε hε
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  filter_upwards [eventually_ge_atTop 2,eventually_lt_of_limsup_lt (hQ.trans_lt (ENNReal.ofReal_pos.2 hδ))]
    with n hn hnδ
  let a : Fin (if trend then 2 else 1) → ℝ := fun j => if j.val = 0 then mu else drift1
  let B : Set Ω := {ω | ε ≤ dist ((solvePair ∘ G n) ω) (WithLp.toLp 2
    (fun j : Fin m => (n : ℝ) * (cointegratingCoefficient n trend (fun t => Y t ω) (Sum.inr j)-beta j)))}
  have hSub : P B ≤ P.outerMeasureStar (G n ⁻¹' F) := by
    apply (measure_mono_ae ?_).trans (measure_le_outerMeasureStar _ _)
    filter_upwards [cointegrating_sample_model_ae Y u beta mu drift1 trend
      (fun h => (hDrift h).1) hRelation] with ω hw hω
    by_contra hbad
    have hUnit : IsUnit (G n ω).1 := (Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr hbad)
    have hGood := cointegrating_sample_full_rank hn trend (fun t => Y t ω) hUnit
    have he := cointegratingCoefficient_scaled_fwl (show 0 < n by omega) trend (fun t => Y t ω)
      a beta (fun t => (u ((t.val:ℤ)+1) ω).ofLp 0) hGood (hw n)
    change ε ≤ dist ((solvePair ∘ G n) ω) (WithLp.toLp 2
      (fun j : Fin m => (n : ℝ) * (cointegratingCoefficient n trend (fun t => Y t ω) (Sum.inr j)-beta j))) at hω
    rw [he] at hω
    change ε ≤ dist ((solvePair ∘ G n) ω) ((solvePair ∘ G n) ω) at hω
    exact hε.not_ge (by simpa only [dist_self] using hω)
  change dist (P B).toReal 0 < δ
  rw [Real.dist_eq,sub_zero,abs_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.toReal_lt_of_lt_ofReal (hSub.trans_lt hnδ)

end Hansen_METRICS.Ch16
