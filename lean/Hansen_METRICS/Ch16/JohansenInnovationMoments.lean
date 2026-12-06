import Hansen_METRICS.Ch16.ADFJointLimit
import Hansen_METRICS.Ch16.CointegratingCovariance
import Hansen_METRICS.Ch16.ForwardProbabilityTransfer
import Hansen_METRICS.Ch16.VARJointForwardMesh

/-! Joint innovation covariance and Brownian score with second moments only. -/

noncomputable section
open Matrix Finset Filter MeasureTheory ProbabilityTheory Set
open AsymptoticStatistics StatLean.TimeSeries
open scoped Topology ENNReal Matrix Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch16

private theorem johansen_mds_contemporary_ae {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} {u : VectorSeries Ω m}
    {F : Filtration ℤ mΩ} (h : StationaryErgodicMDS P u F) (i j : Fin m) :
    ∀ᵐ ω ∂P, Tendsto (fun n => cointegratingContemporaryProduct u n ω i j) atTop
      (𝓝 (seriesLagCovariance P u 0 i j)) := by
  let Q := timeSeriesLaw P u
  let path (ω : Ω) (t : ℤ) := (u t ω).ofLp
  have hPath : MeasurePreserving path P Q := ⟨measurable_pi_iff.mpr fun t =>
    (PiLp.continuous_ofLp 2 _).measurable.comp (h.measurable t),rfl⟩
  let f (z : ℤ → Fin m → ℝ) := z 0 i * z 0 j
  have hf : Measurable f := by
    change Measurable (fun z : ℤ → Fin m → ℝ => z 0 i * z 0 j)
    fun_prop
  have hInt : Integrable f Q := by
    change Integrable f (P.map path)
    rw [integrable_map_measure hf.aestronglyMeasurable hPath.measurable.aemeasurable]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' (h.square_integrable 0)).integrable_mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' (h.square_integrable 0))
  have hI : (∫ x, f x ∂Q) = seriesLagCovariance P u 0 i j := by
    change (∫ x, f x ∂(P.map path)) = _
    rw [integral_map hPath.measurable.aemeasurable hf.aestronglyMeasurable]
    simp only [seriesLagCovariance,neg_zero]
    rfl
  let _ : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff hPath.measurable.aemeasurable).mpr inferInstance
  have hB := birkhoffAverage_ae_tendsto_integral h.ergodic h.stationary.measurable hInt
  filter_upwards [hPath.quasiMeasurePreserving.ae (h.stationary.quasiMeasurePreserving.ae hB)] with ω hw
  rw [hI] at hw
  refine hw.congr fun n => ?_
  simp only [birkhoffAverage,birkhoffSum,smul_eq_mul,cointegratingContemporaryProduct]
  rw [Fin.sum_univ_eq_sum_range (fun t : ℕ => (u ((t:ℤ)+1) ω).ofLp i * (u ((t:ℤ)+1) ω).ofLp j)]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  rw [(Function.iterate_succ_apply seriesTimeShift t (path ω)).symm]
  change f (Hansen_METRICS.Ch14.timeShift^[t+1] (path ω)) = _
  rw [show Hansen_METRICS.Ch14.timeShift = Hansen_METRICS.Ch14.timeShiftBy 1 from rfl,
    Hansen_METRICS.Ch14.iterate_timeShiftBy,mul_one]
  simp [f,path,Hansen_METRICS.Ch14.timeShiftBy]

/-- ECON Theorem 16.22. The sample innovation covariance converges under just the stationary
ergodic MDS assumptions and the time-zero second moment. -/
theorem johansen_mds_contemporary_product_tendsto {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} {u : VectorSeries Ω m}
    {F : Filtration ℤ mΩ} (h : StationaryErgodicMDS P u F) :
    TendstoInMeasure P (cointegratingContemporaryProduct u) atTop
      (fun _ => seriesLagCovariance P u 0) := by
  apply tendstoInMeasure_of_tendsto_ae
    (fun n => (measurable_cointegratingContemporaryProduct h.measurable n).aestronglyMeasurable)
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => johansen_mds_contemporary_ae h i j]
    with ω hω
  exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => hω i j

private theorem johansen_mds_uniform_norm_second {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} {u : VectorSeries Ω m}
    {F : Filtration ℤ mΩ} (h : StationaryErgodicMDS P u F) (t : ℤ) :
    (∫ ω, ‖u t ω‖^2 ∂P) = ∫ ω, ‖u 0 ω‖^2 ∂P := by
  have hMeas (t : ℤ) : Measurable (fun ω => (u t ω).ofLp) :=
    (PiLp.continuous_ofLp 2 _).measurable.comp (h.measurable t)
  have hErg : Hansen_METRICS.Ch14.ErgodicProcess P (fun t ω => (u t ω).ofLp) := h.ergodic
  let f (v : Fin m → ℝ) := ‖WithLp.toLp 2 v‖^2
  have hf : Measurable f :=
    ((continuous_norm.comp (PiLp.continuous_toLp 2 _)).pow 2).measurable
  exact ((Hansen_METRICS.Ch14.strictlyStationary_identDistrib hMeas hErg.toMeasurePreserving t).comp
    hf).integral_eq

/-- ECON Theorem 16.22. The innovation path, covariance and left-endpoint forward score converge
jointly, with no fourth moment requirement. -/
theorem johansen_mds_joint_path_covariance_score {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} {u : VectorSeries Ω m}
    {F : Filtration ℤ mΩ} (h : StationaryErgodicMDS P u F) :
    let Sigma := seriesLagCovariance P u 0
    ∃ ν : Measure (UnitPath m), IsVectorBrownianPathLaw Sigma ν ∧
      ∃ J : UnitPath m → Matrix (Fin m) (Fin m) ℝ, Measurable J ∧
        TendstoInMeasure ν (fun n w => unitForwardSum n w w) atTop J ∧
        WeakConvergesOuter (fun _ => P) (fun n ω =>
          let w := normalizedPartialSumPath u n ω
          ((w,cointegratingContemporaryProduct u n ω),unitForwardSum n w w))
          (ν.map (fun w => ((w,Sigma),J w))) := by
  intro Sigma
  obtain ⟨ν,hLaw,hF⟩ := theorem_16_1 u F h
  let _ : IsProbabilityMeasure ν := hLaw.probability
  let appendCov (w : UnitPath m) := (w,Sigma)
  have hAppend : Measurable appendCov := measurable_id.prodMk measurable_const
  let _ : IsProbabilityMeasure (ν.map appendCov) :=
    (Measure.isProbabilityMeasure_map_iff hAppend.aemeasurable).2 inferInstance
  have hJoint := forward_append_inMeasure hF (johansen_mds_contemporary_product_tendsto h)
  have hMarg : (ν.map appendCov).map Prod.fst = ν := by
    rw [Measure.map_map measurable_fst hAppend]
    exact Measure.map_id
  let C := ∫ ω, ‖u 0 ω‖^2 ∂P
  have hC : 0 ≤ C := integral_nonneg fun _ => sq_nonneg _
  have hB (t : ℤ) : (∫ ω, ‖u t ω‖^2 ∂P) ≤ C :=
    (johansen_mds_uniform_norm_second h t).le
  have hLaw' : IsVectorBrownianPathLaw Sigma ((ν.map appendCov).map Prod.fst) := by
    rw [hMarg]
    exact hLaw
  obtain ⟨J,hJ,hScore,hLim⟩ := vectorVAR_mds_joint_forward_limit h hLaw' hJoint hC hB
  rw [hMarg] at hScore
  refine ⟨ν,hLaw,J,hJ,hScore,?_⟩
  have hLift : Measurable (fun z : UnitPath m × Matrix (Fin m) (Fin m) ℝ => (z,J z.1)) :=
    measurable_id.prodMk (hJ.comp measurable_fst)
  rw [Measure.map_map hLift hAppend] at hLim
  simpa only [Function.comp_def, appendCov] using hLim

end Hansen_METRICS.Ch16
