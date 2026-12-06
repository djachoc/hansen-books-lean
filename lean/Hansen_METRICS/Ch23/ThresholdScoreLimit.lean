import Hansen_METRICS.Ch23.ThresholdScorePartition
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import StatLean.AsymptoticStatistics.ForMathlib.WeakConvergence.OuterSlutsky

/-!
Passing from finite cutoff projections to a compact score law.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set AsymptoticStatistics
open AsymptoticStatistics.EmpiricalProcess
open scoped ENNReal NNReal Topology

namespace Hansen_METRICS.Ch23

private theorem continuous_threshold_score_eval {T : Type*} (t : T) :
    Continuous (fun z : LinfT T => z t) := by
  have h : LipschitzWith 1 (fun z : LinfT T => z t) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [NNReal.coe_one, one_mul, dist_eq_norm]
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero (x-y) t
  exact h.continuous

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). A law supported almost surely on uniformly continuous paths is
uniformly approximated in probability by sufficiently fine projections. -/
theorem threshold_limit_paths_fine {T : Type*} [PseudoMetricSpace T]
    (ν : Measure (LinfT T)) [IsProbabilityMeasure ν]
    (hUC : ∀ᵐ z ∂ν, UniformContinuous (fun t : T => z t))
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ d > 0, ∀ a : FiniteApproximation T,
      (∀ t, dist t (a.rep (a.cell t)) < d) →
        ν {z | η < ‖z - a.project z‖} < ENNReal.ofReal ε := by
  let δ (n : ℕ) : ℝ := 1 / ((n : ℝ)+1)
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let bad (n : ℕ) : Set (LinfT T) :=
    {z | ∃ s t : T, dist s t < δ n ∧ η < |z s - z t|}
  have hBad (n : ℕ) : MeasurableSet (bad n) := by
    have heq : bad n = ⋃ s : T, ⋃ t : T, ⋃ _ : dist s t < δ n,
        {z : LinfT T | η < |z s - z t|} := by ext z; simp [bad]
    rw [heq]
    apply IsOpen.measurableSet
    refine isOpen_iUnion fun s => isOpen_iUnion fun t => isOpen_iUnion fun _ => ?_
    exact isOpen_lt continuous_const
      (continuous_abs.comp ((continuous_threshold_score_eval s).sub (continuous_threshold_score_eval t)))
  have hInd : ∀ᵐ z ∂ν, Tendsto (fun n => (bad n).indicator (fun _ => (1 : ℝ≥0∞)) z) atTop (𝓝 0) := by
    filter_upwards [hUC] with z hz
    obtain ⟨r, hr, hNear⟩ := Metric.uniformContinuous_iff.1 hz η hη
    apply tendsto_const_nhds.congr'
    filter_upwards [hδ.eventually (Iio_mem_nhds hr)] with n hn
    have hNot : z ∉ bad n := by
      rintro ⟨s, t, hst, hbad⟩
      have hdist := hNear (hst.trans hn)
      rw [Real.dist_eq] at hdist
      exact (not_lt_of_ge hdist.le) hbad
    rw [indicator_of_notMem hNot]
  have hProb : Tendsto (fun n => ν (bad n)) atTop (𝓝 0) := by
    have hInt := tendsto_lintegral_filter_of_dominated_convergence (μ := ν)
      (fun _ => (1 : ℝ≥0∞))
      (Eventually.of_forall fun n => measurable_const.indicator (hBad n))
      (Eventually.of_forall fun n => ae_of_all _ (fun z =>
        indicator_le_self _ _ z))
      (by simp) hInd
    simpa only [lintegral_indicator (hBad _), setLIntegral_const, one_mul, lintegral_zero]
      using hInt
  obtain ⟨n, hn⟩ := (hProb.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
  refine ⟨δ n, by positivity, fun a ha => ?_⟩
  apply lt_of_le_of_lt _ hn
  apply measure_mono
  intro z hz
  by_contra hNot
  have hNorm : ‖z - a.project z‖ ≤ η := by
    apply lp.norm_le_of_forall_le hη.le
    intro t
    simp only [lp.coeFn_sub, Pi.sub_apply, FiniteApproximation.project_apply, Real.norm_eq_abs]
    exact le_of_not_gt (fun ht => hNot ⟨t, a.rep (a.cell t), ha t, ht⟩)
  exact (not_lt_of_ge hNorm) hz

private theorem threshold_outer_readout_eq_integral {Ω D : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace D] [MeasurableSpace D] [OpensMeasurableSpace D]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → D} (hY : AEMeasurable Y μ)
    (f : BoundedContinuousFunction D ℝ) :
    (outerExpectation μ (fun ξ => ENNReal.ofReal (f (Y ξ) + ‖f‖))).toReal - ‖f‖ =
      ∫ ξ, f (Y ξ) ∂μ := by
  have hf : Integrable (fun ξ => f (Y ξ)) μ := by
    have hF : AEMeasurable (fun ξ => f (Y ξ)) μ := f.continuous.measurable.comp_aemeasurable hY
    exact (MemLp.of_bound hF.aestronglyMeasurable ‖f‖
      (ae_of_all _ fun ξ => f.norm_coe_le_norm (Y ξ)) : MemLp (fun ξ => f (Y ξ)) 1 μ).integrable le_rfl
  have hp : ∀ᵐ ξ ∂μ, 0 ≤ f (Y ξ) + ‖f‖ := ae_of_all _ fun ξ => by
    linarith [(abs_le.1 (f.norm_coe_le_norm (Y ξ))).1]
  have hm : AEMeasurable (fun ξ => ENNReal.ofReal (f (Y ξ) + ‖f‖)) μ :=
    ((f.continuous.measurable.comp_aemeasurable hY).add_const _).ennreal_ofReal
  have hStar : outerExpectation μ (fun ξ => ENNReal.ofReal (f (Y ξ) + ‖f‖)) =
      ∫⁻ ξ, ENNReal.ofReal (f (Y ξ) + ‖f‖) ∂μ := by
    calc
      _ = outerExpectation μ (hm.mk (fun ξ => ENNReal.ofReal (f (Y ξ) + ‖f‖))) :=
        outerExpectation_congr_ae hm.ae_eq_mk
      _ = _ := (outerExpectation_eq_lintegral hm.measurable_mk).trans
        (lintegral_congr_ae hm.ae_eq_mk.symm)
  rw [hStar,
    ← integral_eq_lintegral_of_nonneg_ae hp (hf.add (integrable_const _)).aestronglyMeasurable,
    integral_add hf (integrable_const _), integral_const, probReal_univ, one_smul, add_sub_cancel_right]

private theorem threshold_outer_readout_bound {Ω T : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (f : BoundedContinuousFunction (LinfT T) ℝ)
    {K : ℝ≥0} (hK : LipschitzWith K f) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (V W : Ω → LinfT T) :
    |(outerExpectation μ (fun x => ENNReal.ofReal (f (V x) + ‖f‖))).toReal -
        (outerExpectation μ (fun x => ENNReal.ofReal (f (W x) + ‖f‖))).toReal| ≤
      (K : ℝ)*ρ + 2*‖f‖ * (μ.outerMeasureStar {x | ρ < dist (V x) (W x)}).toReal := by
  apply abs_outerReadout_diff_le_of_modulus μ f V W (by positivity)
  intro x hx
  rw [← Real.dist_eq]
  exact (hK.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left hx (NNReal.coe_nonneg _))

set_option backward.isDefEq.respectTransparency.types false in
/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). Gaussian finite-dimensional convergence and partition equicontinuity
imply outer convergence to a specified Gaussian law carried by uniformly
continuous paths on the totally bounded cutoff range. -/
theorem threshold_compact_score_weakLimit {T Ξ : Type*} [PseudoMetricSpace T] [MeasurableSpace Ξ]
    (hT : TotallyBounded (univ : Set T)) (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (Y : ℕ → Ξ → LinfT T) (C : T → T → ℝ)
    (hAEC : PartitionAEC (fun _ => μ) Y) (hFDD : FDDConverges (fun _ => μ) Y C)
    (ν : Measure (LinfT T)) [IsProbabilityMeasure ν]
    (hUC : ∀ᵐ z ∂ν, UniformContinuous (fun t : T => z t))
    (hLaw : ∀ {k : ℕ} (t : Fin k → T),
      ν.map (finiteCoordinateProjection t) = multivariateGaussian 0 (finiteCovariance C t)) :
    WeakConvergesOuter (fun _ => μ) Y ν := by
  apply weakConvergesOuter_of_lipschitz_readout
  rintro f ⟨K, hK⟩
  simp only [measure_univ, ENNReal.toReal_one, mul_one]
  let R (n : ℕ) :=
    (outerExpectation μ (fun ξ => ENNReal.ofReal (f (Y n ξ) + ‖f‖))).toReal - ‖f‖
  change Tendsto R atTop (𝓝 (∫ z, f z ∂ν))
  rw [Metric.tendsto_nhds]
  intro ε hε
  let ρ := ε / (16*((K : ℝ)+‖f‖+1))
  have hρ : 0 < ρ := by positivity
  have hρK : (K : ℝ)*ρ ≤ ε/16 := by
    dsimp only [ρ]
    rw [mul_div, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg f, NNReal.coe_nonneg K]
  have hρf : ‖f‖*ρ ≤ ε/16 := by
    dsimp only [ρ]
    rw [mul_div, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg f, NNReal.coe_nonneg K]
  obtain ⟨d, hd, hν⟩ := threshold_limit_paths_fine ν hUC hρ hρ
  obtain ⟨a, ha, hμ⟩ := threshold_partitionAEC_fine hT hAEC hρ hρ hd
  have hνbound := hν a ha
  let fₐ : BoundedContinuousFunction (EuclideanSpace ℝ (Fin a.k)) ℝ :=
    f.compContinuous ⟨finiteReconstruction a, (finiteReconstruction a).continuous⟩
  have hFD := hFDD a.rep
  have hAEM (n : ℕ) : AEMeasurable (fun ξ => a.project (Y n ξ)) μ :=
    (finiteReconstruction a).continuous.measurable.comp_aemeasurable (hFD.forall_aemeasurable n)
  have hInt : Tendsto (fun n => ∫ ξ, f (a.project (Y n ξ)) ∂μ)
      atTop (𝓝 (∫ z, f (a.project z) ∂ν)) := by
    have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hFD.tendsto fₐ
    have hLeft (n : ℕ) : ∫ z, fₐ z ∂μ.map (fun ξ => finiteCoordinateProjection a.rep (Y n ξ)) =
        ∫ ξ, f (a.project (Y n ξ)) ∂μ :=
      integral_map (hFD.forall_aemeasurable n) fₐ.continuous.aestronglyMeasurable
    have hRight : (∫ z, fₐ z ∂multivariateGaussian 0 (finiteCovariance C a.rep)) =
        ∫ z, f (a.project z) ∂ν := by
      rw [← hLaw a.rep]
      exact integral_map (finiteCoordinateProjection a.rep).continuous.measurable.aemeasurable
        fₐ.continuous.aestronglyMeasurable
    simpa only [ProbabilityMeasure.coe_mk, Measure.map_id, hLeft, hRight] using h
  have hLimitErr : |(∫ z, f (a.project z) ∂ν) - ∫ z, f z ∂ν| ≤ ε/4 := by
    have h := threshold_outer_readout_bound (μ := ν) f hK hρ.le id a.project
    have hm : MeasurableSet {z : LinfT T | ρ < dist (id z) (a.project z)} :=
      (isOpen_lt continuous_const (continuous_id.dist a.project.continuous)).measurableSet
    have hv : ν.outerMeasureStar {z : LinfT T | ρ < dist (id z) (a.project z)} =
        ν {z : LinfT T | ρ < dist (id z) (a.project z)} := by
      change outerExpectation ν ({z : LinfT T | ρ < dist (id z) (a.project z)}.indicator
        (fun _ => (1 : ℝ≥0∞))) = _
      rw [outerExpectation_eq_lintegral (measurable_const.indicator hm),
        lintegral_indicator hm, setLIntegral_const, one_mul]
    rw [hv] at h
    have hνnorm : ν {z : LinfT T | ρ < dist (id z) (a.project z)} < ENNReal.ofReal ρ := by
      simpa only [dist_eq_norm, id_eq] using hνbound
    have hP := ENNReal.toReal_mono ENNReal.ofReal_ne_top hνnorm.le
    rw [ENNReal.toReal_ofReal hρ.le] at hP
    have hA := threshold_outer_readout_eq_integral (μ := ν) measurable_id.aemeasurable f
    simp only [id_eq] at hA
    have hB := threshold_outer_readout_eq_integral (μ := ν) a.project.continuous.measurable.aemeasurable f
    have hEq : |(∫ z, f (a.project z) ∂ν) - ∫ z, f z ∂ν| =
        |(outerExpectation ν (fun z => ENNReal.ofReal (f (id z) + ‖f‖))).toReal -
          (outerExpectation ν (fun z => ENNReal.ofReal (f (a.project z) + ‖f‖))).toReal| := by
      rw [← hB, ← hA, sub_sub_sub_cancel_right, abs_sub_comm]
      rfl
    rw [hEq]
    exact h.trans (by nlinarith [mul_le_mul_of_nonneg_left hP (norm_nonneg f)])
  filter_upwards [hμ, hInt.eventually (Metric.ball_mem_nhds _ (half_pos hε))] with n hn hclose
  have h := threshold_outer_readout_bound (μ := μ) f hK hρ.le (Y n) (fun ξ => a.project (Y n ξ))
  have hp : (μ.outerMeasureStar {ξ | ρ < dist (Y n ξ) (a.project (Y n ξ))}).toReal ≤ ρ := by
    have hCompat : {ξ | ρ < dist (Y n ξ) (a.project (Y n ξ))} =
        {ξ | ρ < ‖Y n ξ - a.project (Y n ξ)‖} := by
      ext ξ
      simp only [mem_ofPred_eq, dist_eq_norm]
    rw [hCompat]
    simpa only [ENNReal.toReal_ofReal hρ.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hn.le
  have hSampleErr : |R n - ∫ ξ, f (a.project (Y n ξ)) ∂μ| ≤ ε/4 := by
    rw [← threshold_outer_readout_eq_integral (hAEM n) f]
    change |(_ - ‖f‖) - (_ - ‖f‖)| ≤ _
    rw [sub_sub_sub_cancel_right]
    exact h.trans (by nlinarith [mul_le_mul_of_nonneg_left hp (norm_nonneg f)])
  rw [Real.dist_eq] at hclose
  rw [Real.dist_eq]
  have hMiddle := abs_sub_le (∫ ξ, f (a.project (Y n ξ)) ∂μ)
    (∫ z, f (a.project z) ∂ν) (∫ z, f z ∂ν)
  exact (abs_sub_le _ (∫ ξ, f (a.project (Y n ξ)) ∂μ) _).trans_lt
    (by linarith [hSampleErr, hclose, hLimitErr, hMiddle])

end Hansen_METRICS.Ch23
