import Hansen_METRICS.Ch16.MixingForwardLimit

noncomputable section

open Filter Set MeasureTheory ProbabilityTheory Function
open scoped Topology ENNReal Matrix Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.19. The time-zero covariance must be added when the
regressor is evaluated at the right endpoint of the observation interval. -/
def cointegratingContemporaryProduct {Ω : Type*} {m : ℕ} (u : VectorSeries Ω m)
    (n : ℕ) (ω : Ω) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => (n : ℝ)⁻¹ * ∑ t : Fin n, (u ((t.val:ℤ)+1) ω).ofLp i * (u ((t.val:ℤ)+1) ω).ofLp j

/-- ECON Theorem 16.19. The time-zero sample cross products are measurable. -/
theorem measurable_cointegratingContemporaryProduct {Ω : Type*} [MeasurableSpace Ω]
    {m : ℕ} {u : VectorSeries Ω m} (hu : ∀ t, Measurable (u t)) (n : ℕ) :
    Measurable (cointegratingContemporaryProduct u n) := by
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  exact (Finset.measurable_fun_sum _ fun t _ =>
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp (hu ((t.val:ℤ)+1))).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp (hu ((t.val:ℤ)+1)))).const_mul _

private theorem cointegratingContemporary_product_integrable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} {u : VectorSeries Ω m} {r : ℝ}
    (h : StationaryMixingIncrements P u r) (i j : Fin m) :
    Integrable (fun ω => (u 0 ω).ofLp i * (u 0 ω).ofLp j) P := by
  have hr : 0 < r := by linarith [h.order]
  have hR : MemLp (u 0) (ENNReal.ofReal r) P := by
    apply (integrable_norm_rpow_iff (h.measurable 0).aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top).mp
    simpa only [ENNReal.toReal_ofReal hr.le] using h.moments 0
  have h2 : MemLp (u 0) 2 P := hR.mono_exponent (by exact_mod_cast ENNReal.ofReal_le_ofReal h.order.le)
  exact ((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' h2).integrable_mul
    ((EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' h2)

private theorem cointegratingContemporary_ae_average {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} {u : VectorSeries Ω m} {r : ℝ}
    (h : StationaryMixingIncrements P u r) (i j : Fin m) :
    ∀ᵐ ω ∂P, Tendsto (fun n => cointegratingContemporaryProduct u n ω i j) atTop
      (𝓝 (seriesLagCovariance P u 0 i j)) := by
  let Q := Ch14.processLaw P u
  let path (ω : Ω) (t : ℤ) := u t ω
  let f (z : ℤ → EuclideanSpace ℝ (Fin m)) := (z 0).ofLp i * (z 0).ofLp j
  have hPath : MeasurePreserving path P Q := ⟨measurable_pi_iff.mpr h.measurable,rfl⟩
  have hf : Measurable f :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp (measurable_pi_apply 0)).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp (measurable_pi_apply 0))
  have hInt : Integrable f Q := by
    change Integrable f (P.map path)
    rw [integrable_map_measure hf.aestronglyMeasurable hPath.measurable.aemeasurable]
    exact cointegratingContemporary_product_integrable h i j
  have hI : (∫ x, f x ∂Q) = seriesLagCovariance P u 0 i j := by
    change (∫ x, f x ∂(P.map path)) = _
    rw [integral_map hPath.measurable.aemeasurable hf.aestronglyMeasurable]
    simp only [seriesLagCovariance,neg_zero]
    rfl
  let _ : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff hPath.measurable.aemeasurable).mpr inferInstance
  have hErg := stationaryMixingIncrements_ergodic h
  have hB := StatLean.TimeSeries.birkhoffAverage_ae_tendsto_integral hErg Ch14.measurable_timeShift hInt
  have hShift := Ch14.strictlyStationary_shiftBy hErg.toMeasurePreserving 1
  filter_upwards [hPath.quasiMeasurePreserving.ae (hShift.quasiMeasurePreserving.ae hB)] with ω hw
  rw [hI] at hw
  refine hw.congr fun n => ?_
  simp only [birkhoffAverage,birkhoffSum,smul_eq_mul,cointegratingContemporaryProduct]
  rw [Fin.sum_univ_eq_sum_range (fun t : ℕ => (u ((t:ℤ)+1) ω).ofLp i * (u ((t:ℤ)+1) ω).ofLp j)]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  change f (Ch14.timeShift^[t] (Ch14.timeShift (path ω))) = _
  rw [(Function.iterate_succ_apply Ch14.timeShift t (path ω)).symm]
  rw [show Ch14.timeShift = Ch14.timeShiftBy 1 from rfl,Ch14.iterate_timeShiftBy,mul_one]
  simp [f,path,Ch14.timeShiftBy]

/-- ECON Theorem 16.19. Ergodicity gives the contemporaneous covariance matrix. -/
theorem cointegrating_contemporary_product_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} {u : VectorSeries Ω m} {r : ℝ}
    (h : StationaryMixingIncrements P u r) :
    TendstoInMeasure P (cointegratingContemporaryProduct u) atTop
      (fun _ => seriesLagCovariance P u 0) := by
  apply tendstoInMeasure_of_tendsto_ae
    (fun n => (measurable_cointegratingContemporaryProduct h.measurable n).aestronglyMeasurable)
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => cointegratingContemporary_ae_average h i j] with ω hω
  exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => hω i j

/-- ECON Theorem 16.19. Adding the contemporaneous covariance gives the full one-sided sum. -/
theorem cointegrating_covariance_split {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} {u : VectorSeries Ω m} {r : ℝ}
    (h : StationaryMixingIncrements P u r) (i j : Fin m) :
    (∑' l : ℕ, seriesLagCovariance P u (-(l:ℤ)-1)) i j + seriesLagCovariance P u 0 i j =
      ∑' l : ℕ, seriesLagCovariance P u (-(l:ℤ)) i j := by
  have hs (i j : Fin m) : Summable (fun l : ℕ => seriesLagCovariance P u (-(l:ℤ)) i j) :=
    (summable_abs_iff.mp ((stationaryMixingIncrements_endpoint h).1 i j)).comp_injective
      (by intro a b hab; change -(a:ℤ) = -(b:ℤ) at hab; omega)
  have hs' (i j : Fin m) : Summable (fun l : ℕ => seriesLagCovariance P u (-(l:ℤ)-1) i j) := by
    simpa only [Nat.cast_succ,neg_add_rev,sub_eq_add_neg,add_comm,Function.comp_def] using
      (hs i j).comp_injective Nat.succ_injective
  have hSum : HasSum (fun l : ℕ => seriesLagCovariance P u (-(l:ℤ)-1))
      (Matrix.of fun i j => ∑' l : ℕ, seriesLagCovariance P u (-(l:ℤ)-1) i j) :=
    Pi.hasSum.mpr fun i => Pi.hasSum.mpr fun j => (hs' i j).hasSum
  rw [hSum.tsum_eq]
  change (∑' l : ℕ, seriesLagCovariance P u (-(l:ℤ)-1) i j) + seriesLagCovariance P u 0 i j = _
  rw [(hs i j).tsum_eq_zero_add]
  simp only [Nat.cast_zero,neg_zero,Nat.cast_succ,neg_add_rev,sub_eq_add_neg,add_comm]

end Hansen_METRICS.Ch16
