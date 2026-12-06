import Hansen_METRICS.Ch23.ThresholdLocalUniformDrift
import StatLean.AsymptoticStatistics.EmpiricalProcess.EmpiricalProcess

/-!
Uniform fixed-scale sample moments for threshold regression.

Halfline weights are monotone for nonnegative marks. Positive and negative
parts yield the signed version needed for Gram and residual moments.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set AsymptoticStatistics.EmpiricalProcess
open scoped ENNReal Topology

namespace Hansen_METRICS.Ch23

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). The population first moment of a halfline-weighted mark is continuous
in its cutoff whenever the threshold variable has no atoms. -/
theorem threshold_halfline_mark_continuous {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {q z : Ω → ℝ} (hq : Measurable q) (hz : Integrable z P)
    (hNoAtom : ∀ t, P {x | q x = t} = 0) :
    Continuous (fun t => ∫ x in q ⁻¹' Iio t, z x ∂P) := by
  rw [continuous_iff_continuousAt]
  intro t
  simp_rw [← integral_indicator (hq measurableSet_Iio)]
  apply continuousAt_of_dominated (bound := fun x => ‖z x‖)
  · exact Eventually.of_forall fun u => hz.aestronglyMeasurable.indicator (hq measurableSet_Iio)
  · exact Eventually.of_forall fun u => Eventually.of_forall fun x => by
      by_cases hx : x ∈ q ⁻¹' Iio u <;> simp [hx]
  · exact hz.norm
  · have hAE : ∀ᵐ x ∂P, q x ≠ t := by simpa only [ae_iff, not_not] using hNoAtom t
    filter_upwards [hAE] with x hx
    apply tendsto_const_nhds.congr'
    rcases lt_or_gt_of_ne hx with h | h
    · filter_upwards [Ioi_mem_nhds h] with u hu
      rw [indicator_of_mem (show x ∈ q ⁻¹' Iio t from h),
        indicator_of_mem (show x ∈ q ⁻¹' Iio u from hu)]
    · filter_upwards [Iio_mem_nhds h] with u hu
      rw [indicator_of_notMem (show x ∉ q ⁻¹' Iio t from not_lt_of_gt h),
        indicator_of_notMem (show x ∉ q ⁻¹' Iio u from fun hm =>
          (not_lt_of_ge (show u ≤ q x from hu.le)) (show q x < u from hm))]

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). The empirical mean of any fixed square-integrable mark converges
in probability to its population mean. -/
theorem threshold_sample_mark_wlln {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {μ : Measure Ξ} [IsProbabilityMeasure μ]
    (X : ℕ → Ξ → Ω) (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hLaw : HasLaw (X 0) P μ) {z : Ω → ℝ} (hz : Measurable z) (hz₂ : MemLp z 2 P) :
    TendstoInMeasure μ (fun n ξ => empiricalAvg z n (fun i : Fin n => X i.val ξ))
      atTop (fun _ => ∫ x, z x ∂P) := by
  have hMean : (∫ ξ, z (X 0 ξ) ∂μ) = ∫ x, z x ∂P :=
    hLaw.integral_comp hz.aestronglyMeasurable
  have h := Ch19.normalizedKernelSum_tendsto (h := fun _ => (1 : ℝ)) (V := fun _ => z)
    hind hid (fun _ => one_pos)
    (by simpa only [mul_one] using (tendsto_natCast_atTop_atTop : Tendsto
      (fun n : ℕ => (n : ℝ)) atTop atTop))
    (fun _ => hz) (fun _ => hLaw.memLp_comp hz₂)
    (by simpa only [inv_one, one_mul, hMean] using
      (tendsto_const_nhds (x := ∫ x, z x ∂P)))
    ⟨∫ ξ, z (X 0 ξ)^2 ∂μ, Eventually.of_forall fun n => by rw [mul_one]⟩
  have heq : Ch19.normalizedKernelSum X (fun _ => (1 : ℝ)) (fun _ => z) =
      (fun n ξ => empiricalAvg z n (fun i : Fin n => X i.val ξ)) := by
    funext n ξ
    simp only [Ch19.normalizedKernelSum, empiricalAvg, mul_one]
  rwa [heq] at h

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). A nonnegative square-integrable mark has a uniform weighted halfline
law of large numbers over any compact threshold search interval. -/
private theorem threshold_weighted_halfline_nonnegative_wlln {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Ξ} [IsProbabilityMeasure μ]
    (X : ℕ → Ξ → Ω) (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hLaw : HasLaw (X 0) P μ) {q z : Ω → ℝ} (hq : Measurable q)
    (hNoAtom : ∀ t, P {x | q x = t} = 0) (hz : Measurable z) (hz₂ : MemLp z 2 P)
    (hz₀ : ∀ x, 0 ≤ z x) (a b : ℝ) :
    ∀ ε > 0, Tendsto (fun n => μ.real {ξ | ∃ t ∈ Icc a b, ε ≤
      |empiricalAvg ((q ⁻¹' Iio t).indicator z) n (fun i : Fin n => X i.val ξ) -
        ∫ x in q ⁻¹' Iio t, z x ∂P|}) atTop (𝓝 0) := by
  apply threshold_monotone_uniform_in_measure
  · intro n ξ s hs t ht hst
    unfold empiricalAvg
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Finset.sum_le_sum fun i _ => indicator_le_indicator_of_subset
      (preimage_mono (Iio_subset_Iio hst)) hz₀ _
  · exact (threshold_halfline_mark_continuous hq (hz₂.integrable (by norm_num)) hNoAtom).continuousOn
  · intro t ht
    have hm : MeasurableSet (q ⁻¹' Iio t) := hq measurableSet_Iio
    simpa only [integral_indicator hm] using
      threshold_sample_mark_wlln X hind hid hLaw (hz.indicator hm) (hz₂.indicator hm)

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). A signed square-integrable mark obeys the same uniform law, by applying
the nonnegative law to positive and negative parts. -/
theorem threshold_weighted_halfline_wlln {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Ξ} [IsProbabilityMeasure μ]
    (X : ℕ → Ξ → Ω) (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hLaw : HasLaw (X 0) P μ) {q z : Ω → ℝ} (hq : Measurable q)
    (hNoAtom : ∀ t, P {x | q x = t} = 0) (hz : Measurable z) (hz₂ : MemLp z 2 P)
    (a b : ℝ) :
    ∀ ε > 0, Tendsto (fun n => μ.real {ξ | ∃ t ∈ Icc a b, ε ≤
      |empiricalAvg ((q ⁻¹' Iio t).indicator z) n (fun i : Fin n => X i.val ξ) -
        ∫ x in q ⁻¹' Iio t, z x ∂P|}) atTop (𝓝 0) := by
  let zPos (x : Ω) : ℝ := max (z x) 0
  let zNeg (x : Ω) : ℝ := max (-z x) 0
  have hmPos : Measurable zPos := hz.max measurable_const
  have hmNeg : Measurable zNeg := hz.neg.max measurable_const
  have hpos (x : Ω) : 0 ≤ zPos x := le_max_right _ _
  have hneg (x : Ω) : 0 ≤ zNeg x := le_max_right _ _
  have hlpPos : MemLp zPos 2 P := hz₂.norm.mono' hmPos.aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hpos x)]
      exact max_le (le_abs_self _) (abs_nonneg _))
  have hlpNeg : MemLp zNeg 2 P := hz₂.norm.mono' hmNeg.aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hneg x)]
      exact max_le (neg_le_abs _) (abs_nonneg _))
  intro ε hε
  let dev (w : Ω → ℝ) (n : ℕ) (ξ : Ξ) (t : ℝ) :=
    empiricalAvg ((q ⁻¹' Iio t).indicator w) n (fun i : Fin n => X i.val ξ) -
      ∫ x in q ⁻¹' Iio t, w x ∂P
  let bad (w : Ω → ℝ) (r : ℝ) (n : ℕ) := {ξ | ∃ t ∈ Icc a b, r ≤ |dev w n ξ t|}
  have hPos := threshold_weighted_halfline_nonnegative_wlln X hind hid hLaw hq hNoAtom
    hmPos hlpPos hpos a b (ε/2) (half_pos hε)
  have hNeg := threshold_weighted_halfline_nonnegative_wlln X hind hid hLaw hq hNoAtom
    hmNeg hlpNeg hneg a b (ε/2) (half_pos hε)
  have hSum : Tendsto (fun n => μ.real (bad zPos (ε/2) n) + μ.real (bad zNeg (ε/2) n)) atTop (𝓝 0) := by
    simpa only [add_zero] using hPos.add hNeg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hSum
    (Eventually.of_forall fun _ => measureReal_nonneg) (Eventually.of_forall fun n => ?_)
  have hIncl : bad z ε n ⊆ bad zPos (ε/2) n ∪ bad zNeg (ε/2) n := by
    rintro ξ ⟨t, ht, hξ⟩
    by_contra hbad
    have h1 : |dev zPos n ξ t| < ε/2 := lt_of_not_ge fun h => hbad (Or.inl ⟨t, ht, h⟩)
    have h2 : |dev zNeg n ξ t| < ε/2 := lt_of_not_ge fun h => hbad (Or.inr ⟨t, ht, h⟩)
    have hzsplit : z = fun x => zPos x - zNeg x := by
      funext x
      exact (max_zero_sub_max_neg_zero_eq_self (z x)).symm
    have hIds : (q ⁻¹' Iio t).indicator z = fun x =>
        (q ⁻¹' Iio t).indicator zPos x - (q ⁻¹' Iio t).indicator zNeg x := by
      funext x
      by_cases hx : x ∈ q ⁻¹' Iio t <;> simp [hx, congrFun hzsplit x]
    have hd : dev z n ξ t = dev zPos n ξ t - dev zNeg n ξ t := by
      dsimp only [dev]
      rw [hIds, ← integral_indicator (hq measurableSet_Iio), hIds,
        integral_sub ((hlpPos.integrable (by norm_num)).indicator (hq measurableSet_Iio))
          ((hlpNeg.integrable (by norm_num)).indicator (hq measurableSet_Iio)),
        integral_indicator (hq measurableSet_Iio), integral_indicator (hq measurableSet_Iio)]
      unfold empiricalAvg
      rw [Finset.sum_sub_distrib, mul_sub]
      ring
    apply (not_lt_of_ge hξ)
    rw [hd]
    exact (abs_sub _ _).trans_lt (by linarith)
  exact (measureReal_mono hIncl (measure_ne_top _ _)).trans (measureReal_union_le _ _)

end Hansen_METRICS.Ch23
