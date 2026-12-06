import Hansen_METRICS.Ch23.ThresholdLocalUniformDrift
import Hansen_METRICS.Ch23.ThresholdScoreEntropy
import StatLean.AsymptoticStatistics.EmpiricalProcess.ChangingClassUniform
import StatLean.AsymptoticStatistics.EmpiricalProcess.EmpiricalSquareRadius

/-!
Population second-moment radius of local threshold scores.

The cumulative squared mark has a uniform linear limit. Hence nearby
cutoffs have a vanishing squared-score distance, including after truncation.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set AsymptoticStatistics.EmpiricalProcess
open scoped ENNReal Topology

namespace Hansen_METRICS.Ch23

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). The deterministic specialization of the monotone compact-interval
uniform-convergence lemma. -/
theorem threshold_monotone_uniform {a b : ℝ} {F : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hm : ∀ n, MonotoneOn (F n) (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hF : ∀ t ∈ Icc a b, Tendsto (fun n => F n t) atTop (𝓝 (g t))) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc a b, |F n t - g t| < ε := by
  let : MeasurableSpace Unit := ⊤
  let μ : Measure Unit := Measure.dirac ()
  have hIn (t : ℝ) (ht : t ∈ Icc a b) :
      TendstoInMeasure μ (fun n (_ : Unit) => F n t) atTop (fun _ => g t) := by
    apply tendstoInMeasure_iff_measureReal_dist.2
    intro ε hε
    apply tendsto_const_nhds.congr'
    filter_upwards [(hF t ht).eventually (Metric.ball_mem_nhds (g t) hε)] with n hn
    have hEmpty : {u : Unit | ε ≤ dist (F n t) (g t)} = ∅ := by
      ext u
      exact iff_of_false (fun h => (not_le_of_gt hn) h) (notMem_empty u)
    rw [hEmpty, measureReal_empty]
  intro ε hε
  have h := threshold_monotone_uniform_in_measure (μ := μ)
    (F := fun n (_ : Unit) => F n) (fun n _ => hm n) hg hIn ε hε
  filter_upwards [h.eventually (Iio_mem_nhds zero_lt_one)] with n hn t ht
  by_contra! he
  have hFull : {u : Unit | ∃ t ∈ Icc a b, ε ≤ |F n t - g t|} = univ := by
    ext u
    simp only [mem_univ, iff_true]
    exact ⟨t, ht, he⟩
  rw [hFull, probReal_univ] at hn
  exact (lt_irrefl 1) hn

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). A cumulative squared mark converges uniformly to its linear population
limit over the bounded range of rescaled cutoffs. -/
theorem threshold_population_squared_mark_uniform {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {q z : Ω → ℝ} (hq : Measurable q)
    (hz₂ : MemLp z 2 P) {f D : ℝ → ℝ} (hf : Measurable f)
    (hDensity : P.map q = volume.withDensity (fun t => ENNReal.ofReal (f t)))
    (hD : P[fun ω => (z ω)^2 | MeasurableSpace.comap q inferInstance] =ᵐ[P] fun ω => D (q ω))
    {γ lo hi : ℝ} (hfc : ContinuousAt f γ) (hfγ : 0 ≤ f γ) (hDc : ContinuousAt D γ)
    {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (h0 : Tendsto h atTop (𝓝 0)) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc lo hi,
      |(h n)⁻¹ * (∫ ω in thresholdLocalBin q γ (h n) lo t, (z ω)^2 ∂P) -
        (t-lo) * f γ * D γ| < ε := by
  apply threshold_monotone_uniform
  · intro n s hs t ht hst
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (hh n).le)
    exact setIntegral_mono_set hz₂.integrable_sq.integrableOn
      (Eventually.of_forall fun ω => sq_nonneg (z ω))
      (Eventually.of_forall fun _ hw => ⟨hw.1, hw.2.trans_le hst⟩)
  · have hc : Continuous (fun t : ℝ => (t-lo) * f γ * D γ) := by fun_prop
    exact hc.continuousOn
  · intro t ht
    exact threshold_local_conditional_mark_limit hq hz₂.integrable_sq hf hDensity hD
      ht.1 hfc hfγ hDc hh h0

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). A truncated local score differs between nearby cutoffs by the weight on
the intermediate band. Its second moment is bounded by the untruncated
cumulative-energy increment. -/
private theorem threshold_population_truncated_score_le {Ω T : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {z w : Ω → ℝ} (hz : MemLp z 2 P) (hw : MemLp w 2 P)
    {h : ℝ} (hdom : ∀ x, (w x)^2 ≤ h⁻¹ * (z x)^2)
    (A : T → Set Ω) (hA : ∀ t, MeasurableSet (A t)) {s t : T} (hst : A s ⊆ A t) :
    (∫ x, ((A t).indicator w x - (A s).indicator w x)^2 ∂P) ≤
      h⁻¹ * (∫ x in A t, (z x)^2 ∂P) - h⁻¹ * (∫ x in A s, (z x)^2 ∂P) := by
  let R := A t \ A s
  have hR : MeasurableSet R := (hA t).diff (hA s)
  have hEq (u : Ω → ℝ) (x : Ω) : ((A t).indicator u x - (A s).indicator u x)^2 =
      R.indicator (fun x => (u x)^2) x := by
    by_cases hs : x ∈ A s
    · simp [R, hs, hst hs]
    · by_cases ht : x ∈ A t <;> simp [R, hs, ht]
  have hOn : (∫ x in R, (w x)^2 ∂P) ≤ ∫ x in R, h⁻¹ * (z x)^2 ∂P :=
    integral_mono hw.integrable_sq.integrableOn (hz.integrable_sq.const_mul _).integrableOn hdom
  simp_rw [hEq w]
  rw [integral_indicator hR]
  apply hOn.trans_eq
  rw [integral_const_mul, ← integral_indicator hR, ← mul_sub]
  simp_rw [← hEq z]
  rw [threshold_nested_score_energy P hz (hA s) (hA t) hst,
    integral_indicator (hA s), integral_indicator (hA t)]

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). The local population-square radius vanishes for every shrinking
distance, with the same bound for any dominated row truncation. -/
theorem threshold_population_radius_tendsto {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {q z : Ω → ℝ} (hq : Measurable q)
    (hz₂ : MemLp z 2 P) {f D : ℝ → ℝ} (hf : Measurable f)
    (hDensity : P.map q = volume.withDensity (fun t => ENNReal.ofReal (f t)))
    (hD : P[fun ω => (z ω)^2 | MeasurableSpace.comap q inferInstance] =ᵐ[P] fun ω => D (q ω))
    {γ lo hi : ℝ} (hfc : ContinuousAt f γ) (hfγ : 0 ≤ f γ) (hDc : ContinuousAt D γ)
    {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (h0 : Tendsto h atTop (𝓝 0))
    (w : ℕ → Ω → ℝ) (hw : ∀ n, MemLp (w n) 2 P)
    (hdom : ∀ n x, (w n x)^2 ≤ (h n)⁻¹ * (z x)^2)
    (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => populationSquareRadius P (changingLocalDifferenceClass
      (fun n (t : Icc lo hi) => (thresholdLocalBin q γ (h n) lo t.val).indicator (w n)) n (δ n)))
      atTop (𝓝 0) := by
  let A (n : ℕ) (t : Icc lo hi) := thresholdLocalBin q γ (h n) lo t.val
  let V (n : ℕ) (t : Icc lo hi) := (h n)⁻¹ * ∫ x in A n t, (z x)^2 ∂P
  let g (t : ℝ) := (t-lo) * f γ * D γ
  have hm n t : MeasurableSet (A n t) := thresholdLocalBin_measurableSet hq _ _ _ _
  have hsub n {s t : Icc lo hi} (hs : s.val ≤ t.val) : A n s ⊆ A n t :=
    fun _ hw => ⟨hw.1, hw.2.trans_le hs⟩
  have hu := threshold_population_squared_mark_uniform hq hz₂ hf hDensity hD
    (lo := lo) (hi := hi) hfc hfγ hDc hh h0
  have hg : UniformContinuousOn g (Icc lo hi) := by
    apply isCompact_Icc.uniformContinuousOn_of_continuous
    have hc : Continuous (fun t : ℝ => (t-lo) * f γ * D γ) := by fun_prop
    exact hc.continuousOn
  apply tendsto_order.2
  refine ⟨fun r hr => (not_lt_of_ge zero_le hr).elim, fun r hr => ?_⟩
  obtain ⟨ε, _, hε, hεr⟩ := ENNReal.lt_iff_exists_real_btwn.1 hr
  have hεpos : 0 < ε := ENNReal.ofReal_pos.mp hε
  obtain ⟨d, hd, hgc⟩ := Metric.uniformContinuousOn_iff.1 hg (ε / 4) (by positivity)
  filter_upwards [hu (ε/4) (by positivity), hδ.eventually (Iio_mem_nhds hd)] with n hn hdn
  refine lt_of_le_of_lt ?_ hεr
  unfold populationSquareRadius
  refine iSup_le fun v => iSup_le fun hv => ?_
  obtain ⟨s, t, hnear, rfl⟩ := hv
  have he : dist s.val t.val < d := hnear.trans hdn
  have hgst := hgc s.val s.property t.val t.property he
  rw [Real.dist_eq, abs_lt] at hgst
  have hs : |V n s - g s.val| < ε/4 := hn s.val s.property
  have ht : |V n t - g t.val| < ε/4 := hn t.val t.property
  rw [abs_lt] at hs ht
  have hℒ : ∫ x, ((A n s).indicator (w n) x - (A n t).indicator (w n) x)^2 ∂P ≤ ε := by
    rcases le_total s.val t.val with hst | hts
    · have hflip (x : Ω) : ((A n s).indicator (w n) x - (A n t).indicator (w n) x)^2 =
          ((A n t).indicator (w n) x - (A n s).indicator (w n) x)^2 := by ring
      simp_rw [hflip]
      apply (threshold_population_truncated_score_le hz₂ (hw n) (hdom n)
        (A n) (hm n) (hsub n hst)).trans
      change V n t - V n s ≤ ε
      linarith [hs.1, ht.2, hgst.1]
    · apply (threshold_population_truncated_score_le hz₂ (hw n) (hdom n)
        (A n) (hm n) (hsub n hts)).trans
      change V n s - V n t ≤ ε
      linarith [hs.2, ht.1, hgst.2]
  change (∫⁻ x, ENNReal.ofReal (((A n s).indicator (w n) x - (A n t).indicator (w n) x)^2) ∂P) ≤ _
  have hSq : Integrable (fun x => ((A n s).indicator (w n) x - (A n t).indicator (w n) x)^2) P :=
    (((hw n).indicator (hm n s)).sub ((hw n).indicator (hm n t))).integrable_sq
  exact (ofReal_integral_eq_lintegral_ofReal hSq (Eventually.of_forall fun _ => sq_nonneg _)).symm.le.trans
    (ENNReal.ofReal_le_ofReal hℒ)

end Hansen_METRICS.Ch23
