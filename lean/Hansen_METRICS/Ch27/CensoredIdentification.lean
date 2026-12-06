import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Hansen_METRICS.Ch27

/-- ECON Result (27.6 nonparametric identification of censored regression under full support).
The law of the observed covariate and censored response when their primitives have independent
covariate and error laws. -/
def censoredRegressionLaw {X : Type*} [MeasurableSpace X]
    (ν : Measure X) (F : Measure ℝ) (m : X → ℝ) : Measure (X × ℝ) :=
  (ν.prod F).map (fun p => (p.1, max (m p.1 + p.2) 0))

private def censoredAt (F : Measure ℝ) (t : ℝ) : Measure ℝ :=
  F.map (fun e => max (t + e) 0)

private theorem measurable_censoredAt (t : ℝ) : Measurable (fun e : ℝ => max (t + e) 0) :=
  (measurable_const.add measurable_id).max measurable_const

private instance censoredAt_probability (F : Measure ℝ) [IsProbabilityMeasure F] (t : ℝ) :
    IsProbabilityMeasure (censoredAt F t) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_censoredAt t).aemeasurable).2 inferInstance

private theorem cdf_censoredAt (F : Measure ℝ) [IsProbabilityMeasure F] (t y : ℝ) :
    cdf (censoredAt F t) y = if 0 ≤ y then cdf F (y - t) else 0 := by
  rw [cdf_eq_real, measureReal_def, censoredAt,
    Measure.map_apply (measurable_censoredAt t) measurableSet_Iic]
  by_cases hy : 0 ≤ y
  · have hs : (fun e : ℝ => max (t + e) 0) ⁻¹' Iic y = Iic (y - t) := by
      ext e
      simp only [mem_preimage, mem_Iic, max_le_iff, hy, and_true]
      constructor <;> intro h <;> linarith
    rw [ite_eq_left hy, hs, cdf_eq_real, measureReal_def]
  · have hs : (fun e : ℝ => max (t + e) 0) ⁻¹' Iic y = ∅ := by
      ext e
      simp [hy]
    simp [hy, hs]

private theorem censored_joint_rectangle {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] (F : Measure ℝ) [IsProbabilityMeasure F]
    {m : X → ℝ} (hm : Measurable m) {s : Set X} (hs : MeasurableSet s) {y : ℝ} (hy : 0 ≤ y) :
    censoredRegressionLaw ν F m (s ×ˢ Iic y) =
      ∫⁻ x in s, ENNReal.ofReal (cdf F (y - m x)) ∂ν := by
  let φ := fun p : X × ℝ => (p.1, max (m p.1 + p.2) 0)
  have hφ : Measurable φ := measurable_fst.prodMk
    (((hm.comp measurable_fst).add measurable_snd).max measurable_const)
  have hpre : MeasurableSet (φ ⁻¹' (s ×ˢ Iic y)) :=
    hφ (hs.prod measurableSet_Iic)
  unfold censoredRegressionLaw
  change (ν.prod F).map φ (s ×ˢ Iic y) = _
  rw [Measure.map_apply hφ (hs.prod measurableSet_Iic), Measure.prod_apply hpre,
    ← lintegral_indicator hs]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ s
  · have hfib : Prod.mk x ⁻¹' (φ ⁻¹' (s ×ˢ Iic y)) = Iic (y - m x) := by
      ext e
      simp only [φ, mem_preimage, mem_prod, mem_Iic, hx, true_and, max_le_iff, hy, and_true]
      constructor <;> intro h <;> linarith
    rw [hfib, indicator_of_mem hx, ofReal_cdf]
  · have hfib : Prod.mk x ⁻¹' (φ ⁻¹' (s ×ˢ Iic y)) = ∅ := by
      ext e
      simp [φ, hx]
    rw [hfib, measure_empty, indicator_of_notMem hx]

private theorem cdf_ge_of_forall_gt (F : Measure ℝ) (u a : ℝ)
    (h : ∀ t > u, a ≤ cdf F t) : a ≤ cdf F u := by
  have hcont : Tendsto (cdf F) (𝓝[Ioi u] u) (𝓝 (cdf F u)) :=
    ((cdf F).right_continuous u).mono Ioi_subset_Ici_self
  exact ge_of_tendsto hcont (eventually_nhdsWithin_of_forall fun t ht => h t ht)

private theorem cdf_eq_of_eq_rat (F₁ F₂ : Measure ℝ) (h : ∀ q : ℚ, cdf F₁ q = cdf F₂ q) :
    cdf F₁ = cdf F₂ := by
  ext u
  apply le_antisymm
  · refine cdf_ge_of_forall_gt F₂ u (cdf F₁ u) fun t ht => ?_
    obtain ⟨q, huq, hqt⟩ := exists_rat_btwn ht
    exact ((monotone_cdf F₁ huq.le).trans_eq (h q)).trans (monotone_cdf F₂ hqt.le)
  · refine cdf_ge_of_forall_gt F₁ u (cdf F₂ u) fun t ht => ?_
    obtain ⟨q, huq, hqt⟩ := exists_rat_btwn ht
    exact ((monotone_cdf F₂ huq.le).trans_eq (h q).symm).trans (monotone_cdf F₁ hqt.le)

private theorem censored_laws_ae_eq {X : Type*} [MeasurableSpace X]
    {ν : Measure X} [IsProbabilityMeasure ν]
    {F₁ F₂ : Measure ℝ} [IsProbabilityMeasure F₁] [IsProbabilityMeasure F₂]
    {m₁ m₂ : X → ℝ} (hm₁ : Measurable m₁) (hm₂ : Measurable m₂)
    (hLaw : censoredRegressionLaw ν F₁ m₁ = censoredRegressionLaw ν F₂ m₂) :
    ∀ᵐ x ∂ν, censoredAt F₁ (m₁ x) = censoredAt F₂ (m₂ x) := by
  have hAtRat (q : ℚ) : ∀ᵐ x ∂ν,
      cdf (censoredAt F₁ (m₁ x)) q = cdf (censoredAt F₂ (m₂ x)) q := by
    by_cases hq : 0 ≤ (q : ℝ)
    · let g₁ := fun x => ENNReal.ofReal (cdf F₁ ((q : ℝ) - m₁ x))
      let g₂ := fun x => ENNReal.ofReal (cdf F₂ ((q : ℝ) - m₂ x))
      have hG₁ : Measurable g₁ := ENNReal.measurable_ofReal.comp
        ((monotone_cdf F₁).measurable.comp (measurable_const.sub hm₁))
      have hG₂ : Measurable g₂ := ENNReal.measurable_ofReal.comp
        ((monotone_cdf F₂).measurable.comp (measurable_const.sub hm₂))
      have hg : g₁ =ᵐ[ν] g₂ := ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hG₁ hG₂
        (fun s hs _ => by
          rw [← censored_joint_rectangle ν F₁ hm₁ hs hq,
            ← censored_joint_rectangle ν F₂ hm₂ hs hq, hLaw])
      filter_upwards [hg] with x hx
      rw [cdf_censoredAt, cdf_censoredAt, ite_eq_left hq, ite_eq_left hq]
      have h := congrArg ENNReal.toReal hx
      simpa only [g₁, g₂, ENNReal.toReal_ofReal (cdf_nonneg _ _)] using h
    · exact .of_forall fun x => by simp [cdf_censoredAt, hq]
  filter_upwards [ae_all_iff.mpr hAtRat] with x hx
  exact Measure.eq_of_cdf _ _ (cdf_eq_of_eq_rat _ _ hx)

private def censoredMean (F : Measure ℝ) (t : ℝ) : ℝ := ∫ e, max (t + e) 0 ∂F
private def censoringRemainder (F : Measure ℝ) (t : ℝ) : ℝ := ∫ e, max (-(t + e)) 0 ∂F

private theorem integrable_positive_part {F : Measure ℝ} {g : ℝ → ℝ}
    (hg : Integrable g F) (hm : Measurable g) : Integrable (fun e => max (g e) 0) F := by
  refine hg.norm.mono' (hm.max measurable_const).aestronglyMeasurable (.of_forall fun e => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
  exact max_le (le_abs_self _) (abs_nonneg _)

private theorem censoredMean_decompose (F : Measure ℝ) [IsProbabilityMeasure F]
    (hI : Integrable (fun e : ℝ => e) F) (h0 : (∫ e : ℝ, e ∂F) = 0) (t : ℝ) :
    censoredMean F t = t + censoringRemainder F t := by
  have htE : Integrable (fun e : ℝ => t + e) F := (integrable_const t).add hI
  have htN : Integrable (fun e : ℝ => max (-(t + e)) 0) F :=
    integrable_positive_part
      (show Integrable (fun e : ℝ => -(t + e)) F from htE.neg)
      ((measurable_const.add measurable_id).neg)
  have hEq : (fun e : ℝ => max (t + e) 0) = fun e => (t + e) + max (-(t + e)) 0 := by
    funext e
    by_cases he : 0 ≤ t + e
    · rw [max_eq_left he, max_eq_right (neg_nonpos.mpr he), add_zero]
    · rw [max_eq_right (le_of_lt (lt_of_not_ge he)), max_eq_left (neg_nonneg.mpr
        (le_of_lt (lt_of_not_ge he))), add_neg_cancel]
  unfold censoredMean censoringRemainder
  rw [hEq, integral_add htE htN, integral_add (integrable_const t) hI, h0, add_zero]
  simp [integral_const]

private theorem censoredMean_ge (F : Measure ℝ) [IsProbabilityMeasure F]
    (hI : Integrable (fun e : ℝ => e) F) (h0 : (∫ e : ℝ, e ∂F) = 0) (t : ℝ) :
    t ≤ censoredMean F t := by
  rw [censoredMean_decompose F hI h0 t]
  exact le_add_of_nonneg_right (integral_nonneg fun _ => le_max_right _ _)

private theorem censoredMean_monotone (F : Measure ℝ) [IsProbabilityMeasure F]
    (hI : Integrable (fun e : ℝ => e) F) : Monotone (censoredMean F) := by
  intro s t hst
  have hi a : Integrable (fun e : ℝ => max (a + e) 0) F :=
    integrable_positive_part ((integrable_const a).add hI) (measurable_const.add measurable_id)
  exact integral_mono (hi s) (hi t) (fun e => max_le_max (add_le_add_left hst e) le_rfl)

private theorem tendsto_censoringRemainder (F : Measure ℝ)
    (hI : Integrable (fun e : ℝ => e) F) :
    Tendsto (censoringRemainder F) atTop (𝓝 0) := by
  have h := tendsto_integral_filter_of_dominated_convergence
    (μ := F) (l := (atTop : Filter ℝ)) (F := fun t e : ℝ => max (-(t + e)) 0)
    (f := fun _ => (0 : ℝ)) (fun e : ℝ => ‖e‖)
    (.of_forall fun t => ((measurable_const.add measurable_id).neg.max measurable_const).aestronglyMeasurable)
    ?_ hI.norm ?_
  · change Tendsto (fun t : ℝ => ∫ e, max (-(t + e)) 0 ∂F) atTop (𝓝 0)
    simpa only [integral_zero] using h
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact .of_forall fun e => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
      exact max_le (by linarith [neg_le_abs e]) (abs_nonneg _)
  · exact .of_forall fun e => by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (-e)] with t ht
      exact (max_eq_right (by linarith)).symm

private theorem conditional_cdf_eq_for_ae {X : Type*} [MeasurableSpace X]
    {ν : Measure X} [IsProbabilityMeasure ν] {F₁ F₂ : Measure ℝ}
    [IsProbabilityMeasure F₁] [IsProbabilityMeasure F₂] {m₁ m₂ : X → ℝ}
    (hm₁ : Measurable m₁) (hm₂ : Measurable m₂)
    (hLaw : censoredRegressionLaw ν F₁ m₁ = censoredRegressionLaw ν F₂ m₂) :
    ∀ᵐ x ∂ν, censoredMean F₁ (m₁ x) = censoredMean F₂ (m₂ x) ∧
      ∀ y ≥ 0, cdf F₁ (y - m₁ x) = cdf F₂ (y - m₂ x) := by
  filter_upwards [censored_laws_ae_eq hm₁ hm₂ hLaw] with x hx
  constructor
  · have hMap (G : Measure ℝ) (t : ℝ) : (∫ e, e ∂censoredAt G t) = censoredMean G t :=
      integral_map (f := id) (measurable_censoredAt t).aemeasurable
        measurable_id.aestronglyMeasurable
    exact (hMap F₁ (m₁ x)).symm.trans
      ((congrArg (fun G : Measure ℝ => ∫ e, e ∂G) hx).trans (hMap F₂ (m₂ x)))
  · intro y hy
    simpa only [cdf_censoredAt, ite_eq_left hy] using congrArg (fun G : Measure ℝ => cdf G y) hx

private theorem cdf_le_of_large_locations (F₁ F₂ : Measure ℝ) (a b : ℕ → ℝ)
    (hlarge : Tendsto a atTop atTop)
    (hclose : Tendsto (fun n => a n - b n) atTop (𝓝 0))
    (hCDF : ∀ n y, 0 ≤ y → cdf F₁ (y - a n) = cdf F₂ (y - b n)) (u : ℝ) :
    cdf F₁ u ≤ cdf F₂ u := by
  refine cdf_ge_of_forall_gt F₂ u (cdf F₁ u) fun t hut => ?_
  have hN : ∀ᶠ n in atTop, -u ≤ a n := hlarge.eventually_ge_atTop _
  have hD : ∀ᶠ n in atTop, a n - b n < t - u :=
    hclose.eventually (Iio_mem_nhds (sub_pos.mpr hut))
  obtain ⟨n, hn, hd⟩ := (hN.and hD).exists
  have he := hCDF n (a n + u) (by linarith)
  rw [show a n + u - a n = u by ring] at he
  rw [he]
  exact monotone_cdf F₂ (by linarith)

private theorem cdf_periodic_tail (F : Measure ℝ) {d t u : ℝ} (hd : 0 < d) (hu : t ≤ u)
    (h : ∀ w ≥ t, cdf F (w + d) = cdf F w) : cdf F u = 1 := by
  have hstep (n : ℕ) : cdf F (u + (n : ℝ) * d) = cdf F u := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show u + (↑(n + 1) : ℝ) * d = (u + (n : ℝ) * d) + d by push_cast; ring]
      exact (h _ (hu.trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hd.le)))).trans ih
  have hlarge : Tendsto (fun n : ℕ => u + (n : ℝ) * d) atTop atTop :=
    tendsto_atTop_add_const_left _ u (tendsto_natCast_atTop_atTop.atTop_mul_const hd)
  exact tendsto_nhds_unique (tendsto_const_nhds.congr fun n => (hstep n).symm)
    ((tendsto_cdf_atTop F).comp hlarge)

set_option maxHeartbeats 800000 in
/-- ECON Result (27.6 nonparametric identification of censored regression under full support).
An unbounded location identifies the mean-zero error law. The location is identified
almost surely wherever censoring leaves positive probability of an uncensored outcome. -/
theorem result_27_6_nonparametric_identification_censored_regression
    {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]
    (F₁ F₂ : Measure ℝ) [IsProbabilityMeasure F₁] [IsProbabilityMeasure F₂]
    (m₁ m₂ : X → ℝ) (hm₁ : Measurable m₁) (hm₂ : Measurable m₂)
    (hI₁ : Integrable (fun e : ℝ => e) F₁) (hI₂ : Integrable (fun e : ℝ => e) F₂)
    (h0₁ : (∫ e : ℝ, e ∂F₁) = 0) (h0₂ : (∫ e : ℝ, e ∂F₂) = 0)
    (hSupport : ∀ M : ℝ, ν {x | M < m₁ x} ≠ 0)
    (hLaw : censoredRegressionLaw ν F₁ m₁ = censoredRegressionLaw ν F₂ m₂) :
    F₁ = F₂ ∧ (∀ᵐ x ∂ν, cdf F₁ (-m₁ x) < 1 → m₁ x = m₂ x) ∧
      ((∀ u : ℝ, cdf F₁ u < 1) → m₁ =ᵐ[ν] m₂) := by
  have hCond := conditional_cdf_eq_for_ae hm₁ hm₂ hLaw
  let good (x : X) := censoredMean F₁ (m₁ x) = censoredMean F₂ (m₂ x) ∧
    ∀ y ≥ 0, cdf F₁ (y - m₁ x) = cdf F₂ (y - m₂ x)
  have hGood : ∀ᵐ x ∂ν, good x := hCond
  have hchoose (n : ℕ) : ∃ x, (n : ℝ) < m₁ x ∧ good x := by
    by_contra h
    apply hSupport n
    refine measure_mono_null (fun x hx hg => h ⟨x, hx, hg⟩) (ae_iff.mp hGood)
  choose x hx using hchoose
  let a (n : ℕ) := m₁ (x n)
  let b (n : ℕ) := m₂ (x n)
  have hA : Tendsto a atTop atTop :=
    tendsto_atTop_mono (fun n => (hx n).1.le) tendsto_natCast_atTop_atTop
  have hB : Tendsto b atTop atTop := by
    refine tendsto_atTop.mpr fun t => ?_
    filter_upwards [hA.eventually_ge_atTop (censoredMean F₂ t + 1)] with n hn
    by_contra! hlt
    have hmono := censoredMean_monotone F₂ hI₂ hlt.le
    have hge := censoredMean_ge F₁ hI₁ h0₁ (a n)
    have heq := (hx n).2.1
    change censoredMean F₁ (a n) = censoredMean F₂ (b n) at heq
    linarith
  have hRem₁ := (tendsto_censoringRemainder F₁ hI₁).comp hA
  have hRem₂ := (tendsto_censoringRemainder F₂ hI₂).comp hB
  have hΔ : Tendsto (fun n => a n - b n) atTop (𝓝 0) := by
    convert hRem₂.sub hRem₁ using 1
    · funext n
      have heq : censoredMean F₁ (a n) = censoredMean F₂ (b n) := (hx n).2.1
      rw [censoredMean_decompose F₁ hI₁ h0₁, censoredMean_decompose F₂ hI₂ h0₂] at heq
      change a n - b n = censoringRemainder F₂ (b n) - censoringRemainder F₁ (a n)
      linarith
    · rw [sub_zero]
  have hΔ' : Tendsto (fun n => b n - a n) atTop (𝓝 0) := by
    simpa only [neg_sub, neg_zero] using hΔ.neg
  have hCDF : ∀ n y, 0 ≤ y → cdf F₁ (y - a n) = cdf F₂ (y - b n) :=
    fun n => (hx n).2.2
  have hError : F₁ = F₂ := by
    apply Measure.eq_of_cdf
    ext u
    exact le_antisymm (cdf_le_of_large_locations F₁ F₂ a b hA hΔ hCDF u)
      (cdf_le_of_large_locations F₂ F₁ b a hB hΔ' (fun n y hy => (hCDF n y hy).symm) u)
  have hLocation : ∀ᵐ x ∂ν, cdf F₁ (-m₁ x) < 1 → m₁ x = m₂ x := by
    filter_upwards [hGood] with z hz htail
    have hT : ∀ y ≥ 0, cdf F₁ (y - m₁ z) = cdf F₁ (y - m₂ z) := by
      simpa only [← hError] using hz.2
    rcases lt_trichotomy (m₁ z) (m₂ z) with hlt | heq | hgt
    · exfalso
      have hperiod : ∀ w ≥ -m₂ z, cdf F₁ (w + (m₂ z - m₁ z)) = cdf F₁ w := by
        intro w hw
        have h := hT (w + m₂ z) (by linarith)
        simpa only [show w + m₂ z - m₁ z = w + (m₂ z - m₁ z) by ring, add_sub_cancel_right] using h
      exact (ne_of_lt htail) (cdf_periodic_tail F₁ (sub_pos.mpr hlt) (by linarith) hperiod)
    · exact heq
    · exfalso
      have hperiod : ∀ w ≥ -m₁ z, cdf F₁ (w + (m₁ z - m₂ z)) = cdf F₁ w := by
        intro w hw
        have h := (hT (w + m₁ z) (by linarith)).symm
        simpa only [show w + m₁ z - m₂ z = w + (m₁ z - m₂ z) by ring, add_sub_cancel_right] using h
      exact (ne_of_lt htail) (cdf_periodic_tail F₁ (sub_pos.mpr hgt) le_rfl hperiod)
  exact ⟨hError, hLocation, fun h => hLocation.mono fun z hz => hz (h (-m₁ z))⟩

end Hansen_METRICS.Ch27
