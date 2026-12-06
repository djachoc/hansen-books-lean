import Hansen_METRICS.Ch23.ThresholdLocalScore
import Hansen_METRICS.Ch23.ThresholdPopulationRadius
import Hansen_METRICS.Ch23.ThresholdScoreTruncation
import Hansen_METRICS.Ch23.ThresholdScoreVC
import StatLean.AsymptoticStatistics.EmpiricalProcess.ChangingClassUniformPartitionAEC

/-!
Compact threshold-score process.

The original centered score has the finite-dimensional Gaussian limits and
finite-partition asymptotic equicontinuity on each bounded local range.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set AsymptoticStatistics.EmpiricalProcess
open scoped ENNReal Topology

namespace Hansen_METRICS.Ch23

private theorem threshold_changingLindeberg_of_abs_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Φ Ψ : ℕ → Ω → ℝ} (hLin : ChangingLindeberg P Φ)
    (hDom : ∀ n x, |Ψ n x| ≤ |Φ n x|) : ChangingLindeberg P Ψ := by
  have hSq (n : ℕ) (x : Ω) : (Ψ n x)^2 ≤ (Φ n x)^2 := by
    rw [← sq_abs (Ψ n x), ← sq_abs (Φ n x)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hDom n x) 2
  constructor
  · obtain ⟨K, hK, hBound⟩ := hLin.1
    exact ⟨K, hK, fun n =>
      (lintegral_mono (fun x => ENNReal.ofReal_le_ofReal (hSq n x))).trans (hBound n)⟩
  · intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hLin.2 ε hε)
      (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun n => ?_)
    exact lintegral_mono'
      (Measure.restrict_mono (fun x hx => (show ε * Real.sqrt n < |Ψ n x| from hx).trans_le
        (hDom n x)) le_rfl) (fun x => ENNReal.ofReal_le_ofReal (hSq n x))

set_option backward.isDefEq.respectTransparency.types false in
/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). The cumulative marked threshold scores on a compact range are
asymptotically equicontinuous and have Gaussian finite-dimensional limits
with covariance determined by the length of the overlapping bins. -/
theorem threshold_compact_score_process {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (X : ℕ → Ξ → Ω) (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hLaw : μ.map (X 0) = P)
    {q z : Ω → ℝ} (hq : Measurable q) (hz : Measurable z) (hz₂ : MemLp z 2 P)
    (hz₄ : Integrable (fun x => (z x)^4) P)
    (hzero : P[z | MeasurableSpace.comap q inferInstance] =ᵐ[P] 0)
    {f D : ℝ → ℝ} (hf : Measurable f)
    (hDensity : P.map q = volume.withDensity (fun t => ENNReal.ofReal (f t)))
    (hD : P[fun x => (z x)^2 | MeasurableSpace.comap q inferInstance] =ᵐ[P] fun x => D (q x))
    {γ lo hi : ℝ} (hRange : lo ≤ hi) (hfc : ContinuousAt f γ) (hfγ : 0 ≤ f γ) (hDc : ContinuousAt D γ)
    {U : Set ℝ} (hU : U ∈ 𝓝 γ) {C : ℝ} (hC : 0 ≤ C)
    (hLoc : ∀ᵐ x ∂P, q x ∈ U →
      P[fun x => (z x)^4 | MeasurableSpace.comap q inferInstance] x ≤ C)
    {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (h0 : Tendsto h atTop (𝓝 0))
    (hnT : Tendsto (fun n : ℕ => (n : ℝ) * h n) atTop atTop) :
    ∃ Y : ℕ → Ξ → LinfT (Icc lo hi),
      (∀ n ξ t, Y n ξ t = empiricalProcess P n (fun i : Fin n => X i.val ξ)
        (thresholdLocalScore q z γ (h n) lo t.val)) ∧
      PartitionAEC (fun _ => μ) Y ∧
      FDDConverges (fun _ => μ) Y (fun s t => (min s.val t.val - lo) * f γ * D γ) := by
  let T := Icc lo hi
  let A (n : ℕ) (t : T) := thresholdLocalBin q γ (h n) lo t.val
  let B (n : ℕ) := thresholdLocalBin q γ (h n) lo hi
  let W (n : ℕ) (x : Ω) := (Real.sqrt (h n))⁻¹ * z x
  let Wb (n : ℕ) (x : Ω) := thresholdTruncate ((n : ℝ)+1) (W n x)
  let F (n : ℕ) (t : T) := (A n t).indicator (W n)
  let Fb (n : ℕ) (t : T) := (A n t).indicator (Wb n)
  let Φ (n : ℕ) := (B n).indicator (fun x => |W n x|)
  let Φb (n : ℕ) := (B n).indicator (fun x => |Wb n x|)
  have hA n t : MeasurableSet (A n t) := thresholdLocalBin_measurableSet hq _ _ _ _
  have hB n : MeasurableSet (B n) := thresholdLocalBin_measurableSet hq _ _ _ _
  have hWB n : Measurable (W n) := hz.const_mul _
  have hWb n : Measurable (Wb n) := (measurable_thresholdTruncate _).comp (hWB n)
  have hFb n t : Measurable (Fb n t) := (hWb n).indicator (hA n t)
  have hF n t : Measurable (F n t) := (hWB n).indicator (hA n t)
  have hΦ n : Measurable (Φ n) := (continuous_abs.measurable.comp (hWB n)).indicator (hB n)
  have hΦb n : Measurable (Φb n) := (continuous_abs.measurable.comp (hWb n)).indicator (hB n)
  have hSub n (t : T) : A n t ⊆ B n := fun _ hx => ⟨hx.1, hx.2.trans_le t.property.2⟩
  have hComp n (s t : T) : A n s ⊆ A n t ∨ A n t ⊆ A n s := by
    rcases le_total s.val t.val with hst | hts
    · exact Or.inl (fun _ hx => ⟨hx.1, hx.2.trans_le hst⟩)
    · exact Or.inr (fun _ hx => ⟨hx.1, hx.2.trans_le hts⟩)
  have hIndicDom (w : ℕ → Ω → ℝ) :
      ChangingEnvelope (fun n t => (A n t).indicator (w n))
        (fun n => (B n).indicator (fun x => |w n x|)) := by
    intro n t x
    change |(A n t).indicator (w n) x| ≤ (B n).indicator (fun x => |w n x|) x
    by_cases hx : x ∈ A n t
    · simp only [indicator_of_mem hx, indicator_of_mem (hSub n t hx), le_rfl]
    · rw [indicator_of_notMem hx, abs_zero]
      exact indicator_nonneg (fun _ _ => abs_nonneg _) _
  have hDom : ChangingEnvelope F Φ := hIndicDom W
  have hDomb : ChangingEnvelope Fb Φb := hIndicDom Wb
  have hΦDom n x : |Φb n x| ≤ |Φ n x| := by
    by_cases hx : x ∈ B n
    · simp only [Φ, Φb, indicator_of_mem hx, abs_abs]
      exact thresholdTruncate_abs_le _ _
    · simp [Φ, Φb, hx]
  have hWsq n x : (W n x)^2 = (h n)⁻¹ * (z x)^2 := by
    simp only [W, mul_pow, inv_pow, Real.sq_sqrt (hh n).le]
  have hΦsq n x : (Φ n x)^2 = (h n)⁻¹ * (B n).indicator (fun x => (z x)^2) x := by
    by_cases hx : x ∈ B n
    · simp only [Φ, indicator_of_mem hx, sq_abs, hWsq]
    · simp [Φ, hx]
  have hΦfour n x : (Φ n x)^4 = ((h n)⁻¹)^2 * (B n).indicator (fun x => (z x)^4) x := by
    rw [show (4 : ℕ) = 2*2 from rfl, pow_mul, hΦsq, mul_pow]
    by_cases hx : x ∈ B n
    · simp only [indicator_of_mem hx, ← pow_mul]
    · simp [hx]
  have hSq n : Integrable (fun x => (Φ n x)^2) P := by
    simp_rw [hΦsq]
    exact (hz₂.integrable_sq.indicator (hB n)).const_mul _
  have hFourth n : Integrable (fun x => (Φ n x)^4) P := by
    simp_rw [hΦfour]
    exact (hz₄.indicator (hB n)).const_mul _
  have hLim : Tendsto (fun n => ∫ x, (Φ n x)^2 ∂P) atTop (𝓝 ((hi-lo) * f γ * D γ)) := by
    refine (threshold_local_conditional_mark_limit hq hz₂.integrable_sq hf hDensity hD
      hRange hfc hfγ hDc hh h0).congr fun n => ?_
    simp_rw [hΦsq]
    rw [integral_const_mul, integral_indicator (hB n)]
  obtain ⟨K, _, hK⟩ := threshold_local_conditional_mark_bound hq hz₄ hf hDensity hRange
    hfc hfγ hU hC hLoc hh h0
  have hk : ∀ᶠ n in atTop, (∫ x, (Φ n x)^4 ∂P) ≤ K / h n := by
    filter_upwards [hK] with n hn
    simp_rw [hΦfour, integral_const_mul, integral_indicator (hB n)]
    calc
      _ ≤ ((h n)⁻¹)^2 * (K * h n) := mul_le_mul_of_nonneg_left hn (sq_nonneg _)
      _ = _ := by field_simp [(hh n).ne']
  have hLin := threshold_local_changingLindeberg Φ hΦ hSq hFourth hLim hh hnT hk
  have hLinb := threshold_changingLindeberg_of_abs_le hLin hΦDom
  have hWb₂ (n : ℕ) (Q : ProbabilityMeasure Ω) : MemLp (Wb n) 2 (Q : Measure Ω) := by
    refine MemLp.of_bound (hWb n).aestronglyMeasurable ((n : ℝ)+1) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    exact thresholdTruncate_abs_le_bound (by positivity) _
  have hDense n : EmpProcPointwiseDense (range (Fb n)) P :=
    threshold_weighted_bin_pointwiseDense ((hWb₂ n ⟨P, inferInstance⟩).integrable (by norm_num))
      γ (h n) hRange
  have hL2 (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0)) :
      Tendsto (fun n => populationSquareRadius P (changingLocalDifferenceClass Fb n (δ n)))
        atTop (𝓝 0) := by
    apply threshold_population_radius_tendsto hq hz₂ hf hDensity hD hfc hfγ hDc hh h0 Wb
      (fun n => hWb₂ n ⟨P, inferInstance⟩) _ δ hδ
    intro n x
    rw [← hWsq, ← sq_abs (Wb n x), ← sq_abs (W n x)]
    exact pow_le_pow_left₀ (abs_nonneg _) (thresholdTruncate_abs_le _ _) 2
  have hJ (a : ℕ → ℝ) (ha : Tendsto a atTop (𝓝 0)) :
      Tendsto (fun n => bookUniformCoveringEntropyIntegral (a n) (range (Fb n)) (Φb n))
        atTop (𝓝 0) :=
    threshold_nested_weighted_score_entropy_tendsto Wb hWb hWb₂ A hA B hB hSub hComp a ha
  have hInt n t : Integrable (F n t) P := by
    unfold F W
    exact ((hz₂.integrable (by norm_num)).const_mul _).indicator (hA n t)
  have hIntb n t : Integrable (Fb n t) P :=
    ((hWb₂ n ⟨P, inferInstance⟩).integrable (by norm_num)).indicator (hA n t)
  have hClose n t x : |F n t x - Fb n t x| ≤ ((n : ℝ)+1)⁻¹ * (Φ n x)^2 := by
    by_cases hx : x ∈ A n t
    · simp only [F, Fb, Φ, indicator_of_mem hx, indicator_of_mem (hSub n t hx), sq_abs]
      exact thresholdTruncate_error_bound (by positivity) _
    · simp only [F, Fb, indicator_of_notMem hx, sub_self, abs_zero]
      positivity
  have hBound : ∃ K : ℝ, ∀ n, (∫ x, (Φ n x)^2 ∂P) ≤ K := by
    obtain ⟨M, hM, hMbd⟩ := hLin.1
    refine ⟨M.toReal, fun n => ?_⟩
    have hb := hMbd n
    rw [← ofReal_integral_eq_lintegral_ofReal (hSq n) (Eventually.of_forall fun _ => sq_nonneg _)] at hb
    exact (ENNReal.ofReal_le_iff_le_toReal hM.ne).1 hb
  obtain ⟨K', hBound⟩ := hBound
  have hLaws (i : ℕ) : HasLaw (X i) P μ := ⟨(hX i).aemeasurable, (hid i).map_eq.trans hLaw⟩
  have hTB : TotallyBounded (Set.univ : Set T) := isCompact_univ.totallyBounded
  have hOsc (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0)) :
      Tendsto (fun n => outerExpectation μ (fun ξ =>
        supNormOver (changingLocalDifferenceClass F n (δ n))
          (empiricalProcess P n (fun i : Fin n => X i.val ξ)))) atTop (𝓝 0) := by
    apply threshold_local_oscillation_transfer X hLaws hX F Fb hInt hIntb Φ hΦ hSq hBound hClose
    exact changingLocalOscillation_tendsto_zero P μ X hX hind hid hLaw Fb Φb hDense hFb hDomb
      hΦb hLinb (fun a _ _ => hJ a) δ (hL2 δ hδ)
  let Y (n : ℕ) (ξ : Ξ) : LinfT T :=
    changingClassEmpiricalProcessLinf P F Φ hDom hLin hF hΦ n (fun i : Fin n => X i.val ξ)
  have hEq n (t : T) : F n t = thresholdLocalScore q z γ (h n) lo t.val := by
    funext x
    by_cases hx : x ∈ A n t
    · simp [F, W, thresholdLocalScore, A, hx]
    · simp [F, W, thresholdLocalScore, A, hx]
  refine ⟨Y, fun n ξ t => ?_, ?_, ?_⟩
  · change changingClassEmpiricalProcessLinf P F Φ hDom hLin hF hΦ n
      (fun i : Fin n => X i.val ξ) t = _
    rw [changingClassEmpiricalProcessLinf_apply, hEq]
  · exact partitionAEC_of_localOscillation P μ X F Φ hDom hLin hF hΦ hTB
      (fun δ _ _ => hOsc δ)
  · apply changingClass_fdd_linfT P μ X hX hind hid hLaw F Φ hDom hLin hF hΦ
    intro s t
    have hs : lo ≤ min s.val t.val := le_min s.property.1 t.property.1
    simpa only [changingCovariance, hEq, max_self, max_eq_left (sub_nonneg.mpr hs)] using
      threshold_local_score_covariance hq hz₂ hzero hf hDensity hD
        (u := lo) (v := s.val) (a := lo) (b := t.val) hfc hfγ hDc hh h0

end Hansen_METRICS.Ch23
