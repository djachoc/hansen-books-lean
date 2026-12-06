import Hansen_METRICS.Ch23.ThresholdLocalDrift
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
Uniform convergence of the local drift.

Nonnegative marked bin sums increase with the upper endpoint. Pointwise
convergence to a continuous drift then implies uniform convergence on
bounded local ranges.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

namespace Hansen_METRICS.Ch23

/-- Pointwise convergence in measure of monotone sample paths to a continuous
deterministic function is uniform in measure on a compact interval. -/
theorem threshold_monotone_uniform_in_measure {Ξ : Type*} [MeasurableSpace Ξ]
    {μ : Measure Ξ} [IsFiniteMeasure μ] {a b : ℝ}
    {F : ℕ → Ξ → ℝ → ℝ} {g : ℝ → ℝ}
    (hm : ∀ n ξ, MonotoneOn (F n ξ) (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hF : ∀ t ∈ Icc a b, TendstoInMeasure μ (fun n ξ => F n ξ t) atTop (fun _ => g t)) :
    ∀ ε > 0, Tendsto (fun n => μ.real {ξ | ∃ t ∈ Icc a b, ε ≤ |F n ξ t - g t|})
      atTop (𝓝 0) := by
  classical
  intro ε hε
  obtain ⟨δ, hδ, hCont⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hg) (ε / 2) (by positivity)
  obtain ⟨S, hS, hFinite, hCover⟩ :=
    (isCompact_Icc (a := a) (b := b)).finite_cover_balls (half_pos hδ)
  let T := hFinite.toFinset
  let L (c : ℝ) := max a (c - δ / 2)
  let U (c : ℝ) := min b (c + δ / 2)
  have hL {c : ℝ} (hc : c ∈ S) : L c ∈ Icc a b := by
    have hcx := hS hc
    have hab := hcx.1.trans hcx.2
    exact ⟨le_max_left _ _, max_le hab (by linarith [hcx.2])⟩
  have hU {c : ℝ} (hc : c ∈ S) : U c ∈ Icc a b := by
    have hcx := hS hc
    have hab := hcx.1.trans hcx.2
    exact ⟨le_min hab (by linarith [hcx.1]), min_le_left _ _⟩
  let bad (n : ℕ) (t : ℝ) := {ξ | ε / 2 ≤ |F n ξ t - g t|}
  have hSingle (t : ℝ) (ht : t ∈ Icc a b) :
      Tendsto (fun n => μ.real (bad n t)) atTop (𝓝 0) := by
    exact (tendstoInMeasure_iff_measureReal_dist.mp (hF t ht) (ε / 2)
      (half_pos hε)).congr fun n => by simp only [bad, Real.dist_eq]
  have hUpper : Tendsto (fun n =>
      ∑ c ∈ T, (μ.real (bad n (L c)) + μ.real (bad n (U c)))) atTop (𝓝 0) := by
    simpa only [zero_add, Finset.sum_const_zero] using
      (tendsto_finsetSum (s := T) fun c hc =>
        (hSingle (L c) (hL (hFinite.mem_toFinset.1 hc))).add
          (hSingle (U c) (hU (hFinite.mem_toFinset.1 hc))))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
    (Eventually.of_forall fun _ => measureReal_nonneg) (Eventually.of_forall fun n => ?_)
  have hsub : {ξ | ∃ t ∈ Icc a b, ε ≤ |F n ξ t - g t|} ⊆
      ⋃ c ∈ T, bad n (L c) ∪ bad n (U c) := by
    rintro ξ ⟨t, ht, hbig⟩
    obtain ⟨c, hc, htc⟩ := mem_iUnion₂.1 (hCover ht)
    simp only [Metric.mem_ball, Real.dist_eq, abs_lt] at htc
    have hl : L c ≤ t := max_le ht.1 (by linarith [htc.1])
    have hu : t ≤ U c := le_min ht.2 (by linarith [htc.2])
    have hdL : dist (L c) t < δ := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hl)]
      linarith [le_max_right a (c - δ / 2), htc.2]
    have hdU : dist (U c) t < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu)]
      linarith [min_le_right b (c + δ / 2), htc.1]
    have hGL := hCont (L c) (hL hc) t ht hdL
    have hGU := hCont (U c) (hU hc) t ht hdU
    rw [Real.dist_eq, abs_lt] at hGL hGU
    refine mem_iUnion₂.2 ⟨c, hFinite.mem_toFinset.2 hc, ?_⟩
    by_contra hout
    have hbL : |F n ξ (L c) - g (L c)| < ε / 2 :=
      lt_of_not_ge fun h => hout (Or.inl h)
    have hbU : |F n ξ (U c) - g (U c)| < ε / 2 :=
      lt_of_not_ge fun h => hout (Or.inr h)
    have hFL := hm n ξ (hL hc) ht hl
    have hFU := hm n ξ ht (hU hc) hu
    rw [abs_lt] at hbL hbU
    apply (not_lt_of_ge hbig)
    rw [abs_lt]
    exact ⟨by linarith [hbL.1, hGL.1], by linarith [hbU.2, hGU.2]⟩
  calc
    _ ≤ μ.real (⋃ c ∈ T, bad n (L c) ∪ bad n (U c)) :=
      measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ c ∈ T, μ.real (bad n (L c) ∪ bad n (U c)) := measureReal_biUnion_finset_le _ _
    _ ≤ _ := Finset.sum_le_sum fun c _ => measureReal_union_le _ _

/-- The nonnegative signal term in the threshold profile has the linear
drift limit uniformly on a bounded local range. -/
theorem threshold_local_conditional_mark_uniform_wlln {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Ξ} [IsProbabilityMeasure μ]
    (X : ℕ → Ξ → Ω) (hX : Measurable (X 0))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hLaw : μ.map (X 0) = P)
    {q z : Ω → ℝ} (hq : Measurable q) (hz : Measurable z) (hz₂ : MemLp z 2 P)
    (hzNonneg : ∀ ω, 0 ≤ z ω)
    {f D : ℝ → ℝ} (hf : Measurable f)
    (hDensity : P.map q = volume.withDensity (fun t => ENNReal.ofReal (f t)))
    (hD : P[z | MeasurableSpace.comap q inferInstance] =ᵐ[P] fun ω => D (q ω))
    {γ a b : ℝ} (hfc : ContinuousAt f γ) (hfγ : 0 ≤ f γ)
    (hDc : ContinuousAt D γ)
    {U : Set ℝ} (hU : U ∈ 𝓝 γ) {C : ℝ} (hC : 0 ≤ C)
    (hLoc : ∀ᵐ ω ∂P, q ω ∈ U →
      P[fun ω => (z ω)^2 | MeasurableSpace.comap q inferInstance] ω ≤ C)
    {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (h0 : Tendsto h atTop (𝓝 0))
    (hnT : Tendsto (fun n : ℕ => (n : ℝ) * h n) atTop atTop) :
    ∀ ε > 0, Tendsto (fun n => μ.real {ξ | ∃ t ∈ Icc a b, ε ≤
      |Ch19.normalizedKernelSum X h (fun n => (thresholdLocalBin q γ (h n) a t).indicator z) n ξ -
        (t-a) * f γ * D γ|}) atTop (𝓝 0) := by
  apply threshold_monotone_uniform_in_measure
  · intro n ξ s _ t _ hst
    unfold Ch19.normalizedKernelSum
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr
      (mul_nonneg (Nat.cast_nonneg n) (hh n).le))
    refine Finset.sum_le_sum fun i _ => ?_
    let w := X i.val ξ
    change (thresholdLocalBin q γ (h n) a s).indicator z w ≤
      (thresholdLocalBin q γ (h n) a t).indicator z w
    by_cases hws : w ∈ thresholdLocalBin q γ (h n) a s
    · have hwt : w ∈ thresholdLocalBin q γ (h n) a t := ⟨hws.1, hws.2.trans_le hst⟩
      simp only [indicator_of_mem hws, indicator_of_mem hwt, le_rfl]
    · rw [indicator_of_notMem hws]
      exact indicator_nonneg (fun x _ => hzNonneg x) w
  · have hc : Continuous (fun t : ℝ => (t-a) * f γ * D γ) := by fun_prop
    exact hc.continuousOn
  · intro t ht
    exact threshold_local_conditional_mark_wlln X hX hind hid hLaw hq hz hz₂ hf hDensity hD
      ht.1 hfc hfγ hDc hU hC hLoc hh h0 hnT

end Hansen_METRICS.Ch23
