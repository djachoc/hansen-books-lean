import Hansen_METRICS.Ch21.LocalDensity

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Hansen_METRICS.Ch21

/-- ECON Result (21.5 asymptotic bias and variance of sharp RDD estimator).
At a shrinking bandwidth, the offset is uniformly small on every
bounded kernel support. -/
theorem rd_small_bandwidth {x a : ℝ} (ha : 0 ≤ a) {h : ℕ → ℝ}
    (h0 : Tendsto h atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ u : ℝ, |u| ≤ a → dist (x + u * h n) x < δ := by
  have hsmall : ∀ᶠ n : ℕ in atTop, |h n| < δ / (a + 1) := by
    have := (Metric.tendsto_nhds.mp h0) (δ / (a+1)) (by positivity)
    simpa [Real.dist_eq] using this
  filter_upwards [hsmall] with n hn
  intro u hu
  rw [Real.dist_eq, add_sub_cancel_left, abs_mul]
  have hb := mul_le_mul_of_nonneg_right hu (abs_nonneg (h n))
  have hc := (lt_div_iff₀ (show 0 < a+1 by positivity)).mp hn
  nlinarith [abs_nonneg (h n)]

private theorem rd_shift_integral_limit {G g : ℝ → ℝ} {x a : ℝ} {h : ℕ → ℝ} {s : Set ℝ}
    (hG : Measurable G) (hGi : Integrable G) (ha : 0 ≤ a)
    (hGs : ∀ u, a < |u| → G u = 0) (hg : Measurable g) (hgc : ContinuousWithinAt g s x)
    (hs : ∀ᶠ n in atTop, ∀ u, G u ≠ 0 → x + u * h n ∈ s)
    (h0 : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n => ∫ u, G u * g (x + u * h n)) atTop (𝓝 ((∫ u, G u) * g x)) := by
  rw [← integral_mul_const]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun u => ‖G u‖ * (|g x| + 1)) (Eventually.of_forall fun _ => by fun_prop) ?_
    (hGi.norm.mul_const _) ?_
  · obtain ⟨δ, hδ, hnear⟩ := Metric.continuousWithinAt_iff.mp hgc 1 zero_lt_one
    filter_upwards [rd_small_bandwidth (x := x) ha h0 hδ, hs] with n hn hn'
    refine Eventually.of_forall fun u => ?_
    by_cases hu : G u = 0
    · simp [hu]
    have hb : |u| ≤ a := le_of_not_gt fun hlt => hu (hGs u hlt)
    have hv := hnear (hn' u hu) (hn u hb)
    rw [Real.dist_eq] at hv
    have htriangle := abs_sub_abs_le_abs_sub (g (x + u * h n)) (g x)
    rw [norm_mul, Real.norm_eq_abs (g _)]
    exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
  · refine Eventually.of_forall fun u => ?_
    by_cases hu : G u = 0
    · simp [hu]
    refine tendsto_const_nhds.mul (hgc.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩))
    · simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul h0 :
        Tendsto (fun n => u * h n) atTop (𝓝 (u * 0)))
    · exact hs.mono fun n hn => hn u hu

set_option maxHeartbeats 1100000 in
/-- ECON Result (21.5 asymptotic bias and variance of sharp RDD estimator).
The normalized population kernel moment uses only the density on the
side intersecting the bandwidth window. -/
theorem rd_population_kernel_limit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : Measurable X) {s S : Set ℝ} (hs : MeasurableSet s)
    {f g G : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) (hG : Measurable G)
    (hdensity : (P.map X).restrict s =
      (volume.withDensity fun v => ENNReal.ofReal (f v)).restrict s)
    {x a b : ℝ} (ha : 0 ≤ a) (hGb : ∀ u, ‖G u‖ ≤ b)
    (hGs : ∀ u, a < |u| → G u = 0)
    (hfc : ContinuousWithinAt f S x) (hgc : ContinuousWithinAt g S x)
    {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (h0 : Tendsto h atTop (𝓝 0))
    (hLocal : ∀ᶠ n in atTop, ∀ u, G u ≠ 0 → x + u * h n ∈ s ∩ S) :
    Tendsto (fun n => (h n)⁻¹ * ∫ ω, G ((X ω - x) / h n) * g (X ω) ∂P)
      atTop (𝓝 ((∫ u, G u) * (max (f x) 0 * g x))) := by
  let H := fun v => max (f v) 0 * g v
  have hHm : Measurable H := (hf.max measurable_const).mul hg
  have hHc : ContinuousWithinAt H S x := (hfc.max continuousWithinAt_const).mul hgc
  have hInt := Ch19.integrable_compact_weight hG hGs hGb
  have hLim := rd_shift_integral_limit hG hInt ha hGs hHm hHc
    (hLocal.mono fun _ hn u hu => (hn u hu).2) h0
  refine hLim.congr' ?_
  filter_upwards [hLocal] with n hn
  rw [boundary_kernel_integral hX hs hf hg hG hdensity (hh n) (fun u hu => (hn u hu).1),
    ← mul_assoc, inv_mul_cancel₀ (hh n).ne', one_mul]

set_option maxHeartbeats 1600000 in
/-- ECON Result (21.5 asymptotic bias and variance of sharp RDD estimator).
The design kernel weak law with one-sided local density and local
continuity. Arbitrary values of the multiplier off the support are harmless. -/
theorem rd_kernel_sum_limit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ n, Measurable (X n)) (hInd : iIndepFun X P)
    (hID : ∀ i, IdentDistrib (X i) (X 0) P P) {s S : Set ℝ} (hs : MeasurableSet s)
    {f g G : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) (hG : Measurable G)
    (hdensity : (P.map (X 0)).restrict s =
      (volume.withDensity fun v => ENNReal.ofReal (f v)).restrict s)
    {x a b : ℝ} (ha : 0 ≤ a) (hGb : ∀ u, ‖G u‖ ≤ b)
    (hGs : ∀ u, a < |u| → G u = 0)
    (hfc : ContinuousWithinAt f S x) (hgc : ContinuousWithinAt g S x)
    {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (h0 : Tendsto h atTop (𝓝 0))
    (hnh : Tendsto (fun n : ℕ => (n : ℝ) * h n) atTop atTop)
    (hLocal : ∀ᶠ n in atTop, ∀ u, G u ≠ 0 → x + u * h n ∈ s ∩ S) :
    TendstoInMeasure P (Ch19.normalizedKernelSum X h
      (fun n v => G ((v - x) / h n) * g v)) atTop
      (fun _ => (∫ u, G u) * (max (f x) 0 * g x)) := by
  classical
  let good (n : ℕ) : Prop := ∀ u, G u ≠ 0 → ‖g (x + u * h n)‖ ≤ |g x| + 1
  have hgood : ∀ᶠ n in atTop, good n := by
    obtain ⟨δ, hδ, hnear⟩ := Metric.continuousWithinAt_iff.mp hgc 1 zero_lt_one
    filter_upwards [rd_small_bandwidth (x := x) ha h0 hδ, hLocal] with n hn hn'
    intro u hu
    have hb : |u| ≤ a := le_of_not_gt fun hlt => hu (hGs u hlt)
    have hv := hnear (hn' u hu).2 (hn u hb)
    rw [Real.dist_eq] at hv
    have htriangle := abs_sub_abs_le_abs_sub (g (x + u * h n)) (g x)
    rw [Real.norm_eq_abs]
    linarith
  let V (n : ℕ) (v : ℝ) := if good n then G ((v-x)/h n) * g v else 0
  have hVm (n : ℕ) : Measurable (V n) := by
    by_cases hn : good n
    · simp only [V, ite_eq_left hn]
      exact (hG.comp ((measurable_id.sub_const x).div_const _)).mul hg
    · simp only [V, ite_eq_right hn]
      exact measurable_const
  have hb : 0 ≤ b := (norm_nonneg _).trans (hGb 0)
  have hVb (n : ℕ) (v : ℝ) : ‖V n v‖ ≤ b * (|g x| + 1) := by
    by_cases hn : good n
    · simp only [V, ite_eq_left hn, norm_mul]
      by_cases hv : G ((v-x)/h n) = 0
      · simp only [hv, norm_zero, zero_mul]
        positivity
      have heq : x + ((v-x)/h n)*h n = v := by rw [div_mul_cancel₀ _ (hh n).ne']; ring
      have h := hn _ hv
      rw [heq] at h
      exact mul_le_mul (hGb _) h (norm_nonneg _) hb
    · simp only [V, ite_eq_right hn, norm_zero]
      positivity
  have hV2 (n : ℕ) : MemLp (V n ∘ X 0) 2 P :=
    (memLp_top_of_bound ((hVm n).comp (hX 0)).aestronglyMeasurable _
      (Eventually.of_forall fun ω => hVb n (X 0 ω))).mono_exponent le_top
  have hMean := rd_population_kernel_limit (hX 0) hs hf hg hG hdensity ha hGb hGs
    hfc hgc hh h0 hLocal
  have hGb2 (u : ℝ) : ‖G u ^ 2‖ ≤ b ^ 2 := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hGb u) 2
  have hs2 : ∀ᶠ n in atTop, ∀ u, G u ^ 2 ≠ 0 → x + u * h n ∈ s ∩ S :=
    hLocal.mono fun n hn u hu => hn u fun he => hu (by simp [he])
  have hSecond := rd_population_kernel_limit (hX 0) hs hf (hg.pow_const 2)
    (hG.pow_const 2) hdensity ha hGb2 (fun u hu => by simp [hGs u hu])
    hfc (hgc.pow 2) hh h0 hs2
  have hMeanV : Tendsto (fun n => (h n)⁻¹ * ∫ ω, V n (X 0 ω) ∂P) atTop
      (𝓝 ((∫ u, G u) * (max (f x) 0 * g x))) :=
    hMean.congr' (hgood.mono fun n hn => by simp only [V, ite_eq_left hn])
  let C := (∫ u, G u ^ 2) * (max (f x) 0 * g x ^ 2) + 1
  have hSecondV : Tendsto (fun n => (h n)⁻¹ * ∫ ω, V n (X 0 ω) ^ 2 ∂P) atTop
      (𝓝 (C-1)) := by
    have hEq : C-1 = (∫ u, G u ^ 2) * (max (f x) 0 * g x ^ 2) := add_sub_cancel_right _ _
    rw [hEq]
    refine hSecond.congr' (hgood.mono fun n hn => ?_)
    simp only [V, ite_eq_left hn, mul_pow]
  have hSecondB : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, (∫ ω, V n (X 0 ω) ^ 2 ∂P) ≤ C * h n := by
    refine ⟨C, ?_⟩
    have hLt := hSecondV.eventually (Iio_mem_nhds (show C-1<C by linarith))
    filter_upwards [hLt] with n hn
    change (h n)⁻¹ * (∫ ω, V n (X 0 ω) ^ 2 ∂P) < C at hn
    rw [← div_eq_inv_mul, div_lt_iff₀ (hh n)] at hn
    exact hn.le
  have hLim := Ch19.normalizedKernelSum_tendsto hInd hID hh hnh hVm hV2 hMeanV hSecondB
  refine hLim.congr' (hgood.mono fun n hn => ?_) (Eventually.of_forall fun _ => rfl)
  exact Eventually.of_forall fun _ => by simp only [Ch19.normalizedKernelSum, V, ite_eq_left hn]

end Hansen_METRICS.Ch21
