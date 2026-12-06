import Hansen_METRICS.Ch19.KernelModel
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.CondVar
import StatLean.AsymptoticStatistics.ForMathlib.MeanVarConvergence
import Mathlib.Tactic

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Hansen_METRICS.Ch19

/-- ECON Theorem 19.8. Normalized sample sum of a triangular array of kernels. -/
def normalizedKernelSum {Ω Z : Type*} (Zs : ℕ → Ω → Z)
    (h : ℕ → ℝ) (V : ℕ → Z → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ((n : ℝ) * h n)⁻¹ * ∑ i : Fin n, V n (Zs i ω)

/-- ECON Theorem 19.1. The normalized expectation of the kernel sum under the
common marginal law. -/
theorem normalizedKernelSum_expectation {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P] {Zs : ℕ → Ω → Z}
    (hZid : ∀ i, IdentDistrib (Zs i) (Zs 0) P P) {h : ℕ → ℝ}
    {V : ℕ → Z → ℝ} {n : ℕ} (hn : 0 < n) (hh : h n ≠ 0) (hV : Measurable (V n))
    (hi : Integrable (V n ∘ Zs 0) P) :
    (∫ ω, normalizedKernelSum Zs h V n ω ∂P) =
      (h n)⁻¹ * ∫ ω, V n (Zs 0 ω) ∂P := by
  change (∫ ω, ((n : ℝ) * h n)⁻¹ * ∑ i : Fin n, V n (Zs i ω) ∂P) = _
  rw [integral_const_mul, integral_finsetSum _]
  · have heq : ∀ i : Fin n, (∫ ω, V n (Zs i ω) ∂P) = ∫ ω, V n (Zs 0 ω) ∂P :=
      fun i => ((hZid i).comp hV).integral_eq
    simp_rw [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [(Nat.cast_ne_zero.mpr hn.ne' : (n : ℝ) ≠ 0), hh]
  · exact fun i _ => ((hZid i).symm.comp hV).integrable_snd hi

/-- ECON Theorem 19.1. Row-wise independence gives the exact variance of the
normalized kernel sum. -/
theorem normalizedKernelSum_variance {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P] {Zs : ℕ → Ω → Z}
    (hZ : iIndepFun Zs P) (hZid : ∀ i, IdentDistrib (Zs i) (Zs 0) P P) {h : ℕ → ℝ}
    {V : ℕ → Z → ℝ} {n : ℕ} (hn : 0 < n) (hh : h n ≠ 0) (hV : Measurable (V n))
    (hi : MemLp (V n ∘ Zs 0) 2 P) :
    variance (normalizedKernelSum Zs h V n) P = variance (V n ∘ Zs 0) P / ((n : ℝ) * h n ^ 2) := by
  let Y : Fin n → Ω → ℝ := fun i => V n ∘ Zs i
  have hY (i : Fin n) : IdentDistrib (Y i) (V n ∘ Zs 0) P P := (hZid i).comp hV
  have hm (i : Fin n) : MemLp (Y i) 2 P := (hY i).symm.memLp_snd hi
  have hsum : normalizedKernelSum Zs h V n =
      fun ω => ((n : ℝ) * h n)⁻¹ * (∑ i : Fin n, Y i) ω := by
    funext ω
    simp [normalizedKernelSum, Y]
  have hp : Set.Pairwise (↑(Finset.univ : Finset (Fin n))) fun i j => IndepFun (Y i) (Y j) P := by
    intro i _ j _ hij
    exact (hZ.indepFun (fun h => hij (Fin.ext h))).comp hV hV
  rw [hsum, variance_const_mul, IndepFun.variance_sum (fun i _ => hm i) hp]
  simp_rw [(fun i : Fin n => (hY i).variance_eq), Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [(Nat.cast_ne_zero.mpr hn.ne' : (n : ℝ) ≠ 0), hh]

/-- ECON Theorem 19.8. The row-wise iid kernel weak law from the normalized
population first moment and an order-bandwidth second moment. -/
theorem normalizedKernelSum_tendsto {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P] {Zs : ℕ → Ω → Z}
    (hZ : iIndepFun Zs P)
    (hZid : ∀ i, IdentDistrib (Zs i) (Zs 0) P P) {h : ℕ → ℝ}
    (hh : ∀ n, 0 < h n) (hnh : Tendsto (fun n : ℕ => (n : ℝ) * h n) atTop atTop)
    {V : ℕ → Z → ℝ} (hV : ∀ n, Measurable (V n))
    (hV2 : ∀ n, MemLp (V n ∘ Zs 0) 2 P) {a : ℝ}
    (hmean : Tendsto (fun n => (h n)⁻¹ * ∫ ω, V n (Zs 0 ω) ∂P) atTop (𝓝 a))
    (hsecond : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      (∫ ω, V n (Zs 0 ω) ^ 2 ∂P) ≤ C * h n) :
    TendstoInMeasure P (normalizedKernelSum Zs h V) atTop (fun _ => a) := by
  let Y : (n : ℕ) → Fin n → Ω → ℝ := fun n i => V n ∘ Zs i
  have hid : ∀ n (i : Fin n), IdentDistrib (Y n i) (V n ∘ Zs 0) P P :=
    fun n i => (hZid i).comp (hV n)
  have hmem : ∀ n (i : Fin n), MemLp (Y n i) 2 P :=
    fun n i => (hid n i).symm.memLp_snd (hV2 n)
  have hs : ∀ n, normalizedKernelSum Zs h V n =
      fun ω => ((n : ℝ) * h n)⁻¹ * (∑ i : Fin n, Y n i) ω := by
    intro n
    funext ω
    simp [normalizedKernelSum, Y]
  have hnonzero : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop 0
  apply AsymptoticStatistics.tendstoInMeasure_of_tendsto_mean_of_tendsto_variance
  · intro n
    simpa only [hs, Finset.sum_apply] using
      (memLp_finsetSum Finset.univ (fun i _ => hmem n i)).const_mul (((n : ℝ) * h n)⁻¹)
  · refine hmean.congr' ?_
    filter_upwards [hnonzero] with n hn
    exact (normalizedKernelSum_expectation hZid hn (hh n).ne' (hV n)
      ((hV2 n).integrable one_le_two)).symm
  · have hvar : ∀ n, 0 < n → variance (normalizedKernelSum Zs h V n) P =
        variance (V n ∘ Zs 0) P / ((n : ℝ) * h n ^ 2) := fun n hn =>
      normalizedKernelSum_variance hZ hZid hn (hh n).ne' (hV n) (hV2 n)
    obtain ⟨C, hC⟩ := hsecond
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun n : ℕ => C / ((n : ℝ) * h n)) atTop (𝓝 0) from
        tendsto_const_nhds.div_atTop hnh) (Eventually.of_forall fun n => variance_nonneg _ _) ?_
    filter_upwards [hC, hnonzero] with n hnC hn
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [hvar n hn, div_le_iff₀ (mul_pos hn' (pow_pos (hh n) 2))]
    have hs0 : (n : ℝ) * h n ≠ 0 := (mul_pos hn' (hh n)).ne'
    have heq : C / ((n : ℝ) * h n) * ((n : ℝ) * h n ^ 2) = C * h n := by
      field_simp [hs0, (hh n).ne', (Nat.cast_ne_zero.mpr hn.ne' : (n : ℝ) ≠ 0)]
    rw [heq, variance_eq_sub (hV2 n)]
    exact (sub_le_self _ (sq_nonneg _)).trans hnC

private theorem shift_integral_limit_within {G g : ℝ → ℝ} {x r : ℝ} {h : ℕ → ℝ} {s : Set ℝ}
    (hG : Measurable G) (hGi : Integrable G) (hr : 0 ≤ r)
    (hGs : ∀ u, r < |u| → G u = 0) (hg : Measurable g) (hgc : ContinuousWithinAt g s x)
    (hs : ∀ n u, G u ≠ 0 → x + u * h n ∈ s)
    (hh : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n => ∫ u, G u * g (x + u * h n)) atTop (𝓝 ((∫ u, G u) * g x)) := by
  rw [← integral_mul_const]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun u => ‖G u‖ * (|g x| + 1)) (Eventually.of_forall fun _ => by fun_prop) ?_
    (hGi.norm.mul_const _) ?_
  · obtain ⟨δ, hδ, hnear⟩ := Metric.continuousWithinAt_iff.mp hgc 1 zero_lt_one
    have hsmall : ∀ᶠ n : ℕ in atTop, |h n| < δ / (r + 1) := by
      have := (Metric.tendsto_nhds.mp hh) (δ / (r + 1)) (by positivity)
      simpa [Real.dist_eq] using this
    filter_upwards [hsmall] with n hn
    refine Eventually.of_forall fun u => ?_
    by_cases hu : G u = 0
    · simp [hu]
    have hclose : dist (x + u * h n) x < δ := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_mul]
      have hbound : |u| * |h n| ≤ r * |h n| :=
        mul_le_mul_of_nonneg_right (le_of_not_gt fun h => hu (hGs u h)) (abs_nonneg _)
      have hlt : (r + 1) * |h n| < δ := by
        have := (lt_div_iff₀ (show 0 < r + 1 by positivity)).mp hn
        simpa [mul_comm] using this
      nlinarith [abs_nonneg (h n)]
    have hv := hnear (hs n u hu) hclose
    rw [Real.dist_eq] at hv
    have htriangle := abs_sub_abs_le_abs_sub (g (x + u * h n)) (g x)
    rw [norm_mul, Real.norm_eq_abs (g _)]
    exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
  · refine Eventually.of_forall fun u => ?_
    by_cases hu : G u = 0
    · simp [hu]
    refine tendsto_const_nhds.mul (hgc.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩))
    · simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hh :
        Tendsto (fun n => u * h n) atTop (𝓝 (u * 0)))
    · exact Eventually.of_forall fun n => hs n u hu

/-- ECON Theorem 19.1. Interior substitution and dominated convergence for
bounded-support kernel moments. -/
theorem shift_integral_limit {G g : ℝ → ℝ} {x r : ℝ} {h : ℕ → ℝ}
    (hG : Measurable G) (hGi : Integrable G) (hr : 0 ≤ r)
    (hGs : ∀ u, r < |u| → G u = 0) (hg : Measurable g) (hgc : ContinuousAt g x)
    (hh : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n => ∫ u, G u * g (x + u * h n)) atTop (𝓝 ((∫ u, G u) * g x)) :=
  shift_integral_limit_within hG hGi hr hGs hg hgc.continuousWithinAt (fun _ _ _ => mem_univ _) hh

private theorem scaling_integral {G g : ℝ → ℝ} {x b : ℝ} (hb : 0 < b) :
    (∫ v, G ((v - x) / b) * g v) = b * ∫ u, G u * g (x + u * b) := by
  let T := fun v => G ((v - x) / b) * g v
  have heq : (fun u => G u * g (x + u * b)) = fun u => T (x + u * b) := by
    funext u
    simp [T, hb.ne']
  rw [heq]
  have hsc := Measure.integral_comp_mul_right (fun v => T (x + v)) b
  rw [abs_of_pos (inv_pos.mpr hb)] at hsc
  change (∫ u, T (x + u * b)) = b⁻¹ * ∫ v, T (x + v) at hsc
  rw [hsc, ← mul_assoc, mul_inv_cancel₀ hb.ne', one_mul]
  exact (integral_add_left_eq_self T x).symm

/-- ECON Theorem 19.1. The normalized design-population kernel integral after
the kernel change of variables. -/
theorem mean_with_density {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {f : ℝ → ℝ} (hX : Measurable X) (hf : Measurable f)
    (hf0 : ∀ v, 0 ≤ f v)
    (hD : P.map X = volume.withDensity (fun v => ENNReal.ofReal (f v)))
    {g G : ℝ → ℝ} (hg : Measurable g) (hG : Measurable G) {x b : ℝ} (hb : 0 < b) :
    (∫ ω, G ((X ω - x) / b) * g (X ω) ∂P) =
      b * ∫ u, G u * (f * g) (x + u * b) := by
  let A := fun v => G ((v - x) / b) * g v
  have hA : Measurable A := by fun_prop
  change (∫ ω, A (X ω) ∂P) = _
  rw [← integral_map hX.aemeasurable hA.aestronglyMeasurable, hD,
    integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) A]
  calc
    _ = ∫ v, G ((v - x) / b) * (f * g) v := by
      apply integral_congr_ae
      exact Eventually.of_forall fun v => by
        simp only [A, ENNReal.toReal_ofReal (hf0 v), smul_eq_mul, Pi.mul_apply]
        ring
    _ = _ := scaling_integral hb

/-- ECON Theorem 19.8. A bounded measurable kernel with compact support is integrable. -/
theorem integrable_compact_weight {G : ℝ → ℝ} (hG : Measurable G) {r B : ℝ}
    (hGs : ∀ u, r < |u| → G u = 0) (hGb : ∀ u, ‖G u‖ ≤ B) : Integrable G := by
  let I := Icc (-r) r
  have hcut : I.indicator G = G := by
    funext u
    by_cases hu : u ∈ I
    · simp [hu]
    · have hru : r < |u| := lt_of_not_ge (fun h => hu (abs_le.mp h))
      simp [hu, hGs u hru]
  have hB : Integrable (I.indicator (fun _ : ℝ => B)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const measure_Icc_lt_top.ne)
  apply hB.mono' hG.aestronglyMeasurable
  rw [← hcut]
  refine Eventually.of_forall fun u => ?_
  by_cases hu : u ∈ I
  · simpa only [indicator_of_mem hu] using hGb u
  · simp [hu]

/-- ECON Theorem 19.6. One-sided design-kernel weak law. The observations used
by the kernel lie in the region where the density and multiplier are continuous. -/
theorem designKernelSum_tendstoWithin {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Zs : ℕ → Ω → ℝ × ℝ}
    {x r B : ℝ} {f m σ₂ G g : ℝ → ℝ} {h : ℕ → ℝ} {s : Set ℝ}
    (hS : RegressionSample19 P Zs f m σ₂) (hh : ∀ n, 0 < h n)
    (h0 : Tendsto h atTop (𝓝 0)) (hnh : Tendsto (fun n : ℕ => (n : ℝ) * h n) atTop atTop)
    (hfc : ContinuousWithinAt f s x) (hG : Measurable G) (hr : 0 ≤ r)
    (hGs : ∀ u, r < |u| → G u = 0) (hGb : ∀ u, ‖G u‖ ≤ B)
    (hs : ∀ n u, G u ≠ 0 → x + u * h n ∈ s) (hg : Measurable g)
    (hgc : ContinuousWithinAt g s x) :
    TendstoInMeasure P (normalizedKernelSum Zs h
      (fun n z => G ((z.1 - x) / h n) * g z.1)) atTop (fun _ => (∫ u, G u) * (f x * g x)) := by
  let T := fun v => max (g x - 1) (min (g x + 1) (g v))
  have hTm : Measurable T := by dsimp [T]; fun_prop
  have hTc : ContinuousWithinAt T s x := by
    dsimp [T]
    exact continuousWithinAt_const.max (continuousWithinAt_const.min hgc)
  have hT : ∀ v, |g v - g x| < 1 → T v = g v := by
    intro v hv
    rw [abs_lt] at hv
    dsimp [T]
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  have hTx : T x = g x := hT x (by simp)
  let X := fun ω => (Zs 0 ω).1
  let V := fun (n : ℕ) (z : ℝ × ℝ) => G ((z.1 - x) / h n) * T z.1
  have hX : Measurable X := measurable_fst.comp (hS.measurable_pair 0)
  have hV (n : ℕ) : Measurable (V n) := by dsimp [V]; fun_prop
  have hVlp (n : ℕ) : MemLp (V n ∘ Zs 0) 2 P := by
    refine (memLp_top_of_bound ((hV n).comp (hS.measurable_pair 0)).aestronglyMeasurable
      (B * (|g x| + 1)) (Eventually.of_forall fun ω => ?_)).mono_exponent le_top
    change ‖G ((X ω - x) / h n) * T (X ω)‖ ≤ _
    have hB : 0 ≤ B := (norm_nonneg (G 0)).trans (hGb 0)
    rw [norm_mul]
    refine mul_le_mul (hGb _) ?_ (norm_nonneg _) hB
    rw [Real.norm_eq_abs, abs_le]
    have h₁ : g x - 1 ≤ T (X ω) := le_max_left _ _
    have h₂ : T (X ω) ≤ g x + 1 := max_le (by linarith) (min_le_left _ _)
    exact ⟨by linarith [neg_le_abs (g x)], by linarith [le_abs_self (g x)]⟩
  have hGi := integrable_compact_weight hG hGs hGb
  have hG₂i : Integrable (fun u => G u ^ 2) := integrable_compact_weight (r := r) (hG.pow_const 2)
    (fun u hu => by simp [hGs u hu]) (fun u => by
      simpa [norm_pow] using (pow_le_pow_left₀ (norm_nonneg (G u)) (hGb u) 2))
  have hlim : Tendsto (fun n => (h n)⁻¹ * ∫ ω, V n (Zs 0 ω) ∂P) atTop
      (𝓝 ((∫ u, G u) * (f x * T x))) := by
    have hEq (n : ℕ) : (h n)⁻¹ * (∫ ω, V n (Zs 0 ω) ∂P) =
        ∫ u, G u * (f * T) (x + u * h n) := by
      change (h n)⁻¹ * (∫ ω, G ((X ω - x) / h n) * T (X ω) ∂P) = _
      rw [mean_with_density hX hS.density_measurable hS.density_nonnegative hS.density hTm hG (hh n),
        ← mul_assoc, inv_mul_cancel₀ (hh n).ne', one_mul]
    simpa only [hEq, Pi.mul_apply] using
      shift_integral_limit_within hG hGi hr hGs (hS.density_measurable.mul hTm) (hfc.mul hTc) hs h0
  have h₂lim : Tendsto (fun n => (h n)⁻¹ * ∫ ω, V n (Zs 0 ω) ^ 2 ∂P) atTop
      (𝓝 ((∫ u, G u ^ 2) * (f x * T x ^ 2))) := by
    have hEq (n : ℕ) : (h n)⁻¹ * (∫ ω, V n (Zs 0 ω) ^ 2 ∂P) =
        ∫ u, G u ^ 2 * (f * fun v => T v ^ 2) (x + u * h n) := by
      change (h n)⁻¹ * (∫ ω, (G ((X ω - x) / h n) * T (X ω)) ^ 2 ∂P) = _
      simp_rw [mul_pow]
      rw [mean_with_density hX hS.density_measurable hS.density_nonnegative hS.density
        (hTm.pow_const 2) (hG.pow_const 2) (hh n), ← mul_assoc, inv_mul_cancel₀ (hh n).ne', one_mul]
    simpa only [hEq, Pi.mul_apply] using shift_integral_limit_within (hG.pow_const 2) hG₂i hr
      (fun u hu => by simp [hGs u hu]) (hS.density_measurable.mul (hTm.pow_const 2))
      (hfc.mul (hTc.pow 2)) (fun n u hu => hs n u (fun h => hu (by simp [h]))) h0
  let a := (∫ u, G u ^ 2) * (f x * T x ^ 2)
  have hav : ∀ᶠ n in atTop, (h n)⁻¹ * (∫ ω, V n (Zs 0 ω) ^ 2 ∂P) < a + 1 :=
    h₂lim.eventually (p := fun u => u < a + 1) (Iio_mem_nhds (by dsimp [a]; linarith))
  have hB₂ : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      (∫ ω, V n (Zs 0 ω) ^ 2 ∂P) ≤ C * h n := ⟨a + 1, hav.mono fun n hn => by
        rw [← div_eq_inv_mul, div_lt_iff₀ (hh n)] at hn
        exact hn.le⟩
  have hsum := normalizedKernelSum_tendsto hS.independent hS.ident_distrib hh hnh hV hVlp hlim hB₂
  rw [hTx] at hsum
  refine hsum.congr' ?_ EventuallyEq.rfl
  obtain ⟨δ, hδ, hn⟩ := Metric.continuousWithinAt_iff.mp hgc 1 zero_lt_one
  have hsmall : ∀ᶠ n : ℕ in atTop, h n < δ / (r + 1) := h0.eventually (Iio_mem_nhds (by positivity))
  filter_upwards [hsmall] with n hn'
  refine Eventually.of_forall fun ω => ?_
  unfold normalizedKernelSum
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  let u := ((Zs i ω).1 - x) / h n
  change G u * T (Zs i ω).1 = G u * g (Zs i ω).1
  by_cases hu : G u = 0
  · simp [hu]
  have heq : (Zs i ω).1 = x + u * h n := by
    dsimp [u]
    rw [div_mul_cancel₀ _ (hh n).ne']
    ring
  have hdist : dist (Zs i ω).1 x < δ := by
    rw [heq, Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos (hh n)]
    have hb := mul_le_mul_of_nonneg_right (le_of_not_gt fun h => hu (hGs _ h)) (hh n).le
    have hlt := (lt_div_iff₀ (show 0 < r + 1 by positivity)).mp hn'
    nlinarith [hh n]
  have hs' : (Zs i ω).1 ∈ s := by rw [heq]; exact hs n u hu
  rw [hT _ (by simpa [Real.dist_eq] using hn hs' hdist)]

/-- ECON Theorem 19.8. A design-measurable multiplier can be integrated against
the conditional mean of the response. -/
theorem local_weighted_integral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X W : Ω → ℝ} (hX : Measurable X)
    {g A : ℝ → ℝ} (hA : Measurable A) (hW : Integrable W P)
    (hprod : Integrable (fun ω => A (X ω) * W ω) P)
    (hCEF : P[W | MeasurableSpace.comap X inferInstance] =ᵐ[P] g ∘ X) :
    (∫ ω, A (X ω) * W ω ∂P) = ∫ ω, A (X ω) * g (X ω) ∂P := by
  have hXm : @Measurable Ω ℝ (MeasurableSpace.comap X inferInstance) inferInstance X :=
    measurable_iff_comap_le.mpr le_rfl
  have hpull := condExp_mul_of_stronglyMeasurable_left (hA.comp hXm).stronglyMeasurable hprod hW
  rw [← integral_condExp hX.comap_le (f := fun ω => A (X ω) * W ω)]
  exact integral_congr_ae (hpull.trans (hCEF.mono fun ω hω => by
    simpa only [Pi.mul_apply, Function.comp_apply] using congrArg (A (X ω) * ·) hω))

/-- ECON Theorem 19.8. Kernel moments of a response with continuous local
conditional first and second moments converge to the matching population moments. -/
theorem weightedKernelSum_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Zs : ℕ → Ω → ℝ × ℝ}
    (hZ : iIndepFun Zs P) (hZid : ∀ i, IdentDistrib (Zs i) (Zs 0) P P)
    (hZm : ∀ i, Measurable (Zs i))
    {x r B : ℝ} {f G : ℝ → ℝ} {h : ℕ → ℝ}
    (hh : ∀ n, 0 < h n) (h0 : Tendsto h atTop (𝓝 0))
    (hnh : Tendsto (fun n : ℕ => (n : ℝ) * h n) atTop atTop)
    (hf : Measurable f) (hf0 : ∀ v, 0 ≤ f v) (hfc : ContinuousAt f x)
    (hD : P.map (fun ω => (Zs 0 ω).1) = volume.withDensity (fun v => ENNReal.ofReal (f v)))
    (hG : Measurable G) (hr : 0 ≤ r) (hGs : ∀ u, r < |u| → G u = 0)
    (hGb : ∀ u, ‖G u‖ ≤ B) {W : ℝ × ℝ → ℝ} (hW : Measurable W)
    (hW2 : MemLp (W ∘ Zs 0) 2 P) {g₁ g₂ : ℝ → ℝ}
    (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    (hg₁c : ContinuousAt g₁ x) (hg₂c : ContinuousAt g₂ x)
    (hcef₁ : P[W ∘ Zs 0 | MeasurableSpace.comap (fun ω => (Zs 0 ω).1) inferInstance] =ᵐ[P]
      fun ω => g₁ (Zs 0 ω).1)
    (hcef₂ : P[fun ω => W (Zs 0 ω) ^ 2 |
      MeasurableSpace.comap (fun ω => (Zs 0 ω).1) inferInstance] =ᵐ[P]
      fun ω => g₂ (Zs 0 ω).1) :
    TendstoInMeasure P (normalizedKernelSum Zs h
      (fun n z => G ((z.1 - x) / h n) * W z)) atTop (fun _ => (∫ u, G u) * (f x * g₁ x)) := by
  let X := fun ω => (Zs 0 ω).1
  let V := fun (n : ℕ) (z : ℝ × ℝ) => G ((z.1 - x) / h n) * W z
  have hX : Measurable X := measurable_fst.comp (hZm 0)
  have hV : ∀ n, Measurable (V n) := fun n => by dsimp [V]; fun_prop
  have hV2 : ∀ n, MemLp (V n ∘ Zs 0) 2 P := by
    intro n
    refine (hW2.const_mul B).mono ((hV n).comp (hZm 0)).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    change ‖G ((X ω - x) / h n) * W (Zs 0 ω)‖ ≤ ‖B * W (Zs 0 ω)‖
    have hB : 0 ≤ B := (norm_nonneg (G 0)).trans (hGb 0)
    rw [norm_mul, norm_mul, Real.norm_eq_abs B, abs_of_nonneg hB]
    exact mul_le_mul_of_nonneg_right (hGb _) (norm_nonneg _)
  have hGi := integrable_compact_weight hG hGs hGb
  have hG₂i : Integrable (fun u => G u ^ 2) := integrable_compact_weight (r := r) (hG.pow_const 2)
    (fun u hu => by simp [hGs u hu]) (fun u => by
      simpa [norm_pow] using (pow_le_pow_left₀ (norm_nonneg (G u)) (hGb u) 2))
  apply normalizedKernelSum_tendsto hZ hZid hh hnh hV hV2
  · have heq : ∀ n, (h n)⁻¹ * (∫ ω, V n (Zs 0 ω) ∂P) =
        ∫ u, G u * (f * g₁) (x + u * h n) := by
      intro n
      change (h n)⁻¹ * (∫ ω, G ((X ω - x) / h n) * (W ∘ Zs 0) ω ∂P) = _
      rw [local_weighted_integral hX (by fun_prop : Measurable fun v => G ((v - x) / h n))
        (hW2.integrable one_le_two) ((hV2 n).integrable one_le_two) hcef₁,
        mean_with_density hX hf hf0 hD hg₁ hG (hh n), ← mul_assoc,
        inv_mul_cancel₀ (hh n).ne', one_mul]
    simpa only [heq, Pi.mul_apply] using shift_integral_limit hG hGi hr hGs (hf.mul hg₁) (hfc.mul hg₁c) h0
  · have heq : ∀ n, (h n)⁻¹ * (∫ ω, V n (Zs 0 ω) ^ 2 ∂P) =
        ∫ u, G u ^ 2 * (f * g₂) (x + u * h n) := by
      intro n
      have hpt : (fun ω => V n (Zs 0 ω) ^ 2) =
          fun ω => (G ((X ω - x) / h n)) ^ 2 * W (Zs 0 ω) ^ 2 := by
        funext ω
        dsimp [V, X]
        ring
      rw [hpt]
      change (h n)⁻¹ * (∫ ω, (G ((X ω - x) / h n)) ^ 2 * (W ∘ Zs 0) ω ^ 2 ∂P) = _
      rw [local_weighted_integral hX
        (by fun_prop : Measurable fun v => (G ((v - x) / h n)) ^ 2)
        hW2.integrable_sq (hpt ▸ (hV2 n).integrable_sq) hcef₂,
        mean_with_density hX hf hf0 hD hg₂ (hG.pow_const 2) (hh n), ← mul_assoc,
        inv_mul_cancel₀ (hh n).ne', one_mul]
    have hlim : Tendsto (fun n => (h n)⁻¹ * ∫ ω, V n (Zs 0 ω) ^ 2 ∂P) atTop
        (𝓝 ((∫ u, G u ^ 2) * (f x * g₂ x))) := by
      simp_rw [heq]
      exact shift_integral_limit (hG.pow_const 2) hG₂i hr
        (fun u hu => by simp [hGs u hu]) (hf.mul hg₂) (hfc.mul hg₂c) h0
    let a := (∫ u, G u ^ 2) * (f x * g₂ x)
    have hb : ∀ᶠ n in atTop, (h n)⁻¹ * (∫ ω, V n (Zs 0 ω) ^ 2 ∂P) < a + 1 := by
      exact hlim.eventually (p := fun v => v < a + 1) (Iio_mem_nhds (by dsimp [a]; linarith))
    refine ⟨a + 1, hb.mono ?_⟩
    intro n hn
    rw [← div_eq_inv_mul, div_lt_iff₀ (hh n)] at hn
    exact hn.le

/-- ECON Theorem 19.8. Convergence in probability is preserved by pairing. -/
theorem tendstoInMeasure_pair {Ω E F : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] [PseudoMetricSpace F] {P : Measure Ω}
    {U : ℕ → Ω → E} {V : ℕ → Ω → F} {u : E} {v : F}
    (hU : TendstoInMeasure P U atTop (fun _ => u))
    (hV : TendstoInMeasure P V atTop (fun _ => v)) :
    TendstoInMeasure P (fun n ω => (U n ω, V n ω)) atTop (fun _ => (u, v)) := by
  rw [tendstoInMeasure_iff_dist] at hU hV ⊢
  intro ε hε
  have hlim := (hU ε hε).add (hV ε hε)
  rw [zero_add] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => zero_le) (fun n => ?_)
  rw [show {ω | ε ≤ dist (U n ω, V n ω) (u, v)} =
      {ω | ε ≤ dist (U n ω) u} ∪ {ω | ε ≤ dist (V n ω) v} by
        ext ω
        simp [Prod.dist_eq, le_max_iff]]
  exact measure_union_le _ _

/-- ECON Theorem 19.8. The continuous mapping theorem in probability for a
deterministic limit. -/
theorem tendstoInMeasure_continuousAt {Ω E F : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] [PseudoMetricSpace F] {P : Measure Ω} {U : ℕ → Ω → E} {u : E}
    (hU : TendstoInMeasure P U atTop (fun _ => u)) {g : E → F} (hg : ContinuousAt g u) :
    TendstoInMeasure P (fun n ω => g (U n ω)) atTop (fun _ => g u) := by
  rw [tendstoInMeasure_iff_dist] at hU ⊢
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp hg ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hU δ hδ)
    (fun _ => zero_le) (fun n => measure_mono ?_)
  intro ω hω
  exact le_of_not_gt (fun h => not_lt_of_ge hω (hd h))

/-- ECON Theorem 19.8. The conditional raw second moment combines the squared
regression mean with the conditional residual variance. -/
theorem response_second_moment {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Zs : ℕ → Ω → ℝ × ℝ} {f m σ₂ : ℝ → ℝ}
    (hS : RegressionSample19 P Zs f m σ₂) :
    P[(fun ω => (Zs 0 ω).2 ^ 2) | MeasurableSpace.comap (fun ω => (Zs 0 ω).1) inferInstance]
      =ᵐ[P] fun ω => m (Zs 0 ω).1 ^ 2 + σ₂ (Zs 0 ω).1 := by
  let X := fun ω => (Zs 0 ω).1
  let Y := fun ω => (Zs 0 ω).2
  have hX : Measurable X := measurable_fst.comp (hS.measurable_pair 0)
  have hcond : P[Y | MeasurableSpace.comap X inferInstance] =ᵐ[P] fun ω => m (X ω) :=
    hS.regression_mean
  have hvar : Var[Y; P | MeasurableSpace.comap X inferInstance] =ᵐ[P] fun ω => σ₂ (X ω) := by
    unfold condVar
    refine (condExp_congr_ae (m := MeasurableSpace.comap X inferInstance)
      (hcond.mono fun ω hω => ?_)).trans hS.residual_variance
    change (Y ω - (P[Y | MeasurableSpace.comap X inferInstance]) ω) ^ 2 = (Y ω - m (X ω)) ^ 2
    rw [hω]
  filter_upwards [hvar, condVar_ae_eq_condExp_sq_sub_sq_condExp hX.comap_le hS.response_L2,
    hcond] with ω hω hv hm
  change (P[Y ^ 2 | MeasurableSpace.comap X inferInstance]) ω = m (X ω) ^ 2 + σ₂ (X ω)
  change (Var[Y; P | MeasurableSpace.comap X inferInstance]) ω =
    (P[Y ^ 2 | MeasurableSpace.comap X inferInstance]) ω -
      (P[Y | MeasurableSpace.comap X inferInstance]) ω ^ 2 at hv
  rw [hm, hω] at hv
  linarith

/-- ECON Theorem 19.8. A locally continuous design multiplier is sufficient
for the kernel moment weak law, even if it is unbounded away from `x`. -/
theorem designKernelSum_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Zs : ℕ → Ω → ℝ × ℝ}
    {x r B : ℝ} {f m σ₂ G g : ℝ → ℝ} {h : ℕ → ℝ} {N : Set ℝ}
    (hS : RegressionSample19 P Zs f m σ₂) (hA : Assumption19_1 h x N f m σ₂)
    (hG : Measurable G) (hr : 0 ≤ r) (hGs : ∀ u, r < |u| → G u = 0)
    (hGb : ∀ u, ‖G u‖ ≤ B) (hg : Measurable g) (hgc : ContinuousAt g x) :
    TendstoInMeasure P (normalizedKernelSum Zs h
      (fun n z => G ((z.1 - x) / h n) * g z.1)) atTop (fun _ => (∫ u, G u) * (f x * g x)) := by
  let T := fun v => max (g x - 1) (min (g x + 1) (g v))
  have hTm : Measurable T := by dsimp [T]; fun_prop
  have hTc : ContinuousAt T x := by dsimp [T]; exact continuousAt_const.max (continuousAt_const.min hgc)
  have hT : ∀ v, |g v - g x| < 1 → T v = g v := by
    intro v hv
    rw [abs_lt] at hv
    dsimp [T]
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  let X := fun ω => (Zs 0 ω).1
  have hX : Measurable X := measurable_fst.comp (hS.measurable_pair 0)
  have hTx : T x = g x := hT x (by simp)
  have hTlp : MemLp (T ∘ X) 2 P := by
    refine (memLp_top_of_bound (hTm.comp hX).aestronglyMeasurable (|g x| + 1)
      (Eventually.of_forall fun ω => ?_)).mono_exponent le_top
    change ‖T (X ω)‖ ≤ |g x| + 1
    rw [Real.norm_eq_abs, abs_le]
    have h₁ : g x - 1 ≤ T (X ω) := le_max_left _ _
    have h₂ : T (X ω) ≤ g x + 1 := max_le (by linarith) (min_le_left _ _)
    exact ⟨by linarith [neg_le_abs (g x)], by linarith [le_abs_self (g x)]⟩
  have hXm : @Measurable Ω ℝ (MeasurableSpace.comap X inferInstance) inferInstance X :=
    measurable_iff_comap_le.mpr le_rfl
  have hCEF : P[T ∘ X | MeasurableSpace.comap X inferInstance] =ᵐ[P] T ∘ X := by
    rw [condExp_of_stronglyMeasurable hX.comap_le (hTm.comp hXm).stronglyMeasurable
      (hTlp.integrable one_le_two)]
  have hVar : P[(fun ω => T (X ω) ^ 2) | MeasurableSpace.comap X inferInstance] =ᵐ[P]
      fun ω => T (X ω) ^ 2 := by
    exact Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable hX.comap_le
      ((hTm.comp hXm).pow_const 2).stronglyMeasurable hTlp.integrable_sq)
  have hfc := hA.density_continuous.continuousAt (hA.neighborhood_open.mem_nhds hA.evaluation_mem)
  have hsum := weightedKernelSum_tendsto hS.independent hS.ident_distrib hS.measurable_pair
    hA.bandwidth_positive hA.bandwidth_zero hA.effective_size_infinite hS.density_measurable
    hS.density_nonnegative hfc hS.density hG hr hGs hGb (hTm.comp measurable_fst) hTlp hTm
    (hTm.pow_const 2) hTc (hTc.pow 2) hCEF hVar
  rw [hTx] at hsum
  refine hsum.congr' ?_ EventuallyEq.rfl
  obtain ⟨δ, hδ, hn⟩ := Metric.continuousAt_iff.mp hgc 1 zero_lt_one
  have hsmall : ∀ᶠ n : ℕ in atTop, h n < δ / (r + 1) :=
    hA.bandwidth_zero.eventually (Iio_mem_nhds (by positivity))
  filter_upwards [hsmall] with n hn'
  refine Eventually.of_forall fun ω => ?_
  unfold normalizedKernelSum
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  let u := ((Zs i ω).1 - x) / h n
  change G u * T (Zs i ω).1 = G u * g (Zs i ω).1
  by_cases hu : r < |u|
  · simp [hGs u hu]
  have heq : (Zs i ω).1 = x + u * h n := by
    dsimp [u]
    rw [div_mul_cancel₀ _ (hA.bandwidth_positive n).ne']
    ring
  have hdist : dist (Zs i ω).1 x < δ := by
    rw [heq, Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos (hA.bandwidth_positive n)]
    have hbound := mul_le_mul_of_nonneg_right (le_of_not_gt hu) (hA.bandwidth_positive n).le
    have hlt := (lt_div_iff₀ (show 0 < r + 1 by positivity)).mp hn'
    nlinarith [hA.bandwidth_positive n]
  rw [hT _ (by simpa [Real.dist_eq] using hn hdist)]

/-- ECON Theorem 19.8. Response-weighted kernel moments converge under the
common regression sampling and bandwidth assumptions. -/
theorem responseKernelSum_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Zs : ℕ → Ω → ℝ × ℝ}
    {x r B : ℝ} {f m σ₂ G : ℝ → ℝ} {h : ℕ → ℝ} {N : Set ℝ}
    (hS : RegressionSample19 P Zs f m σ₂) (hA : Assumption19_1 h x N f m σ₂)
    (hG : Measurable G) (hr : 0 ≤ r) (hGs : ∀ u, r < |u| → G u = 0)
    (hGb : ∀ u, ‖G u‖ ≤ B) :
    TendstoInMeasure P (normalizedKernelSum Zs h
      (fun n z => G ((z.1 - x) / h n) * z.2)) atTop (fun _ => (∫ u, G u) * (f x * m x)) := by
  have hN := hA.neighborhood_open.mem_nhds hA.evaluation_mem
  have hmc := hA.regression_continuous.continuousAt hN
  exact weightedKernelSum_tendsto hS.independent hS.ident_distrib hS.measurable_pair
    hA.bandwidth_positive hA.bandwidth_zero hA.effective_size_infinite hS.density_measurable
    hS.density_nonnegative (hA.density_continuous.continuousAt hN) hS.density hG hr hGs hGb
    measurable_snd hS.response_L2 hS.regression_measurable
    ((hS.regression_measurable.pow_const 2).add hS.variance_measurable) hmc
    ((hmc.pow 2).add (hA.variance_continuous.continuousAt hN)) hS.regression_mean
    (response_second_moment hS)

end Hansen_METRICS.Ch19
