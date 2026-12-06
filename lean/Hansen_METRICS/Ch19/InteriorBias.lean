import Hansen_METRICS.Ch19.BoundaryLimits

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set AsymptoticStatistics
open scoped ENNReal Topology

namespace Hansen_METRICS.Ch19

private theorem eventually_integrable_shift {G g : ℝ → ℝ} {x r : ℝ} {h : ℕ → ℝ}
    (hG : Measurable G) (hGi : Integrable G) (hr : 0 ≤ r)
    (hs : ∀ u, r < |u| → G u = 0) (hg : Measurable g) (hc : ContinuousAt g x)
    (h0 : Tendsto h atTop (𝓝 0)) :
    ∀ᶠ n in atTop, Integrable (fun u => G u * g (x + u * h n)) := by
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp hc 1 zero_lt_one
  have hsmall : ∀ᶠ n : ℕ in atTop, |h n| < δ / (r + 1) := by
    simpa only [Real.dist_eq, sub_zero] using
      (Metric.tendsto_nhds.mp h0) (δ / (r + 1)) (by positivity)
  filter_upwards [hsmall] with n hn
  refine (hGi.norm.mul_const (|g x| + 1)).mono' (by fun_prop) (Eventually.of_forall fun u => ?_)
  by_cases hu : r < |u|
  · simp [hs u hu]
  have hdist : dist (x + u * h n) x < δ := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_mul]
    have h₁ := mul_le_mul_of_nonneg_right (le_of_not_gt hu) (abs_nonneg (h n))
    have h₂ := (lt_div_iff₀ (show 0 < r + 1 by positivity)).mp hn
    nlinarith [abs_nonneg (h n)]
  have hg₁ := hd hdist
  rw [Real.dist_eq] at hg₁
  rw [norm_mul, Real.norm_eq_abs (g _)]
  exact mul_le_mul_of_nonneg_left (by linarith [abs_sub_abs_le_abs_sub (g (x + u * h n)) (g x)])
    (norm_nonneg _)

private theorem kernel_first_sample_moment {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ × ℝ}
    {f m σ₂ K : ℝ → ℝ} {r B x : ℝ} {h : ℕ → ℝ}
    (hS : RegressionSample19 P Z f m σ₂) (hK : Kernel19 K r B)
    (hh : ∀ n, 0 < h n) (h0 : Tendsto h atTop (𝓝 0))
    (hf : HasDerivAt f (deriv f x) x) :
    let S₁ := normalizedKernelSum Z h (fun n z => K (kernelOffset x (h n) z.1) * kernelOffset x (h n) z.1)
    (∀ n, MemLp (S₁ n) 2 P) ∧
      Tendsto (fun n => (∫ ω, S₁ n ω ∂P) / h n) atTop (𝓝 (deriv f x)) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → variance (S₁ n) P ≤ C / ((n : ℝ) * h n) := by
  intro S₁
  let G := fun u => K u * u
  let H := fun u => K u * u ^ 2
  let F := fun (n : ℕ) (z : ℝ × ℝ) => G (kernelOffset x (h n) z.1)
  have hS' : S₁ = normalizedKernelSum Z h F := rfl
  obtain ⟨hGm, hGs, hGb⟩ : Measurable G ∧ (∀ u, r < |u| → G u = 0) ∧
      (∀ u, ‖G u‖ ≤ B * r) := by
    simpa only [G, pow_one] using kernel_bounds hK (by decide : 0 < 1) 1
  obtain ⟨hHm, hHs, hHb⟩ : Measurable H ∧ (∀ u, r < |u| → H u = 0) ∧
      (∀ u, ‖H u‖ ≤ B * r ^ 2) := by
    simpa only [H, pow_one] using kernel_bounds hK (by decide : 0 < 1) 2
  have hGi := integrable_compact_weight hGm hGs hGb
  have hHi := integrable_compact_weight hHm hHs hHb
  have hF (n : ℕ) : Measurable (F n) := by unfold F kernelOffset; fun_prop
  have hFL (n : ℕ) (i : ℕ) : MemLp (F n ∘ Z i) 2 P :=
    (memLp_top_of_bound ((hF n).comp (hS.measurable_pair i)).aestronglyMeasurable
      (B * r) (Eventually.of_forall fun ω => hGb _)).mono_exponent le_top
  have hGL (n : ℕ) : MemLp (S₁ n) 2 P := by
    rw [hS']
    change MemLp (fun ω => ((n : ℝ) * h n)⁻¹ * ∑ i : Fin n, F n (Z i ω)) 2 P
    exact (memLp_finsetSum Finset.univ (fun i : Fin n => fun _ => hFL n i)).const_mul _
  have hX : Measurable (fun ω => (Z 0 ω).1) := measurable_fst.comp (hS.measurable_pair 0)
  have hmean (n : ℕ) (hn : 0 < n) :
      (∫ ω, S₁ n ω ∂P) = ∫ u, G u * f (x + u * h n) := by
    rw [hS', normalizedKernelSum_expectation hS.ident_distrib hn (hh n).ne' (hF n)
      ((hFL n 0).integrable one_le_two)]
    have heq := mean_with_density (x := x) hX hS.density_measurable hS.density_nonnegative hS.density
      (measurable_const (a := (1 : ℝ))) hGm (hh n)
    simp only [mul_one, Pi.mul_apply] at heq
    change (h n)⁻¹ * (∫ ω, G (((Z 0 ω).1 - x) / h n) ∂P) = _
    rw [heq, ← mul_assoc, inv_mul_cancel₀ (hh n).ne', one_mul]
  refine ⟨hGL, ?_, ?_⟩
  · obtain ⟨q, hqm, hqc, hq, hEq⟩ := slopeExtension hS.density_measurable
      (hf.hasDerivWithinAt (s := univ))
    rw [continuousWithinAt_univ] at hqc
    have hHi' := eventually_integrable_shift hHm hHi hK.radius_positive.le hHs hqm hqc h0
    have hlim := shift_integral_limit hHm hHi hK.radius_positive.le hHs hqm hqc h0
    have hZero : (∫ u, G u) = 0 := kernel_first_moment hK
    have hHmass : (∫ u, H u) = 1 := by
      simpa only [H, mul_comm (K _)] using hK.second_moment
    rw [hHmass, one_mul, hq] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ), hHi'] with n hn hIn
    have hshift : (fun u => G u * f (x + u * h n)) =
        (fun u => G u * f x) + (fun u => h n * (H u * q (x + u * h n))) := by
      funext u
      have hE := hEq (x + u * h n)
      rw [add_sub_cancel_left] at hE
      have hF₀ : f (x + u * h n) = f x + u * h n * q (x + u * h n) := by linarith
      rw [hF₀]
      simp only [G, H, Pi.add_apply]
      ring
    rw [hmean n hn, hshift]
    have hi₁ : Integrable (fun u => G u * f x) := hGi.mul_const _
    have hi₂ : Integrable (fun u => h n * (H u * q (x + u * h n))) := hIn.const_mul _
    have hIg := integral_add hi₁ hi₂
    change _ = (∫ u, ((fun v => G v * f x) + (fun v => h n * (H v * q (x + v * h n)))) u) / h n
    calc
      _ = (0 + h n * ∫ u, H u * q (x + u * h n)) / h n := by
        rw [zero_add, mul_div_cancel_left₀ _ (hh n).ne']
      _ = ((∫ u, G u * f x) + ∫ u, h n * (H u * q (x + u * h n))) / h n := by
        rw [integral_mul_const, hZero, zero_mul, integral_const_mul]
      _ = _ := congrArg (· / h n) hIg.symm
  · have hG₂m : Measurable (fun u => G u ^ 2) := hGm.pow_const 2
    have hG₂s : ∀ u, r < |u| → G u ^ 2 = 0 := fun u hu => by simp [hGs u hu]
    have hG₂i : Integrable (fun u => G u ^ 2) :=
      integrable_compact_weight hG₂m hG₂s (fun u => by
        simpa [norm_pow] using (pow_le_pow_left₀ (norm_nonneg (G u)) (hGb u) 2))
    have hE₂ (n : ℕ) : ((h n)⁻¹ * ∫ ω, (F n (Z 0 ω)) ^ 2 ∂P) =
        ∫ u, G u ^ 2 * f (x + u * h n) := by
      have heq := mean_with_density (x := x) hX hS.density_measurable hS.density_nonnegative hS.density
        (measurable_const (a := (1 : ℝ))) hG₂m (hh n)
      simp only [mul_one, Pi.mul_apply] at heq
      change (h n)⁻¹ * (∫ ω, G (((Z 0 ω).1 - x) / h n) ^ 2 ∂P) = _
      rw [heq, ← mul_assoc, inv_mul_cancel₀ (hh n).ne', one_mul]
    have hlim₂ : Tendsto (fun n => (h n)⁻¹ * ∫ ω, (F n (Z 0 ω)) ^ 2 ∂P) atTop
        (𝓝 ((∫ u, G u ^ 2) * f x)) := by
      simp_rw [hE₂]
      exact shift_integral_limit hG₂m hG₂i hK.radius_positive.le hG₂s hS.density_measurable
        hf.continuousAt h0
    obtain ⟨C, hC⟩ := hlim₂.bddAbove_range
    refine ⟨max C 1, zero_lt_one.trans_le (le_max_right _ _), fun n hn => ?_⟩
    have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hC' : (h n)⁻¹ * (∫ ω, (F n (Z 0 ω)) ^ 2 ∂P) ≤ max C 1 :=
      (hC (mem_range_self n)).trans (le_max_left _ _)
    rw [hS', normalizedKernelSum_variance hS.independent hS.ident_distrib hn (hh n).ne'
      (hF n) (hFL n 0), variance_eq_sub (hFL n 0), div_le_iff₀ (mul_pos hn₀ (pow_pos (hh n) 2))]
    have h₂ : (∫ ω, F n (Z 0 ω) ^ 2 ∂P) ≤ max C 1 * h n := by
      rwa [← div_eq_inv_mul, div_le_iff₀ (hh n)] at hC'
    have hsc : max C 1 / ((n : ℝ) * h n) * ((n : ℝ) * h n ^ 2) = max C 1 * h n := by
      field_simp [hn₀.ne', (hh n).ne']
    rw [hsc]
    exact (sub_le_self _ (sq_nonneg _)).trans h₂

private theorem scaled_first_moment_cutoff_tight {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U D : ℕ → Ω → ℝ} {h : ℕ → ℝ}
    (hh : ∀ n, 0 < h n) (hU : ∀ n, MemLp (U n) 2 P) {C a : ℝ} (hC : 0 < C)
    (hv : ∀ n : ℕ, 0 < n → variance (U n) P ≤ C / ((n : ℝ) * h n))
    {f₀ : ℝ} (hf₀ : 0 < f₀) :
    IsBoundedInProb (fun _ => P) (fun n ω =>
      (if f₀ / 2 ≤ D n ω then a * h n * (U n ω - ∫ u, U n u ∂P) / D n ω else 0) /
        Real.sqrt (h n / (n : ℝ))) := by
  intro ε hε
  let M := Real.sqrt (C / ε)
  have hMp : 0 < M := Real.sqrt_pos.2 (div_pos hC hε)
  let b := |a| / (f₀ / 2)
  have hb : 0 ≤ b := div_nonneg (abs_nonneg _) (half_pos hf₀).le
  refine ⟨b * M, fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa [not_lt_of_ge (mul_nonneg hb hMp.le)] using hε.le
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let L := Real.sqrt ((n : ℝ) * h n)
  have hL : 0 < L := Real.sqrt_pos.2 (mul_pos hn₀ (hh n))
  have hδ : 0 < M / L := div_pos hMp hL
  have hscale : h n / Real.sqrt (h n / (n : ℝ)) = L := by
    rw [Real.sqrt_div (hh n).le, div_div_eq_mul_div, show L = _ from Real.sqrt_mul hn₀.le _]
    have hh' := Real.sqrt_pos.2 (hh n)
    field_simp [hh'.ne']
    nlinarith [Real.sq_sqrt (hh n).le]
  have hsub : {ω | b * M < ‖(if f₀ / 2 ≤ D n ω then
      a * h n * (U n ω - ∫ u, U n u ∂P) / D n ω else 0) / Real.sqrt (h n / (n : ℝ))‖}
      ⊆ {ω | M / L ≤ |U n ω - ∫ u, U n u ∂P|} := by
    intro ω hω
    change b * M < ‖(if f₀ / 2 ≤ D n ω then
      a * h n * (U n ω - ∫ u, U n u ∂P) / D n ω else 0) / Real.sqrt (h n / (n : ℝ))‖ at hω
    change M / L ≤ |U n ω - ∫ u, U n u ∂P|
    by_cases hD : f₀ / 2 ≤ D n ω
    · have hDp : 0 < D n ω := (half_pos hf₀).trans_le hD
      have heq : (a * h n * (U n ω - ∫ u, U n u ∂P) / D n ω) /
          Real.sqrt (h n / (n : ℝ)) = (a / D n ω) * L * (U n ω - ∫ u, U n u ∂P) := by
        rw [← hscale]
        ring
      simp only [hD, ↓reduceIte] at hω
      rw [heq, Real.norm_eq_abs, abs_mul, abs_mul, abs_div,
        abs_of_pos hDp, abs_of_pos hL] at hω
      have hb' : |a| / D n ω ≤ b := div_le_div_of_nonneg_left (abs_nonneg _) (half_pos hf₀) hD
      have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb' hL.le)
        (abs_nonneg (U n ω - ∫ u, U n u ∂P))
      by_contra! hs
      have hf : L * |U n ω - ∫ u, U n u ∂P| ≤ M := by
        have := (lt_div_iff₀ hL).mp hs
        nlinarith
      have hg := mul_le_mul_of_nonneg_left hf hb
      nlinarith
    · simp [hD] at hω
      exact (not_lt_of_ge (mul_nonneg hb hMp.le) hω).elim
  have hV := (measure_mono hsub).trans (meas_ge_le_variance_div_sq (hU n) hδ)
  have hE : variance (U n) P / (M / L) ^ 2 ≤ ε := by
    refine (div_le_div_of_nonneg_right (hv n hn) (sq_nonneg _)).trans ?_
    have hM₂ : M ^ 2 = C / ε := Real.sq_sqrt (div_nonneg hC.le hε.le)
    have hL₂ : L ^ 2 = (n : ℝ) * h n := Real.sq_sqrt (mul_nonneg hn₀.le (hh n).le)
    rw [div_pow, hM₂, hL₂, div_div_div_cancel_right₀ (mul_pos hn₀ (hh n)).ne',
      div_div_eq_mul_div, mul_div_cancel_left₀ _ hC.ne']
  rw [measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hV.trans (ENNReal.ofReal_le_ofReal hE))).trans_eq
    (ENNReal.toReal_ofReal hε.le)

private theorem nw_bias_pointwise {n : ℕ} (a : ℝ) (ha : a ≠ 0)
    (K m q : ℝ → ℝ) (x b d : ℝ) (hb : b ≠ 0) (X : Fin n → ℝ)
    (hrep : ∀ v, m v - m x = d * (v - x) + (v - x) ^ 2 * q v) :
    let r := fun i => kernelOffset x b (X i)
    let S₀ := a⁻¹ * ∑ i, K (r i)
    let S₁ := a⁻¹ * ∑ i, K (r i) * r i
    let T₂ := a⁻¹ * ∑ i, K (r i) * r i ^ 2 * q (X i)
    S₀ ≠ 0 → designWeightedMean (nwWeight K x b X) X m - m x =
      (d * b * S₁ + b ^ 2 * T₂) / S₀ := by
  intro r S₀ S₁ T₂ hs
  have hFit : designWeightedMean (nwWeight K x b X) X m =
      (a⁻¹ * ∑ i, K (r i) * m (X i)) / S₀ :=
    nw_normalized_identity a ha K x b X (m ∘ X)
  have hN : a⁻¹ * (∑ i, K (r i) * m (X i)) =
      m x * S₀ + (d * b * S₁ + b ^ 2 * T₂) := by
    dsimp only [S₀, S₁, T₂]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hR : X i - x = r i * b := by dsimp [r, kernelOffset]; rw [div_mul_cancel₀ _ hb]
    have hm := hrep (X i)
    rw [hR] at hm
    have he : m (X i) = m x + d * (r i * b) + (r i * b) ^ 2 * q (X i) := by linarith
    rw [he]
    ring
  rw [hFit, hN, add_div, mul_div_cancel_right₀ _ hs, add_sub_cancel_left]

set_option maxHeartbeats 2000000 in
/-- ECON Theorem 19.1. The conditional biases of the Nadaraya-Watson and local
linear fits have the stated second-order terms at an interior evaluation point. -/
theorem theorem_19_1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ℝ × ℝ} {f m σ₂ K : ℝ → ℝ} {r B x : ℝ} {h : ℕ → ℝ} {N : Set ℝ}
    (hS : RegressionSample19 P Z f m σ₂) (hA : Assumption19_1 h x N f m σ₂)
    (hK : Kernel19 K r B) (hm : ContDiffOn ℝ 2 m N) (hf : ContDiffOn ℝ 1 f N) :
    let c := iteratedDeriv 2 m x / 2
    (BiasExpansion19 P h 2 (fun n => h n ^ 2 * (c + deriv f x * deriv m x / f x))
      (fun n ω => designWeightedMean (nwWeight K x (h n) (fun i : Fin n => (Z i ω).1))
        (fun i => (Z i ω).1) m - m x)) ∧
    (BiasExpansion19 P h 2 (fun n => h n ^ 2 * c)
      (fun n ω => designWeightedMean (llWeight K x (h n) (fun i : Fin n => (Z i ω).1))
        (fun i => (Z i ω).1) m - m x)) := by
  intro c
  have hN := hA.neighborhood_open.mem_nhds hA.evaluation_mem
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hN
  let M := Metric.ball x ρ
  have hx : x ∈ M := Metric.mem_ball_self hρ
  have hM : M ∈ 𝓝 x := Metric.ball_mem_nhds x hρ
  obtain ⟨q, hqm, hqc₀, hq, hrep⟩ := secondOrderExtension hS.regression_measurable
    (convex_ball x ρ) hx (hm.mono hball)
  have hqc : ContinuousAt q x := hqc₀.continuousAt hM
  rw [iteratedDerivWithin_eq_iteratedDeriv Metric.isOpen_ball.uniqueDiffOn (hm.contDiffAt hN) hx] at hq
  rw [derivWithin_of_mem_nhds hM] at hrep
  let d := deriv m x
  let S := fun j => normalizedKernelSum Z h (fun n z =>
    K (kernelOffset x (h n) z.1) * kernelOffset x (h n) z.1 ^ j)
  let T := fun j => normalizedKernelSum Z h (fun n z =>
    K (kernelOffset x (h n) z.1) * kernelOffset x (h n) z.1 ^ j * q z.1)
  let I := fun j : ℕ => ∫ u, K u ^ 1 * u ^ j
  have hSlim (j : ℕ) : TendstoInMeasure P (S j) atTop (fun _ => I j * f x) := by
    obtain ⟨hj₁, hj₂, hj₃⟩ := kernel_bounds hK (by decide : 0 < 1) j
    simpa only [S, I, pow_one, mul_one, kernelOffset] using designKernelSum_tendsto hS hA hj₁
      hK.radius_positive.le hj₂ hj₃ (measurable_const (a := (1 : ℝ))) continuousAt_const
  have hTlim (j : ℕ) : TendstoInMeasure P (T j) atTop (fun _ => I j * (f x * q x)) := by
    obtain ⟨hj₁, hj₂, hj₃⟩ := kernel_bounds hK (by decide : 0 < 1) j
    simpa only [T, I, pow_one, kernelOffset] using designKernelSum_tendsto hS hA hj₁ hK.radius_positive.le
      hj₂ hj₃ hqm hqc
  obtain ⟨hI₀, hI₁, hI₂⟩ : I 0 = 1 ∧ I 1 = 0 ∧ I 2 = 1 := kernel_normalized_moments hK
  have hS₀ := hSlim 0
  have hS₁ := hSlim 1
  have hS₂ := hSlim 2
  have hT₂ := hTlim 2
  rw [hI₀, one_mul] at hS₀
  rw [hI₁, zero_mul] at hS₁
  rw [hI₂, one_mul] at hS₂ hT₂
  let S₀ := normalizedKernelSum Z h (fun n z => K (kernelOffset x (h n) z.1))
  let S₁ := normalizedKernelSum Z h (fun n z => K (kernelOffset x (h n) z.1) * kernelOffset x (h n) z.1)
  have hs₀ : TendstoInMeasure P S₀ atTop (fun _ => f x) := by
    simpa only [S, pow_zero, mul_one] using hS₀
  have hs₁ : TendstoInMeasure P S₁ atTop (fun _ => 0) := by
    simpa only [S, pow_one] using hS₁
  have hfpos := hA.density_positive
  have hD : f x * f x - (0 : ℝ) ^ 2 ≠ 0 := by
    simpa using mul_ne_zero hfpos.ne' hfpos.ne'
  constructor
  · let μ := fun n => ∫ ω, S₁ n ω ∂P
    obtain ⟨hsLp, hμ, C, hC, hvar⟩ := kernel_first_sample_moment hS hK
      hA.bandwidth_positive hA.bandwidth_zero
      ((hf.contDiffAt hN).differentiableAt (by decide)).hasDerivAt
    let M₀ := fun n ω => designWeightedMean (nwWeight K x (h n) (fun i : Fin n => (Z i ω).1))
      (fun i => (Z i ω).1) m - m x
    let c₀ := c + deriv f x * d / f x
    let R₂ := fun n ω => if f x / 2 ≤ S₀ n ω then d * h n * (S₁ n ω - μ n) / S₀ n ω else 0
    let R₁ := fun n ω => M₀ n ω - h n ^ 2 * c₀ - R₂ n ω
    refine ⟨R₁, R₂, fun n ω => by dsimp [R₁, R₂, M₀, c₀, d]; ring, ?_,
      scaled_first_moment_cutoff_tight hA.bandwidth_positive hsLp hC hvar hfpos⟩
    have hRare : Tendsto (fun n => P {ω | S₀ n ω < f x / 2}) atTop (𝓝 0) := by
      have hlim := tendstoInMeasure_iff_norm.mp hs₀ (f x / 2) (half_pos hfpos)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
        (fun _ => zero_le) (fun n => measure_mono ?_)
      intro ω hω
      change S₀ n ω < f x / 2 at hω
      change f x / 2 ≤ ‖S₀ n ω - f x‖
      rw [Real.norm_eq_abs, abs_of_neg (by linarith)]
      linarith
    have hμ' : TendstoInMeasure P (fun n (_ : Ω) => μ n / h n) atTop (fun _ => deriv f x) :=
      tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
        (Eventually.of_forall fun _ => hμ)
    let A := fun y : ℝ × ℝ × ℝ => (d * y.1 + y.2.1) / y.2.2 - c₀
    have hA₀ : ContinuousAt A (deriv f x, f x * q x, f x) := by
      dsimp only [A]
      exact ((by fun_prop : ContinuousAt (fun y : ℝ × ℝ × ℝ => d * y.1 + y.2.1)
        (deriv f x, f x * q x, f x)).div (by fun_prop) hfpos.ne').sub continuousAt_const
    have hp := tendstoInMeasure_pair (E := ℝ) (F := ℝ) hT₂ hs₀
    have hp' := tendstoInMeasure_pair (E := ℝ) (F := ℝ × ℝ) hμ' hp
    have hlim := tendstoInMeasure_continuousAt (E := ℝ × ℝ × ℝ) (F := ℝ) hp' hA₀
    have hCent : A (deriv f x, f x * q x, f x) = 0 := by
      dsimp only [A, c₀]
      have hqc' : q x = c := hq
      rw [hqc']
      field_simp [hfpos.ne']
      ring
    rw [hCent] at hlim
    have hR := adopt_on_large_event (b := fun n ω => R₁ n ω / h n ^ 2) hlim hRare ?_
    · simpa only [TendstoInProbZero, sub_zero] using tendstoInMeasure_iff_measureReal_norm.mp hR
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      refine Eventually.of_forall fun ω hw => ?_
      let a := (n : ℝ) * h n
      have ha : a ≠ 0 := (mul_pos (Nat.cast_pos.mpr hn) (hA.bandwidth_positive n)).ne'
      have hge : f x / 2 ≤ S₀ n ω := le_of_not_gt hw
      have hpos : 0 < S₀ n ω := (half_pos hfpos).trans_le hge
      have hpoint : M₀ n ω = (d * h n * S₁ n ω + h n ^ 2 * T 2 n ω) / S₀ n ω :=
        nw_bias_pointwise a ha K m q x (h n) d (hA.bandwidth_positive n).ne'
          (fun i : Fin n => (Z i ω).1) hrep hpos.ne'
      change (d * (μ n / h n) + T 2 n ω) / S₀ n ω - c₀ = R₁ n ω / h n ^ 2
      simp only [R₁, hpoint, R₂, hge, ↓reduceIte]
      field_simp [hpos.ne', (hA.bandwidth_positive n).ne']
      ring
  · have hBias := ll_bias_from_moments hA.bandwidth_positive hrep hs₀ hs₁ hS₂ hT₂ (hTlim 3) hD
    have hCent : (f x * (f x * q x) - 0 * (I 3 * (f x * q x))) / (f x * f x - (0 : ℝ) ^ 2) = c := by
      change _ = iteratedDeriv 2 m x / 2
      rw [← hq]
      field_simp [hfpos.ne']
      ring
    rwa [hCent] at hBias

end Hansen_METRICS.Ch19
