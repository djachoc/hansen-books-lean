import Hansen_METRICS.Ch19.InteriorBias
import Hansen_METRICS.Ch19.ResidualCLT

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set AsymptoticStatistics
open scoped Topology Asymptotics

namespace Hansen_METRICS.Ch19

private theorem zeroInProb_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : ℕ → Ω → ℝ} :
    TendstoInProbZero (fun _ => P) U ↔ TendstoInMeasure P U atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_measureReal_norm, TendstoInProbZero]
  simp only [sub_zero]

private theorem inProb_zero_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U V : ℕ → Ω → ℝ} (hU : TendstoInMeasure P U atTop (fun _ => 0))
    (hV : TendstoInMeasure P V atTop (fun _ => 0)) :
    TendstoInMeasure P (fun n ω => U n ω + V n ω) atTop (fun _ => 0) := by
  have hp := tendstoInMeasure_pair (E := ℝ) (F := ℝ) hU hV
  have hc : ContinuousAt (fun z : ℝ × ℝ => z.1 + z.2) (0, 0) :=
    continuousAt_fst.add continuousAt_snd
  simpa only [zero_add] using tendstoInMeasure_continuousAt (E := ℝ × ℝ) (F := ℝ) hp hc

private theorem tight_of_distribution {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : ℕ → Ω → ℝ} {Q : Measure ℝ} [IsProbabilityMeasure Q]
    (hU : TendstoInDistribution U atTop (id : ℝ → ℝ) (fun _ => P) Q)
    (hUm : ∀ n, Measurable (U n)) : IsBoundedInProb (fun _ => P) U := by
  apply isBoundedInProb_of_weakConverges hUm (ν := Q)
  intro g
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hU.tendsto) g
  change Tendsto (fun n => ∫ ω, g ω ∂P.map (U n)) atTop (𝓝 (∫ ω, g ω ∂Q.map id)) at h
  rwa [Measure.map_id] at h

private theorem scaledBias_negligible {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : ℕ → Ω → ℝ} {c : ℝ} {h : ℕ → ℝ}
    (hh : ∀ n, 0 < h n) (h0 : Tendsto h atTop (𝓝 0))
    (hRate : (fun n : ℕ => (n : ℝ) * h n ^ 5) =O[atTop] (fun _ : ℕ => (1 : ℝ)))
    (hB : BiasExpansion19 P h 2 (fun n => h n ^ 2 * c) U) :
    TendstoInMeasure P (fun (n : ℕ) ω => Real.sqrt ((n : ℝ) * h n) * (U n ω - h n ^ 2 * c))
      atTop (fun _ => 0) := by
  obtain ⟨R₁, R₂, hEq, h₁, h₂⟩ := hB
  obtain ⟨C, hC, hDom⟩ := hRate.exists_pos
  let a := fun n : ℕ => Real.sqrt ((n : ℝ) * h n) * h n ^ 2
  have hsq (n : ℕ) : a n ^ 2 = (n : ℝ) * h n ^ 5 := by
    dsimp [a]
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (hh n).le)]
    ring
  have ha (n : ℕ) : 0 ≤ a n := mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
  let a' := fun n => min (a n) (Real.sqrt C)
  have ha' : ∀ᶠ n in atTop, a' n = a n := by
    filter_upwards [hDom.bound] with n hn
    have hbn : (n : ℝ) * h n ^ 5 ≤ C := by
      simpa [Real.norm_eq_abs, abs_of_nonneg (hh n).le]
        using hn
    have hb : a n ≤ Real.sqrt C := by
      rw [← Real.sqrt_sq (ha n), hsq]
      exact Real.sqrt_le_sqrt hbn
    exact min_eq_left hb
  have haBound : IsBoundedInProb (fun _ => P) (fun n (_ : Ω) => a' n) := by
    intro ε hε
    refine ⟨Real.sqrt C, fun n => ?_⟩
    have hnorm : ‖a' n‖ ≤ Real.sqrt C := by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (ha n) (Real.sqrt_nonneg _))]
      exact min_le_right _ _
    have hset : {ω : Ω | Real.sqrt C < ‖a' n‖} = ∅ := by
      ext ω
      exact iff_false_intro (not_lt_of_ge hnorm)
    simpa only [hset, measureReal_empty] using hε.le
  have hr₁ := zeroInProb_iff.mp (tendstoInProbZero_of_isBoundedInProb_mul haBound h₁)
  have hR₁ : TendstoInMeasure P (fun (n : ℕ) ω => Real.sqrt ((n : ℝ) * h n) * R₁ n ω)
      atTop (fun _ => 0) := by
    refine hr₁.congr' ?_ EventuallyEq.rfl
    filter_upwards [ha'] with n hn
    refine Eventually.of_forall fun ω => ?_
    change a' n * (R₁ n ω / h n ^ 2) = _
    rw [hn]
    dsimp [a]
    field_simp [(hh n).ne']
  have hH : TendstoInProbZero (fun _ => P) (fun n (_ : Ω) => h n) := zeroInProb_iff.mpr
    (tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const) (Eventually.of_forall fun _ => h0))
  have hr₂ := zeroInProb_iff.mp (tendstoInProbZero_of_isBoundedInProb_mul h₂ hH)
  have hR₂ : TendstoInMeasure P (fun (n : ℕ) ω => Real.sqrt ((n : ℝ) * h n) * R₂ n ω)
      atTop (fun _ => 0) := by
    refine hr₂.congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    refine Eventually.of_forall fun ω => ?_
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have heq : Real.sqrt ((n : ℝ) * h n) * Real.sqrt (h n / n) = h n := by
      rw [← Real.sqrt_mul (mul_nonneg hn'.le (hh n).le)]
      have hx : (n : ℝ) * h n * (h n / n) = h n ^ 2 := by field_simp [hn'.ne']
      rw [hx, Real.sqrt_sq (hh n).le]
    change R₂ n ω / Real.sqrt (h n / n) * h n = _
    calc
      _ = R₂ n ω / Real.sqrt (h n / n) *
          (Real.sqrt ((n : ℝ) * h n) * Real.sqrt (h n / n)) := congrArg (_ * ·) heq.symm
      _ = (R₂ n ω * Real.sqrt ((n : ℝ) * h n) * Real.sqrt (h n / n)) /
          Real.sqrt (h n / n) := by ring
      _ = R₂ n ω * Real.sqrt ((n : ℝ) * h n) :=
        mul_div_cancel_right₀ _ (Real.sqrt_pos.2 (div_pos (hh n) hn')).ne'
      _ = _ := mul_comm _ _
  refine (inProb_zero_add hR₁ hR₂).congr_left fun n => Eventually.of_forall fun ω => ?_
  change _ = Real.sqrt ((n : ℝ) * h n) * (U n ω - h n ^ 2 * c)
  have he : U n ω - h n ^ 2 * c = R₁ n ω + R₂ n ω := hEq n ω
  rw [he, mul_add]

private theorem fit_linear_difference {n : ℕ} (w m Y : Fin n → ℝ) :
    (∑ i, w i * Y i) - (∑ i, w i * m i) = ∑ i, w i * (Y i - m i) := by
  simp only [mul_sub, Finset.sum_sub_distrib]

set_option maxHeartbeats 4000000 in
/-- ECON Theorem 19.9. Bias-centered Nadaraya-Watson and local linear fits have
the same Gaussian limit under the neighborhood moment and bandwidth conditions. -/
theorem theorem_19_9 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ℝ × ℝ} {f m σ₂ K : ℝ → ℝ} {r B x : ℝ} {h : ℕ → ℝ} {N : Set ℝ}
    (hS : RegressionSample19 P Z f m σ₂) (hA : Assumption19_1 h x N f m σ₂)
    (hK : Kernel19 K r B) (hm : ContDiffOn ℝ 2 m N) (hf : ContDiffOn ℝ 1 f N)
    (hM : LocalResidualMoment19 P (Z 0) m N)
    (hRate : (fun n : ℕ => (n : ℝ) * h n ^ 5) =O[atTop] (fun _ : ℕ => (1 : ℝ))) :
    let c := iteratedDeriv 2 m x / 2
    let Q := gaussianReal 0 (kernelRoughness K * σ₂ x / f x).toNNReal
    (TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt ((n : ℝ) * h n) *
      (nwFit K x (h n) (fun i : Fin n => (Z i ω).1) (fun i => (Z i ω).2) - m x -
        h n ^ 2 * (c + deriv f x * deriv m x / f x))) atTop (id : ℝ → ℝ) (fun _ => P) Q) ∧
    (TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt ((n : ℝ) * h n) *
      (llFit K x (h n) (fun i : Fin n => (Z i ω).1) (fun i => (Z i ω).2) - m x - h n ^ 2 * c))
      atTop (id : ℝ → ℝ) (fun _ => P) Q) := by
  intro c Q
  let E := fun z : ℝ × ℝ => z.2 - m z.1
  let S := fun j => normalizedKernelSum Z h (fun n z =>
    K (kernelOffset x (h n) z.1) * kernelOffset x (h n) z.1 ^ j)
  let A := fun (n : ℕ) => Real.sqrt ((n : ℝ) * h n)
  let T := fun j n ω => A n * normalizedKernelSum Z h (fun n z => K (kernelOffset x (h n) z.1) *
    kernelOffset x (h n) z.1 ^ j * E z) n ω
  let F₀ := fun n ω => T 0 n ω / f x
  have hf₀ := hA.density_positive
  have htm (j : ℕ) (n : ℕ) : Measurable (T j n) := by
    dsimp [T, A, normalizedKernelSum, E, kernelOffset]
    have := hK.measurable
    have := hS.regression_measurable
    have := hS.measurable_pair
    fun_prop
  let I := fun j : ℕ => ∫ u, K u ^ 1 * u ^ j
  have hSm (j : ℕ) : TendstoInMeasure P (S j) atTop (fun _ => I j * f x) := by
    obtain ⟨hm', hs, hb⟩ := kernel_bounds hK (by decide : 0 < 1) j
    simpa only [S, I, pow_one, mul_one, kernelOffset] using designKernelSum_tendsto hS hA hm'
      hK.radius_positive.le hs hb (measurable_const (a := (1 : ℝ))) continuousAt_const
  have hTight (j : ℕ) : IsBoundedInProb (fun _ => P) (T j) := by
    obtain ⟨hm', hs, hb⟩ := kernel_bounds hK (by decide : 0 < 1) j
    have hb₀ : 0 ≤ B ^ 1 * r ^ j := (norm_nonneg _).trans (hb 0)
    have hc := weighted_residual_clt hS hA hm' hK.radius_positive.le hs
      (fun u => (hb u).trans (le_add_of_nonneg_right zero_le_one)) (by linarith : 0 < B ^ 1 * r ^ j + 1) hM
    exact tight_of_distribution (U := T j) (by simpa only [T, A, E, pow_one] using hc) (htm j)
  have hBase : TendstoInDistribution F₀ atTop (id : ℝ → ℝ) (fun _ => P) Q := by
    let G := fun u => K u / f x
    have hg : Measurable G := hK.measurable.div_const _
    have hgS (u : ℝ) (hu : r < |u|) : G u = 0 := by simp [G, hK.support u hu]
    have hB : 0 ≤ B := (hK.nonnegative 0).trans (hK.bounded 0)
    have hb (u : ℝ) : ‖G u‖ ≤ B / f x + 1 := by
      rw [Real.norm_eq_abs, show G u = _ from rfl, abs_div, abs_of_nonneg (hK.nonnegative u), abs_of_pos hf₀]
      exact (div_le_div_of_nonneg_right (hK.bounded u) hf₀.le).trans (le_add_of_nonneg_right zero_le_one)
    have hp : 0 < B / f x + 1 := by positivity
    have hC := weighted_residual_clt hS hA hg hK.radius_positive.le hgS hb hp hM
    have hv : (∫ u, G u ^ 2) * (f x * σ₂ x) = kernelRoughness K * σ₂ x / f x := by
      simp_rw [G, div_pow, integral_div, kernelRoughness]
      field_simp [hf₀.ne']
    rw [hv] at hC
    refine hC.congr (fun n => Eventually.of_forall fun ω => ?_) EventuallyEq.rfl
    simp only [F₀, T, A, E, G, normalizedKernelSum, pow_zero, mul_one]
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
    ring
  obtain ⟨hI₀, hI₁, hI₂⟩ : I 0 = 1 ∧ I 1 = 0 ∧ I 2 = 1 := kernel_normalized_moments hK
  have hs₀ := hSm 0
  have hs₁ := hSm 1
  have hs₂ := hSm 2
  rw [hI₀, one_mul] at hs₀
  rw [hI₁, zero_mul] at hs₁
  rw [hI₂, one_mul] at hs₂
  obtain ⟨hBN, hBL⟩ := theorem_19_1 hS hA hK hm hf
  have hNB := scaledBias_negligible hA.bandwidth_positive hA.bandwidth_zero hRate hBN
  have hLB := scaledBias_negligible hA.bandwidth_positive hA.bandwidth_zero hRate hBL
  have hf' : f x ≠ 0 := hf₀.ne'
  have hDen : f x * f x - (0 : ℝ) ^ 2 ≠ 0 := by simpa using mul_ne_zero hf' hf'
  have hZ := hS.measurable_pair
  have hm' := hS.regression_measurable
  have hK' := hK.measurable
  constructor
  · let F := fun (n : ℕ) ω => A n * (nwFit K x (h n) (fun i : Fin n => (Z i ω).1)
      (fun i => (Z i ω).2) - m x - h n ^ 2 * (c + deriv f x * deriv m x / f x))
    have hFm (n : ℕ) : Measurable (F n) := by dsimp [F, nwFit, nwWeight, kernelOffset]; fun_prop
    apply tendstoInDistribution_of_tendstoInMeasure_sub F id hBase _ (fun n => (hFm n).aemeasurable)
    have hc : ContinuousAt (fun t : ℝ => t⁻¹ - (f x)⁻¹) (f x) :=
      (continuousAt_id.inv₀ hf').sub continuousAt_const
    have hd := tendstoInMeasure_continuousAt (E := ℝ) (F := ℝ) hs₀ hc
    have hδ : TendstoInMeasure P (fun n ω => (S 0 n ω)⁻¹ - (f x)⁻¹) atTop (fun _ => 0) := by
      simpa only [sub_self] using hd
    have hN : TendstoInMeasure P (fun n ω => T 0 n ω * ((S 0 n ω)⁻¹ - (f x)⁻¹)) atTop (fun _ => 0) :=
      zeroInProb_iff.mp (tendstoInProbZero_of_isBoundedInProb_mul (hTight 0) (zeroInProb_iff.mpr hδ))
    refine (inProb_zero_add hN hNB).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    refine Eventually.of_forall fun ω => ?_
    let X := fun i : Fin n => (Z i ω).1
    let Y := fun i : Fin n => (Z i ω).2
    have ha : (n : ℝ) * h n ≠ 0 := (mul_pos (Nat.cast_pos.mpr hn) (hA.bandwidth_positive n)).ne'
    have hF : nwFit K x (h n) X Y - designWeightedMean (nwWeight K x (h n) X) X m =
        nwFit K x (h n) X (fun i => Y i - m (X i)) := fit_linear_difference _ _ _
    have hres := nw_normalized_identity ((n : ℝ) * h n) ha K x (h n) X (fun i => Y i - m (X i))
    have ht : A n * nwFit K x (h n) X (fun i => Y i - m (X i)) = T 0 n ω / S 0 n ω := by
      simp only [hres, T, S, normalizedKernelSum, pow_zero, mul_one, X, Y, E, mul_div_assoc]
    change T 0 n ω * ((S 0 n ω)⁻¹ - (f x)⁻¹) + A n *
      (designWeightedMean (nwWeight K x (h n) X) X m - m x -
        h n ^ 2 * (c + deriv f x * deriv m x / f x)) = F n ω - F₀ n ω
    dsimp only [F, F₀]
    change _ = A n * (nwFit K x (h n) X Y - m x - h n ^ 2 * _) - T 0 n ω / f x
    rw [show T 0 n ω * ((S 0 n ω)⁻¹ - (f x)⁻¹) = T 0 n ω / S 0 n ω - T 0 n ω / f x by ring,
      ← ht, ← hF]
    ring
  · let F := fun (n : ℕ) ω => A n * (llFit K x (h n) (fun i : Fin n => (Z i ω).1)
      (fun i => (Z i ω).2) - m x - h n ^ 2 * c)
    have hFm (n : ℕ) : Measurable (F n) := by
      dsimp [F, llFit, llWeight, sampleDesignMoment, kernelOffset]
      fun_prop
    apply tendstoInDistribution_of_tendstoInMeasure_sub F id hBase _ (fun n => (hFm n).aemeasurable)
    let L := fun z : ℝ × ℝ × ℝ => z.2.2 / (z.1 * z.2.2 - z.2.1 ^ 2)
    let R := fun z : ℝ × ℝ × ℝ => -z.2.1 / (z.1 * z.2.2 - z.2.1 ^ 2)
    let W := fun n ω => (S 0 n ω, S 1 n ω, S 2 n ω)
    let w := (f x, (0 : ℝ), f x)
    have hL : ContinuousAt (fun z => L z - (f x)⁻¹) w := by
      dsimp only [L]
      exact ((by fun_prop : ContinuousAt (fun z : ℝ × ℝ × ℝ => z.2.2) w).div (by fun_prop) hDen).sub
        continuousAt_const
    have hR : ContinuousAt R w := by
      dsimp only [R]
      exact (by fun_prop : ContinuousAt (fun z : ℝ × ℝ × ℝ => -z.2.1) w).div (by fun_prop) hDen
    have hW := tendstoInMeasure_pair (E := ℝ) (F := ℝ × ℝ) hs₀
      (tendstoInMeasure_pair (E := ℝ) (F := ℝ) hs₁ hs₂)
    have hL₀ : L w - (f x)⁻¹ = 0 := by
      dsimp [L, w]
      simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero]
      field_simp [hf']
      simp
    have hR₀ : R w = 0 := by simp [R, w]
    have hLd := tendstoInMeasure_continuousAt (E := ℝ × ℝ × ℝ) (F := ℝ) hW hL
    have hRd := tendstoInMeasure_continuousAt (E := ℝ × ℝ × ℝ) (F := ℝ) hW hR
    rw [hL₀] at hLd
    rw [hR₀] at hRd
    have hl : TendstoInMeasure P (fun n ω => T 0 n ω * (L (W n ω) - (f x)⁻¹)) atTop (fun _ => 0) :=
      zeroInProb_iff.mp (tendstoInProbZero_of_isBoundedInProb_mul (hTight 0) (zeroInProb_iff.mpr hLd))
    have hr : TendstoInMeasure P (fun n ω => T 1 n ω * R (W n ω)) atTop (fun _ => 0) :=
      zeroInProb_iff.mp (tendstoInProbZero_of_isBoundedInProb_mul (hTight 1) (zeroInProb_iff.mpr hRd))
    refine (inProb_zero_add (inProb_zero_add hl hr) hLB).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    refine Eventually.of_forall fun ω => ?_
    let X := fun i : Fin n => (Z i ω).1
    let Y := fun i : Fin n => (Z i ω).2
    have ha : (n : ℝ) * h n ≠ 0 := (mul_pos (Nat.cast_pos.mpr hn) (hA.bandwidth_positive n)).ne'
    have hF : llFit K x (h n) X Y - designWeightedMean (llWeight K x (h n) X) X m =
        llFit K x (h n) X (fun i => Y i - m (X i)) := fit_linear_difference _ _ _
    have hres := ll_normalized_identity ((n : ℝ) * h n) ha K x (h n) X (fun i => Y i - m (X i))
    have ht : A n * llFit K x (h n) X (fun i => Y i - m (X i)) =
        T 0 n ω * L (W n ω) + T 1 n ω * R (W n ω) := by
      simp only [hres, T, S, normalizedKernelSum, sampleDesignMoment, pow_zero, pow_one, mul_one, X, Y, E, L, R, W,
        div_eq_mul_inv]
      ring
    change T 0 n ω * (L (W n ω) - (f x)⁻¹) + T 1 n ω * R (W n ω) + A n *
      (designWeightedMean (llWeight K x (h n) X) X m - m x - h n ^ 2 * c) = F n ω - F₀ n ω
    have ht' : T 0 n ω * L (W n ω) + T 1 n ω * R (W n ω) = A n *
        (llFit K x (h n) X Y - designWeightedMean (llWeight K x (h n) X) X m) := by rw [← ht, hF]
    change _ = A n * (llFit K x (h n) X Y - m x - h n ^ 2 * c) - T 0 n ω / f x
    rw [show T 0 n ω * (L (W n ω) - (f x)⁻¹) + T 1 n ω * R (W n ω) =
      (T 0 n ω * L (W n ω) + T 1 n ω * R (W n ω)) - T 0 n ω / f x by ring, ht']
    ring

set_option maxHeartbeats 1500000 in
/-- ECON Theorem 19.10. Undersmoothing makes the second-order centering term
negligible for both regression fits. -/
theorem theorem_19_10 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ℝ × ℝ} {f m σ₂ K : ℝ → ℝ} {r B x : ℝ} {h : ℕ → ℝ} {N : Set ℝ}
    (hS : RegressionSample19 P Z f m σ₂) (hA : Assumption19_1 h x N f m σ₂)
    (hK : Kernel19 K r B) (hm : ContDiffOn ℝ 2 m N) (hf : ContDiffOn ℝ 1 f N)
    (hM : LocalResidualMoment19 P (Z 0) m N)
    (hRate : Tendsto (fun n : ℕ => (n : ℝ) * h n ^ 5) atTop (𝓝 0)) :
    let Q := gaussianReal 0 (kernelRoughness K * σ₂ x / f x).toNNReal
    (TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt ((n : ℝ) * h n) *
      (nwFit K x (h n) (fun i : Fin n => (Z i ω).1) (fun i => (Z i ω).2) - m x))
      atTop (id : ℝ → ℝ) (fun _ => P) Q) ∧
    (TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt ((n : ℝ) * h n) *
      (llFit K x (h n) (fun i : Fin n => (Z i ω).1) (fun i => (Z i ω).2) - m x))
      atTop (id : ℝ → ℝ) (fun _ => P) Q) := by
  intro Q
  let c := iteratedDeriv 2 m x / 2
  let A := fun n : ℕ => Real.sqrt ((n : ℝ) * h n)
  have hB : (fun n : ℕ => (n : ℝ) * h n ^ 5) =O[atTop] (fun _ : ℕ => (1 : ℝ)) :=
    ((Asymptotics.isLittleO_one_iff ℝ).mpr hRate).isBigO
  obtain ⟨hn, hl⟩ := theorem_19_9 hS hA hK hm hf hM hB
  have hStep (U : ℕ → Ω → ℝ) (c₀ : ℝ)
      (hU : TendstoInDistribution (fun n ω => A n * (U n ω - h n ^ 2 * c₀)) atTop
        (id : ℝ → ℝ) (fun _ => P) Q) :
      TendstoInDistribution (fun n ω => A n * U n ω) atTop (id : ℝ → ℝ) (fun _ => P) Q := by
    have hEq (n : ℕ) : A n * h n ^ 2 = Real.sqrt ((n : ℝ) * h n ^ 5) := by
      have hSqrt : Real.sqrt ((h n ^ 2) ^ 2) = h n ^ 2 := Real.sqrt_sq (sq_nonneg _)
      have hr : 0 ≤ (n : ℝ) * h n := mul_nonneg (Nat.cast_nonneg _) (hA.bandwidth_positive n).le
      calc
        _ = Real.sqrt ((n : ℝ) * h n) * Real.sqrt ((h n ^ 2) ^ 2) := by rw [hSqrt]
        _ = Real.sqrt ((n : ℝ) * h n * (h n ^ 2) ^ 2) := (Real.sqrt_mul hr _).symm
        _ = _ := congrArg Real.sqrt (by ring)
    have ht : Tendsto (fun n => A n * h n ^ 2 * c₀) atTop (𝓝 0) := by
      simp_rw [hEq]
      simpa only [Real.sqrt_zero, zero_mul] using (hRate.sqrt.mul_const c₀)
    have hp := tendstoInMeasure_of_tendsto_ae (μ := P) (f := fun n (_ : Ω) => A n * h n ^ 2 * c₀)
      (g := fun _ => 0) (fun _ => aestronglyMeasurable_const) (Eventually.of_forall fun _ => ht)
    have hAEM (n : ℕ) : AEMeasurable (fun ω => A n * U n ω) P := by
      have h := (hU.forall_aemeasurable n).add (aemeasurable_const : AEMeasurable (fun _ : Ω => A n * h n ^ 2 * c₀) P)
      convert h using 1
      funext ω
      simp only [Pi.add_apply]
      ring
    refine tendstoInDistribution_of_tendstoInMeasure_sub _ id hU (hp.congr_left ?_) hAEM
    intro n
    refine Eventually.of_forall fun ω => ?_
    change A n * h n ^ 2 * c₀ = A n * U n ω - A n * (U n ω - h n ^ 2 * c₀)
    ring
  exact ⟨hStep _ (c + deriv f x * deriv m x / f x) hn, hStep _ c hl⟩

end Hansen_METRICS.Ch19
