import Hansen_METRICS.Ch19.InteriorLimits
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set AsymptoticStatistics
open scoped ENNReal Topology Asymptotics

namespace Hansen_METRICS.Ch19

/-- ECON Theorem 19.5. Probability-order decomposition of a bias expansion
with deterministic bandwidth and a stated centering term. -/
def BiasExpansion19 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (h : ℕ → ℝ)
    (order : ℕ) (center : ℕ → ℝ) (bias : ℕ → Ω → ℝ) : Prop :=
  ∃ R₁ R₂ : ℕ → Ω → ℝ,
    (∀ n ω, bias n ω - center n = R₁ n ω + R₂ n ω) ∧
    TendstoInProbZero (fun _ => P) (fun n ω => R₁ n ω / h n ^ order) ∧
    IsBoundedInProb (fun _ => P) (fun n ω => R₂ n ω / Real.sqrt (h n / (n : ℝ)))

private theorem bias_of_littleO {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : ℕ → ℝ} {j : ℕ} {b : ℕ → ℝ} {M : ℕ → Ω → ℝ}
    (hO : TendstoInMeasure P (fun n ω => (M n ω - b n) / h n ^ j) atTop (fun _ => 0)) :
    BiasExpansion19 P h j b M := by
  refine ⟨(fun n ω => M n ω - b n), 0, fun n ω => by simp, ?_, ?_⟩
  · simpa only [TendstoInProbZero, sub_zero] using tendstoInMeasure_iff_measureReal_norm.mp hO
  · intro ε hε
    refine ⟨0, fun n => ?_⟩
    simpa using hε.le

/-- ECON Theorem 19.5. The side of the design available at an endpoint. -/
def designHalfline (lower : Bool) (x : ℝ) : Set ℝ := if lower then Ici x else Iic x

/-- ECON Theorem 19.5. The one-sided kernel at an endpoint. -/
def oneSidedKernel19 (lower : Bool) (K : ℝ → ℝ) : ℝ → ℝ := (designHalfline lower 0).indicator K

private theorem measurableSet_designHalfline (lower : Bool) (x : ℝ) :
    MeasurableSet (designHalfline lower x) := by
  cases lower <;> simp [designHalfline, measurableSet_Ici, measurableSet_Iic]

private theorem offset_halfline (lower : Bool) {x b v : ℝ} (hb : 0 < b) :
    kernelOffset x b v ∈ designHalfline lower 0 ↔ v ∈ designHalfline lower x := by
  cases lower
  · simp [designHalfline, kernelOffset, div_nonpos_iff, hb.le, not_le.mpr hb]
  · simp [designHalfline, kernelOffset, le_div_iff₀ hb, sub_nonneg]

private theorem design_on_halfline {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : ℕ → Ω → ℝ × ℝ} {f m σ₂ : ℝ → ℝ} (hS : RegressionSample19 P Z f m σ₂)
    (lower : Bool) (x : ℝ) (hf : ∀ v ∉ designHalfline lower x, f v = 0) :
    ∀ᵐ ω ∂P, ∀ i, (Z i ω).1 ∈ designHalfline lower x := by
  let s := designHalfline lower x
  have hs := measurableSet_designHalfline lower x
  refine ae_all_iff.mpr fun i => ?_
  have hi : P.map (Prod.fst ∘ Z i) = volume.withDensity (fun v => ENNReal.ofReal (f v)) :=
    ((hS.ident_distrib i).comp measurable_fst).map_eq.trans hS.density
  have hX : Measurable (Prod.fst ∘ Z i) := measurable_fst.comp (hS.measurable_pair i)
  have hM : P ((Prod.fst ∘ Z i) ⁻¹' sᶜ) = 0 := by
    rw [← Measure.map_apply hX hs.compl, hi, withDensity_apply _ hs.compl]
    apply lintegral_eq_zero_iff' hS.density_measurable.ennreal_ofReal.aemeasurable |>.mpr
    change ∀ᵐ v ∂(volume : Measure ℝ).restrict sᶜ, ENNReal.ofReal (f v) = 0
    rw [ae_restrict_iff' hs.compl]
    exact Eventually.of_forall fun v hv => by simp [hf v hv]
  exact ae_iff.mpr hM

private theorem oneSided_moment_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ × ℝ}
    {f m σ₂ K g : ℝ → ℝ} {r B x : ℝ} {h : ℕ → ℝ} {lower : Bool}
    (hS : RegressionSample19 P Z f m σ₂) (hK : Kernel19 K r B)
    (hh : ∀ n, 0 < h n) (h0 : Tendsto h atTop (𝓝 0))
    (hnh : Tendsto (fun n : ℕ => (n : ℝ) * h n) atTop atTop)
    (hf : ∀ v ∉ designHalfline lower x, f v = 0)
    (hfc : ContinuousWithinAt f (designHalfline lower x) x)
    {q : ℕ} (hq : 0 < q) (j : ℕ) (hg : Measurable g)
    (hgc : ContinuousWithinAt g (designHalfline lower x) x) :
    TendstoInMeasure P (normalizedKernelSum Z h (fun n z =>
      K (kernelOffset x (h n) z.1) ^ q * kernelOffset x (h n) z.1 ^ j * g z.1))
      atTop (fun _ => (∫ u in designHalfline lower 0, K u ^ q * u ^ j) * (f x * g x)) := by
  let G := (designHalfline lower 0).indicator (fun u => K u ^ q * u ^ j)
  have hs := measurableSet_designHalfline lower 0
  obtain ⟨hK₀, hK₁, hK₂⟩ := kernel_bounds hK hq j
  have hG : Measurable G := hK₀.indicator hs
  have hGs : ∀ u, r < |u| → G u = 0 := by
    intro u hu
    by_cases hut : u ∈ designHalfline lower 0 <;> simp [G, hut, hK₁ u hu]
  have hB0 : 0 ≤ B ^ q * r ^ j := (norm_nonneg _).trans (hK₂ 0)
  have hGb : ∀ u, ‖G u‖ ≤ B ^ q * r ^ j := by
    intro u
    by_cases hu : u ∈ designHalfline lower 0
    · simpa only [G, indicator_of_mem hu] using hK₂ u
    · simp [G, hu, hB0]
  have hu (n : ℕ) (u : ℝ) (hGu : G u ≠ 0) : x + u * h n ∈ designHalfline lower x := by
    apply (offset_halfline lower (hh n)).mp
    have hEq : kernelOffset x (h n) (x + u * h n) = u := by simp [kernelOffset, (hh n).ne']
    rw [hEq]
    by_contra h
    exact hGu (indicator_of_notMem h _)
  have hlim := designKernelSum_tendstoWithin hS hh h0 hnh hfc hG hK.radius_positive.le hGs hGb hu hg hgc
  have hae := design_on_halfline hS lower x hf
  have hGint : (∫ u, G u) = ∫ u in designHalfline lower 0, K u ^ q * u ^ j := integral_indicator hs
  rw [hGint] at hlim
  refine hlim.congr_left fun n => ?_
  filter_upwards [hae] with ω hω
  unfold normalizedKernelSum
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := (offset_halfline (v := (Z i ω).1) lower (hh n)).mpr (hω i)
  change G (kernelOffset x (h n) (Z i ω).1) * g (Z i ω).1 = _
  rw [show G (kernelOffset x (h n) (Z i ω).1) = _ from indicator_of_mem hi _]

private theorem halfline_mass {K : ℝ → ℝ} {r B : ℝ} (hK : Kernel19 K r B) (lower : Bool) :
    (∫ u in designHalfline lower 0, K u) = 1 / 2 := by
  have heven (u : ℝ) : K |u| = K u := by
    rcases le_or_gt 0 u with hu | hu
    · rw [abs_of_nonneg hu]
    · rw [abs_of_neg hu, hK.even]
  have hEq := integral_comp_abs (f := K)
  simp_rw [heven, hK.mass] at hEq
  have hRight : (∫ u in Ici (0 : ℝ), K u) = 1 / 2 := by
    rw [integral_Ici_eq_integral_Ioi]
    linarith
  cases lower
  · have hLeft := integral_comp_neg_Iic (0 : ℝ) K
    have hFun : (fun u => K (-u)) = K := funext hK.even
    rw [hFun, neg_zero] at hLeft
    change (∫ u in Iic (0 : ℝ), K u) = _
    rw [hLeft, ← integral_Ici_eq_integral_Ioi]
    exact hRight
  · exact hRight

private theorem halfline_first {K : ℝ → ℝ} {r B : ℝ} (hK : Kernel19 K r B) (lower : Bool) :
    (∫ u in designHalfline lower 0, K u * u) = (if lower then 1 else -1) * boundaryMoment K 1 := by
  have hRight : (∫ u in Ici (0 : ℝ), K u * u) = boundaryMoment K 1 := by
    simp only [boundaryMoment, pow_one, mul_comm]
  cases lower
  · have hLeft := integral_comp_neg_Iic (0 : ℝ) (fun u => K u * u)
    have hFun : (fun u => K (-u) * (-u)) = fun u => -(K u * u) := by
      funext u
      simp [hK.even u]
    change (∫ u in Iic (0 : ℝ), K (-u) * (-u)) = _ at hLeft
    rw [hFun, integral_neg, neg_zero] at hLeft
    simp only [designHalfline, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul]
    rw [← hRight, integral_Ici_eq_integral_Ioi]
    linarith
  · simpa only [designHalfline, ↓reduceIte, one_mul] using hRight

/-- ECON Theorem 19.5. Agreement outside an event whose probability tends to
zero preserves convergence in probability. -/
theorem adopt_on_large_event {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a b : ℕ → Ω → ℝ} {c : ℝ} (ha : TendstoInMeasure P a atTop (fun _ => c))
    {bad : ℕ → Set Ω} (hb : Tendsto (fun n => P (bad n)) atTop (𝓝 0))
    (heq : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, ω ∉ bad n → a n ω = b n ω) :
    TendstoInMeasure P b atTop (fun _ => c) := by
  rw [tendstoInMeasure_iff_norm] at ha ⊢
  intro ε hε
  have hlim := (ha ε hε).add hb
  rw [zero_add] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [heq] with n hn
  apply (measure_mono_ae ?_).trans (measure_union_le _ _)
  filter_upwards [hn] with ω hw hεω
  apply or_iff_not_imp_right.mpr
  intro hnot
  change ε ≤ ‖a n ω - c‖
  rwa [hw hnot]

private theorem rarely_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : ℕ → Ω → ℝ} {u : ℝ} (hu : u ≠ 0)
    (hU : TendstoInMeasure P U atTop (fun _ => u)) :
    Tendsto (fun n => P {ω | U n ω = 0}) atTop (𝓝 0) := by
  have h := tendstoInMeasure_iff_norm.mp hU |u| (abs_pos.mpr hu)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => zero_le) (fun n => measure_mono ?_)
  intro ω hω
  simp [Real.norm_eq_abs, show U n ω = 0 from hω]

/-- ECON Theorem 19.5. The difference quotient extended by its derivative at
the evaluation point is measurable and continuous from the appropriate side. -/
theorem slopeExtension {m : ℝ → ℝ} {x d : ℝ} {s : Set ℝ}
    (hm : Measurable m) (hd : HasDerivWithinAt m d s x) :
    ∃ q : ℝ → ℝ, Measurable q ∧ ContinuousWithinAt q s x ∧ q x = d ∧
      ∀ v, m v - m x = (v - x) * q v := by
  let q := fun v => if v = x then d else (m v - m x) / (v - x)
  refine ⟨q, ?_, ?_, by simp [q], ?_⟩
  · dsimp [q]
    exact measurable_const.piecewise (measurableSet_singleton x)
      ((hm.sub_const _).div (measurable_id.sub_const _))
  · rw [← continuousWithinAt_sdiff_self]
    have hp : ∀ᶠ v in 𝓝[s \ {x}] x, v ≠ x := eventually_mem_nhdsWithin.mono fun _ hv => hv.2
    have ht := hasDerivWithinAt_iff_tendsto_slope.mp hd
    change Tendsto q (𝓝[s \ {x}] x) (𝓝 (q x))
    rw [show q x = d by simp [q]]
    refine ht.congr' ?_
    filter_upwards [hp] with v hv
    simp [q, hv, slope_def_field]
  · intro v
    by_cases hv : v = x
    · subst v
      simp
    · simp only [q, hv, ↓reduceIte]
      field_simp [sub_ne_zero.mpr hv]

set_option maxHeartbeats 1000000 in
/-- ECON Theorem 19.5. The Nadaraya-Watson boundary bias is first order, with
the corrected first half-line moment and the opposite sign at the upper endpoint. -/
theorem theorem_19_5 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ℝ × ℝ} {f m σ₂ K : ℝ → ℝ} {r B x d : ℝ} {h : ℕ → ℝ} (lower : Bool)
    (hS : RegressionSample19 P Z f m σ₂) (hK : Kernel19 K r B)
    (hh : ∀ n, 0 < h n) (h0 : Tendsto h atTop (𝓝 0))
    (hnh : Tendsto (fun n : ℕ => (n : ℝ) * h n) atTop atTop)
    (hf : ∀ v ∉ designHalfline lower x, f v = 0)
    (hfc : ContinuousWithinAt f (designHalfline lower x) x) (hfpos : 0 < f x)
    (hd : HasDerivWithinAt m d (designHalfline lower x) x) :
    BiasExpansion19 P h 1 (fun n => h n * (d * ((if lower then 1 else -1) * 2 * boundaryMoment K 1)))
      (fun n ω => designWeightedMean (nwWeight K x (h n) (fun i : Fin n => (Z i ω).1))
        (fun i => (Z i ω).1) m - m x) := by
  obtain ⟨q, hqm, hqc, hq, hrep⟩ := slopeExtension hS.regression_measurable hd
  let X : (n : ℕ) → Ω → Fin n → ℝ := fun _ ω i => (Z i ω).1
  let S := normalizedKernelSum Z h (fun n z => K (kernelOffset x (h n) z.1))
  let T := normalizedKernelSum Z h (fun n z => K (kernelOffset x (h n) z.1) *
      kernelOffset x (h n) z.1 * q z.1)
  let c := d * ((if lower then 1 else -1) * 2 * boundaryMoment K 1)
  let b := (if lower then 1 else -1) * boundaryMoment K 1 * (f x * d)
  have hSlim : TendstoInMeasure P S atTop (fun _ => f x / 2) := by
    have h := oneSided_moment_tendsto hS hK hh h0 hnh hf hfc (by decide : 0 < 1) 0
      (measurable_const (a := (1 : ℝ))) continuousWithinAt_const
    have hEq : (1 / 2 : ℝ) * f x = f x / 2 := by ring
    simpa only [S, pow_one, pow_zero, mul_one, halfline_mass hK lower, hEq] using h
  have hT : TendstoInMeasure P T atTop (fun _ => b) := by
    simpa only [T, b, pow_one, hq, halfline_first hK lower] using
      oneSided_moment_tendsto hS hK hh h0 hnh hf hfc (by decide : 0 < 1) 1 hqm hqc
  have hSn : f x / 2 ≠ 0 := (half_pos hfpos).ne'
  have hpair := tendstoInMeasure_pair (E := ℝ) (F := ℝ) hT hSlim
  have hc : ContinuousAt (fun z : ℝ × ℝ => z.1 / z.2 - c) (b, f x / 2) :=
    (continuousAt_fst.div continuousAt_snd hSn).sub continuousAt_const
  have hlim := tendstoInMeasure_continuousAt (E := ℝ × ℝ) (F := ℝ) hpair hc
  have hcent : b / (f x / 2) - c = 0 := by
    dsimp [b, c]
    field_simp [hfpos.ne']
    ring
  rw [hcent] at hlim
  apply bias_of_littleO
  refine adopt_on_large_event hlim (rarely_zero hSn hSlim) ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  refine Eventually.of_forall fun ω hω => ?_
  let k := fun i : Fin n => K (kernelOffset x (h n) (X n ω i))
  let r := fun i : Fin n => kernelOffset x (h n) (X n ω i)
  let a := (n : ℝ) * h n
  let s := ∑ i, k i
  have ha : a ≠ 0 := (mul_pos (Nat.cast_pos.mpr hn) (hh n)).ne'
  have hS₀ : S n ω = a⁻¹ * s := rfl
  have hs : s ≠ 0 := by
    intro h
    exact hω (by simp [hS₀, h])
  have hT₀ : T n ω = a⁻¹ * ∑ i, k i * r i * q (X n ω i) := rfl
  change T n ω / S n ω - c =
    (designWeightedMean (nwWeight K x (h n) (X n ω)) (X n ω) m - m x - h n * c) / h n ^ 1
  rw [hT₀, hS₀]
  simp only [pow_one]
  have hFit : designWeightedMean (nwWeight K x (h n) (X n ω)) (X n ω) m - m x =
      (∑ i, k i * (m (X n ω i) - m x)) / s := by
    change (∑ i, k i / s * m (X n ω i)) - m x = _
    have hEq : (∑ i, k i / s * m (X n ω i)) = (∑ i, k i * m (X n ω i)) / s := by
      simp_rw [div_eq_mul_inv, mul_right_comm (k _), Finset.sum_mul]
    rw [hEq]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    field_simp [hs]
    rw [mul_comm s]
  rw [hFit]
  have hSum : (∑ i, k i * (m (X n ω i) - m x)) = h n * ∑ i, k i * r i * q (X n ω i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hrep]
    dsimp [r, kernelOffset]
    field_simp [(hh n).ne']
  rw [hSum]
  field_simp [ha, hs, (hh n).ne']

/-- ECON Theorem 19.6. A measurable continuous-at-the-endpoint extension of
the second-order regression difference quotient supplied by Taylor's theorem. -/
theorem secondOrderExtension {m : ℝ → ℝ} {x : ℝ} {s : Set ℝ}
    (hm : Measurable m) (hs : Convex ℝ s) (hx : x ∈ s) (hc : ContDiffOn ℝ 2 m s) :
    ∃ q : ℝ → ℝ, Measurable q ∧ ContinuousWithinAt q s x ∧
      q x = iteratedDerivWithin 2 m s x / 2 ∧
      ∀ v, m v - m x = derivWithin m s x * (v - x) + (v - x) ^ 2 * q v := by
  let c := iteratedDerivWithin 2 m s x / 2
  let R := fun v => m v - taylorWithinEval m 2 s x v
  let q := fun v => c + R v / (v - x) ^ 2
  have hPoly (v : ℝ) : taylorWithinEval m 2 s x v =
      m x + derivWithin m s x * (v - x) + c * (v - x) ^ 2 := by
    rw [show (2 : ℕ) = 1 + 1 by decide, taylorWithinEval_succ,
      show (1 : ℕ) = 0 + 1 by decide, taylorWithinEval_succ, taylor_within_zero_eval]
    simp only [Nat.cast_zero, zero_add, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one,
      mul_one, inv_one, one_mul, pow_one, smul_eq_mul, iteratedDerivWithin_one]
    dsimp [c]
    ring
  have hR : Measurable R := by
    dsimp only [R]
    simp_rw [hPoly]
    have hP : Measurable (fun v => m x + derivWithin m s x * (v - x) + c * (v - x) ^ 2) := by fun_prop
    exact hm.sub hP
  have hqx : q x = c := by simp [q, R]
  have ht := (taylor_isLittleO hs hx hc).tendsto_div_nhds_zero
  refine ⟨q, ?_, ?_, hqx, ?_⟩
  · dsimp only [q]
    exact measurable_const.add (hR.div ((measurable_id.sub_const x).pow_const 2))
  · change Tendsto q (𝓝[s] x) (𝓝 (q x))
    rw [hqx, ← add_zero c]
    exact tendsto_const_nhds.add ht
  · intro v
    by_cases hv : v = x
    · subst v
      simp
    · dsimp only [q, R]
      rw [hPoly]
      field_simp [sub_ne_zero.mpr hv]
      ring

private theorem ll_scaled_bias_pointwise {n : ℕ} (a : ℝ) (ha : a ≠ 0)
    (K m q : ℝ → ℝ) (x b d : ℝ) (hb : b ≠ 0) (X : Fin n → ℝ)
    (hrep : ∀ v, m v - m x = d * (v - x) + (v - x) ^ 2 * q v) :
    let S : ℕ → ℝ := fun j => a⁻¹ * sampleDesignMoment K x b X j
    let T : ℕ → ℝ := fun j => a⁻¹ * ∑ i, K (kernelOffset x b (X i)) *
      kernelOffset x b (X i) ^ j * q (X i)
    S 0 * S 2 - S 1 ^ 2 ≠ 0 →
    (designWeightedMean (llWeight K x b X) X m - m x) / b ^ 2 =
      (S 2 * T 2 - S 1 * T 3) / (S 0 * S 2 - S 1 ^ 2) := by
  intro S T hD
  let r := fun i => kernelOffset x b (X i)
  let F := fun i => K (r i)
  let U := fun (j : ℕ) => a⁻¹ * ∑ i, F i * r i ^ j * m (X i)
  have hU (j : ℕ) : U j = m x * S j + d * b * S (j + 1) + b ^ 2 * T (j + 2) := by
    dsimp only [U, S, T, sampleDesignMoment]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hRi : X i - x = r i * b := by dsimp [r, kernelOffset]; rw [div_mul_cancel₀ _ hb]
    have hm : m (X i) = m x + d * (r i * b) + (r i * b) ^ 2 * q (X i) := by
      have hr := hrep (X i)
      rw [hRi] at hr
      linarith
    rw [hm]
    simp only [pow_add]
    ring
  have hfit : designWeightedMean (llWeight K x b X) X m =
      (S 2 * U 0 - S 1 * U 1) / (S 0 * S 2 - S 1 ^ 2) :=
    ll_normalized_identity a ha K x b X (m ∘ X)
  rw [hfit, hU 0, hU 1]
  norm_num only [Nat.reduceAdd]
  have hnum : S 2 * (m x * S 0 + d * b * S 1 + b ^ 2 * T 2) -
      S 1 * (m x * S 1 + d * b * S 2 + b ^ 2 * T 3) =
      m x * (S 0 * S 2 - S 1 ^ 2) + b ^ 2 * (S 2 * T 2 - S 1 * T 3) := by ring
  rw [hnum, add_div, mul_div_cancel_right₀ _ hD, add_sub_cancel_left, mul_div_assoc,
    mul_div_cancel_left₀ _ (pow_ne_zero _ hb)]

set_option maxHeartbeats 1000000 in
/-- ECON Theorem 19.6. The local linear bias expansion from the limiting design
moments and a second-order Taylor difference quotient. -/
theorem ll_bias_from_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ × ℝ} {x d : ℝ} {h : ℕ → ℝ} {K m q : ℝ → ℝ}
    (hh : ∀ n, 0 < h n)
    (hrep : ∀ v, m v - m x = d * (v - x) + (v - x) ^ 2 * q v)
    {s₀ s₁ s₂ t₂ t₃ : ℝ}
    (hS₀ : TendstoInMeasure P (normalizedKernelSum Z h (fun n z => K (kernelOffset x (h n) z.1)))
      atTop (fun _ => s₀))
    (hS₁ : TendstoInMeasure P (normalizedKernelSum Z h (fun n z => K (kernelOffset x (h n) z.1) *
      kernelOffset x (h n) z.1)) atTop (fun _ => s₁))
    (hS₂ : TendstoInMeasure P (normalizedKernelSum Z h (fun n z => K (kernelOffset x (h n) z.1) *
      kernelOffset x (h n) z.1 ^ 2)) atTop (fun _ => s₂))
    (hT₂ : TendstoInMeasure P (normalizedKernelSum Z h (fun n z => K (kernelOffset x (h n) z.1) *
      kernelOffset x (h n) z.1 ^ 2 * q z.1)) atTop (fun _ => t₂))
    (hT₃ : TendstoInMeasure P (normalizedKernelSum Z h (fun n z => K (kernelOffset x (h n) z.1) *
      kernelOffset x (h n) z.1 ^ 3 * q z.1)) atTop (fun _ => t₃))
    (hden : s₀ * s₂ - s₁ ^ 2 ≠ 0) :
    BiasExpansion19 P h 2 (fun n => h n ^ 2 * ((s₂ * t₂ - s₁ * t₃) / (s₀ * s₂ - s₁ ^ 2)))
      (fun n ω => designWeightedMean (llWeight K x (h n) (fun i : Fin n => (Z i ω).1))
        (fun i => (Z i ω).1) m - m x) := by
  let c := (s₂ * t₂ - s₁ * t₃) / (s₀ * s₂ - s₁ ^ 2)
  let A := fun z : ℝ × ℝ × ℝ × ℝ × ℝ =>
    (z.2.2.1 * z.2.2.2.1 - z.2.1 * z.2.2.2.2) / (z.1 * z.2.2.1 - z.2.1 ^ 2) - c
  have hA : ContinuousAt A (s₀, s₁, s₂, t₂, t₃) := by
    dsimp [A]
    exact ((by fun_prop : ContinuousAt (fun z : ℝ × ℝ × ℝ × ℝ × ℝ =>
      z.2.2.1 * z.2.2.2.1 - z.2.1 * z.2.2.2.2) (s₀, s₁, s₂, t₂, t₃)).div
      (by fun_prop) hden).sub continuousAt_const
  have hp₁ := tendstoInMeasure_pair (E := ℝ) (F := ℝ) hT₂ hT₃
  have hp₂ := tendstoInMeasure_pair (E := ℝ) (F := ℝ × ℝ) hS₂ hp₁
  have hp₃ := tendstoInMeasure_pair (E := ℝ) (F := ℝ × ℝ × ℝ) hS₁ hp₂
  have hp₄ := tendstoInMeasure_pair (E := ℝ) (F := ℝ × ℝ × ℝ × ℝ) hS₀ hp₃
  have hlim := tendstoInMeasure_continuousAt (E := ℝ × ℝ × ℝ × ℝ × ℝ) (F := ℝ) hp₄ hA
  have hc : A (s₀, s₁, s₂, t₂, t₃) = 0 := sub_self _
  rw [hc] at hlim
  let D := fun z : ℝ × ℝ × ℝ => z.1 * z.2.2 - z.2.1 ^ 2
  have hD : ContinuousAt D (s₀, s₁, s₂) := by dsimp [D]; fun_prop
  have hp₀ := tendstoInMeasure_pair (E := ℝ) (F := ℝ) hS₁ hS₂
  have hpD := tendstoInMeasure_pair (E := ℝ) (F := ℝ × ℝ) hS₀ hp₀
  have hLimD := tendstoInMeasure_continuousAt (E := ℝ × ℝ × ℝ) (F := ℝ) hpD hD
  have hRare := rarely_zero hden hLimD
  apply bias_of_littleO
  refine adopt_on_large_event hlim hRare ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  refine Eventually.of_forall fun ω hω => ?_
  let a := (n : ℝ) * h n
  let X := fun i : Fin n => (Z i ω).1
  let S := fun j => a⁻¹ * sampleDesignMoment K x (h n) X j
  let T := fun j => a⁻¹ * ∑ i, K (kernelOffset x (h n) (X i)) *
    kernelOffset x (h n) (X i) ^ j * q (X i)
  have ha : a ≠ 0 := (mul_pos (Nat.cast_pos.mpr hn) (hh n)).ne'
  have hDet : S 0 * S 2 - S 1 ^ 2 ≠ 0 := by
    simpa only [D, S, normalizedKernelSum, a, sampleDesignMoment, X, pow_zero, mul_one, pow_one] using hω
  have hPoint := ll_scaled_bias_pointwise a ha K m q x (h n) d (hh n).ne' X hrep hDet
  have heq : (designWeightedMean (llWeight K x (h n) X) X m - m x) / h n ^ 2 - c =
      (designWeightedMean (llWeight K x (h n) X) X m - m x - h n ^ 2 * c) / h n ^ 2 := by
    field_simp [(hh n).ne']
  refine (Eq.trans ?_ heq)
  simpa only [A, normalizedKernelSum, sampleDesignMoment, a, X, pow_zero, mul_one, pow_one] using
    congrArg (· - c) hPoint.symm

private theorem integrable_boundary_power {K : ℝ → ℝ} {r B : ℝ} (hK : Kernel19 K r B)
    {q : ℕ} (hq : 0 < q) (j : ℕ) : IntegrableOn (fun u => K u ^ q * u ^ j) (Ici 0) := by
  obtain ⟨hm, hs, hb⟩ := kernel_bounds hK hq j
  exact (integrable_compact_weight hm hs hb).integrableOn

private theorem boundaryMoment_det_pos {K : ℝ → ℝ} {r B : ℝ} (hK : Kernel19 K r B) :
    0 < boundaryMoment K 0 * boundaryMoment K 2 - boundaryMoment K 1 ^ 2 := by
  let ν := boundaryMoment K
  have hν₀ : ν 0 = 1 / 2 := by
    simpa only [ν, boundaryMoment, pow_zero, one_mul, designHalfline, ↓reduceIte] using
      halfline_mass hK true
  let c := ν 1 / ν 0
  let G := fun u => (u - c) ^ 2 * K u
  have hm (j : ℕ) : IntegrableOn (fun u => u ^ j * K u) (Ici 0) := by
    simpa only [mul_comm, pow_one] using integrable_boundary_power hK (by decide : 0 < 1) j
  have hrepr : G = fun u => u ^ 2 * K u - (2 * c) * (u ^ 1 * K u) + c ^ 2 * (u ^ 0 * K u) := by
    funext u
    dsimp only [G]
    ring
  have hGi : IntegrableOn G (Ici 0) := by
    rw [hrepr]
    exact ((hm 2).sub ((hm 1).const_mul _)).add ((hm 0).const_mul _)
  have hGpos : 0 < ∫ u in Ici (0 : ℝ), G u := by
    apply lt_of_le_of_ne (integral_nonneg fun u => mul_nonneg (sq_nonneg _) (hK.nonnegative u))
    intro hzero
    have hz := (integral_eq_zero_iff_of_nonneg (μ := (volume : Measure ℝ).restrict (Ici 0))
      (f := G) (fun u => mul_nonneg (sq_nonneg _) (hK.nonnegative u)) hGi).mp hzero.symm
    have hne : ∀ᵐ u ∂(volume : Measure ℝ).restrict (Ici 0), u ≠ c := by
      apply ae_restrict_of_ae
      rw [ae_iff]
      simp only [not_not]
      exact measure_singleton c
    have hKzero : K =ᵐ[(volume : Measure ℝ).restrict (Ici 0)] 0 := by
      filter_upwards [hz, hne] with u hu huc
      exact (mul_eq_zero.mp hu).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr huc))
    have hcontra : ν 0 = 0 := by
      change (∫ u in Ici (0 : ℝ), u ^ 0 * K u) = 0
      simp only [pow_zero, one_mul, integral_congr_ae hKzero, Pi.zero_apply, integral_zero]
    linarith
  have hI : (∫ u in Ici (0 : ℝ), G u) = ν 2 - (2 * c) * ν 1 + c ^ 2 * ν 0 := by
    rw [hrepr]
    let F := fun j u => u ^ (j : ℕ) * K u
    let f₁ := fun u => (2 * c) * F 1 u
    let f₀ := fun u => c ^ 2 * F 0 u
    have h₁ : IntegrableOn f₁ (Ici 0) := (hm 1).const_mul _
    have h₀ : IntegrableOn f₀ (Ici 0) := (hm 0).const_mul _
    calc
      _ = (∫ u in Ici (0 : ℝ), (F 2 - f₁) u) + ∫ u in Ici (0 : ℝ), f₀ u :=
        integral_add ((hm 2).sub h₁) h₀
      _ = ((∫ u in Ici (0 : ℝ), F 2 u) - ∫ u in Ici (0 : ℝ), f₁ u) +
          ∫ u in Ici (0 : ℝ), f₀ u :=
        congrArg (· + ∫ u in Ici (0 : ℝ), f₀ u) (integral_sub (hm 2) h₁)
      _ = _ := by
        dsimp only [f₁, f₀]
        rw [integral_const_mul, integral_const_mul]
        rfl
  rw [hI] at hGpos
  change 0 < ν 0 * ν 2 - ν 1 ^ 2
  rw [hν₀] at hGpos ⊢
  dsimp only [c] at hGpos
  rw [hν₀] at hGpos
  nlinarith

private theorem boundary_roughness_eq {K : ℝ → ℝ} {r B : ℝ} (hK : Kernel19 K r B) :
    let ν := boundaryMoment K
    let V := fun j : ℕ => ∫ u in Ici (0 : ℝ), K u ^ 2 * u ^ j
    kernelRoughness (boundaryKernel K) =
      (ν 2 ^ 2 * V 0 - 2 * ν 2 * ν 1 * V 1 + ν 1 ^ 2 * V 2) /
        (ν 0 * ν 2 - ν 1 ^ 2) ^ 2 := by
  intro ν V
  let D := ν 0 * ν 2 - ν 1 ^ 2
  let g := fun u => (ν 2 ^ 2 * (K u ^ 2 * u ^ 0) -
      (2 * ν 2 * ν 1) * (K u ^ 2 * u ^ 1) + ν 1 ^ 2 * (K u ^ 2 * u ^ 2)) / D ^ 2
  have heq : (fun u => boundaryKernel K u ^ 2) = (Ici (0 : ℝ)).indicator g := by
    funext u
    by_cases hu : 0 ≤ u
    · simp only [boundaryKernel, hu, ↓reduceIte, indicator_of_mem (show u ∈ Ici (0 : ℝ) from hu), g]
      change (((ν 2 - ν 1 * u) * K u) / D) ^ 2 = _
      simp only [div_eq_mul_inv, mul_pow, pow_zero, pow_one, mul_one, inv_pow]
      ring
    · simp [boundaryKernel, hu]
  rw [kernelRoughness, heq, integral_indicator measurableSet_Ici]
  have hVi (j : ℕ) := integrable_boundary_power hK (by decide : 0 < 2) j
  simp only [g, div_eq_mul_inv, integral_mul_const]
  let F := fun j u => K u ^ 2 * u ^ (j : ℕ)
  let f₀ := fun u => ν 2 ^ 2 * F 0 u
  let f₁ := fun u => (2 * ν 2 * ν 1) * F 1 u
  let f₂ := fun u => ν 1 ^ 2 * F 2 u
  have h₀ : IntegrableOn f₀ (Ici 0) := (hVi 0).const_mul _
  have h₁ : IntegrableOn f₁ (Ici 0) := (hVi 1).const_mul _
  have h₂ : IntegrableOn f₂ (Ici 0) := (hVi 2).const_mul _
  calc
    _ = ((∫ u in Ici (0 : ℝ), (f₀ - f₁) u) + ∫ u in Ici (0 : ℝ), f₂ u) * (D ^ 2)⁻¹ :=
      congrArg (· * (D ^ 2)⁻¹) (integral_add (h₀.sub h₁) h₂)
    _ = (((∫ u in Ici (0 : ℝ), f₀ u) - ∫ u in Ici (0 : ℝ), f₁ u) +
        ∫ u in Ici (0 : ℝ), f₂ u) * (D ^ 2)⁻¹ :=
      congrArg (fun a => (a + ∫ u in Ici (0 : ℝ), f₂ u) * (D ^ 2)⁻¹) (integral_sub h₀ h₁)
    _ = _ := by
      dsimp only [f₀, f₁, f₂]
      rw [integral_const_mul, integral_const_mul, integral_const_mul]

set_option maxHeartbeats 2000000 in
/-- ECON Theorem 19.6. Local linear smoothing at a lower support endpoint has
second-order bias and the variance of its one-sided equivalent kernel. -/
theorem theorem_19_6 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ℝ × ℝ} {f m σ₂ K : ℝ → ℝ} {r B x δ : ℝ} {h : ℕ → ℝ}
    (hS : RegressionSample19 P Z f m σ₂) (hK : Kernel19 K r B)
    (hh : ∀ n, 0 < h n) (h0 : Tendsto h atTop (𝓝 0))
    (hnh : Tendsto (fun n : ℕ => (n : ℝ) * h n) atTop atTop)
    (hf : ∀ v < x, f v = 0) (hfc : ContinuousWithinAt f (Ici x) x) (hfpos : 0 < f x)
    (hδ : 0 < δ) (hm : ContDiffOn ℝ 2 m (Icc x (x + δ)))
    (hσ : ContinuousWithinAt σ₂ (Ici x) x) :
    let ν := boundaryMoment K
    let Bₓ := (iteratedDerivWithin 2 m (Icc x (x + δ)) x / 2) *
      ((ν 2 ^ 2 - ν 1 * ν 3) / (ν 0 * ν 2 - ν 1 ^ 2))
    (BiasExpansion19 P h 2 (fun n => h n ^ 2 * Bₓ)
      (fun n ω => designWeightedMean (llWeight K x (h n) (fun i : Fin n => (Z i ω).1))
        (fun i => (Z i ω).1) m - m x)) ∧
    (TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ) * h n * designWeightedVariance
      (llWeight K x (h n) (fun i : Fin n => (Z i ω).1)) (fun i => (Z i ω).1) σ₂)
      atTop (fun _ => kernelRoughness (boundaryKernel K) * σ₂ x / f x)) := by
  intro ν Bₓ
  let S := fun j => normalizedKernelSum Z h (fun n z =>
    K (kernelOffset x (h n) z.1) * kernelOffset x (h n) z.1 ^ j)
  let V := fun j => normalizedKernelSum Z h (fun n z =>
    K (kernelOffset x (h n) z.1) ^ 2 * kernelOffset x (h n) z.1 ^ j * σ₂ z.1)
  let v := fun j : ℕ => ∫ u in Ici (0 : ℝ), K u ^ 2 * u ^ j
  have hKdet := boundaryMoment_det_pos hK
  have hdet : (ν 0 * f x) * (ν 2 * f x) - (ν 1 * f x) ^ 2 ≠ 0 := by
    have heq : (ν 0 * f x) * (ν 2 * f x) - (ν 1 * f x) ^ 2 =
        (ν 0 * ν 2 - ν 1 ^ 2) * f x ^ 2 := by ring
    rw [heq]
    exact mul_ne_zero hKdet.ne' (pow_ne_zero _ hfpos.ne')
  have hfc' : ContinuousWithinAt f (designHalfline true x) x := hfc
  have hf' : ∀ y ∉ designHalfline true x, f y = 0 := fun _ hy => hf _ (lt_of_not_ge hy)
  have hSlim (j : ℕ) : TendstoInMeasure P (S j) atTop (fun _ => ν j * f x) := by
    simpa only [S, ν, boundaryMoment, designHalfline, ↓reduceIte, pow_one, mul_one,
      mul_comm (K _)] using oneSided_moment_tendsto hS hK hh h0 hnh hf' hfc' (by decide : 0 < 1) j
      (measurable_const (a := (1 : ℝ))) continuousWithinAt_const
  have hVlim (j : ℕ) : TendstoInMeasure P (V j) atTop (fun _ => v j * (f x * σ₂ x)) :=
    oneSided_moment_tendsto hS hK hh h0 hnh hf' hfc' (by decide : 0 < 2) j hS.variance_measurable hσ
  constructor
  · obtain ⟨q, hqm, hqc, hq, hrep⟩ := secondOrderExtension hS.regression_measurable
      (convex_Icc x (x + δ)) ⟨le_rfl, by linarith⟩ hm
    have hqc' : ContinuousWithinAt q (Ici x) x := by
      refine (continuousWithinAt_congr_set ?_).mp hqc
      filter_upwards [Iio_mem_nhds (show x < x + δ by linarith)] with y hy
      exact propext ⟨fun hy' => hy'.1, fun hy' => ⟨hy', hy.le⟩⟩
    have hTlim (j : ℕ) : TendstoInMeasure P (normalizedKernelSum Z h (fun n z =>
        K (kernelOffset x (h n) z.1) * kernelOffset x (h n) z.1 ^ j * q z.1))
        atTop (fun _ => ν j * (f x * q x)) := by
      simpa only [ν, boundaryMoment, designHalfline, ↓reduceIte, pow_one, mul_comm (K _)] using
        oneSided_moment_tendsto hS hK hh h0 hnh hf' hfc' (by decide : 0 < 1) j hqm hqc'
    have h0' : TendstoInMeasure P (normalizedKernelSum Z h (fun n z => K (kernelOffset x (h n) z.1)))
        atTop (fun _ => ν 0 * f x) := by simpa only [S, pow_zero, mul_one] using hSlim 0
    have h1' : TendstoInMeasure P (normalizedKernelSum Z h (fun n z => K (kernelOffset x (h n) z.1) *
        kernelOffset x (h n) z.1)) atTop (fun _ => ν 1 * f x) := by
      simpa only [S, pow_one] using hSlim 1
    have hBias := ll_bias_from_moments hh hrep h0' h1' (hSlim 2) (hTlim 2) (hTlim 3) hdet
    have hC : (ν 2 * f x * (ν 2 * (f x * q x)) - ν 1 * f x * (ν 3 * (f x * q x))) /
        (ν 0 * f x * (ν 2 * f x) - (ν 1 * f x) ^ 2) = Bₓ := by
      change _ = (iteratedDerivWithin 2 m (Icc x (x + δ)) x / 2) * _
      rw [← hq]
      field_simp [hdet, hKdet.ne', hfpos.ne']
    rwa [hC] at hBias
  · let A := fun z : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ =>
      (z.2.2.1 ^ 2 * z.2.2.2.1 - 2 * z.2.2.1 * z.2.1 * z.2.2.2.2.1 +
        z.2.1 ^ 2 * z.2.2.2.2.2) / (z.1 * z.2.2.1 - z.2.1 ^ 2) ^ 2
    let e := (ν 0 * f x, ν 1 * f x, ν 2 * f x, v 0 * (f x * σ₂ x), v 1 * (f x * σ₂ x),
      v 2 * (f x * σ₂ x))
    have hA : ContinuousAt A e := by
      dsimp only [A]
      exact (by fun_prop : ContinuousAt (fun z : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ =>
        z.2.2.1 ^ 2 * z.2.2.2.1 - 2 * z.2.2.1 * z.2.1 * z.2.2.2.2.1 +
          z.2.1 ^ 2 * z.2.2.2.2.2) e).div (by fun_prop) (pow_ne_zero _ hdet)
    have hp₁ := tendstoInMeasure_pair (E := ℝ) (F := ℝ) (hVlim 1) (hVlim 2)
    have hp₂ := tendstoInMeasure_pair (E := ℝ) (F := ℝ × ℝ) (hVlim 0) hp₁
    have hp₃ := tendstoInMeasure_pair (E := ℝ) (F := ℝ × ℝ × ℝ) (hSlim 2) hp₂
    have hp₄ := tendstoInMeasure_pair (E := ℝ) (F := ℝ × ℝ × ℝ × ℝ) (hSlim 1) hp₃
    have hp₅ := tendstoInMeasure_pair (E := ℝ) (F := ℝ × ℝ × ℝ × ℝ × ℝ) (hSlim 0) hp₄
    have hlim := tendstoInMeasure_continuousAt (E := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) (F := ℝ) hp₅ hA
    have hC : A e = kernelRoughness (boundaryKernel K) * σ₂ x / f x := by
      have hr := boundary_roughness_eq hK
      change kernelRoughness (boundaryKernel K) =
        (ν 2 ^ 2 * v 0 - 2 * ν 2 * ν 1 * v 1 + ν 1 ^ 2 * v 2) / (ν 0 * ν 2 - ν 1 ^ 2) ^ 2 at hr
      rw [hr]
      dsimp only [A, e]
      field_simp [hdet, hKdet.ne', hfpos.ne']
    refine hlim.congr' ?_ (Eventually.of_forall fun _ => hC)
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    refine Eventually.of_forall fun ω => ?_
    have ha := (mul_pos (Nat.cast_pos.mpr hn) (hh n)).ne'
    simpa only [A, S, V, normalizedKernelSum, sampleDesignMoment] using
      (ll_normalized_variance ((n : ℝ) * h n) ha K x (h n) (fun i : Fin n => (Z i ω).1) σ₂).symm

end Hansen_METRICS.Ch19
