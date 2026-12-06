import Hansen_METRICS.Ch23.ThresholdLocalMoments
import Hansen_METRICS.Ch23.ThresholdLocalLindeberg
import StatLean.AsymptoticStatistics.EmpiricalProcess.ChangingClassMarginal

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set AsymptoticStatistics.EmpiricalProcess
open scoped ENNReal Topology

namespace Hansen_METRICS.Ch23

/-- The weight on one observation in a local threshold score. -/
def thresholdLocalScore {Ω : Type*} (q z : Ω → ℝ) (γ h u v : ℝ) (ω : Ω) : ℝ :=
  (Real.sqrt h)⁻¹ * (thresholdLocalBin q γ h u v).indicator z ω

private theorem threshold_local_score_measurable {Ω : Type*} [MeasurableSpace Ω]
    {q z : Ω → ℝ} (hq : Measurable q) (hz : Measurable z) (γ h u v : ℝ) :
    Measurable (thresholdLocalScore q z γ h u v) :=
  (hz.indicator (thresholdLocalBin_measurableSet hq _ _ _ _)).const_mul _

private theorem threshold_local_score_mean_zero {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {q z : Ω → ℝ} (hq : Measurable q)
    (hz : Integrable z P) (hzero : P[z | MeasurableSpace.comap q inferInstance] =ᵐ[P] 0)
    (γ h u v : ℝ) :
    (∫ ω, thresholdLocalScore q z γ h u v ω ∂P) = 0 := by
  have hA : MeasurableSet[MeasurableSpace.comap q inferInstance] (thresholdLocalBin q γ h u v) :=
    ⟨(fun w : ℝ => (w-γ)/h) ⁻¹' Ico u v,
      ((measurable_id.sub_const γ).div_const _) measurableSet_Ico, rfl⟩
  simp only [thresholdLocalScore]
  rw [integral_const_mul, integral_indicator (thresholdLocalBin_measurableSet hq _ _ _ _),
    ← setIntegral_condExp hq.comap_le hz hA, integral_congr_ae (ae_restrict_of_ae hzero)]
  simp only [Pi.zero_apply, integral_zero, mul_zero]

private theorem thresholdLocalBin_inter {Ω : Type*} {q : Ω → ℝ} {γ h u v a b : ℝ} :
    thresholdLocalBin q γ h u v ∩ thresholdLocalBin q γ h a b =
      thresholdLocalBin q γ h (max u a) (min v b) := by
  ext ω
  simp only [thresholdLocalBin, mem_inter_iff, mem_preimage, mem_Ico, max_le_iff, lt_min_iff,
    and_assoc, and_left_comm]

/-- The local score covariance is proportional to the overlap length of
the two threshold bands. Opposite arms have zero covariance. -/
theorem threshold_local_score_covariance {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {q z : Ω → ℝ} (hq : Measurable q)
    (hz₂ : MemLp z 2 P) (hzero : P[z | MeasurableSpace.comap q inferInstance] =ᵐ[P] 0)
    {f D : ℝ → ℝ} (hf : Measurable f)
    (hDensity : P.map q = volume.withDensity (fun t => ENNReal.ofReal (f t)))
    (hD : P[fun ω => (z ω)^2 | MeasurableSpace.comap q inferInstance] =ᵐ[P] fun ω => D (q ω))
    {γ u v a b : ℝ} (hfc : ContinuousAt f γ) (hfγ : 0 ≤ f γ) (hDc : ContinuousAt D γ)
    {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (h0 : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n => (∫ ω, thresholdLocalScore q z γ (h n) u v ω *
        thresholdLocalScore q z γ (h n) a b ω ∂P) -
        (∫ ω, thresholdLocalScore q z γ (h n) u v ω ∂P) *
          (∫ ω, thresholdLocalScore q z γ (h n) a b ω ∂P))
      atTop (𝓝 (max (min v b - max u a) 0 * f γ * D γ)) := by
  let A (n : ℕ) := thresholdLocalBin q γ (h n) (max u a) (min v b)
  have hF (n : ℕ) :
      (∫ ω, thresholdLocalScore q z γ (h n) u v ω * thresholdLocalScore q z γ (h n) a b ω ∂P) -
        (∫ ω, thresholdLocalScore q z γ (h n) u v ω ∂P) *
          (∫ ω, thresholdLocalScore q z γ (h n) a b ω ∂P) =
        (h n)⁻¹ * ∫ ω in A n, (z ω)^2 ∂P := by
    classical
    rw [threshold_local_score_mean_zero hq (hz₂.integrable (by norm_num)) hzero γ (h n) u v,
      zero_mul, sub_zero]
    have heq (ω : Ω) : thresholdLocalScore q z γ (h n) u v ω *
        thresholdLocalScore q z γ (h n) a b ω =
        (h n)⁻¹ * (A n).indicator (fun ω => (z ω)^2) ω := by
      have hAl : thresholdLocalBin q γ (h n) u v ∩ thresholdLocalBin q γ (h n) a b = A n :=
        thresholdLocalBin_inter
      simp only [thresholdLocalScore, ← hAl]
      by_cases h₁ : ω ∈ thresholdLocalBin q γ (h n) u v <;>
        by_cases h₂ : ω ∈ thresholdLocalBin q γ (h n) a b
      · simp only [indicator_of_mem h₁, indicator_of_mem h₂, indicator_of_mem (show ω ∈
          thresholdLocalBin q γ (h n) u v ∩ thresholdLocalBin q γ (h n) a b from ⟨h₁, h₂⟩),
          ← pow_two, mul_pow, inv_pow, Real.sq_sqrt (hh n).le]
      · simp [h₁, h₂]
      · simp [h₁, h₂]
      · simp [h₁, h₂]
    simp_rw [heq]
    rw [integral_const_mul, integral_indicator (thresholdLocalBin_measurableSet hq _ _ _ _)]
  by_cases hOrder : max u a ≤ min v b
  · rw [max_eq_left (sub_nonneg.mpr hOrder)]
    exact (threshold_local_conditional_mark_limit hq hz₂.integrable_sq hf hDensity hD
      hOrder hfc hfγ hDc hh h0).congr fun n => (hF n).symm
  · have hEmpty (n : ℕ) : A n = ∅ := by
      have hempty : Ico (max u a) (min v b) = ∅ :=
        Ico_eq_empty (fun hlt => hOrder hlt.le)
      simp [A, thresholdLocalBin, hempty]
    rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge hOrder)), zero_mul, zero_mul]
    refine (tendsto_const_nhds (x := (0 : ℝ))).congr fun n => ?_
    rw [hF, hEmpty, setIntegral_empty, mul_zero]

set_option backward.isDefEq.respectTransparency.types false in
/-- Finite-dimensional local marked-score convergence on a bounded
threshold range. The local conditional fourth-moment envelope controls
the Lindeberg tail of the entire family of bin scores. -/
theorem threshold_local_score_fdd {Ω Ξ T : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Ξ} [IsProbabilityMeasure μ]
    (X : ℕ → Ξ → Ω) (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hLaw : μ.map (X 0) = P)
    {q z : Ω → ℝ} (hq : Measurable q) (hz : Measurable z) (hz₂ : MemLp z 2 P)
    (hz₄ : Integrable (fun ω => (z ω)^4) P)
    (hzero : P[z | MeasurableSpace.comap q inferInstance] =ᵐ[P] 0)
    {f D : ℝ → ℝ} (hf : Measurable f)
    (hDensity : P.map q = volume.withDensity (fun t => ENNReal.ofReal (f t)))
    (hD : P[fun ω => (z ω)^2 | MeasurableSpace.comap q inferInstance] =ᵐ[P] fun ω => D (q ω))
    {γ lo hi : ℝ} (hRange : lo ≤ hi) (hfc : ContinuousAt f γ) (hfγ : 0 ≤ f γ) (hDc : ContinuousAt D γ)
    (u v : T → ℝ) (hu : ∀ t, lo ≤ u t) (hv : ∀ t, v t ≤ hi)
    {U : Set ℝ} (hU : U ∈ 𝓝 γ) {C : ℝ} (hC : 0 ≤ C)
    (hLoc : ∀ᵐ ω ∂P, q ω ∈ U →
      P[fun ω => (z ω)^4 | MeasurableSpace.comap q inferInstance] ω ≤ C)
    {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (h0 : Tendsto h atTop (𝓝 0))
    (hnT : Tendsto (fun n : ℕ => (n : ℝ) * h n) atTop atTop)
    {k : ℕ} (t : Fin k → T) :
    TendstoInDistribution
      (fun (n : ℕ) ξ => (Real.sqrt n)⁻¹ • ∑ i : Fin n,
        WithLp.toLp 2 (fun j : Fin k => thresholdLocalScore q z γ (h n) (u (t j)) (v (t j))
          (X i.val ξ)))
      atTop (id : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
      (fun _ => μ)
      (multivariateGaussian 0 (fun i j =>
        max (min (v (t i)) (v (t j)) - max (u (t i)) (u (t j))) 0 * f γ * D γ)) := by
  let S (n : ℕ) (t : T) := thresholdLocalScore q z γ (h n) (u t) (v t)
  let A (n : ℕ) := thresholdLocalBin q γ (h n) lo hi
  let Φ (n : ℕ) (ω : Ω) := (Real.sqrt (h n))⁻¹ * (A n).indicator (fun ω => |z ω|) ω
  have hA (n : ℕ) : MeasurableSet (A n) := thresholdLocalBin_measurableSet hq _ _ _ _
  have hΦ (n : ℕ) : Measurable (Φ n) :=
    ((continuous_abs.measurable.comp hz).indicator (hA n)).const_mul _
  have hDom : ChangingEnvelope S Φ := by
    intro n t ω
    by_cases hw : ω ∈ thresholdLocalBin q γ (h n) (u t) (v t)
    · have hwa : ω ∈ A n := ⟨(hu t).trans hw.1, hw.2.trans_le (hv t)⟩
      simp only [S, Φ, thresholdLocalScore, indicator_of_mem hw, indicator_of_mem hwa,
        abs_mul, abs_of_nonneg (show 0 ≤ (Real.sqrt (h n))⁻¹ from by positivity), le_rfl]
    · dsimp only [S]
      rw [thresholdLocalScore, indicator_of_notMem hw, mul_zero, abs_zero]
      exact mul_nonneg (by positivity) (indicator_nonneg (fun _ _ => abs_nonneg _) _)
  have hΦ₂ (n : ℕ) (ω : Ω) : Φ n ω ^ 2 =
      (h n)⁻¹ * (A n).indicator (fun ω => (z ω)^2) ω := by
    by_cases hw : ω ∈ A n
    · simp only [Φ, indicator_of_mem hw, mul_pow, inv_pow, Real.sq_sqrt (hh n).le, sq_abs]
    · simp only [Φ, indicator_of_notMem hw, mul_zero, zero_pow (by decide : 2 ≠ 0)]
  have hΦ₄ (n : ℕ) (ω : Ω) : Φ n ω ^ 4 =
      ((h n)⁻¹)^2 * (A n).indicator (fun ω => (z ω)^4) ω := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hΦ₂, mul_pow]
    by_cases hw : ω ∈ A n
    · simp only [indicator_of_mem hw, ← pow_mul]
    · simp only [indicator_of_notMem hw, zero_pow (by decide : 2 ≠ 0), mul_zero]
  have hSq (n : ℕ) : Integrable (fun ω => Φ n ω ^ 2) P := by
    simp_rw [hΦ₂]
    exact (hz₂.integrable_sq.indicator (hA n)).const_mul _
  have hFourth (n : ℕ) : Integrable (fun ω => Φ n ω ^ 4) P := by
    simp_rw [hΦ₄]
    exact (hz₄.indicator (hA n)).const_mul _
  have hLim : Tendsto (fun n => ∫ ω, Φ n ω ^ 2 ∂P) atTop (𝓝 ((hi-lo) * f γ * D γ)) := by
    refine (threshold_local_conditional_mark_limit hq hz₂.integrable_sq hf hDensity hD
      hRange hfc hfγ hDc hh h0).congr fun n => ?_
    simp_rw [hΦ₂]
    rw [integral_const_mul, integral_indicator (hA n)]
  obtain ⟨K, _, hK⟩ := threshold_local_conditional_mark_bound hq hz₄ hf hDensity hRange
    hfc hfγ hU hC hLoc hh h0
  have hb : ∀ᶠ n in atTop, (∫ ω, Φ n ω ^ 4 ∂P) ≤ K / h n := by
    filter_upwards [hK] with n hn
    simp_rw [hΦ₄, integral_const_mul, integral_indicator (hA n)]
    calc
      _ ≤ ((h n)⁻¹)^2 * (K * h n) := mul_le_mul_of_nonneg_left hn (sq_nonneg _)
      _ = _ := by field_simp [(hh n).ne']
  have hL := threshold_local_changingLindeberg Φ hΦ hSq hFourth hLim hh hnT hb
  let cov (s t : T) := max (min (v s) (v t) - max (u s) (u t)) 0 * f γ * D γ
  have hCov (s t : T) : Tendsto (fun n => changingCovariance P S n s t) atTop (𝓝 (cov s t)) :=
    threshold_local_score_covariance hq hz₂ hzero hf hDensity hD hfc hfγ hDc hh h0
  have hF := changingClass_fdd P μ X hX hind hid hLaw S Φ hDom hL
    (fun n t => threshold_local_score_measurable hq hz γ (h n) (u t) (v t)) hΦ cov hCov t
  have heq (n : ℕ) (ω : Ω) : centeredCoordinateVector P S t n ω =
      WithLp.toLp 2 (fun j : Fin k => S n (t j) ω) := by
    apply WithLp.ofLp_injective
    ext j
    simp only [centeredCoordinateVector, WithLp.ofLp_toLp]
    rw [show (∫ y, S n (t j) y ∂P) = 0 from
      threshold_local_score_mean_zero hq (hz₂.integrable (by norm_num)) hzero _ _ _ _, sub_zero]
  simpa only [heq, S, cov] using hF

end Hansen_METRICS.Ch23
