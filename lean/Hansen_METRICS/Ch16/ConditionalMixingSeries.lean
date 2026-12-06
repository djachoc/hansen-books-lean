import Hansen_METRICS.Ch16.MixingMaximalMoment
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

noncomputable section

open ENNReal Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.7. A summable sequence of integrable norms gives a
finite sum of extended integrals of those norms. -/
theorem forward_tsum_lintegral_norm_ne_top {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (hX : ∀ l, Integrable (X l) P)
    (hSum : Summable (fun l => ∫ ω, ‖X l ω‖ ∂P)) :
    (∑' l, ∫⁻ ω, ‖X l ω‖ₑ ∂P) ≠ ∞ := by
  have hEq (i : ℕ) : ∫⁻ ω, ‖X i ω‖ₑ ∂P = ‖∫ ω, ‖X i ω‖ ∂P‖ₑ := by
    have hnon : 0 ≤ ∫ ω, ‖X i ω‖ ∂P := integral_nonneg fun _ => norm_nonneg _
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg hnon,
      ofReal_integral_eq_lintegral_ofReal (hX i).norm (Eventually.of_forall fun _ => norm_nonneg _)]
    simp only [Real.enorm_eq_ofReal_abs, Real.norm_eq_abs]
  simp_rw [hEq]
  exact ENNReal.tsum_coe_ne_top_iff_summable.2 <| NNReal.summable_coe.1 hSum.abs

/-- ECON Theorem 16.7. Summable L¹ norms make the pointwise series integrable. -/
theorem forward_integrable_tsum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hm : ∀ l, Measurable (X l)) (hX : ∀ l, Integrable (X l) P)
    (hSum : Summable (fun l => ∫ ω, ‖X l ω‖ ∂P)) :
    Integrable (fun ω => ∑' l, X l ω) P := by
  have hL := forward_tsum_lintegral_norm_ne_top hX hSum
  refine ⟨(Measurable.tsum hm).aestronglyMeasurable, ?_⟩
  change ∫⁻ ω, ‖∑' l, X l ω‖ₑ ∂P < ⊤
  calc
    _ ≤ ∫⁻ ω, ∑' l, ‖X l ω‖ₑ ∂P := lintegral_mono fun _ => enorm_tsum_le_tsum_enorm
    _ = ∑' l, ∫⁻ ω, ‖X l ω‖ₑ ∂P := lintegral_tsum fun i => (hm i).aemeasurable.enorm
    _ < _ := hL.lt_top

/-- ECON Theorem 16.7. Summable integrated conditional norms give a.e.
absolute convergence of the forecast series. -/
theorem forward_ae_summable_norm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : ∀ l, Integrable (X l) P)
    (hSum : Summable (fun l => ∫ ω, ‖X l ω‖ ∂P)) :
    ∀ᵐ ω ∂P, Summable (fun l => ‖X l ω‖) := by
  apply summable_norm_of_tsum_eLpNorm_ne_top (p := 1) le_rfl
  simpa only [eLpNorm_one_eq_lintegral_enorm (hX _).aestronglyMeasurable] using
    forward_tsum_lintegral_norm_ne_top hX hSum

/-- ECON Theorem 16.7. Absolute L¹ summability of the future forecasts
follows from the stated mixing exponent. -/
theorem stationaryMixingIncrements_forecast_integral_summable
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℕ} {u : VectorSeries Ω m} {r : ℝ} (h : StationaryMixingIncrements P u r) (j : Fin m) :
    Summable (fun l : ℕ => ∫ ω,
      ‖P[mixingCoordinate u j (l : ℤ) | Ch14.pastSigma u 0] ω‖ ∂P) := by
  let X (l : ℕ) := mixingCoordinate u j (l : ℤ)
  let F := Ch14.pastSigma u 0
  let _ : MeasurableSpace Ω := mΩ
  have hF : F ≤ mΩ := Ch14.pastSigma_le h.measurable 0
  have hr₂ : (2 : ℝ≥0∞) ≤ ENNReal.ofReal r := by exact_mod_cast ENNReal.ofReal_le_ofReal h.order.le
  let C := 8 * lpNorm (X 0) (ENNReal.ofReal r) P
  apply (h.mixing.mul_left C).of_nonneg_of_le (fun l => integral_nonneg fun _ => norm_nonneg _)
  intro l
  let Z := P[X l | F]
  let G := fun ω => if 0 ≤ Z ω then (1 : ℝ) else -1
  have hZ : Measurable[F] Z := stronglyMeasurable_condExp.measurable
  have hG : Measurable[F] G := by
    let _ : MeasurableSpace Ω := F
    exact Measurable.ite (measurableSet_le measurable_const hZ) measurable_const measurable_const
  have hGm : @Measurable Ω ℝ mΩ _ G := hG.mono hF le_rfl
  have hAbs (ω : Ω) : ‖G ω‖ = 1 := by unfold G; split <;> norm_num
  have hGLp : MemLp G (ENNReal.ofReal r) P :=
    (memLp_const (1 : ℝ)).of_le hGm.aestronglyMeasurable (.of_forall fun ω => by simp [hAbs])
  have hGN : lpNorm G (ENNReal.ofReal r) P = 1 := by
    have he : eLpNorm G (ENNReal.ofReal r) P = eLpNorm (fun _ : Ω => (1 : ℝ)) (ENNReal.ofReal r) P :=
      eLpNorm_congr_norm_ae hGm.aestronglyMeasurable aestronglyMeasurable_const
        (.of_forall fun ω => by simp [hAbs])
    rw [← toReal_eLpNorm,he, toReal_eLpNorm, lpNorm_const]
    · norm_num
    · exact ne_of_gt (lt_of_lt_of_le (by norm_num) hr₂)
    · exact MeasureTheory.IsProbabilityMeasure.ne_zero P
  have hX := (mixingCoordinate_moments h j l)
  have hG₂ := hGLp.mono_exponent hr₂
  have hX₂ := hX.1.mono_exponent hr₂
  have hInt : Integrable (G * X l) P := hG₂.integrable_mul hX₂
  have hPull : P[G * X l | F] =ᵐ[P] G * Z :=
    condExp_mul_of_stronglyMeasurable_left hG.stronglyMeasurable hInt (hX₂.integrable one_le_two)
  have hPoint (ω : Ω) : ‖Z ω‖ = (G*Z) ω := by
    by_cases hw : 0 ≤ Z ω
    · simp [G, hw, Real.norm_of_nonneg hw]
    · simp [G, hw, Real.norm_eq_abs, abs_of_neg (lt_of_not_ge hw)]
  change (∫ ω, ‖Z ω‖ ∂P) ≤ _
  simp_rw [hPoint]
  rw [← integral_congr_ae hPull, integral_condExp hF]
  have hCov : cov[G, X l; P] = ∫ ω, (G * X l) ω ∂P := by
    rw [covariance_eq_sub hG₂ hX₂]
    change (∫ ω, (G * X l) ω ∂P) - (∫ ω, G ω ∂P) * (∫ ω, X l ω ∂P) = _
    rw [show (∫ ω, X l ω ∂P) = 0 from hX.2.1, mul_zero, sub_zero]
  rw [← hCov]
  have hPast : Measurable[Ch14.pastSigma u ((l:ℤ)-(l:ℤ))] G := by
    rwa [sub_self]
  have hFuture : Measurable[Ch14.futureSigma u (l : ℤ)] (X l) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp
      (Ch14.futureSigma_measurable (Y := u) le_rfl)
  have hp : r⁻¹+r⁻¹ < 1 := by
    have hr : 0 < r := by linarith [h.order]
    linarith only [(div_lt_one hr).mpr h.order, show r⁻¹+r⁻¹=2/r by ring]
  have hb := Ch14.abs_covariance_le_alphaMix h.measurable hPast hFuture
    (by linarith [h.order]) (by linarith [h.order]) hp hGLp hX.1
  have hN : lpNorm (X l) (ENNReal.ofReal r) P = lpNorm (X 0) (ENNReal.ofReal r) P := by
    rw [← toReal_eLpNorm,← toReal_eLpNorm,hX.2.2.eLpNorm_eq]
    rfl
  rw [hGN, mul_one, hN, show 1-r⁻¹-r⁻¹ = 1-2/r by ring,
    stationaryMixingIncrements_alphaMix_eq h] at hb
  exact (le_abs_self _).trans hb

end Hansen_METRICS.Ch16
