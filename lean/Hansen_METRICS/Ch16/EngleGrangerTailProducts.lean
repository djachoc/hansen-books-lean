import Hansen_METRICS.Ch14.NeweyWestMixing

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.20. The absolute tail product separates into a
product of first absolute moments and a summable covariance correction.
This avoids multiplying a single second-moment tail by the lag order. -/
theorem engleGranger_integral_abs_tail_product_le {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℤ → Ω → E} (hY : ∀ t, Measurable (Y t)) {t : ℤ} {l : ℕ}
    {F G : Ω → ℝ} (hF : Measurable[Ch14.pastSigma Y (t-(l:ℤ))] F)
    (hG : Measurable[Ch14.futureSigma Y t] G) {r : ℝ} (hr : 2 < r)
    (hFp : MemLp F (ENNReal.ofReal r) P) (hGp : MemLp G (ENNReal.ofReal r) P) :
    (∫ ω, |F ω * G ω| ∂P) ≤
      (∫ ω, |F ω| ∂P) * (∫ ω, |G ω| ∂P) +
        8 * lpNorm F (ENNReal.ofReal r) P * lpNorm G (ENNReal.ofReal r) P *
          (Ch14.alphaMix P Y l)^(1-2/r) := by
  have hr0 : 0 < r := by linarith
  have h1 : 1 < r := by linarith
  have hr2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_ofNat (n := 2)]
    exact ENNReal.ofReal_le_ofReal hr.le
  have he : r⁻¹ + r⁻¹ = 2/r := by rw [div_eq_mul_inv]; ring
  have hlt : r⁻¹+r⁻¹ < 1 := he ▸ (div_lt_one hr0).2 hr
  have hFa : Measurable[Ch14.pastSigma Y (t-(l:ℤ))] (fun ω => |F ω|) := continuous_abs.measurable.comp hF
  have hGa : Measurable[Ch14.futureSigma Y t] (fun ω => |G ω|) := continuous_abs.measurable.comp hG
  have h := Ch14.abs_covariance_le_alphaMix hY hFa hGa h1 h1 hlt hFp.abs hGp.abs
  have hCov : cov[fun ω => |F ω|,fun ω => |G ω|;P] =
      (∫ ω, |F ω| * |G ω| ∂P) - (∫ ω, |F ω| ∂P)*(∫ ω, |G ω| ∂P) :=
    covariance_eq_sub ((hFp.mono_exponent hr2).abs) ((hGp.mono_exponent hr2).abs)
  have hExp : 1-r⁻¹-r⁻¹ = 1-2/r := by rw [div_eq_mul_inv]; ring
  rw [hCov,hExp,lpNorm_fun_abs hFp.aestronglyMeasurable,lpNorm_fun_abs hGp.aestronglyMeasurable] at h
  simp only [abs_mul]
  linarith only [(le_abs_self _).trans h]

end Hansen_METRICS.Ch16
