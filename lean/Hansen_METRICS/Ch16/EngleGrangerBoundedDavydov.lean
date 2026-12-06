import Hansen_METRICS.Ch14.NeweyWestMixing

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.20. The bounded-factor endpoint of Davydov's inequality. It retains the
full summability exponent as the finite moment exponent of the bounded
factor tends to infinity. -/
theorem engleGranger_abs_covariance_le_mixing_bounded_left {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℤ → Ω → E} (hY : ∀ t, Measurable (Y t)) {t : ℤ} {l : ℕ}
    {F G : Ω → ℝ} (hF : Measurable[Ch14.pastSigma Y (t-(l:ℤ))] F)
    (hG : Measurable[Ch14.futureSigma Y t] G) {r B : ℝ} (hr : 1 < r) (hB : 0 ≤ B)
    (hFb : ∀ ω, |F ω| ≤ B) (hGp : MemLp G (ENNReal.ofReal r) P) :
    |cov[F,G;P]| ≤ 8*B*lpNorm G (ENNReal.ofReal r) P *
      (Ch14.alphaMix P Y l)^(1-r⁻¹) := by
  let q (n : ℕ) : ℝ := (n:ℝ)+1
  let α := Ch14.alphaMix P Y l
  let C := 8*B*lpNorm G (ENNReal.ofReal r) P
  let a := 1-r⁻¹
  have ha : 0 < a := by
    dsimp [a]
    rw [sub_pos, ← one_div]
    exact (div_lt_one (by linarith)).2 hr
  have hq0 (n : ℕ) : 0 < q n := by dsimp [q]; positivity
  have hq : ∀ᶠ n in atTop, 1 < q n := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hnr : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
    dsimp [q]
    linarith
  have hinv : Tendsto (fun n => (q n)⁻¹) atTop (𝓝 0) := by
    simpa only [q,one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hCut : ∀ᶠ n in atTop, (q n)⁻¹ < a := hinv.eventually (Iio_mem_nhds ha)
  have hI (n : ℕ) : MemLp F (ENNReal.ofReal (q n)) P :=
    (memLp_const B).of_le (hF.mono (Ch14.pastSigma_le hY _) le_rfl).aestronglyMeasurable
      (ae_of_all _ fun ω => by simpa only [Real.norm_eq_abs,abs_of_nonneg hB] using hFb ω)
  have hL (n : ℕ) : lpNorm F (ENNReal.ofReal (q n)) P ≤ B := by
    have h := lpNorm_mono_real (f := F) (memLp_const (μ := P) (p := ENNReal.ofReal (q n)) B)
      (fun ω => by simpa only [Real.norm_eq_abs] using hFb ω)
    exact h.trans_eq (by rw [lpNorm_const (ENNReal.ofReal_pos.mpr (hq0 n)).ne' (IsProbabilityMeasure.ne_zero P),
      measureReal_def, measure_univ, ENNReal.toReal_one, Real.one_rpow, mul_one, Real.norm_of_nonneg hB])
  have hBd : ∀ᶠ n in atTop, |cov[F,G;P]| ≤ C*α^(a-(q n)⁻¹) := by
    filter_upwards [hq,hCut] with n hqn hn
    have hSum : (q n)⁻¹+r⁻¹ < 1 := by dsimp [a] at hn; linarith
    have h := Ch14.abs_covariance_le_alphaMix hY hF hG hqn hr hSum (hI n) hGp
    refine h.trans ?_
    rw [show 1-(q n)⁻¹-r⁻¹ = a-(q n)⁻¹ by dsimp [a]; ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hL n) (by norm_num)) lpNorm_nonneg)
      (Real.rpow_nonneg (Ch14.alphaMix_nonneg _ _ _) _)
  have hPow : Tendsto (fun n => α^(a-(q n)⁻¹)) atTop (𝓝 (α^a)) := by
    by_cases hα : α = 0
    · rw [hα,Real.zero_rpow ha.ne']
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hCut] with n hn
      exact (Real.zero_rpow (sub_pos.mpr hn).ne').symm
    · have h := (tendsto_const_nhds (x := a)).sub hinv
      rw [sub_zero] at h
      exact (Real.continuousAt_const_rpow hα).tendsto.comp h
  exact le_of_tendsto_of_tendsto tendsto_const_nhds (hPow.const_mul C) hBd

end Hansen_METRICS.Ch16
