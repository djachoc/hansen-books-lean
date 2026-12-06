import Hansen_METRICS.Ch20.SeriesSampling

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace Hansen_METRICS.Ch20

/-- ECON Theorem 20.6. A population bias tending to zero and an estimation
bound with vanishing mean imply consistency whenever the good event has
probability approaching one. -/
theorem series_consistency_from_estimation_bound
    {Ξ : Type*} [MeasurableSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (ISE estimateBound : ℕ → Ξ → ℝ) (bias : ℕ → ℝ) (bad : ℕ → Set Ξ)
    (hISE : ∀ n ξ, 0 ≤ ISE n ξ) (hbound0 : ∀ n ξ, 0 ≤ estimateBound n ξ)
    (hboundInt : ∀ n, Integrable (estimateBound n) μ)
    (hGood : Tendsto (fun n => μ.real (bad n)) atTop (𝓝 0))
    (hI : ∀ n ξ, ξ ∉ bad n → ISE n ξ ≤ bias n + estimateBound n ξ)
    (hBias : Tendsto bias atTop (𝓝 0))
    (hEstimate : Tendsto (fun n => ∫ ξ, estimateBound n ξ ∂μ) atTop (𝓝 0)) :
    TendstoInMeasure μ ISE atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  have hh : 0 < ε/2 := by positivity
  have hBias' : ∀ᶠ n in atTop, bias n < ε/2 := hBias.eventually (Iio_mem_nhds hh)
  have hUp : Tendsto (fun n => μ.real (bad n) + (∫ ξ, estimateBound n ξ ∂μ)/(ε/2))
      atTop (𝓝 0) := by
    simpa only [zero_div, add_zero] using hGood.add (hEstimate.div_const (ε/2))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUp
  · exact Eventually.of_forall fun _ => measureReal_nonneg
  · filter_upwards [hBias'] with n hn
    have hs : {ξ | ε ≤ ‖ISE n ξ - 0‖} ⊆ bad n ∪ {ξ | ε/2 ≤ estimateBound n ξ} := by
      intro ξ hξ
      change ε ≤ ‖ISE n ξ - 0‖ at hξ
      rw [sub_zero, Real.norm_of_nonneg (hISE n ξ)] at hξ
      by_cases hb : ξ ∈ bad n
      · exact Or.inl hb
      · right
        change ε/2 ≤ estimateBound n ξ
        linarith only [hn, hξ, hI n ξ hb]
    calc
      _ ≤ μ.real (bad n ∪ {ξ | ε/2 ≤ estimateBound n ξ}) := measureReal_mono hs
      _ ≤ μ.real (bad n) + μ.real {ξ | ε/2 ≤ estimateBound n ξ} :=
        measureReal_union_le _ _
      _ ≤ _ := by
        have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all μ (hbound0 n)) (hboundInt n) (ε/2)
        exact add_le_add_right ((le_div_iff₀ hh).2 (by simpa only [mul_comm] using hm)) _

/-- ECON Theorem 20.7. A mean estimation bound of the same order as the bias
gives the integrated-error probability rate after discarding an event of
vanishing probability. -/
theorem series_rate_from_estimation_bound
    {Ξ : Type*} [MeasurableSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (ISE estimateBound : ℕ → Ξ → ℝ) (r : ℕ → ℝ) (bad : ℕ → Set Ξ)
    (hISE : ∀ n ξ, 0 ≤ ISE n ξ) (hbound0 : ∀ n ξ, 0 ≤ estimateBound n ξ)
    (hboundInt : ∀ n, Integrable (estimateBound n) μ)
    (hGood : Tendsto (fun n => μ.real (bad n)) atTop (𝓝 0))
    (hI : ∀ n ξ, ξ ∉ bad n → ISE n ξ ≤ r n + estimateBound n ξ)
    (hr : ∀ᶠ n in atTop, 0 < r n)
    {C : ℝ} (hC : 0 ≤ C)
    (hEstimate : ∀ᶠ n in atTop, (∫ ξ, estimateBound n ξ ∂μ) ≤ C*r n) :
    SeriesIsBigOInProb μ ISE r := by
  intro ε hε
  let B : ℝ := 2*(C+1)/ε
  have hB : 0 < B := by dsimp [B]; positivity
  have hB' : (ε/2)*B = C+1 := by dsimp [B]; field_simp [hε.ne']
  refine ⟨1+B, by linarith, ?_⟩
  have hev : ∀ᶠ n in atTop, μ.real (bad n) < ε/2 :=
    hGood.eventually (Iio_mem_nhds (show 0 < ε/2 by positivity))
  filter_upwards [hr, hEstimate, hev] with n hn hnE hnBad
  have hs : {ξ | (1+B)*r n < |ISE n ξ|} ⊆ bad n ∪ {ξ | B*r n ≤ estimateBound n ξ} := by
    intro ξ hξ
    change (1+B)*r n < |ISE n ξ| at hξ
    rw [abs_of_nonneg (hISE n ξ)] at hξ
    by_cases hb : ξ ∈ bad n
    · exact Or.inl hb
    · right
      change B*r n ≤ estimateBound n ξ
      linarith only [hI n ξ hb, hξ]
  have htail : μ.real {ξ | B*r n ≤ estimateBound n ξ} ≤ ε/2 := by
    have hm := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all μ (hbound0 n)) (hboundInt n) (B*r n)
    apply (le_of_mul_le_mul_left ?_ (show 0 < B*r n by positivity))
    calc
      B*r n * μ.real {ξ | B*r n ≤ estimateBound n ξ} ≤ C*r n := hm.trans hnE
      _ ≤ (C+1)*r n := mul_le_mul_of_nonneg_right (by linarith) hn.le
      _ = B*r n * (ε/2) := by rw [← hB']; ring
  calc
    _ ≤ μ.real (bad n ∪ {ξ | B*r n ≤ estimateBound n ξ}) := measureReal_mono hs
    _ ≤ μ.real (bad n) + μ.real {ξ | B*r n ≤ estimateBound n ξ} := measureReal_union_le _ _
    _ ≤ ε := by linarith only [htail, hnBad]

end Hansen_METRICS.Ch20
