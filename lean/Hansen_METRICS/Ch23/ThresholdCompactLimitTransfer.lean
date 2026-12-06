import StatLean.AsymptoticStatistics.ForMathlib.WeakConvergence.OuterSlutsky

noncomputable section

open Filter MeasureTheory Set AsymptoticStatistics
open scoped ENNReal Topology

namespace Hansen_METRICS.Ch23

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). Localizing the maximizing cutoff on compact intervals transfers the
limits of the compact statistics to the full, measurable statistic. -/
theorem threshold_weakLimit_of_compact_localization {Ξ : Type*} [MeasurableSpace Ξ]
    {μ : Measure Ξ} [IsProbabilityMeasure μ] {ν : Measure ℝ}
    (X : ℕ → Ξ → ℝ) (Xc : ℕ → ℕ → Ξ → ℝ) (νc : ℕ → Measure ℝ)
    (hXm : ∀ n, Measurable (X n))
    (hCompact : ∀ R, WeakConvergesOuter (fun _ => μ) (Xc R) (νc R))
    (hLocal : ∀ η > 0, ∀ K : ℕ, ∃ R ≥ K, ∀ᶠ n in atTop,
      μ.real {ξ | X n ξ ≠ Xc R n ξ} ≤ η)
    (hLimit : WeakConverges νc ν) :
    WeakConverges (fun n => μ.map (X n)) ν := by
  apply (weakConvergesOuter_of_measurable (μ := fun _ => μ) hXm).1
  intro f
  let readout (Y : Ξ → ℝ) :=
    (outerExpectation μ (fun ξ => ENNReal.ofReal (f (Y ξ) + ‖f‖))).toReal -
      ‖f‖ * (μ univ).toReal
  change Tendsto (fun n => readout (X n)) atTop (𝓝 (∫ x, f x ∂ν))
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  have hLimF := hLimit f
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hLimF (ε/3) (by positivity)
  let η := ε/(3*(1+2*‖f‖))
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨R, hR, hTail⟩ := hLocal η hη K
  have hC : Tendsto (fun n => readout (Xc R n)) atTop (𝓝 (∫ x, f x ∂νc R)) := hCompact R f
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hTail.and (hC.eventually
    (Metric.ball_mem_nhds _ (show 0 < ε/3 by positivity))))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hTailn, hCn⟩ := hN n hn
  have hDiff : |readout (X n) - readout (Xc R n)| ≤ 2*‖f‖ * η := by
    have hMod := abs_outerReadout_diff_le_of_modulus μ f (X n) (Xc R n) (δ := 0) (η := 0)
      le_rfl (fun ξ hξ => by
        have heq := dist_eq_zero.mp (le_antisymm hξ dist_nonneg)
        simp [heq])
    dsimp only [readout]
    rw [sub_sub_sub_cancel_right]
    simp only [zero_add] at hMod
    refine hMod.trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hSet : {ξ | 0 < dist (X n ξ) (Xc R n ξ)} = {ξ | X n ξ ≠ Xc R n ξ} := by
      ext ξ
      exact dist_pos
    change (μ.outerMeasureStar {ξ | 0 < dist (X n ξ) (Xc R n ξ)}).toReal ≤ η
    rw [hSet]
    exact (ENNReal.toReal_mono (measure_ne_top μ _)
      (outerMeasureStar_le_measure μ _)).trans hTailn
  have hSize : 2*‖f‖ * η ≤ ε/3 := by
    dsimp only [η]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith only [hε]
  have hLast := hK R hR
  rw [Real.dist_eq] at hLast ⊢
  have hMid : |readout (Xc R n) - ∫ x, f x ∂νc R| < ε/3 := by
    simpa only [Metric.mem_ball, Real.dist_eq] using hCn
  calc
    _ ≤ |readout (X n) - readout (Xc R n)| +
        |readout (Xc R n) - ∫ x, f x ∂νc R| + |(∫ x, f x ∂νc R) - ∫ x, f x ∂ν| := by
      simpa only [Real.dist_eq] using dist_triangle4 (readout (X n)) (readout (Xc R n))
        (∫ x, f x ∂νc R) (∫ x, f x ∂ν)
    _ < ε := by linarith only [hDiff.trans hSize, hMid, hLast]

end Hansen_METRICS.Ch23
