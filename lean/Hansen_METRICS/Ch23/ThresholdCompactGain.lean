import Hansen_METRICS.Ch23.ThresholdProfileStability
import StatLean.AsymptoticStatistics.ForMathlib.InProbability

noncomputable section

open Filter MeasureTheory Set Matrix AsymptoticStatistics
open scoped Matrix Matrix.Norms.Elementwise Topology

namespace Hansen_METRICS.Ch23

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). Compact-uniform Gram and score convergence makes the difference in
the candidate and true-cutoff profiling adjustments negligible. -/
theorem threshold_compact_gain_difference_vanish {Ξ T κ : Type*}
    [MeasurableSpace Ξ] [Fintype κ] [DecidableEq κ]
    {μ : Measure Ξ} [IsProbabilityMeasure μ]
    (G : ℕ → Ξ → T → Matrix κ κ ℝ) (u : ℕ → Ξ → T → (κ → ℝ))
    (u₀ : ℕ → Ξ → (κ → ℝ)) (t₀ : T) {Q : Matrix κ κ ℝ} (hQ : IsUnit Q.det)
    (hBase : IsBoundedInProb (fun _ => μ) u₀)
    (hG : ∀ δ > 0, Tendsto (fun n => μ.real {ξ | ∃ t, δ ≤ dist (G n ξ t) Q})
      atTop (𝓝 0))
    (hu : ∀ δ > 0, Tendsto (fun n => μ.real {ξ | ∃ t, δ ≤ dist (u n ξ t) (u₀ n ξ)})
      atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n => μ.real {ξ | ∃ t, ε ≤
      |thresholdGramScoreGain (G n ξ t) (u n ξ t) -
        thresholdGramScoreGain (G n ξ t₀) (u₀ n ξ)|}) atTop (𝓝 0) := by
  intro ε hε
  refine Metric.tendsto_atTop.2 fun η hη => ?_
  obtain ⟨M,hM⟩ := hBase (η/4) (by positivity)
  let m := max M 1
  obtain ⟨δ,hδ,hStable⟩ := thresholdGramScoreGain_uniform_stability hQ (m+1) hε
  let ρ := min δ 1
  have hρ : 0 < ρ := lt_min hδ one_pos
  let badG (n : ℕ) := {ξ | ∃ t, ρ ≤ dist (G n ξ t) Q}
  let badu (n : ℕ) := {ξ | ∃ t, ρ ≤ dist (u n ξ t) (u₀ n ξ)}
  have hGe := (hG ρ hρ).eventually (Iio_mem_nhds (show 0 < η/4 by positivity))
  have hue := (hu ρ hρ).eventually (Iio_mem_nhds (show 0 < η/4 by positivity))
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hGe.and hue)
  refine ⟨N, fun n hn => ?_⟩
  have hSub :
      {ξ | ∃ t, ε ≤ |thresholdGramScoreGain (G n ξ t) (u n ξ t) -
        thresholdGramScoreGain (G n ξ t₀) (u₀ n ξ)|} ⊆
      {ξ | M < ‖u₀ n ξ‖} ∪ (badG n ∪ badu n) := by
    rintro ξ ⟨t, ht⟩
    by_contra hbad
    have hMB : ‖u₀ n ξ‖ ≤ m := (le_of_not_gt fun h => hbad (Or.inl h)).trans (le_max_left _ _)
    have hGt (t : T) : dist (G n ξ t) Q < δ := by
      have h := lt_of_not_ge fun h => hbad (Or.inr (Or.inl ⟨t,h⟩))
      exact h.trans_le (min_le_left _ _)
    have hUt : dist (u n ξ t) (u₀ n ξ) < ρ := lt_of_not_ge fun h => hbad (Or.inr (Or.inr ⟨t,h⟩))
    have hUt₀ : dist (u n ξ t) 0 ≤ m+1 := by
      rw [← dist_zero_right (u₀ n ξ)] at hMB
      have hsmall : dist (u n ξ t) (u₀ n ξ) < 1 := hUt.trans_le (min_le_right _ _)
      linarith only [hMB,hsmall,dist_triangle (u n ξ t) (u₀ n ξ) 0]
    have hB₀ : dist (u₀ n ξ) 0 ≤ m+1 := by rw [dist_zero_right]; linarith only [hMB]
    exact (not_lt_of_ge ht) (hStable _ _ (hGt t) (hGt t₀) _ _ hUt₀ hB₀
      (hUt.trans_le (min_le_left _ _)))
  have hB := (measureReal_mono (μ := μ) hSub (measure_ne_top μ _)).trans ((measureReal_union_le _ _).trans
    (add_le_add_right (measureReal_union_le _ _) _))
  obtain ⟨hG',hu'⟩ := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact hB.trans_lt (by linarith only [hM n,hG',hu',hη])

end Hansen_METRICS.Ch23
