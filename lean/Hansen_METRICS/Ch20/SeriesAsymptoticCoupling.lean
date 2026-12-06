import Hansen_METRICS.Ch20.SeriesNoiseCoupling
import Hansen_METRICS.Ch20.SeriesGaussianNoiseTails

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Hansen_METRICS.Ch20

/-- ECON Result (20.21 Gaussian strong approximation for series process).
Vanishing total variation after Gaussian smoothing at width 1/d is sufficient
for one sequence of unsmoothed vector couplings at the required logarithmic rate. -/
theorem series_pairwise_coupling_of_smoothedTV {k : ℕ → ℕ}
    (hk : Tendsto k atTop atTop)
    (μ ν : (n : ℕ) → Measure (EuclideanSpace ℝ (Fin (k n))))
    [∀ n, IsProbabilityMeasure (μ n)] [∀ n, IsProbabilityMeasure (ν n)]
    {δ : ℕ → ℝ≥0∞} (hδ : Tendsto δ atTop (𝓝 0))
    (hTV : ∀ n (s : Set (EuclideanSpace ℝ (Fin (k n)))), MeasurableSet s →
      seriesAddNoise (ν n) (stdGaussian (EuclideanSpace ℝ (Fin (k n)))) (k n : ℝ)⁻¹ s ≤
        seriesAddNoise (μ n) (stdGaussian (EuclideanSpace ℝ (Fin (k n)))) (k n : ℝ)⁻¹ s + δ n) :
    ∃ π : (n : ℕ) → Measure (EuclideanSpace ℝ (Fin (k n)) × EuclideanSpace ℝ (Fin (k n))),
      (∀ n, IsProbabilityMeasure (π n)) ∧ (∀ n, (π n).fst = μ n) ∧
      (∀ n, (π n).snd = ν n) ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n => π n {z |
        ε ≤ Real.sqrt (Real.log (k n : ℝ)) * ‖z.1 - z.2‖}) atTop (𝓝 0) := by
  let E (n : ℕ) := EuclideanSpace ℝ (Fin (k n))
  let γ (n : ℕ) := stdGaussian (E n)
  let r (n : ℕ) := seriesSmoothingRadius (k n)
  let N (n : ℕ) := γ n {z | r n ≤ (k n : ℝ)⁻¹ * ‖z‖}
  have hp (n : ℕ) := series_coupling_of_noisy_discrepancy (μ n) (ν n) (γ n)
    (k n : ℝ)⁻¹ (r n) (hTV n)
  choose π hPr hfst hsnd ht using hp
  refine ⟨π, hPr, hfst, hsnd, ?_⟩
  obtain ⟨hN, hR⟩ := series_standardGaussian_smoothing_radius_rates hk
  have hNt : Tendsto N atTop (𝓝 0) := hN
  have hlim : Tendsto (fun n => N n + δ n + N n) atTop (𝓝 0) := by
    simpa only [zero_add] using (hNt.add hδ).add hNt
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le) ?_
  have hSmall : ∀ᶠ n in atTop, Real.sqrt (Real.log (k n : ℝ)) * r n < ε / 2 :=
    hR.eventually (gt_mem_nhds (by positivity : 0 < ε / 2))
  filter_upwards [hSmall] with n hn
  have hinv : (0 : ℝ) ≤ (k n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hBound : π n {z | 2 * r n ≤ dist z.1 z.2} ≤ N n + δ n + N n := by
    simpa only [N,abs_of_nonneg hinv] using ht n
  refine (measure_mono ?_).trans hBound
  intro z hz
  change 2 * r n ≤ dist z.1 z.2
  by_contra! hBad
  have hProd := mul_le_mul_of_nonneg_left hBad.le
    (Real.sqrt_nonneg (Real.log (k n : ℝ)))
  rw [dist_eq_norm] at hProd
  change ε ≤ Real.sqrt (Real.log (k n : ℝ)) * ‖z.1 - z.2‖ at hz
  have h2 : Real.sqrt (Real.log (k n : ℝ)) * (2 * r n) < ε := by
    rw [show Real.sqrt (Real.log (k n : ℝ)) * (2 * r n) =
      2 * (Real.sqrt (Real.log (k n : ℝ)) * r n) by ring]
    linarith
  exact (hz.trans hProd).not_gt h2

end Hansen_METRICS.Ch20
