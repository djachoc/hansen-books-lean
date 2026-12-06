import Hansen_METRICS.Ch23.ThresholdScoreLimit
import Hansen_METRICS.Ch23.ThresholdBrownianCovariance

noncomputable section

open MeasureTheory ProbabilityTheory Set AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped NNReal

namespace Hansen_METRICS.Ch23

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). A cumulative marked-score process with overlap covariance converges in
outer expectation to the scaled Brownian motion started at the left cutoff. -/
theorem threshold_compact_score_brownian_limit {Ξ Ω : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω]
    (μ : Measure Ξ) [IsProbabilityMeasure μ] (P : Measure Ω) [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) (lo hi D : ℝ) (hD : 0 ≤ D)
    (Y : ℕ → Ξ → LinfT (Icc lo hi))
    (hAEC : PartitionAEC (fun _ => μ) Y)
    (hFDD : FDDConverges (fun _ => μ) Y (fun s t => (min s.val t.val-lo)*D)) :
    ∃ G : Ω → LinfT (Icc lo hi), AEMeasurable G P ∧
      (∀ᵐ ω ∂P, ∀ t : Icc lo hi, G ω t =
        Real.sqrt D * W (Real.toNNReal (t.val-lo)) ω) ∧
      WeakConvergesOuter (fun _ => μ) Y (P.map G) := by
  obtain ⟨G, hGm, hG, hGuc, hLaw⟩ := threshold_brownian_covariance_law hW lo hi (Real.sqrt D)
  let : IsProbabilityMeasure (P.map G) := (Measure.isProbabilityMeasure_map_iff hGm).2 inferInstance
  have hTB : TotallyBounded (univ : Set (Icc lo hi)) := isCompact_univ.totallyBounded
  refine ⟨G, hGm, hG, threshold_compact_score_weakLimit hTB μ Y _ hAEC hFDD _ hGuc ?_⟩
  intro k t
  simpa only [Real.sq_sqrt hD] using hLaw t

end Hansen_METRICS.Ch23
