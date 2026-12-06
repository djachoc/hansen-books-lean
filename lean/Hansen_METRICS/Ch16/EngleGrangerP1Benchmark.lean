import Hansen_METRICS.Ch16.EngleGrangerP1Link
import Hansen_METRICS.Ch16.EngleGrangerBrownianEnergy
import Hansen_METRICS.Ch16.EngleGrangerPathMoments

noncomputable section

open MeasureTheory ProbabilityTheory AsymptoticStatistics
open scoped Matrix ENNReal Topology

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.20. In the standardized white-increment random-walk
benchmark, the intercept-only Engle-Granger test with `p = 1` converges to
the Phillips-Ouliaris Brownian ratio. Identity contemporaneous covariance
and zero lagged covariance remove the need to estimate short-run dynamics. -/
theorem theorem_16_20_unaugmented_intercept_white {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ}
    (Y u : VectorSeries Ω (m+1)) {r : ℝ}
    (hM : StationaryMixingIncrements P u r) (hY : ∀ t, Measurable (Y t))
    (hInc : ∀ t, ∀ᵐ ω ∂P, Y t ω-Y (t-1) ω = u t ω)
    (hCov : seriesLagCovariance P u 0 = 1)
    (hWhite : ∀ t : ℤ, t ≠ 0 → seriesLagCovariance P u t = 0) :
    ∃ ν : Measure (UnitPath (m+1)), IsVectorBrownianPathLaw 1 ν ∧
      WeakConvergesOuter (fun _ => P)
        (fun n ω => adfStatistic 0 n .none (cointegratingResidual n false (fun t => Y t ω)))
        (ν.map (engleGrangerBrownianLimit false)) := by
  obtain ⟨ν,hB,hPath⟩ := theorem_16_4 Y u hM hY hInc
  rw [engleGrangerP1_longRunCovariance_eq_one u hCov hWhite] at hB
  let : IsProbabilityMeasure ν := hB.probability
  have hPos : ∀ᵐ p ∂ν, 0 < (engleGrangerBrownianPathMoments p).2.2.2 :=
    engleGranger_brownian_residual_energy_pos_ae hB Matrix.PosDef.one false
  refine ⟨ν,hB,engleGrangerP1_limit_from_path_moments Y u hM hInc hCov ν
    (fun n ω => engleGrangerSamplePathMoments n (fun t => Y t ω)) engleGrangerBrownianPathMoments
    (engleGranger_brownian_path_moments_aemeasurable hB) hPos
    (engleGranger_sample_path_moments_weak Y hY hB hPath) (fun _ _ => rfl) (fun _ => rfl)
    (measurable_engleGrangerP1_statistic Y hY)⟩

end Hansen_METRICS.Ch16
