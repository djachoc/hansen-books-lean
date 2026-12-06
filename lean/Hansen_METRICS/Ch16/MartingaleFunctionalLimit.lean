import Hansen_METRICS.Ch16.BrownianCanonical
import Hansen_METRICS.Ch16.MartingaleGridLevels
import Hansen_METRICS.Ch16.MartingaleTightness

noncomputable section

open MeasureTheory ProbabilityTheory
open AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.1. A stationary ergodic square-integrable martingale
difference partial-sum path converges to Brownian motion with the innovation
covariance. -/
theorem theorem_16_1 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} (e : VectorSeries Ω m)
    (F : Filtration ℤ ‹MeasurableSpace Ω›) (hM : StationaryErgodicMDS P e F) :
    ∃ ν : Measure (UnitPath m), IsVectorBrownianPathLaw (seriesLagCovariance P e 0) ν ∧
      WeakConvergesOuter (fun _ => P) (normalizedPartialSumPath e) ν := by
  obtain ⟨ν, hν⟩ := exists_vectorBrownianPathLaw (stationaryMDS_lagZero_posSemidef hM)
  let _ : IsProbabilityMeasure ν := hν.probability
  exact ⟨ν, hν, result_16_2_functional_central_limit_theorem P (normalizedPartialSumPath e)
    ν hν.tight (stationaryMDS_path_fdd e F hM hν)
    (fun ε η hε hη => stationaryMDS_path_equicontinuous e F hM hε hη)⟩

/-- ECON Theorem 16.1. The partial-sum path converges to every path law that
satisfies the vector Brownian characterization with the innovation covariance,
not only to one such law. -/
theorem theorem_16_1_forall {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} (e : VectorSeries Ω m)
    (F : Filtration ℤ ‹MeasurableSpace Ω›) (hM : StationaryErgodicMDS P e F)
    (ν : Measure (UnitPath m)) (hν : IsVectorBrownianPathLaw (seriesLagCovariance P e 0) ν) :
    WeakConvergesOuter (fun _ => P) (normalizedPartialSumPath e) ν := by
  let _ : IsProbabilityMeasure ν := hν.probability
  exact result_16_2_functional_central_limit_theorem P (normalizedPartialSumPath e)
    ν hν.tight (stationaryMDS_path_fdd e F hM hν)
    (fun ε η hε hη => stationaryMDS_path_equicontinuous e F hM hε hη)

end Hansen_METRICS.Ch16
