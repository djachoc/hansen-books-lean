import Hansen_METRICS.Ch16.UnitRootLinearTrend
import Hansen_METRICS.Ch16.BrownianHalfMeanLaw
import Hansen_METRICS.Ch16.IntegratedWoldLimit

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped Topology ENNReal Matrix Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch16

/-- ECON Result (16.6 sample mean and linear trend regression under a unit root).
The sample means and scaled trend coefficients converge to the integrals
of the Brownian path. The two half means use the corrected covariance. -/
theorem result_16_6_sample_mean_linear_trend {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} (Y : VectorSeries Ω m)
    (S : Matrix (Fin m) (Fin m) ℝ) (ν : Measure (UnitPath m))
    (hB : IsVectorBrownianPathLaw S ν)
    (hF : WeakConvergesOuter (fun _ => P) (normalizedLevelPath Y) ν) :
    WeakConvergesOuter (fun _ => P)
      (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ • levelIntervalMean (fun t => Y t ω) 0 n)
      (ν.map (unitPathIntegral (fun _ => 1) 0 1)) ∧
    WeakConvergesOuter (fun _ => P)
      (fun (n : ℕ) ω => ((Real.sqrt n)⁻¹ • levelIntervalMean (fun t => Y t ω) 0 (n/2),
        (Real.sqrt n)⁻¹ • levelIntervalMean (fun t => Y t ω) (n/2) (n-n/2)))
      (ν.map (fun p => ((2 : ℝ) • unitPathIntegral (fun _ => 1) 0 (1/2) p,
        (2 : ℝ) • unitPathIntegral (fun _ => 1) (1/2) 1 p))) ∧
    WeakConvergesOuter (fun _ => P)
      (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ • linearTrendCoefficient n (fun t => Y t ω))
      (ν.map brownianTrendCoefficient) ∧
    (ν.map (fun p => (2 : ℝ) • (unitPathIntegral (fun _ => 1) (1/2) 1 p -
       unitPathIntegral (fun _ => 1) 0 (1/2) p)) =
      multivariateGaussian 0 ((1/3 : ℝ) • S)) := by
  obtain ⟨hWhole, hHalves⟩ := unit_root_level_means Y S ν hB hF
  exact ⟨hWhole, hHalves, unit_root_linear_trend Y S ν hB hF, brownian_half_mean_difference_law hB⟩

/-- ECON Theorem 16.5. Under the conditions of Theorem 16.3 (integrated Wold
process with stationary ergodic martingale-difference innovations), the
demeaned, linearly detrended and first-difference detrended level paths
converge to the demeaned Brownian motion, the detrended Brownian motion and the
Brownian bridge built from the Brownian motion with covariance
Θ(1) Σ Θ(1)′. -/
theorem theorem_16_5_of_theorem_16_3 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} (Y e : VectorSeries Ω m)
    (D E : ℤ → TimeSeriesL2 P m) (θ : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (F : Filtration ℤ ‹MeasurableSpace Ω›) (hM : StationaryErgodicMDS P e F)
    (hA : Assumption16_1 D E θ) (hE : ∀ t, E t =ᵐ[P] e t)
    (hY : ∀ t, Measurable (Y t))
    (hDiff : ∀ t, D t =ᵐ[P] fun ω => Y t ω - Y (t-1) ω) :
    ∃ ν : Measure (UnitPath m),
      IsVectorBrownianPathLaw
        ((∑' j, θ j) * innovationCrossMoment (E 0) (E 0) * (∑' j, θ j)ᵀ) ν ∧
      WeakConvergesOuter (fun _ => P)
        (fun (n : ℕ) ω => normalizedGridResiduals n (demeanedLevels (fun t => Y t ω) n))
        (ν.map demeanedBrownianPath) ∧
      WeakConvergesOuter (fun _ => P)
        (fun (n : ℕ) ω => normalizedGridResiduals n (detrendedLevels (fun t => Y t ω) n))
        (ν.map detrendedBrownianPath) ∧
      WeakConvergesOuter (fun _ => P)
        (fun (n : ℕ) ω => normalizedGridResiduals n
          (differenceDetrendedLevels (fun t => Y t ω) n))
        (ν.map brownianBridgePath) := by
  obtain ⟨ν, hB, hF⟩ := theorem_16_3 Y e D E θ F hM hA hE hY hDiff
  exact ⟨ν, hB, theorem_16_5 Y _ ν hB hF⟩

end Hansen_METRICS.Ch16
