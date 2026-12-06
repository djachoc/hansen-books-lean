import Hansen_METRICS.Ch14.Stationarity
import Mathlib.Probability.Moments.Covariance

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set

namespace Hansen_METRICS.Ch14

/-- ECON Result (14.8 variance of sample mean under stationarity).
A scalar covariance-stationary process has finite second moments, a common
mean, and covariances that depend only on the lag. -/
structure CovarianceStationary {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : ℤ → Ω → ℝ) : Prop where
  measurable : ∀ t, Measurable (Y t)
  memLp : ∀ t, MemLp (Y t) 2 P
  mean_eq : ∀ t, (∫ ω, Y t ω ∂P) = ∫ ω, Y 0 ω ∂P
  covariance_lag : ∀ t k, cov[Y t, Y (t + k); P] = cov[Y 0, Y k; P]

/-- ECON Result (14.8 variance of sample mean under stationarity).
The time-zero lag covariance function. -/
def autocovariance {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : ℤ → Ω → ℝ) (k : ℤ) : ℝ := cov[Y 0, Y k; P]

/-- ECON Result (14.8 variance of sample mean under stationarity).
Covariance stationarity identifies a pair covariance by its lag. -/
theorem CovarianceStationary.covariance_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : ℤ → Ω → ℝ} (h : CovarianceStationary P Y) (s t : ℤ) :
    cov[Y s, Y t; P] = autocovariance P Y (t - s) := by
  have hs : s + (t - s) = t := by omega
  simpa only [autocovariance, hs] using h.covariance_lag s (t - s)

/-- ECON Result (14.8 variance of sample mean under stationarity).
Scalar lag covariances are even. -/
theorem CovarianceStationary.autocovariance_neg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : ℤ → Ω → ℝ} (h : CovarianceStationary P Y) (k : ℤ) :
    autocovariance P Y (-k) = autocovariance P Y k := by
  rw [autocovariance, covariance_comm, h.covariance_eq, zero_sub, neg_neg]

/-- ECON Result (14.20 moments of MA(1) and MA(q) processes).
Scalar white noise has mean zero, common variance and zero covariance between
distinct dates. -/
structure WhiteNoise {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (e : ℤ → Ω → ℝ) (σ₂ : ℝ) : Prop where
  measurable : ∀ t, Measurable (e t)
  memLp : ∀ t, MemLp (e t) 2 P
  mean_zero : ∀ t, (∫ ω, e t ω ∂P) = 0
  covariance : ∀ s t, cov[e s, e t; P] = if s = t then σ₂ else 0

/-- ECON Result (14.20 moments of MA(1) and MA(q) processes).
White noise is covariance stationary. -/
theorem WhiteNoise.covarianceStationary {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {e : ℤ → Ω → ℝ} {σ₂ : ℝ} (h : WhiteNoise P e σ₂) :
    CovarianceStationary P e := by
  refine ⟨h.measurable, h.memLp, fun t => (h.mean_zero t).trans (h.mean_zero 0).symm, ?_⟩
  intro t k
  rw [h.covariance, h.covariance]
  have heq : (t = t + k) ↔ (0 : ℤ) = k := by omega
  simp only [heq]

/-- ECON Result (14.20 moments of MA(1) and MA(q) processes).
The variance of each white-noise innovation is the common variance. -/
theorem WhiteNoise.variance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {e : ℤ → Ω → ℝ} {σ₂ : ℝ} (h : WhiteNoise P e σ₂) (t : ℤ) : variance (e t) P = σ₂ := by
  rw [← covariance_self (h.measurable t).aemeasurable, h.covariance]
  simp

/-- ECON Result (14.20 moments of MA(1) and MA(q) processes).
The uncentered second moments of white noise equal its covariances. -/
theorem WhiteNoise.cross_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e : ℤ → Ω → ℝ} {σ₂ : ℝ} (h : WhiteNoise P e σ₂) (s t : ℤ) :
    (∫ ω, e s ω * e t ω ∂P) = if s = t then σ₂ else 0 := by
  have hc := covariance_eq_sub (h.memLp s) (h.memLp t)
  rw [h.covariance, h.mean_zero, zero_mul, sub_zero] at hc
  exact hc.symm

end Hansen_METRICS.Ch14
