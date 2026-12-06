import Hansen_METRICS.Ch16.FunctionalConvergence
import Mathlib.Dynamics.Ergodic.Ergodic
import Mathlib.Probability.Process.Adapted
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped Topology ENNReal Matrix

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.1. A vector time series indexed by all integers. -/
abbrev VectorSeries (Ω : Type*) (m : ℕ) := ℤ → Ω → EuclideanSpace ℝ (Fin m)

/-- ECON Theorem 16.1. The path law records the joint laws of the series
coordinates at all integer times. -/
def timeSeriesLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {m : ℕ}
    (e : VectorSeries Ω m) : Measure (ℤ → Fin m → ℝ) :=
  P.map (fun ω t j => (e t ω).ofLp j)

/-- ECON Theorem 16.1. Integer shifts act on the laws of time series. -/
def seriesTimeShift {m : ℕ} (x : ℤ → Fin m → ℝ) (t : ℤ) (j : Fin m) : ℝ :=
  x (t+1) j

/-- ECON Theorem 16.1. Strictly stationary, ergodic, square-integrable
martingale differences in the given filtration. -/
structure StationaryErgodicMDS {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {m : ℕ} (e : VectorSeries Ω m) (F : Filtration ℤ ‹MeasurableSpace Ω›) : Prop where
  measurable : ∀ t, Measurable (e t)
  adapted : Adapted F e
  square_integrable : ∀ t, MemLp (e t) 2 P
  zero_conditional_mean : ∀ t, P[e t | F (t-1)] =ᵐ[P] 0
  stationary : MeasurePreserving seriesTimeShift (timeSeriesLaw P e) (timeSeriesLaw P e)
  ergodic : Ergodic seriesTimeShift (timeSeriesLaw P e)

/-- ECON Theorem 16.4. The strong mixing coefficient between the past at
time zero and the future starting at a given lag. -/
def seriesAlphaMixing {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {m : ℕ}
    (u : VectorSeries Ω m) (lag : ℕ) : ℝ :=
  let past := MeasurableSpace.comap
    (fun ω (t : {a : ℤ // a ≤ 0}) (j : Fin m) => (u t.1 ω).ofLp j) inferInstance
  let future := MeasurableSpace.comap
    (fun ω (t : {a : ℤ // (lag : ℤ) ≤ a}) (j : Fin m) => (u t.1 ω).ofLp j) inferInstance
  sSup {a : ℝ | ∃ A B : Set Ω, @MeasurableSet Ω past A ∧ @MeasurableSet Ω future B ∧
    a = |P.real (A ∩ B) - P.real A * P.real B|}

/-- ECON Theorem 16.4. Stationary centered vector increments with an r-th
moment and the summability condition in the book's mixing theorem. -/
structure StationaryMixingIncrements {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {m : ℕ} (e : VectorSeries Ω m) (r : ℝ) : Prop where
  measurable : ∀ t, Measurable (e t)
  stationary : MeasurePreserving seriesTimeShift (timeSeriesLaw P e) (timeSeriesLaw P e)
  order : 2 < r
  moments : ∀ t, Integrable (fun ω => ‖e t ω‖^r) P
  centered : ∀ t, (∫ ω, e t ω ∂P) = 0
  mixing : Summable (fun j : ℕ => (seriesAlphaMixing P e j)^(1-2/r))

/-- ECON Theorem 16.4. Lagged and long-run covariance matrices of centered
processes. -/
def seriesLagCovariance {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {m : ℕ} (u : VectorSeries Ω m) (j : ℤ) : Matrix (Fin m) (Fin m) ℝ :=
  fun a b => ∫ ω, (u 0 ω).ofLp a * (u (-j) ω).ofLp b ∂P

/-- ECON Theorem 16.4. The two-sided long-run covariance sum. -/
def seriesLongRunCovariance {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {m : ℕ} (u : VectorSeries Ω m) : Matrix (Fin m) (Fin m) ℝ :=
  ∑' h : ℤ, seriesLagCovariance P u h

/-- ECON Theorem 16.1. A finite step grid for the normalized sample path. -/
def seriesGridIndex (n : ℕ) (t : UnitTime) : Fin (n+1) :=
  ⟨min n ⌊(n : ℝ) * (t : ℝ)⌋₊, Nat.lt_succ_of_le (min_le_left _ _)⟩

/-- ECON Theorem 16.1. The bounded process that holds a sample value
constant between adjacent grid points. -/
def seriesStepPath {m : ℕ} (n : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin m)) : UnitPath m := by
  refine ⟨fun z => (x (seriesGridIndex n z.1)).ofLp z.2, memℓp_infty ?_⟩
  let f : Fin (n+1) × Fin m → ℝ := fun ij => ‖(x ij.1).ofLp ij.2‖
  apply (Set.finite_range f).bddAbove.mono
  rintro _ ⟨z,rfl⟩
  exact ⟨(seriesGridIndex n z.1,z.2),rfl⟩

/-- ECON Theorem 16.1. The vector partial sum through time n, starting at
time one. -/
def vectorPartialSum {Ω : Type*} {m : ℕ} (e : VectorSeries Ω m) (n : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin m) :=
  ∑ i : Fin n, e ((i : ℕ) + 1) ω

/-- ECON Theorem 16.1. The normalized partial-sum process in the uniform
path space. -/
def normalizedPartialSumPath {Ω : Type*} {m : ℕ} (e : VectorSeries Ω m) (n : ℕ) (ω : Ω) :
    UnitPath m :=
  seriesStepPath n (fun j => (Real.sqrt n)⁻¹ • vectorPartialSum e j ω)

/-- ECON Theorem 16.3. The normalized level path on the grid. -/
def normalizedLevelPath {Ω : Type*} {m : ℕ} (Y : VectorSeries Ω m) (n : ℕ) (ω : Ω) :
    UnitPath m :=
  seriesStepPath n (fun j => (Real.sqrt n)⁻¹ • Y j ω)

/-- ECON Theorem 16.1. Vector Brownian path laws have continuous paths and
centered Gaussian finite-dimensional laws with covariance min(s,t) times Ω. -/
structure IsVectorBrownianPathLaw {m : ℕ} (Sigma : Matrix (Fin m) (Fin m) ℝ)
    (ν : Measure (UnitPath m)) : Prop where
  probability : IsProbabilityMeasure ν
  tight : IsTightMeasureSet ({ν} : Set (Measure (UnitPath m)))
  continuous_paths : ∀ᵐ p ∂ν, ∀ j : Fin m, Continuous (fun t : UnitTime => p (t,j))
  gaussian_marginals : ∀ {k : ℕ} (t : Fin k → UnitTime),
    ν.map (fun p => WithLp.toLp 2 (fun ij : Fin k × Fin m => p (t ij.1,ij.2))) =
      multivariateGaussian 0 (fun ij ab => min ((t ij.1 : UnitTime) : ℝ) (t ab.1 : ℝ) * Sigma ij.2 ab.2)

/-- ECON Result (16.6 sample mean and linear trend regression under a unit root).
Extend one coordinate by zero outside the unit interval before integration. -/
def unitPathCoordinate {m : ℕ} (p : UnitPath m) (j : Fin m) (t : ℝ) : ℝ :=
  if h : t ∈ UnitTime then p (⟨t,h⟩,j) else 0

/-- ECON Result (16.6 sample mean and linear trend regression under a unit root).
A vector linear path statistic expressed by coordinatewise weighted integrals. -/
def unitPathIntegral {m : ℕ} (w : ℝ → ℝ) (a b : ℝ) (p : UnitPath m) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun j => ∫ t in a..b, w t * unitPathCoordinate p j t)

end Hansen_METRICS.Ch16
