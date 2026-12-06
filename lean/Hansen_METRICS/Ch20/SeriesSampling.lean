import Hansen_METRICS.Ch20.SeriesProjections
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Distributions.Gaussian.Real
import StatLean.AsymptoticStatistics.ForMathlib.InProbability
import StatLean.AsymptoticStatistics.EmpiricalProcess.TriangularLindeberg

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix ENNReal Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch20

/-- ECON Assumption 20.1. Independent observations from one population and a
sequence of measurable, bounded series bases on the regressor support. -/
structure SeriesDesign (Ω Ξ S : Type*) [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [MeasurableSpace S] (P : Measure Ω) (μ : Measure Ξ) (k : ℕ → ℕ) where
  regressor : Ω → S
  measurable_regressor : Measurable regressor
  draw : ℕ → Ξ → Ω
  measurable_draw : ∀ i, Measurable (draw i)
  independent_draws : iIndepFun draw μ
  population_law : ∀ i, μ.map (draw i) = P
  basis : (d : ℕ) → S → Fin d → ℝ
  measurable_basis : ∀ d, Measurable (basis d)
  bounded_basis : ∀ d j, ∃ C : ℝ, ∀ x, |basis d x j| ≤ C

/-- ECON Theorem 20.4. The Gram matrix evaluated at the observed whitened
regressors, with the sample averaging convention at every sample size. -/
def sampleWhitenedGram {Ω Ξ S : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [MeasurableSpace S] {P : Measure Ω} {μ : Measure Ξ} {k : ℕ → ℕ}
    (D : SeriesDesign Ω Ξ S P μ k) (n : ℕ) (ξ : Ξ) : Matrix (Fin (k n)) (Fin (k n)) ℝ :=
  fun j l => (n : ℝ)⁻¹ * ∑ i : Fin n,
    let z := (whitenedSeries (P.map D.regressor) (D.basis (k n))
      (D.regressor (D.draw i ξ))).ofLp
    z j * z l

/-- ECON Theorem 20.6. The conditional mean model, with a square-integrable
response and a measurable version of its regression function on the support. -/
structure SeriesRegression (Ω Ξ S : Type*) [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [MeasurableSpace S] (P : Measure Ω) (μ : Measure Ξ) (k : ℕ → ℕ)
    extends SeriesDesign Ω Ξ S P μ k where
  outcome : Ω → ℝ
  mean : S → ℝ
  measurable_outcome : Measurable outcome
  square_integrable_outcome : MemLp outcome 2 P
  measurable_mean : Measurable mean
  conditional_mean :
    P[outcome | MeasurableSpace.comap regressor ‹MeasurableSpace S›] =ᵐ[P] mean ∘ regressor

/-- ECON Theorem 20.6. The ordinary sample Gram matrix of the unwhitened basis. -/
def sampleSeriesGram {Ω Ξ S : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [MeasurableSpace S] {P : Measure Ω} {μ : Measure Ξ} {k : ℕ → ℕ}
    (D : SeriesDesign Ω Ξ S P μ k) (n : ℕ) (ξ : Ξ) : Matrix (Fin (k n)) (Fin (k n)) ℝ :=
  fun j l => (n : ℝ)⁻¹ * ∑ i : Fin n,
    let z := D.basis (k n) (D.regressor (D.draw i ξ))
    z j * z l

/-- ECON Theorem 20.6. Sample least squares estimator in the original basis. -/
def fittedSeriesCoefficient {Ω Ξ S : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [MeasurableSpace S] {P : Measure Ω} {μ : Measure Ξ} {k : ℕ → ℕ}
    (R : SeriesRegression Ω Ξ S P μ k) (n : ℕ) (ξ : Ξ) : Fin (k n) → ℝ :=
  (sampleSeriesGram R.toSeriesDesign n ξ)⁻¹ *ᵥ (fun j =>
    (n : ℝ)⁻¹ * ∑ i : Fin n, R.basis (k n) (R.regressor (R.draw i ξ)) j * R.outcome (R.draw i ξ))

/-- ECON Theorem 20.6. Integrated squared error as a function of the sample. -/
def seriesISE {Ω Ξ S : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [MeasurableSpace S] {P : Measure Ω} {μ : Measure Ξ} {k : ℕ → ℕ}
    (R : SeriesRegression Ω Ξ S P μ k) (n : ℕ) (ξ : Ξ) : ℝ :=
  ∫ x, (seriesPredictor (R.basis (k n)) (fittedSeriesCoefficient R n ξ) x - R.mean x)^2
    ∂P.map R.regressor

/-- ECON Theorem 20.7. The stochastic big-O convention at a positive asymptotic
rate, allowing a finite prefix with vanishing rates. -/
def SeriesIsBigOInProb {Ξ : Type*} [MeasurableSpace Ξ] (μ : Measure Ξ)
    (f : ℕ → Ξ → ℝ) (r : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ n in atTop, μ.real {ξ | M * r n < |f n ξ|} ≤ ε

/-- ECON Theorem 20.7. Conditional second-moment bound for the structural error. -/
def seriesUniformVarianceBound {Ω Ξ S : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [MeasurableSpace S] {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Ξ} {k : ℕ → ℕ}
    (R : SeriesRegression Ω Ξ S P μ k) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂(P.map R.regressor),
    errorSecondMoment P (R.outcome - R.mean ∘ R.regressor) R.regressor x ≤ ENNReal.ofReal C

/-- ECON Theorem 20.8. The additional moment and approximation conditions for
asymptotic normality, specialized to the regression model's structural error. -/
def SeriesRegression.normalityAssumptions {Ω Ξ S : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [MeasurableSpace S] {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Ξ} {k : ℕ → ℕ}
    (R : SeriesRegression Ω Ξ S P μ k) : Prop :=
  Assumption20_2 P (R.outcome - R.mean ∘ R.regressor) R.regressor k
    (fun d => seriesEnvelope (P.map R.regressor) (R.basis d))
    (fun d => seriesL2Error (P.map R.regressor) (R.basis d) R.mean)

/-- ECON Theorem 20.8. Population score for a linear series functional. Its
variance is the quadratic form with covariance Q⁻¹ Ω Q⁻¹. -/
def seriesFunctionalScore {Ω Ξ S : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [MeasurableSpace S] {P : Measure Ω} {μ : Measure Ξ} {k : ℕ → ℕ}
    (R : SeriesRegression Ω Ξ S P μ k) (d : ℕ) (a : Fin d → ℝ) (ω : Ω) : ℝ :=
  (a ⬝ᵥ ((seriesGram (P.map R.regressor) (R.basis d))⁻¹ *ᵥ R.basis d (R.regressor ω))) *
    (R.outcome ω - R.mean (R.regressor ω))

/-- ECON Theorem 20.8. The fitted functional centered at the population series
projection, equivalently centered at the target with its approximation bias
added back. -/
def seriesCenteredStatistic {Ω Ξ S : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [MeasurableSpace S] {P : Measure Ω} {μ : Measure Ξ} {k : ℕ → ℕ}
    (R : SeriesRegression Ω Ξ S P μ k) (n : ℕ) (a : Fin (k n) → ℝ) (ξ : Ξ) : ℝ :=
  Real.sqrt ((n : ℝ) / ∫ ω, (seriesFunctionalScore R (k n) a ω)^2 ∂P) *
    (a ⬝ᵥ (fittedSeriesCoefficient R n ξ -
      seriesCoefficient (P.map R.regressor) (R.basis (k n)) R.mean))

/-- ECON Theorem 20.10. Pointwise statistic centered at the regression function. -/
def seriesPointwiseStatistic {Ω Ξ S : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [MeasurableSpace S] {P : Measure Ω} {μ : Measure Ξ} {k : ℕ → ℕ}
    (R : SeriesRegression Ω Ξ S P μ k) (n : ℕ) (x : S) (ξ : Ξ) : ℝ :=
  let a := R.basis (k n) x
  Real.sqrt ((n : ℝ) / ∫ ω, (seriesFunctionalScore R (k n) a ω)^2 ∂P) *
    (seriesPredictor (R.basis (k n)) (fittedSeriesCoefficient R n ξ) x - R.mean x)

end Hansen_METRICS.Ch20
