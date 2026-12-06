import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Independence.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import StatLean.AsymptoticStatistics.ForMathlib.InProbability

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology Matrix

namespace Hansen_METRICS.Ch19

/-- ECON Assumption 19.1. An iid sample of design-response pairs with a design density
and measurable versions of the conditional regression mean and residual variance. -/
structure RegressionSample19 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : ℕ → Ω → ℝ × ℝ) (f m σ₂ : ℝ → ℝ) : Prop where
  measurable_pair : ∀ i, Measurable (Z i)
  independent : iIndepFun Z P
  ident_distrib : ∀ i, IdentDistrib (Z i) (Z 0) P P
  density_measurable : Measurable f
  density_nonnegative : ∀ v, 0 ≤ f v
  density : P.map (fun ω => (Z 0 ω).1) = volume.withDensity (fun v => ENNReal.ofReal (f v))
  regression_measurable : Measurable m
  variance_measurable : Measurable σ₂
  response_L2 : MemLp (fun ω => (Z 0 ω).2) 2 P
  regression_mean : P[fun ω => (Z 0 ω).2 |
      MeasurableSpace.comap (fun ω => (Z 0 ω).1) inferInstance] =ᵐ[P]
    fun ω => m (Z 0 ω).1
  residual_variance : P[fun ω => ((Z 0 ω).2 - m (Z 0 ω).1) ^ 2 |
      MeasurableSpace.comap (fun ω => (Z 0 ω).1) inferInstance] =ᵐ[P]
    fun ω => σ₂ (Z 0 ω).1

/-- ECON Assumption 19.1. The bandwidth tends to zero and the effective sample size
diverges. The density, regression and variance functions are continuous near the
evaluation point, whose design density is positive. -/
structure Assumption19_1 (h : ℕ → ℝ) (x : ℝ) (N : Set ℝ)
    (f m σ₂ : ℝ → ℝ) : Prop where
  bandwidth_positive : ∀ n, 0 < h n
  bandwidth_zero : Tendsto h atTop (𝓝 0)
  effective_size_infinite : Tendsto (fun n : ℕ => (n : ℝ) * h n) atTop atTop
  neighborhood_open : IsOpen N
  evaluation_mem : x ∈ N
  density_continuous : ContinuousOn f N
  regression_continuous : ContinuousOn m N
  variance_continuous : ContinuousOn σ₂ N
  density_positive : 0 < f x

/-- ECON Theorem 19.1. The normalized symmetric, bounded, compactly supported kernel
used in the interior and one-sided expansions. -/
structure Kernel19 (K : ℝ → ℝ) (radius cap : ℝ) : Prop where
  measurable : Measurable K
  nonnegative : ∀ u, 0 ≤ K u
  even : Function.Even K
  bounded : ∀ u, K u ≤ cap
  radius_positive : 0 < radius
  support : ∀ u, radius < |u| → K u = 0
  mass : (∫ u, K u) = 1
  second_moment : (∫ u, u ^ 2 * K u) = 1

/-- ECON Theorem 19.1. Scaled design offset at evaluation point `x`. -/
def kernelOffset (x h v : ℝ) : ℝ := (v - x) / h

/-- ECON Result (19.7 finite-sample conditional variance of Nadaraya-Watson estimator).
Nadaraya-Watson design weights, with zero weights when the denominator vanishes. -/
def nwWeight {n : ℕ} (K : ℝ → ℝ) (x h : ℝ) (X : Fin n → ℝ) (i : Fin n) : ℝ :=
  K (kernelOffset x h (X i)) / ∑ j : Fin n, K (kernelOffset x h (X j))

/-- ECON Theorem 19.1. Unnormalized sample moment of the kernel-weighted scaled design. -/
def sampleDesignMoment {n : ℕ} (K : ℝ → ℝ) (x h : ℝ) (X : Fin n → ℝ) (p : ℕ) : ℝ :=
  ∑ i : Fin n, K (kernelOffset x h (X i)) * (kernelOffset x h (X i)) ^ p

/-- ECON Theorem 19.1. Local linear intercept weights from the two-by-two normal
equations, with zero weights when their determinant vanishes. -/
def llWeight {n : ℕ} (K : ℝ → ℝ) (x h : ℝ) (X : Fin n → ℝ) (i : Fin n) : ℝ :=
  let S₀ := sampleDesignMoment K x h X 0
  let S₁ := sampleDesignMoment K x h X 1
  let S₂ := sampleDesignMoment K x h X 2
  K (kernelOffset x h (X i)) * (S₂ - kernelOffset x h (X i) * S₁) /
    (S₀ * S₂ - S₁ ^ 2)

/-- ECON Theorem 19.8. Nadaraya-Watson regression estimator. -/
def nwFit {n : ℕ} (K : ℝ → ℝ) (x h : ℝ) (X Y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, nwWeight K x h X i * Y i

/-- ECON Theorem 19.8. Local linear regression intercept estimator. -/
def llFit {n : ℕ} (K : ℝ → ℝ) (x h : ℝ) (X Y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, llWeight K x h X i * Y i

/-- ECON Theorem 19.1. Explicit conditional-mean expression of a linear smoother. -/
def designWeightedMean {n : ℕ} (w X : Fin n → ℝ) (m : ℝ → ℝ) : ℝ :=
  ∑ i : Fin n, w i * m (X i)

/-- ECON Theorem 19.2. Explicit conditional-variance expression of a linear smoother
under conditionally uncorrelated errors. -/
def designWeightedVariance {n : ℕ} (w X : Fin n → ℝ) (σ₂ : ℝ → ℝ) : ℝ :=
  ∑ i : Fin n, w i ^ 2 * σ₂ (X i)

/-- ECON Theorem 19.2. The squared-kernel integral appearing in the variance limit. -/
def kernelRoughness (K : ℝ → ℝ) : ℝ := ∫ u, (K u) ^ 2

/-- ECON Theorem 19.6. Half-line kernel moments at a lower design boundary. -/
def boundaryMoment (K : ℝ → ℝ) (j : ℕ) : ℝ :=
  ∫ u in Ici 0, u ^ j * K u

/-- ECON Theorem 19.6. The equivalent local linear kernel at a lower boundary. -/
def boundaryKernel (K : ℝ → ℝ) (u : ℝ) : ℝ :=
  if 0 ≤ u then
    ((boundaryMoment K 2 - boundaryMoment K 1 * u) * K u) /
      (boundaryMoment K 0 * boundaryMoment K 2 - boundaryMoment K 1 ^ 2)
  else 0

/-- ECON Theorem 19.6. The corrected triangular local-linear equivalent kernel
at unit support. -/
def triangularBoundaryKernel (u : ℝ) : ℝ :=
  if u ∈ Icc 0 1 then 6 * (1 - u) * (1 - 2 * u) else 0

/-- ECON Proposition 19.1. Product kernel with coordinate-specific bandwidths. -/
def productKernel19 {d : ℕ} (K : ℝ → ℝ) (h x z : Fin d → ℝ) : ℝ :=
  ∏ j : Fin d, K ((z j - x j) / h j) / h j

/-- ECON Result (19.16 exact conditional variance of local polynomial estimator).
The unscaled Vandermonde design for fitting the local polynomial at `x`. -/
def localPolynomialDesign {n : ℕ} (p : ℕ) (x : ℝ) (X : Fin n → ℝ) :
    Matrix (Fin n) (Fin (p + 1)) ℝ :=
  Matrix.of fun i j => (X i - x) ^ (j : ℕ)

/-- ECON Result (19.16 exact conditional variance of local polynomial estimator).
The weighted least-squares map from responses to the coefficient vector. -/
def localPolynomialWeights {n : ℕ} (p : ℕ) (K : ℝ → ℝ) (x h : ℝ) (X : Fin n → ℝ) :
    Matrix (Fin (p + 1)) (Fin n) ℝ :=
  let D := localPolynomialDesign p x X
  let W := Matrix.diagonal fun i : Fin n => K (kernelOffset x h (X i))
  (Dᵀ * W * D)⁻¹ * Dᵀ * W

end Hansen_METRICS.Ch19
