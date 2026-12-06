import Mathlib.Probability.Kernel.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Real

/-!
Bootstrap convergence modes (ECON Definitions 10.1 and 10.2).

The bootstrap world at sample size `n` is a Markov kernel `κ n : Kernel Ω (Ωs n)` from the data
space to the resample space: `κ n ω` is the conditional law of the resample given the data `ω`,
so `P*(A)(ω) = κ n ω A`. A bootstrap statistic is a function `Zs n : Ω → Ωs n → E` of the data
and the resample. Efron's nonparametric bootstrap is the constant kernel on index draws
`Fin n → Fin n` (`ProbabilityTheory.Kernel.const`), with `Zs n ω ι` a statistic of
`fun i => Y (ι i) ω`.

The sets inside `κ n ω` are written without a measurability requirement (outer-measure values
via `Measure.real`), so the definitions apply to every bootstrap statistic. Theorems add
measurability where they need it.
-/

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Hansen_METRICS.Ch10

variable {Ω E : Type*} {Ωs : ℕ → Type*} [MeasurableSpace Ω] [∀ n, MeasurableSpace (Ωs n)]

/-- ECON Theorem 10.1.
Bootstrap convergence in probability `Zs n →p* Z` (Definition 10.1): for every `ε > 0`, the
bootstrap probability `P*(‖Zs n − Z‖ > ε) = κ n ω {ωs | ε < dist (Zs n ω ωs) (Z ω)}`
converges to `0` in `P`-probability. The target `Z` may depend on the data. -/
def TendstoInProbStar [PseudoMetricSpace E] (P : Measure Ω) (κ : ∀ n, Kernel Ω (Ωs n))
    (Zs : ∀ n, Ω → Ωs n → E) (Z : Ω → E) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    TendstoInMeasure P (fun n ω => (κ n ω).real {ωs | ε < dist (Zs n ω ωs) (Z ω)}) atTop
      (fun _ => (0 : ℝ))

/-- ECON Theorem 10.4.
Bootstrap convergence in distribution of a scalar statistic `Zs n →d* μ` (Definition 10.2):
at every continuity point `x` of the limit law (`μ {x} = 0`), the bootstrap distribution
function `P*(Zs n ≤ x) = κ n ω {ωs | Zs n ω ωs ≤ x}` converges in `P`-probability to
`μ (Iic x)`. -/
def TendstoInDistStar (P : Measure Ω) (κ : ∀ n, Kernel Ω (Ωs n))
    (Zs : ∀ n, Ω → Ωs n → ℝ) (μ : Measure ℝ) : Prop :=
  ∀ x : ℝ, μ {x} = 0 →
    TendstoInMeasure P (fun n ω => (κ n ω).real {ωs | Zs n ω ωs ≤ x}) atTop
      (fun _ => μ.real (Iic x))

/-- ECON Theorem 10.4.
Bootstrap convergence in distribution of a statistic with values in a topological space
(Definition 10.2, vector case), stated with bounded continuous test functions: for every
bounded continuous `f`, the bootstrap expectation `E*[f(Zs n)] = ∫ f (Zs n ω ωs) ∂(κ n ω)`
converges in `P`-probability to `∫ f ∂μ`. Theorems using it assume `Zs n ω` measurable, so that
the bootstrap expectation is the integral of `f` against the bootstrap law. -/
def TendstoInDistStarBC [TopologicalSpace E] [MeasurableSpace E] (P : Measure Ω)
    (κ : ∀ n, Kernel Ω (Ωs n)) (Zs : ∀ n, Ω → Ωs n → E) (μ : Measure E) : Prop :=
  ∀ f : BoundedContinuousFunction E ℝ,
    TendstoInMeasure P (fun n ω => ∫ ωs, f (Zs n ω ωs) ∂(κ n ω)) atTop
      (fun _ => ∫ y, f y ∂μ)

end Hansen_METRICS.Ch10
