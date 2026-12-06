import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section

open Set Filter MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator Topology ENNReal

namespace Hansen_METRICS.Ch16

/-- ECON Assumption 16.1. Euclidean square-integrable random vectors, considered
with their canonical almost-everywhere identification. -/
abbrev TimeSeriesL2 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (m : ℕ) :=
  Lp (EuclideanSpace ℝ (Fin m)) 2 P

/-- ECON Assumption 16.1. Strict stationarity means that each joint finite-time
law is unchanged when all time indices receive the same integer shift. -/
def StrictStationaryL2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}
    (U : ℤ → TimeSeriesL2 P m) : Prop :=
  ∀ {k : ℕ} (t : Fin k → ℤ) (a : ℤ),
    P.map (fun ω (i : Fin k) (j : Fin m) => (U (t i + a) ω).ofLp j) =
      P.map (fun ω (i : Fin k) (j : Fin m) => (U (t i) ω).ofLp j)

/-- ECON Assumption 16.1. Cross second moments of two square-integrable
innovations, in their original coordinate order. -/
def innovationCrossMoment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}
    (U V : TimeSeriesL2 P m) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => ∫ ω, (U ω).ofLp i * (V ω).ofLp j ∂P

/-- ECON Assumption 16.1. Apply a moving-average coefficient matrix to a
square-integrable innovation. -/
def woldApply {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (U : TimeSeriesL2 P m) : TimeSeriesL2 P m :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ) A).compLp U

/-- ECON Assumption 16.1. The tail following a given moving-average coefficient. -/
def woldTail {m : ℕ} (θ : ℕ → Matrix (Fin m) (Fin m) ℝ) (j : ℕ) :
    Matrix (Fin m) (Fin m) ℝ :=
  ∑' l : ℕ, θ (j+1+l)

/-- ECON Assumption 16.1. A stationary mean-zero difference has a square-
integrable Wold representation. The coefficient sum and the sum of the
tail norms exist. -/
structure Assumption16_1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}
    (D e : ℤ → TimeSeriesL2 P m) (θ : ℕ → Matrix (Fin m) (Fin m) ℝ) : Prop where
  differences_stationary : StrictStationaryL2 D
  innovations_stationary : StrictStationaryL2 e
  centered : ∀ t, (∫ ω, D t ω ∂P) = 0
  innovations_centered : ∀ t, (∫ ω, e t ω ∂P) = 0
  white_noise : ∀ t s, innovationCrossMoment (e t) (e s) =
    if t = s then innovationCrossMoment (e 0) (e 0) else 0
  contemporaneous_coefficient : θ 0 = 1
  wold_representation : ∀ t : ℤ,
    HasSum (fun j : ℕ => woldApply (θ j) (e (t - j))) (D t)
  coefficient_series : Summable θ
  tail_norm_series : Summable (fun j => ‖woldTail θ j‖)

/-- ECON Theorem 16.2. Beveridge-Nelson transitory lag coefficient. -/
def beveridgeNelsonCoefficient {m : ℕ} (θ : ℕ → Matrix (Fin m) (Fin m) ℝ) (j : ℕ) :
    Matrix (Fin m) (Fin m) ℝ :=
  -woldTail θ j

/-- ECON Theorem 16.2. The moving-average coefficients have the
Beveridge-Nelson factorization coefficient by coefficient. -/
theorem beveridgeNelson_coefficient_identity {m : ℕ}
    {θ : ℕ → Matrix (Fin m) (Fin m) ℝ} (hθ : Summable θ) :
    θ 0 = (∑' j, θ j) + beveridgeNelsonCoefficient θ 0 ∧
    ∀ j, θ (j+1) = beveridgeNelsonCoefficient θ (j+1) - beveridgeNelsonCoefficient θ j := by
  constructor
  · rw [hθ.tsum_eq_zero_add]
    simp only [beveridgeNelsonCoefficient, woldTail, zero_add]
    have h : (∑' i : ℕ, θ (i+1)) = ∑' i : ℕ, θ (1+i) :=
      tsum_congr fun i => congrArg θ (Nat.add_comm _ _)
    rw [← h]
    abel
  · intro j
    have hj : Summable (fun i : ℕ => θ (j+1+i)) := by
      simpa only [Nat.add_comm (j+1)] using (summable_nat_add_iff (k := j+1)).2 hθ
    have h := hj.tsum_eq_zero_add
    change (∑' l : ℕ, θ (j+1+l)) = θ (j+1+0) + ∑' l : ℕ, θ (j+1+(l+1)) at h
    have ht : (∑' l : ℕ, θ (j+1+(l+1))) = woldTail θ (j+1) :=
      tsum_congr fun l => congrArg θ (by omega)
    simp only [Nat.add_zero] at h
    rw [ht] at h
    change woldTail θ j = θ (j+1) + woldTail θ (j+1) at h
    simp only [beveridgeNelsonCoefficient, h]
    abel

/-- ECON Theorem 16.2. The tail condition supplies absolute
summability of the Beveridge-Nelson transitory coefficients. -/
theorem beveridgeNelson_coefficient_summable {m : ℕ}
    {θ : ℕ → Matrix (Fin m) (Fin m) ℝ}
    (hθ : Summable (fun j => ‖woldTail θ j‖)) :
    Summable (fun j => ‖beveridgeNelsonCoefficient θ j‖) := by
  simpa only [beveridgeNelsonCoefficient, norm_neg] using hθ

end Hansen_METRICS.Ch16
