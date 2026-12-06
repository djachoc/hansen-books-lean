import Hansen_METRICS.Ch16.TrendAndKPSS
import Mathlib.Analysis.Complex.Basic

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix ENNReal

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.9. A scalar series represented in one-dimensional
Euclidean coordinates for the common martingale setup. -/
def scalarAsVector {Ω : Type*} (Y : ℤ → Ω → ℝ) : VectorSeries Ω 1 :=
  fun t ω => WithLp.toLp 2 (fun _ : Fin 1 => Y t ω)

/-- ECON Theorem 16.14. Deterministic components included in an augmented
Dickey-Fuller regression. -/
inductive DFDeterministic
  | none
  | intercept
  | trend

/-- ECON Theorem 16.14. Number of deterministic columns in the selected ADF regression. -/
def DFDeterministic.columns : DFDeterministic → ℕ
  | .none => 0
  | .intercept => 1
  | .trend => 2

/-- ECON Theorem 16.13. A stable autoregression for the differences of the
scalar level series. -/
def stableDifferenceAR {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {q : ℕ} (beta : Fin q → ℝ) (Y e : ℤ → Ω → ℝ) : Prop :=
  (∀ z : ℂ, ‖z‖ ≤ 1 → 1 - (∑ j : Fin q, (beta j : ℂ)*z^(j.val+1)) ≠ 0) ∧
  ∀ t : ℤ, ∀ᵐ ω ∂P, Y t ω - Y (t-1) ω =
    (∑ j : Fin q, beta j * (Y (t-(j.val : ℤ)-1) ω - Y (t-(j.val : ℤ)-2) ω)) + e t ω

/-- ECON Theorem 16.14. The sample design uses lagged levels, lagged
differences, and the chosen deterministic columns. -/
def adfDesign (q n : ℕ) (d : DFDeterministic) (Y : ℤ → ℝ) :
    Matrix (Fin n) (Fin (1+q+d.columns)) ℝ :=
  fun i j =>
    let t : ℤ := (i.val : ℤ) + (q : ℤ) + 1
    if j.val = 0 then Y (t-1) else
    if j.val ≤ q then Y (t-j.val) - Y (t-(j.val : ℤ)-1) else
    if j.val = q+1 then 1 else (t : ℝ)

/-- ECON Theorem 16.13. The sample differences for the ADF regression. -/
def adfResponse (q n : ℕ) (Y : ℤ → ℝ) : Fin n → ℝ :=
  fun i => Y ((i.val : ℤ)+q+1) - Y ((i.val : ℤ)+q)

/-- ECON Theorem 16.13. Least-squares coefficients of the differenced
regression, whose first component estimates rho minus one. -/
def adfCoefficient (q n : ℕ) (d : DFDeterministic) (Y : ℤ → ℝ) : Fin (1+q+d.columns) → ℝ :=
  let A := adfDesign q n d Y
  (Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ adfResponse q n Y)

/-- ECON Theorem 16.14. The ordinary t-ratio on the lagged level uses the
sample residual variance and the corresponding diagonal of the inverse Gram. -/
def adfStatistic (q n : ℕ) (d : DFDeterministic) (Y : ℤ → ℝ) : ℝ :=
  let A := adfDesign q n d Y
  let coef := adfCoefficient q n d Y
  let e := adfResponse q n Y - A *ᵥ coef
  let s2 := (n : ℝ)⁻¹ * ∑ i, (e i)^2
  coef 0 / Real.sqrt (s2 * ((Aᵀ * A)⁻¹) 0 0)

/-- ECON Theorem 16.14. The transformed Brownian level for an ADF statistic. -/
def dfLimitPath (d : DFDeterministic) (p : UnitPath 1) : UnitPath 1 :=
  match d with
  | .none => p
  | .intercept => demeanedBrownianPath p
  | .trend => detrendedBrownianPath p

/-- ECON Theorem 16.9. Integrated squared scalar path in the unit interval. -/
def scalarPathSquareIntegral (p : UnitPath 1) : ℝ :=
  ∫ t in (0 : ℝ)..1, (unitPathCoordinate p 0 t)^2

/-- ECON Theorem 16.14. Expanding the intercept and trend terms in the
Brownian forward integral gives this scalar numerator. -/
def dfLimitNumerator (d : DFDeterministic) (p : UnitPath 1) : ℝ :=
  let endValue := unitPathCoordinate p 0 1
  let avg := (unitPathIntegral (fun _ => 1) 0 1 p).ofLp 0
  let base := (endValue^2-1)/2
  match d with
  | .none => base
  | .intercept => base - avg*endValue
  | .trend =>
    base - (brownianTrendCoefficient p 0 0)*endValue -
      (brownianTrendCoefficient p 1 0)*(endValue-avg)

/-- ECON Result (16.12 asymptotic normality of levels AR(p) estimator).
The levels coefficients are given by the unit-root coordinate and the
signed first differences of the short-run coefficients. -/
def ARLevelDifferenceMatrix (q : ℕ) : Matrix (Fin (q+1)) (Fin q) ℝ :=
  fun i j => if i.val = j.val then 1 else if i.val = j.val+1 then -1 else 0

/-- ECON Theorem 16.13. The stationary difference-lag vector. -/
def differenceLags {Ω : Type*} (q : ℕ) (Y : ℤ → Ω → ℝ) (t : ℤ) (ω : Ω) :
    Fin q → ℝ :=
  fun j => Y (t-j.val-1) ω - Y (t-j.val-2) ω

/-- ECON Theorem 16.13. The stationary asymptotic covariance uses the
population Gram and the innovation-weighted score second moments. -/
def ARShortRunCovariance {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (q : ℕ) (Y e : ℤ → Ω → ℝ) : Matrix (Fin q) (Fin q) ℝ :=
  let X := differenceLags q Y 0
  let Q : Matrix (Fin q) (Fin q) ℝ := fun i j => ∫ ω, X ω i * X ω j ∂P
  let V : Matrix (Fin q) (Fin q) ℝ := fun i j => ∫ ω, X ω i * X ω j * e 0 ω^2 ∂P
  Q⁻¹ * V * Q⁻¹

end Hansen_METRICS.Ch16
