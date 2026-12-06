import Hansen_METRICS.Ch16.CointegrationStatistics
import Hansen_METRICS.Ch16.GrangerRepresentation
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix MatrixOrder ENNReal

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.16. Difference lags in a vector autoregression. -/
def vectorDifferenceLag {Ω : Type*} {m p : ℕ} (Y : VectorSeries Ω m)
    (t : ℤ) (ω : Ω) (j : Fin p × Fin m) : ℝ :=
  (Y (t-j.1.val-1) ω - Y (t-j.1.val-2) ω).ofLp j.2

/-- ECON Theorem 16.16. Normal-equation estimate in the differenced VAR
with lagged levels and the chosen number of short-run difference lags. -/
def vectorUnitRootFit {m : ℕ} (n p : ℕ) (Y : ℤ → EuclideanSpace ℝ (Fin m)) :
    Matrix (Fin (p+1) × Fin m) (Fin m) ℝ :=
  let X : Matrix (Fin n) (Fin (p+1) × Fin m) ℝ := fun i j =>
    let t : ℤ := (i.val : ℤ) + p + 1
    if j.1.val = 0 then (Y (t-1)).ofLp j.2
    else (Y (t-j.1.val) - Y (t-j.1.val-1)).ofLp j.2
  let B : Matrix (Fin n) (Fin m) ℝ := fun i j =>
    (Y ((i.val : ℤ)+p+1) - Y ((i.val : ℤ)+p)).ofLp j
  (Xᵀ * X)⁻¹ * Xᵀ * B

/-- ECON Theorem 16.16. Stable vector autoregression in the first differences. -/
def stableVectorDifferenceAR {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {m p : ℕ} (Y e : VectorSeries Ω m) (D : Fin p → Matrix (Fin m) (Fin m) ℝ) : Prop :=
  (∀ z : ℂ, ‖z‖ ≤ 1 →
    IsUnit (1 - ∑ j, z^(j.val+1) • (D j).map Complex.ofReal)) ∧
  ∀ t : ℤ, ∀ᵐ ω ∂P, Y t ω - Y (t-1) ω = e t ω +
    ∑ j, WithLp.toLp 2 (D j *ᵥ (Y (t-j.val-1) ω - Y (t-j.val-2) ω).ofLp)

/-- ECON Theorem 16.16. The stationary coefficient covariance formed with
the block Gram and innovation-weighted score moment. -/
def vectorShortRunCovariance {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {m : ℕ}
    (p : ℕ) (Y e : VectorSeries Ω m) :
    Matrix (Fin m × (Fin p × Fin m)) (Fin m × (Fin p × Fin m)) ℝ :=
  let Z := vectorDifferenceLag Y 0
  let Q : Matrix (Fin p × Fin m) (Fin p × Fin m) ℝ :=
    fun j k => ∫ ω, Z ω j * Z ω k ∂P
  let B : Matrix (Fin m × (Fin p × Fin m)) (Fin m × (Fin p × Fin m)) ℝ :=
    fun ij lk => if ij.1 = lk.1 then Q ij.2 lk.2 else 0
  let V : Matrix (Fin m × (Fin p × Fin m)) (Fin m × (Fin p × Fin m)) ℝ :=
    fun ij lk => ∫ ω, (e 0 ω).ofLp ij.1 * Z ω ij.2 * ((e 0 ω).ofLp lk.1 * Z ω lk.2) ∂P
  B⁻¹ * V * B⁻¹

/-- ECON Theorem 16.22. Deterministic specifications for the Johansen trace statistic. -/
inductive JohansenDeterministic
  | none
  | restrictedIntercept
  | intercept
  | restrictedTrend

/-- ECON Theorem 16.22. Number of deterministic columns of the short-run design. -/
def JohansenDeterministic.shortColumns : JohansenDeterministic → ℕ
  | .none => 0
  | .restrictedIntercept => 0
  | .intercept => 1
  | .restrictedTrend => 1

/-- ECON Theorem 16.22. Number of deterministic columns in the cointegration relation. -/
def JohansenDeterministic.longColumns : JohansenDeterministic → ℕ
  | .none => 0
  | .restrictedIntercept => 1
  | .intercept => 0
  | .restrictedTrend => 1

/-- ECON Theorem 16.22. The finite-sample residualized moment pencil with the
selected deterministic specification. -/
def johansenSamplePencil {m : ℕ} (n p : ℕ) (model : JohansenDeterministic)
    (Y : ℤ → EuclideanSpace ℝ (Fin m)) :
    Matrix (Fin (m+model.longColumns)) (Fin (m+model.longColumns)) ℝ ×
      Matrix (Fin (m+model.longColumns)) (Fin (m+model.longColumns)) ℝ := by
  let t (i : Fin n) : ℤ := (i.val : ℤ)+p+1
  let Z : Matrix (Fin n) ((Fin p × Fin m) ⊕ Fin model.shortColumns) ℝ :=
    fun i => Sum.elim (fun j => (Y (t i-j.1.val-1)-Y (t i-j.1.val-2)).ofLp j.2) (fun _ => 1)
  let M : Matrix (Fin n) (Fin n) ℝ := 1 - Z * (Zᵀ*Z)⁻¹ * Zᵀ
  let U0 : Matrix (Fin n) (Fin m) ℝ := M * Matrix.of (fun i j => (Y (t i)-Y (t i-1)).ofLp j)
  let U1 : Matrix (Fin n) (Fin (m+model.longColumns)) ℝ :=
    M * Matrix.of (fun i j => if hj : j.val < m then (Y (t i-1)).ofLp ⟨j.val,hj⟩ else
      match model with
      | .restrictedIntercept => 1
      | .restrictedTrend => ((t i-1 : ℤ) : ℝ)
      | _ => 0)
  exact (U1ᵀ*U0*(U0ᵀ*U0)⁻¹*U0ᵀ*U1,U1ᵀ*U1)

/-- ECON Theorem 16.22. The lagged-level trend columns retained after
cointegration and short-run projection. -/
def johansenLimitRegressor {d : ℕ} (model : JohansenDeterministic)
    (withDrift : Bool) (p : UnitPath d) : UnitPath (d+model.longColumns) := by
  let center := demeanedBrownianPath p
  let f (z : UnitTime × Fin (d+model.longColumns)) : ℝ :=
    let t := z.1
    let j := z.2
    if hj : j.val < d then
      match model with
      | .none => p (t,⟨j.val,hj⟩)
      | .restrictedIntercept => p (t,⟨j.val,hj⟩)
      | .intercept => if withDrift && decide (j.val+1=d) then (t : ℝ)-1/2 else center (t,⟨j.val,hj⟩)
      | .restrictedTrend => center (t,⟨j.val,hj⟩)
    else
      match model with
      | .restrictedIntercept => 1
      | .restrictedTrend => (t : ℝ)-1/2
      | _ => 0
  refine ⟨f,memℓp_infty ⟨‖p‖+‖center‖+1,?_⟩⟩
  rintro _ ⟨⟨t,j⟩,rfl⟩
  have hp (i : Fin d) : |p (t,i)| ≤ ‖p‖ :=
    lp.norm_apply_le_norm ENNReal.top_ne_zero p (t,i)
  have hc (i : Fin d) : |center (t,i)| ≤ ‖center‖ :=
    lp.norm_apply_le_norm ENNReal.top_ne_zero center (t,i)
  have ht : |(t : ℝ)-1/2| ≤ 1 :=
    abs_le.mpr ⟨by linarith [t.property.1], by linarith [t.property.2]⟩
  change |f (t,j)| ≤ ‖p‖+‖center‖+1
  dsimp [f]
  have hnp := norm_nonneg p
  have hnc := norm_nonneg center
  split
  · next h =>
    cases model with
    | none => exact (hp _).trans (by linarith only [hnc])
    | restrictedIntercept => exact (hp _).trans (by linarith only [hnc])
    | intercept =>
      change |(if withDrift && decide (j.val+1=d) then (t : ℝ)-1/2 else center (t,⟨j.val,h⟩))| ≤
        ‖p‖+‖center‖+1
      split
      · exact ht.trans (by linarith only [hnp,hnc])
      · exact (hc _).trans (by linarith only [hnp])
    | restrictedTrend => exact (hc _).trans (by linarith only [hnp])
  · cases model with
    | none =>
      change |(0 : ℝ)| ≤ _
      rw [abs_zero]
      linarith only [hnp, hnc]
    | restrictedIntercept =>
      change |(1 : ℝ)| ≤ _
      rw [abs_one]
      linarith only [hnp, hnc]
    | intercept =>
      change |(0 : ℝ)| ≤ _
      rw [abs_zero]
      linarith only [hnp, hnc]
    | restrictedTrend => exact ht.trans (by linarith only [hnp,hnc])

end Hansen_METRICS.Ch16
