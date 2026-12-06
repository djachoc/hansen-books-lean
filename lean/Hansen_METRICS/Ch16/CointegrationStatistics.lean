import Hansen_METRICS.Ch16.DickeyFuller
import Hansen_METRICS.Ch16.ForwardSums

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Matrix

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.19. Select designated coordinates of a bounded vector path. -/
def selectPathCoordinates {m k : ℕ} (f : Fin k → Fin m) (p : UnitPath m) : UnitPath k :=
  ⟨fun t => p (t.1,f t.2), memℓp_infty ⟨‖p‖, fun _ ⟨t,ht⟩ =>
    ht ▸ lp.norm_apply_le_norm ENNReal.top_ne_zero p (t.1,f t.2)⟩⟩

/-- ECON Theorem 16.19. Path cross products formed by integrating the
pointwise product of each pair of coordinates. -/
def unitPathCrossMoment {a b : ℕ} (X : UnitPath a) (Y : UnitPath b) :
    Matrix (Fin a) (Fin b) ℝ :=
  fun i j => ∫ t in (0 : ℝ)..1, unitPathCoordinate X i t * unitPathCoordinate Y j t

/-- ECON Theorem 16.19. The sample cointegrating regression includes an
intercept and, when requested, a deterministic trend. -/
def cointegratingDesign {m : ℕ} (trend : Bool) (Y : ℤ → EuclideanSpace ℝ (Fin (m+1)))
    (t : ℤ) : Fin (if trend then 2 else 1) ⊕ Fin m → ℝ :=
  Sum.elim (fun j => if j.val = 0 then 1 else (t : ℝ)) (fun j => (Y t).ofLp j.succ)

/-- ECON Theorem 16.19. Sample coefficients of the cointegrating regression. -/
def cointegratingCoefficient {m : ℕ} (n : ℕ) (trend : Bool)
    (Y : ℤ → EuclideanSpace ℝ (Fin (m+1))) : Fin (if trend then 2 else 1) ⊕ Fin m → ℝ :=
  let A : Matrix (Fin n) (Fin (if trend then 2 else 1) ⊕ Fin m) ℝ :=
    fun i => cointegratingDesign trend Y ((i.val : ℤ)+1)
  (Aᵀ*A)⁻¹ *ᵥ (Aᵀ *ᵥ (fun i => (Y ((i.val : ℤ)+1)).ofLp 0))

/-- ECON Theorem 16.20. Sample residuals entering the Engle-Granger ADF regression. -/
def cointegratingResidual {m : ℕ} (n : ℕ) (trend : Bool)
    (Y : ℤ → EuclideanSpace ℝ (Fin (m+1))) (t : ℤ) : ℝ :=
  (Y t).ofLp 0 - (cointegratingDesign trend Y t) ⬝ᵥ (cointegratingCoefficient n trend Y)

/-- ECON Theorem 16.20. The standard Brownian residual is the first
coordinate after removing its projection on the remaining coordinates. -/
def brownianCointegratingResidual {m : ℕ} (trend : Bool) (p : UnitPath (m+1)) :
    (Fin m → ℝ) × UnitPath 1 := by
  let d := if trend then detrendedBrownianPath p else demeanedBrownianPath p
  let x := selectPathCoordinates Fin.succ d
  let y := selectPathCoordinates (fun _ : Fin 1 => 0) d
  let b := (unitPathCrossMoment x x)⁻¹ *ᵥ (fun j => unitPathCrossMoment x y j 0)
  refine ⟨b, ⟨fun t => y t - ∑ j, b j * x (t.1,j), memℓp_infty ?_⟩⟩
  refine ⟨‖y‖ + ∑ j : Fin m, |b j| *‖x‖, ?_⟩
  rintro _ ⟨t,rfl⟩
  have hy := lp.norm_apply_le_norm ENNReal.top_ne_zero y t
  have hx (j : Fin m) := lp.norm_apply_le_norm ENNReal.top_ne_zero x (t.1,j)
  change |y t - ∑ j, b j * x (t.1,j)| ≤ _
  apply (abs_sub _ _).trans
  apply add_le_add hy
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hx j) (abs_nonneg _)

/-- ECON Theorem 16.20. The Phillips-Ouliaris Brownian ratio. The forward
integral is expressed by terminal squares minus its quadratic variation. -/
def engleGrangerBrownianLimit {m : ℕ} (trend : Bool) (p : UnitPath (m+1)) : ℝ :=
  let (z, v) := brownianCointegratingResidual trend p
  let Q := 1 + ∑ j, (z j)^2
  (((unitPathCoordinate v 0 1)^2 - (unitPathCoordinate v 0 0)^2 - Q)/2) /
    (Real.sqrt (scalarPathSquareIntegral v) * Real.sqrt Q)

/-- ECON Result (16.15 spurious regression asymptotics). The sample
correlation, slope, and t-ratio divided by the square root of sample size. -/
def spuriousSampleStatistics (n : ℕ) (Y : ℤ → EuclideanSpace ℝ (Fin 2)) : ℝ × ℝ × ℝ :=
  let x (j : Fin n) := (demeanedLevels (fun t => Y t) n (j.val+1)).ofLp 1
  let y (j : Fin n) := (demeanedLevels (fun t => Y t) n (j.val+1)).ofLp 0
  let W := ∑ j, x j*y j
  let X := ∑ j, (x j)^2
  let V := ∑ j, (y j)^2
  let rho := W / (Real.sqrt X * Real.sqrt V)
  (rho,W/X,rho/Real.sqrt (1-rho^2))

/-- ECON Result (16.15 spurious regression asymptotics). Continuous-time
correlation, slope, and scaled t-ratio for the demeaned Brownian coordinates. -/
def spuriousBrownianStatistics (p : UnitPath 2) : ℝ × ℝ × ℝ :=
  let x := demeanedBrownianPath p
  let C := unitPathCrossMoment x x
  let rho := C 0 1 / (Real.sqrt (C 0 0) * Real.sqrt (C 1 1))
  (rho,C 0 1 / C 1 1,rho/Real.sqrt (1-rho^2))

end Hansen_METRICS.Ch16
