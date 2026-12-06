import Hansen_METRICS.Ch16.CointegrationStatistics
import Hansen_METRICS.Ch16.MixingFunctionalLimit
import Hansen_METRICS.Ch03.LeastSquaresAlgebra

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory
open AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped Matrix Topology

namespace Hansen_METRICS.Ch16

private theorem engleGranger_normal_eq {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (A : Matrix n k ℝ) (hA : IsUnit (Aᵀ * A).det) (y : n → ℝ) :
    (Aᵀ * A) *ᵥ Ch03.olsCoef A y = Aᵀ *ᵥ y := by
  rw [Ch03.olsCoef, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA, Matrix.one_mulVec]

/-- ECON Theorem 16.20. Least-squares coefficients transform equivariantly under a
nonsingular recoding of the columns and addition of a fitted vector to the outcome. -/
theorem engleGranger_ols_recode {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (A : Matrix n k ℝ) (hA : IsUnit (Aᵀ * A).det)
    (K : Matrix k k ℝ) (hK : IsUnit K.det) (y : n → ℝ) (c : k → ℝ) :
    K *ᵥ Ch03.olsCoef (A * K) (y + A *ᵥ c) = Ch03.olsCoef A y + c := by
  have hKt : IsUnit Kᵀ.det := by simpa only [Matrix.det_transpose] using hK
  have hG : IsUnit ((A * K)ᵀ * (A * K)).det := by
    rw [Matrix.transpose_mul, show Kᵀ * Aᵀ * (A * K) = (Kᵀ * (Aᵀ * A)) * K by
      simp only [Matrix.mul_assoc], Matrix.det_mul, Matrix.det_mul]
    exact (hKt.mul hA).mul hK
  apply (Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hA))
  apply (Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hKt))
  have hy : Aᵀ *ᵥ (A *ᵥ Ch03.olsCoef A y) = Aᵀ *ᵥ y := by
    rw [Matrix.mulVec_mulVec, engleGranger_normal_eq _ hA]
  have hn := engleGranger_normal_eq (A * K) hG (y + A *ᵥ c)
  calc
    _ = (A * K)ᵀ *ᵥ (y + A *ᵥ c) := by
      rw [← hn, Matrix.transpose_mul]
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = _ := by
      simp only [Matrix.transpose_mul, ← Matrix.mulVec_mulVec, Matrix.mulVec_add, hy]

/-- ECON Theorem 16.20. After subtracting the deterministic drift, the original
sample levels have the Brownian path limit with the long-run covariance. -/
theorem engleGranger_drift_free_path_FCLT {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} (Y u : VectorSeries Ω m) (drift : EuclideanSpace ℝ (Fin m))
    {r : ℝ} (hM : StationaryMixingIncrements P u r) (hY : ∀ t, Measurable (Y t))
    (hInc : ∀ t, ∀ᵐ ω ∂P, Y t ω - Y (t-1) ω = drift + u t ω) :
    ∃ ν : Measure (UnitPath m), IsVectorBrownianPathLaw (seriesLongRunCovariance P u) ν ∧
      WeakConvergesOuter (fun _ => P)
        (normalizedLevelPath (fun t ω => Y t ω - (t : ℝ) • drift)) ν := by
  apply theorem_16_4 _ u hM (fun t => (hY t).sub measurable_const)
  intro t
  filter_upwards [hInc t] with ω hω
  change Y t ω - (t : ℝ) • drift - (Y (t - 1) ω - ((t - 1 : ℤ) : ℝ) • drift) = u t ω
  rw [Int.cast_sub, Int.cast_one, sub_smul, one_smul]
  calc
    _ = Y t ω - Y (t - 1) ω - drift := by abel
    _ = u t ω := by rw [hω]; abel

/-- ECON Theorem 16.20. The fitted cointegrating residual at every date is
invariant under a nonsingular column recoding and an outcome shift along the
fitted columns. This includes the presample lags of the residual ADF regression. -/
theorem engleGranger_residual_recode {n m : ℕ} (trend : Bool)
    (Z Y : ℤ → EuclideanSpace ℝ (Fin (m+1)))
    (K : Matrix (Fin (if trend then 2 else 1) ⊕ Fin m) (Fin (if trend then 2 else 1) ⊕ Fin m) ℝ)
    (c : Fin (if trend then 2 else 1) ⊕ Fin m → ℝ) (hK : IsUnit K.det)
    (hDesign : ∀ t, cointegratingDesign trend Y t = cointegratingDesign trend Z t ᵥ* K)
    (hOutcome : ∀ t, (Y t).ofLp 0 = (Z t).ofLp 0 + cointegratingDesign trend Z t ⬝ᵥ c)
    (hA : let A : Matrix (Fin n) (Fin (if trend then 2 else 1) ⊕ Fin m) ℝ :=
      fun i => cointegratingDesign trend Z ((i.val : ℤ)+1)
      IsUnit (Aᵀ * A).det) :
    cointegratingResidual n trend Y = cointegratingResidual n trend Z := by
  let A : Matrix (Fin n) (Fin (if trend then 2 else 1) ⊕ Fin m) ℝ :=
    fun i => cointegratingDesign trend Z ((i.val : ℤ)+1)
  let y : Fin n → ℝ := fun i => (Z ((i.val : ℤ)+1)).ofLp 0
  have hAY : (fun i : Fin n => cointegratingDesign trend Y ((i.val : ℤ)+1)) = A * K := by
    funext i j
    exact congrFun (hDesign _) j
  have hyY : (fun i : Fin n => (Y ((i.val : ℤ)+1)).ofLp 0) = y + A *ᵥ c :=
    funext fun i => hOutcome _
  have hβ :
      K *ᵥ cointegratingCoefficient n trend Y = cointegratingCoefficient n trend Z + c := by
    unfold cointegratingCoefficient
    rw [hAY, hyY]
    exact engleGranger_ols_recode A hA K hK y c
  funext t
  rw [cointegratingResidual, cointegratingResidual, hOutcome, hDesign,
    ← Matrix.dotProduct_mulVec, hβ, dotProduct_add]
  ring

/-- ECON Theorem 16.20. Fitting an intercept or a trend removes every additive
component in the corresponding deterministic span, including drift in the trend case. -/
theorem engleGranger_residual_add_deterministic {n m : ℕ} (trend : Bool)
    (Z : ℤ → EuclideanSpace ℝ (Fin (m+1)))
    (C : Fin (if trend then 2 else 1) → Fin (m+1) → ℝ)
    (hA : let A : Matrix (Fin n) (Fin (if trend then 2 else 1) ⊕ Fin m) ℝ :=
      fun i => cointegratingDesign trend Z ((i.val : ℤ)+1)
      IsUnit (Aᵀ * A).det) :
    let Y : ℤ → EuclideanSpace ℝ (Fin (m+1)) := fun t =>
      Z t + WithLp.toLp 2 (fun j => ∑ a : Fin (if trend then 2 else 1), (if a.val = 0 then 1 else (t : ℝ)) * C a j)
    cointegratingResidual n trend Y = cointegratingResidual n trend Z := by
  intro Y
  let B : Matrix (Fin (if trend then 2 else 1)) (Fin m) ℝ := fun a j => C a j.succ
  let K : Matrix (Fin (if trend then 2 else 1) ⊕ Fin m) (Fin (if trend then 2 else 1) ⊕ Fin m) ℝ :=
    Matrix.fromBlocks 1 B 0 1
  let c : Fin (if trend then 2 else 1) ⊕ Fin m → ℝ := Sum.elim (fun a => C a 0) 0
  have hK : IsUnit K.det := by
    simp [K]
  apply engleGranger_residual_recode trend Z Y K c hK ?_ ?_ hA
  · intro t
    rw [show K = Matrix.fromBlocks 1 B 0 1 from rfl, Matrix.vecMul_fromBlocks]
    funext j
    cases j with
    | inl a => simp [cointegratingDesign]
    | inr j =>
      simp only [cointegratingDesign, Sum.elim_inr, Function.comp_apply,
        Matrix.vecMul_one, Pi.add_apply, Y, WithLp.ofLp_add]
      rw [add_comm]
      rfl
  · intro t
    simp [Y, c, cointegratingDesign, dotProduct, Fintype.sum_sum_type]

end Hansen_METRICS.Ch16
