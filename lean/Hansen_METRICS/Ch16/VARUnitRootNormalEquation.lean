import Hansen_METRICS.Ch16.VARStationaryDifferences
import Hansen_METRICS.Ch16.OuterContinuousReadout
import StatLean.AsymptoticStatistics.ForMathlib.WeakConvergence.OuterSlutsky

/-! Sample normal equations at the different rates of the two VAR blocks. -/

noncomputable section

open AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open Filter MeasureTheory Set
open scoped Matrix ENNReal Topology

namespace Hansen_METRICS.Ch16

/-- The scale-free matrix normal equation for a multivariate least squares fit. -/
theorem matrix_rescaled_normal_equation {I J R : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [Fintype R] (X : Matrix R I ℝ) (S : Matrix I I ℝ)
    (B : Matrix I J ℝ) (E : Matrix R J ℝ)
    (hS : IsUnit S.det) (hQ : IsUnit ((X*S)ᵀ * (X*S)).det) :
    S⁻¹ * ((Xᵀ * X)⁻¹ * Xᵀ * (X * B + E) - B) =
      ((X*S)ᵀ * (X*S))⁻¹ * ((X*S)ᵀ * E) := by
  let G := Xᵀ * X
  let Q := (X*S)ᵀ * (X*S)
  have hSt : IsUnit Sᵀ.det := by simpa only [Matrix.det_transpose] using hS
  have hForm : Q = Sᵀ * G * S := by
    dsimp only [Q, G]
    rw [Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  have hGform : G = Sᵀ⁻¹ * Q * S⁻¹ := by
    rw [hForm, ← mul_assoc Sᵀ⁻¹, ← mul_assoc Sᵀ⁻¹, Matrix.nonsing_inv_mul _ hSt, one_mul,
      Matrix.mul_nonsing_inv_cancel_right _ _ hS]
  have hG : IsUnit G.det := by
    rw [hGform, Matrix.det_mul, Matrix.det_mul]
    exact ((Matrix.isUnit_nonsing_inv_det _ hSt).mul hQ).mul (Matrix.isUnit_nonsing_inv_det _ hS)
  have hfit : (Xᵀ * X)⁻¹ * Xᵀ * (X * B + E) - B = G⁻¹ * Xᵀ * E := by
    rw [Matrix.mul_add, ← Matrix.mul_assoc _ X B, Matrix.mul_assoc G⁻¹ Xᵀ X]
    change (G⁻¹ * G) * B + (G⁻¹ * Xᵀ) * E - B = _
    rw [Matrix.nonsing_inv_mul _ hG, Matrix.one_mul, add_comm B, add_sub_cancel_right]
  rw [hfit]
  change S⁻¹ * (G⁻¹ * Xᵀ * E) = Q⁻¹ * ((X*S)ᵀ * E)
  have hM : Q * (S⁻¹ * (G⁻¹ * Xᵀ * E)) = (X*S)ᵀ * E := by
    rw [← Matrix.mul_assoc Q, hForm, Matrix.mul_nonsing_inv_cancel_right _ _ hS]
    calc
      _ = (Sᵀ * (G * G⁻¹)) * Xᵀ * E := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [Matrix.mul_nonsing_inv _ hG, Matrix.mul_one, Matrix.transpose_mul]
  rw [← hM, Matrix.nonsing_inv_mul_cancel_left _ _ hQ]

/-- The vector unit-root regression design in the same column order as the fit. -/
def vectorUnitRootDesign {m : ℕ} (n p : ℕ) (Y : ℤ → EuclideanSpace ℝ (Fin m)) :
    Matrix (Fin n) (Fin (p+1) × Fin m) ℝ :=
  fun i j =>
    let t : ℤ := (i.val : ℤ) + p + 1
    if j.1.val = 0 then (Y (t-1)).ofLp j.2
    else (Y (t-j.1.val) - Y (t-j.1.val-1)).ofLp j.2

/-- At the vector unit root, the level block is zero and the remaining
columns encode the population autoregression of differences. -/
def vectorUnitRootCoefficient {m p : ℕ} (D : Fin p → Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin (p+1) × Fin m) (Fin m) ℝ :=
  fun j a => Fin.cases 0 (fun i => D i a j.2) j.1

/-- The fitted VAR error in any nonsingular column scale is the solution
of the corresponding innovation-score normal equation. -/
theorem vectorUnitRoot_rescaled_error {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m p : ℕ} {Y e : VectorSeries Ω m}
    {D : Fin p → Matrix (Fin m) (Fin m) ℝ} (hAR : stableVectorDifferenceAR P Y e D)
    (S : ℕ → Matrix (Fin (p+1) × Fin m) (Fin (p+1) × Fin m) ℝ) :
    ∀ᵐ ω ∂P, ∀ n : ℕ,
      let A := vectorUnitRootDesign n p (fun t => Y t ω) * S n
      IsUnit (S n).det → IsUnit (Aᵀ * A).det →
      (S n)⁻¹ * (vectorUnitRootFit n p (fun t => Y t ω) - vectorUnitRootCoefficient D) =
        (Aᵀ * A)⁻¹ * (Aᵀ * (show Matrix (Fin n) (Fin m) ℝ from
          fun i j => (e ((i.val : ℤ)+p+1) ω).ofLp j)) := by
  filter_upwards [ae_all_iff.mpr hAR.2] with ω hω
  intro n A hS hQ
  let X := vectorUnitRootDesign n p (fun t => Y t ω)
  let B := vectorUnitRootCoefficient D
  let E : Matrix (Fin n) (Fin m) ℝ := fun i j => (e ((i.val : ℤ)+p+1) ω).ofLp j
  let Δ : Matrix (Fin n) (Fin m) ℝ := fun i j =>
    (Y ((i.val : ℤ)+p+1) ω - Y ((i.val : ℤ)+p) ω).ofLp j
  have hΔ : Δ = X * B + E := by
    ext i j
    let t : ℤ := (i.val : ℤ)+p+1
    have ht : t-1 = (i.val : ℤ)+p := by dsimp [t]; omega
    have hR := congrArg (fun x : EuclideanSpace ℝ (Fin m) => x.ofLp j) (hω t)
    change Δ i j = (X * B) i j + E i j
    have hL := map_sum (EuclideanSpace.proj (𝕜 := ℝ) j)
      (fun l : Fin p => WithLp.toLp 2 (D l *ᵥ
        (Y (t-l.val-1) ω - Y (t-l.val-2) ω).ofLp)) Finset.univ
    change (∑ l : Fin p, WithLp.toLp 2 (D l *ᵥ
      (Y (t-l.val-1) ω - Y (t-l.val-2) ω).ofLp)).ofLp j = _ at hL
    simp only [WithLp.ofLp_add, Pi.add_apply, hL] at hR
    change (Y t ω - Y ((i.val : ℤ)+p) ω).ofLp j = _
    rw [← ht, hR, add_comm]
    congr 1
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_succ]
    simp only [B, vectorUnitRootCoefficient, Fin.cases_zero, Fin.cases_succ, mul_zero,
      Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    change (D l *ᵥ (Y (t-l.val-1) ω - Y (t-l.val-2) ω).ofLp) j = _
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    simp only [X, vectorUnitRootDesign, Fin.val_succ, Nat.succ_ne_zero, ite_false, Nat.cast_succ]
    rw [show t - ((l.val : ℤ)+1) = t-l.val-1 by omega,
      show t-l.val-1-1 = t-l.val-2 by omega, mul_comm]
  change (S n)⁻¹ * ((Xᵀ * X)⁻¹ * Xᵀ * Δ - B) = _
  rw [hΔ]
  exact matrix_rescaled_normal_equation X (S n) B E hS hQ

/-- The vector VAR Gram matrix and its matrices of equation scores. -/
abbrev VectorVARNormalInput (m p : ℕ) :=
  ((Fin (p+1) × Fin m) → (Fin (p+1) × Fin m) → ℝ) ×
    ((Fin (p+1) × Fin m) → Fin m → ℝ)

private def vectorVARScale (m p n : ℕ) :
    Matrix (Fin (p+1) × Fin m) (Fin (p+1) × Fin m) ℝ :=
  Matrix.diagonal (fun j => if j.1.val = 0 then (n : ℝ)⁻¹ else (Real.sqrt n)⁻¹)

/-- The normal inputs at rates n and square root n for the level and lag
columns respectively. -/
def vectorVARNormalInputs {Ω : Type*} {m : ℕ} (p n : ℕ) (Y e : VectorSeries Ω m) (ω : Ω) :
    VectorVARNormalInput m p :=
  let X := vectorUnitRootDesign n p (fun t => Y t ω)
  let A := X * vectorVARScale m p n
  let E : Matrix (Fin n) (Fin m) ℝ := fun i j => (e ((i.val : ℤ)+p+1) ω).ofLp j
  (Aᵀ*A, Aᵀ*E)

private def vectorVARExtract {m p : ℕ} (B : Matrix (Fin (p+1) × Fin m) (Fin m) ℝ) :
    (Fin m → Fin m → ℝ) × EuclideanSpace ℝ (Fin m × (Fin p × Fin m)) :=
  (fun i j => B (0,j) i, WithLp.toLp 2 (fun ij => B (ij.2.1.succ,ij.2.2) ij.1))

private theorem vectorVARExtract_continuous {m p : ℕ} :
    Continuous (vectorVARExtract (m := m) (p := p)) := by
  exact (continuous_pi fun i => continuous_pi fun j =>
    (continuous_apply i).comp (continuous_apply (0,j))).prodMk
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun ij =>
      (continuous_apply ij.1).comp (continuous_apply (ij.2.1.succ,ij.2.2))))

def vectorVARInputGram {m p : ℕ} (z : VectorVARNormalInput m p) :
    Matrix (Fin (p+1) × Fin m) (Fin (p+1) × Fin m) ℝ := z.1

/-- Solve the vector VAR mixed-rate normal equations and extract the
level and short-run coefficient limits. -/
def vectorVARReadNormalInputs {m p : ℕ} (z : VectorVARNormalInput m p) :
    (Fin m → Fin m → ℝ) × EuclideanSpace ℝ (Fin m × (Fin p × Fin m)) :=
  vectorVARExtract ((vectorVARInputGram z)⁻¹ * (show Matrix _ _ ℝ from z.2))

private theorem vectorVARReadNormalInputs_continuousAt {m p : ℕ}
    {z : VectorVARNormalInput m p} (h : (vectorVARInputGram z).det ≠ 0) :
    ContinuousAt vectorVARReadNormalInputs z := by
  have hi := (continuousAt_matrix_inv (vectorVARInputGram z) (by
    rw [show Ring.inverse = (Inv.inv : ℝ → ℝ) from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ h)).comp continuous_fst.continuousAt
  have hm : Continuous (fun z : VectorVARNormalInput m p => vectorVARInputGram z * (show Matrix _ _ ℝ from z.2)) :=
      continuous_fst.matrix_mul continuous_snd
  exact vectorVARExtract_continuous.continuousAt.comp
    (hm.continuousAt.comp (hi.prodMk continuous_snd.continuousAt))

set_option maxHeartbeats 600000 in
/-- ECON Theorem 16.16. The normalized VAR coefficient readout is measurable. -/
theorem vectorVARReadNormalInputs_measurable {m p : ℕ} :
    Measurable (vectorVARReadNormalInputs (m := m) (p := p)) := by
  have hI : Measurable (fun z : VectorVARNormalInput m p => (vectorVARInputGram z)⁻¹) :=
    by
      have hG : Continuous (vectorVARInputGram (m := m) (p := p)) := continuous_fst
      refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
      simp only [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv, smul_eq_mul]
      exact hG.matrix_det.measurable.inv.mul
        ((continuous_apply j).comp ((continuous_apply i).comp hG.matrix_adjugate)).measurable
  apply vectorVARExtract_continuous.measurable.comp
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  exact Finset.measurable_sum _ fun k _ =>
    ((measurable_pi_apply k).comp ((measurable_pi_apply i).comp hI)).mul
      ((measurable_pi_apply j).comp ((measurable_pi_apply k).comp measurable_snd))

private theorem vectorVARReadNormalInputs_exact {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m p : ℕ} {Y e : VectorSeries Ω m}
    {D : Fin p → Matrix (Fin m) (Fin m) ℝ} (hAR : stableVectorDifferenceAR P Y e D) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, 0 < n → (vectorVARInputGram (vectorVARNormalInputs p n Y e ω)).det ≠ 0 →
      vectorVARReadNormalInputs (vectorVARNormalInputs p n Y e ω) =
        let b := vectorUnitRootFit n p (fun t => Y t ω)
        ((n : ℝ) • (fun i j => b (0,j) i : Fin m → Fin m → ℝ),
        WithLp.toLp 2 (fun ij : Fin m × (Fin p × Fin m) =>
          Real.sqrt n * (b (ij.2.1.succ,ij.2.2) ij.1 - D ij.2.1 ij.1 ij.2.2))) := by
  filter_upwards [vectorUnitRoot_rescaled_error hAR (vectorVARScale m p)] with ω hω
  intro n hn hG
  let t : Fin (p+1) × Fin m → ℝ :=
    fun j => if j.1.val = 0 then (n : ℝ)⁻¹ else (Real.sqrt n)⁻¹
  have ht (j : Fin (p+1) × Fin m) : t j ≠ 0 := by
    dsimp [t]
    split_ifs
    · exact inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
    · exact inv_ne_zero (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hn))
  have hS : IsUnit (vectorVARScale m p n).det := by
    rw [isUnit_iff_ne_zero]
    change (Matrix.diagonal t).det ≠ 0
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => ht j)
  have hEq := hω n hS (isUnit_iff_ne_zero.mpr hG)
  let b := vectorUnitRootFit n p (fun t => Y t ω)
  change vectorVARExtract ((vectorVARInputGram (vectorVARNormalInputs p n Y e ω))⁻¹ *
      (show Matrix _ _ ℝ from (vectorVARNormalInputs p n Y e ω).2)) = _
  change (Matrix.diagonal t)⁻¹ * (b - vectorUnitRootCoefficient D) =
      (vectorVARInputGram (vectorVARNormalInputs p n Y e ω))⁻¹ * (show Matrix _ _ ℝ from (vectorVARNormalInputs p n Y e ω).2) at hEq
  rw [← hEq, Matrix.inv_diagonal]
  have hi (j : Fin (p+1) × Fin m) : Ring.inverse t j = (t j)⁻¹ := by
    have h := congrFun (Ring.inverse_mul_cancel t (Pi.isUnit_iff.mpr (fun j =>
      isUnit_iff_ne_zero.mpr (ht j)))) j
    change Ring.inverse t j * t j = 1 at h
    exact mul_right_cancel₀ (ht j) (h.trans (inv_mul_cancel₀ (ht j)).symm)
  apply Prod.ext
  · ext i j
    change (Matrix.diagonal (Ring.inverse t) * (b - vectorUnitRootCoefficient D)) (0,j) i =
      (n : ℝ) * b (0,j) i
    rw [Matrix.diagonal_mul, hi]
    simp [t, vectorUnitRootCoefficient, b]
  · apply PiLp.ext
    intro ij
    change (Matrix.diagonal (Ring.inverse t) * (b - vectorUnitRootCoefficient D))
      (ij.2.1.succ,ij.2.2) ij.1 = _
    rw [Matrix.diagonal_mul, hi]
    simp [t, vectorUnitRootCoefficient, b]

set_option maxHeartbeats 1000000 in
/-- Joint weak convergence of the mixed-rate normal inputs transfers to
the fitted vector VAR on an almost surely nonsingular limiting Gram law. -/
theorem vectorVAR_limit_from_normalInputs {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m p : ℕ} {Y e : VectorSeries Ω m}
    {D : Fin p → Matrix (Fin m) (Fin m) ℝ} (hAR : stableVectorDifferenceAR P Y e D)
    {ν : Measure (VectorVARNormalInput m p)} [IsProbabilityMeasure ν]
    (h : WeakConvergesOuter (fun _ => P) (fun n => vectorVARNormalInputs p n Y e) ν)
    (hm : ∀ n, Measurable (vectorVARNormalInputs p n Y e))
    (hν : ∀ᵐ z ∂ν, (vectorVARInputGram z).det ≠ 0) :
    WeakConvergesOuter (fun _ => P) (fun n ω =>
      let b := vectorUnitRootFit n p (fun t => Y t ω)
      ((n : ℝ) • (fun i j => b (0,j) i : Fin m → Fin m → ℝ),
      WithLp.toLp 2 (fun ij : Fin m × (Fin p × Fin m) =>
        Real.sqrt n * (b (ij.2.1.succ,ij.2.2) ij.1 - D ij.2.1 ij.1 ij.2.2))))
      (ν.map vectorVARReadNormalInputs) := by
  let _ : IsProbabilityMeasure (ν.map vectorVARReadNormalInputs) :=
    (Measure.isProbabilityMeasure_map_iff vectorVARReadNormalInputs_measurable.aemeasurable).mpr
      inferInstance
  have hr := outer_weakConverges_ae_continuous_readout h vectorVARReadNormalInputs_measurable
    (fun n => vectorVARReadNormalInputs_measurable.comp (hm n))
    (hν.mono fun _ hz => vectorVARReadNormalInputs_continuousAt hz)
  let V : Set (VectorVARNormalInput m p) := {z | (vectorVARInputGram z).det = 0}
  have hV : IsClosed V := isClosed_eq (show Continuous (fun z : VectorVARNormalInput m p =>
    (vectorVARInputGram z).det) from continuous_fst.matrix_det) continuous_const
  have hV₀ : ν V = 0 := by simpa only [V, not_not] using ae_iff.mp hν
  have hL := limsup_outerMeasureStar_preimage_isClosed_le h hV
  rw [hV₀] at hL
  apply hr.slutsky_of_tendstoInOuterProbability_dist
  intro ε hε
  apply Metric.tendsto_nhds.mpr
  intro η hη
  have ht : ∀ᶠ n : ℕ in atTop, P.outerMeasureStar (vectorVARNormalInputs p n Y e ⁻¹' V) <
      ENNReal.ofReal η :=
    eventually_lt_of_limsup_lt (hL.trans_lt (ENNReal.ofReal_pos.2 hη))
  filter_upwards [ht, eventually_gt_atTop (0 : ℕ)] with n ht hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  apply ENNReal.toReal_lt_of_lt_ofReal
  refine (measure_mono_ae ?_).trans_lt ((measure_le_outerMeasureStar P _).trans_lt ht)
  filter_upwards [vectorVARReadNormalInputs_exact hAR] with ω hw hbad
  by_contra hgood
  have hEq := hw n hn hgood
  change ε ≤ dist (vectorVARReadNormalInputs (vectorVARNormalInputs p n Y e ω)) _ at hbad
  rw [hEq, dist_self] at hbad
  exact hε.not_ge hbad

end Hansen_METRICS.Ch16
