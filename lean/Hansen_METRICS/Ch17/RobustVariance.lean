import Hansen_METRICS.Ch17.Within
import Hansen_METRICS.Ch04.FiniteSampleAndGaussMarkov
import Mathlib.Tactic

noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Hansen_METRICS.Ch17

/-- ECON Result (17.22 fixed-T bias of White heteroskedasticity-robust variance estimator).
The residual for an observed period is the idiosyncratic error less its unit mean. -/
def panelResidual {Ω : Type*} {T : ℕ} (e : Fin T → Ω → ℝ) (t : Fin T) (ω : Ω) : ℝ :=
  e t ω - (∑ s, e s ω) / (T : ℝ)

private theorem panelResidual_memLp {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {T : ℕ} {e : Fin T → Ω → ℝ} (hE : ∀ t, MemLp (e t) 2 Q) (t : Fin T) :
    MemLp (panelResidual e t) 2 Q := by
  have hSum : MemLp (fun ω => ∑ s, e s ω) 2 Q := memLp_finsetSum Finset.univ (fun s _ => hE s)
  unfold panelResidual
  simp_rw [div_eq_inv_mul]
  exact (hE t).sub (hSum.const_mul _)

private theorem panelResidual_secondMoment {Ω : Type*} [MeasurableSpace Ω]
    {Q : Measure Ω} [IsProbabilityMeasure Q] {T : ℕ} (hT : 0 < T)
    (e : Fin T → Ω → ℝ) (v : Fin T → ℝ)
    (hE : ∀ t, MemLp (e t) 2 Q)
    (hv : ∀ s t, (∫ ω, e s ω * e t ω ∂Q) = if s = t then v t else 0)
    (t : Fin T) :
    (∫ ω, panelResidual e t ω ^ 2 ∂Q) =
      (((T : ℝ) - 2) / T) * v t + ((∑ s, v s) / T) / T := by
  let E := fun ω => ∑ s, e s ω
  have hL : MemLp E 2 Q := memLp_finsetSum Finset.univ fun s _ => hE s
  have cross (s : Fin T) : (∫ ω, e s ω * E ω ∂Q) = v s := by
    change (∫ ω, e s ω * ∑ t, e t ω ∂Q) = _
    simp_rw [Finset.mul_sum]
    have hsum := integral_finsetSum (Finset.univ : Finset (Fin T))
      (fun t _ => (hE s).integrable_mul (hE t))
    simp only [Pi.mul_apply] at hsum
    rw [hsum]
    simp only [hv]
    rw [Finset.sum_eq_single s]
    · simp
    · intro t _ ht
      simp [Ne.symm ht]
    · exact fun h => (h (Finset.mem_univ _)).elim
  have hEE : (∫ ω, E ω * E ω ∂Q) = ∑ s, v s := by
    conv_lhs => enter [2, ω]; change (∑ s, e s ω) * E ω; rw [Finset.sum_mul]
    have hsum := integral_finsetSum (Finset.univ : Finset (Fin T))
      (fun s _ => (hE s).integrable_mul hL)
    simp only [Pi.mul_apply] at hsum
    rw [hsum]
    exact Finset.sum_congr rfl fun s _ => cross s
  have hT' : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  have hEt : Integrable (fun ω => e t ω * E ω) Q := (hE t).integrable_mul hL
  have hEEi : Integrable (fun ω => E ω * E ω) Q := hL.integrable_mul hL
  have hlin : (∫ ω, panelResidual e t ω ^ 2 ∂Q) =
      (∫ ω, e t ω ^ 2 ∂Q) - (2 / (T : ℝ)) * (∫ ω, e t ω * E ω ∂Q) +
        ((T : ℝ) ^ 2)⁻¹ * (∫ ω, E ω * E ω ∂Q) := by
    have hEq (ω : Ω) : panelResidual e t ω ^ 2 =
        (e t ω ^ 2 - (2 / (T : ℝ)) * (e t ω * E ω)) +
          ((T : ℝ) ^ 2)⁻¹ * (E ω * E ω) := by
      dsimp [panelResidual, E]
      field_simp
      ring
    simp_rw [hEq]
    have ha := integral_add ((hE t).integrable_sq.sub (hEt.const_mul (2 / T)))
      (hEEi.const_mul (((T : ℝ) ^ 2)⁻¹))
    have hb := integral_sub (hE t).integrable_sq (hEt.const_mul (2 / T))
    simp only [Pi.sub_apply] at ha
    rw [ha, hb, integral_const_mul, integral_const_mul]
  have htt : (∫ ω, e t ω ^ 2 ∂Q) = v t := by
    simpa [pow_two] using hv t t
  rw [hlin, cross, hEE, htt]
  field_simp

def varianceEstimateUnit {Ω : Type*} {T : ℕ}
    (e : Fin T → Ω → ℝ) (ω : Ω) : ℝ :=
  (∑ t, panelResidual e t ω ^ 2) / ((T : ℝ) - 1)

private theorem varianceEstimateUnit_memLp {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {T : ℕ} {e : Fin T → Ω → ℝ} (hE : ∀ t, MemLp (e t) 2 Q) :
    Integrable (varianceEstimateUnit e) Q := by
  unfold varianceEstimateUnit
  simp_rw [div_eq_inv_mul]
  exact (integrable_finsetSum _ fun t _ => (panelResidual_memLp hE t).integrable_sq).const_mul _

private theorem varianceEstimateUnit_unbiased {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {T : ℕ} (hT : 2 ≤ T)
    (e : Fin T → Ω → ℝ) (v : Fin T → ℝ)
    (hE : ∀ t, MemLp (e t) 2 Q)
    (hv : ∀ s t, (∫ ω, e s ω * e t ω ∂Q) = if s = t then v t else 0) :
    (∫ ω, varianceEstimateUnit e ω ∂Q) = (∑ t, v t) / (T : ℝ) := by
  have ht : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have ht₀ : (T : ℝ) ≠ 0 := by linarith
  have ht₁ : (T : ℝ) - 1 ≠ 0 := by linarith
  simp only [varianceEstimateUnit, div_eq_inv_mul]
  rw [integral_const_mul, integral_finsetSum _ (fun t _ => (panelResidual_memLp hE t).integrable_sq)]
  simp_rw [panelResidual_secondMoment (by omega : 0 < T) e v hE hv]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- ECON Result (17.22 fixed-T bias of White heteroskedasticity-robust variance estimator).
The fixed-effects covariance sandwich constructed from given period weights.
Each unit is internally demeaned before either Gram is formed. -/
def feCovarianceEntry {N k : ℕ} {T : Fin N → ℕ}
    (X : ∀ i, Matrix (Fin (T i)) (Fin k) ℝ) (w : ∀ i, Fin (T i) → ℝ) (a b : Fin k) : ℝ :=
  let Xt := fun i => withinOp (T i) * X i
  let Q := (∑ i, (Xt i)ᵀ * Xt i)⁻¹
  let R := fun i => Xt i * Q
  ∑ i, ∑ t, (R i t a * R i t b) * w i t

private theorem integral_feCovarianceEntry {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {N k : ℕ} {T : Fin N → ℕ} (X : ∀ i, Matrix (Fin (T i)) (Fin k) ℝ)
    (w : Ω → ∀ i, Fin (T i) → ℝ) (hw : ∀ i t, Integrable (fun ω => w ω i t) Q)
    (a b : Fin k) :
    ∫ ω, feCovarianceEntry X (w ω) a b ∂Q =
      feCovarianceEntry X (fun i t => ∫ ω, w ω i t ∂Q) a b := by
  simp only [feCovarianceEntry]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun t _ => (hw i t).const_mul _]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ fun t _ => (hw i t).const_mul _]
  exact Finset.sum_congr rfl fun _ _ => integral_const_mul _ _

/-- ECON Result (17.22 fixed-T bias of White heteroskedasticity-robust variance estimator).
The White covariance estimator with true within residuals has a finite-T
bias depending on the within-unit average of the error variances. -/
theorem result_17_22_fixed_t_bias_white {Ω : Type*} [MeasurableSpace Ω]
    {Q : Measure Ω} [IsProbabilityMeasure Q] {N T k : ℕ} (hT : 2 ≤ T)
    (X : Fin N → Matrix (Fin T) (Fin k) ℝ) (e : Fin N → Fin T → Ω → ℝ)
    (v : Fin N → Fin T → ℝ) (hE : ∀ i t, MemLp (e i t) 2 Q)
    (hv : ∀ i s t, (∫ ω, e i s ω * e i t ω ∂Q) = if s = t then v i t else 0) :
    let vbar := fun i : Fin N => (∑ t, v i t) / (T : ℝ)
    (∀ i t, (∫ ω, panelResidual (e i) t ω ^ 2 ∂Q) =
      (((T : ℝ) - 2) / T) * v i t + vbar i / T) ∧
    ∀ a b, (∫ ω, feCovarianceEntry X (fun i t =>
      ((T : ℝ) / ((T : ℝ) - 1)) * panelResidual (e i) t ω ^ 2) a b ∂Q) =
      (((T : ℝ) - 2) / ((T : ℝ) - 1)) * feCovarianceEntry X v a b +
        ((T : ℝ) - 1)⁻¹ * feCovarianceEntry X (fun i _ => vbar i) a b := by
  intro vbar
  have hm (i : Fin N) (t : Fin T) :=
    panelResidual_secondMoment (by omega : 0 < T) (e i) (v i) (hE i) (hv i) t
  refine ⟨hm, ?_⟩
  intro a b
  rw [integral_feCovarianceEntry X _ (fun i t => ((panelResidual_memLp (hE i) t).integrable_sq).const_mul _)]
  simp_rw [integral_const_mul, hm]
  have ht : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have ht0 : (T : ℝ) ≠ 0 := by linarith
  have ht1 : (T : ℝ) - 1 ≠ 0 := by linarith
  simp only [feCovarianceEntry, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun t _ => ?_
  dsimp only [vbar]
  field_simp

/-- ECON Result (17.22 fixed-T bias of White heteroskedasticity-robust variance estimator).
The White estimator with true within residuals is unbiased in the two cases
named in the text: within-unit homoskedasticity, or two periods. -/
theorem result_17_22_fixed_t_bias_white_unbiased {Ω : Type*} [MeasurableSpace Ω]
    {Q : Measure Ω} [IsProbabilityMeasure Q] {N T k : ℕ} (hT : 2 ≤ T)
    (X : Fin N → Matrix (Fin T) (Fin k) ℝ) (e : Fin N → Fin T → Ω → ℝ)
    (v : Fin N → Fin T → ℝ) (hE : ∀ i t, MemLp (e i t) 2 Q)
    (hv : ∀ i s t, (∫ ω, e i s ω * e i t ω ∂Q) = if s = t then v i t else 0)
    (hcase : (∀ i t, v i t = (∑ s, v i s) / (T : ℝ)) ∨ T = 2) :
    ∀ a b, (∫ ω, feCovarianceEntry X (fun i t =>
      ((T : ℝ) / ((T : ℝ) - 1)) * panelResidual (e i) t ω ^ 2) a b ∂Q) =
      feCovarianceEntry X v a b := by
  intro a b
  rw [(result_17_22_fixed_t_bias_white hT X e v hE hv).2 a b]
  beta_reduce
  have hB : feCovarianceEntry X (fun i (_ : Fin T) => (∑ s, v i s) / (T : ℝ)) a b =
      feCovarianceEntry X v a b := by
    rcases hcase with h | h
    · have hfun : (fun i (_ : Fin T) => (∑ s, v i s) / (T : ℝ)) = v :=
        funext fun i => funext fun t => (h i t).symm
      rw [hfun]
    · subst h
      have key : ∀ (B : Matrix (Fin 2) (Fin k) ℝ) (c : Fin k),
          (withinOp 2 * B) 0 c = -((withinOp 2 * B) 1 c) := by
        intro B c
        simp [withinOp, meanProjection, vecMulVec, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.one_apply]
        ring
      have hOpp : ∀ (Qm : Matrix (Fin k) (Fin k) ℝ) (i : Fin N) (c : Fin k),
          (withinOp 2 * X i * Qm) 0 c = -((withinOp 2 * X i * Qm) 1 c) := by
        intro Qm i c
        rw [Matrix.mul_assoc]
        exact key (X i * Qm) c
      simp only [feCovarianceEntry, Fin.sum_univ_two, hOpp]
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast
      ring
  rw [hB]
  have ht : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have ht1 : (T : ℝ) - 1 ≠ 0 := by linarith
  have hc : ((T : ℝ) - 2) / ((T : ℝ) - 1) + ((T : ℝ) - 1)⁻¹ = 1 := by
    field_simp
    ring
  linear_combination (feCovarianceEntry X v a b) * hc

def adjustedPeriodVariance {Ω : Type*} {T : ℕ}
    (e : Fin T → Ω → ℝ) (t : Fin T) (ω : Ω) : ℝ :=
  ((T : ℝ) * panelResidual e t ω ^ 2 - varianceEstimateUnit e ω) / ((T : ℝ) - 2)

private theorem adjustedPeriodVariance_integrable {Ω : Type*} [MeasurableSpace Ω]
    {Q : Measure Ω} {T : ℕ} {e : Fin T → Ω → ℝ}
    (hE : ∀ t, MemLp (e t) 2 Q) (t : Fin T) :
    Integrable (adjustedPeriodVariance e t) Q := by
  unfold adjustedPeriodVariance
  simp_rw [div_eq_inv_mul]
  exact (((panelResidual_memLp hE t).integrable_sq.const_mul (T : ℝ)).sub
    (varianceEstimateUnit_memLp hE)).const_mul _

private theorem adjustedPeriodVariance_unbiased {Ω : Type*} [MeasurableSpace Ω]
    {Q : Measure Ω} [IsProbabilityMeasure Q] {T : ℕ} (hT : 2 < T)
    (e : Fin T → Ω → ℝ) (v : Fin T → ℝ) (hE : ∀ t, MemLp (e t) 2 Q)
    (hv : ∀ s t, (∫ ω, e s ω * e t ω ∂Q) = if s = t then v t else 0) (t : Fin T) :
    (∫ ω, adjustedPeriodVariance e t ω ∂Q) = v t := by
  simp only [adjustedPeriodVariance, div_eq_inv_mul]
  rw [integral_const_mul, integral_sub ((panelResidual_memLp hE t).integrable_sq.const_mul _)
    (varianceEstimateUnit_memLp hE), integral_const_mul,
    panelResidual_secondMoment (by omega) e v hE hv,
    varianceEstimateUnit_unbiased (by omega) e v hE hv]
  have ht : (2 : ℝ) < T := by exact_mod_cast hT
  have hT0 : (T : ℝ) ≠ 0 := by linarith
  have hT2 : (T : ℝ) - 2 ≠ 0 := by linarith
  field_simp
  ring

/-- ECON Result (17.22 unbiasedness of Stock-Watson variance estimator).
With true within residuals, the corrected balanced-panel sandwich is
conditionally unbiased. The subtraction coefficient on the unit variance
component is the reciprocal of T minus two. -/
theorem result_17_22_unbiasedness_stock_watson_variance {Ω : Type*} [MeasurableSpace Ω]
    {Q : Measure Ω} [IsProbabilityMeasure Q] {N T k : ℕ} (hT : 2 < T)
    (X : Fin N → Matrix (Fin T) (Fin k) ℝ) (e : Fin N → Fin T → Ω → ℝ)
    (v : Fin N → Fin T → ℝ) (hE : ∀ i t, MemLp (e i t) 2 Q)
    (hv : ∀ i s t, (∫ ω, e i s ω * e i t ω ∂Q) = if s = t then v i t else 0) :
    (∀ i, (∫ ω, varianceEstimateUnit (e i) ω ∂Q) = (∑ t, v i t) / T) ∧
    ∀ a b, (∫ ω, feCovarianceEntry X (fun i t => adjustedPeriodVariance (e i) t ω) a b ∂Q) =
      feCovarianceEntry X v a b := by
  refine ⟨fun i => varianceEstimateUnit_unbiased hT.le (e i) (v i) (hE i) (hv i), ?_⟩
  intro a b
  rw [integral_feCovarianceEntry X _ (fun i t => adjustedPeriodVariance_integrable (hE i) t)]
  simp_rw [fun i t => adjustedPeriodVariance_unbiased hT (e i) (v i) (hE i) (hv i) t]

/-- ECON Result (17.22 unbiasedness of Stock-Watson variance estimator).
Equation (17.58) form at true within residuals: with coefficient 1/(T-2) on the
B-hat term the estimator is unbiased, while the printed coefficient 1/(T-1)
leaves the bias B_fe/((T-1)(T-2)). -/
theorem result_17_22_unbiasedness_stock_watson_variance_printed {Ω : Type*}
    [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q] {N T k : ℕ} (hT : 2 < T)
    (X : Fin N → Matrix (Fin T) (Fin k) ℝ) (e : Fin N → Fin T → Ω → ℝ)
    (v : Fin N → Fin T → ℝ) (hE : ∀ i t, MemLp (e i t) 2 Q)
    (hv : ∀ i s t, (∫ ω, e i s ω * e i t ω ∂Q) = if s = t then v i t else 0) (a b : Fin k) :
    (∫ ω, (((T : ℝ) - 1) / ((T : ℝ) - 2) *
        feCovarianceEntry X (fun i t => ((T : ℝ) / ((T : ℝ) - 1)) *
          panelResidual (e i) t ω ^ 2) a b -
      ((T : ℝ) - 2)⁻¹ * feCovarianceEntry X (fun i (_ : Fin T) =>
          (∑ t, panelResidual (e i) t ω ^ 2) / ((T : ℝ) - 1)) a b) ∂Q) =
        feCovarianceEntry X v a b ∧
    (∫ ω, (((T : ℝ) - 1) / ((T : ℝ) - 2) *
        feCovarianceEntry X (fun i t => ((T : ℝ) / ((T : ℝ) - 1)) *
          panelResidual (e i) t ω ^ 2) a b -
      ((T : ℝ) - 1)⁻¹ * feCovarianceEntry X (fun i (_ : Fin T) =>
          (∑ t, panelResidual (e i) t ω ^ 2) / ((T : ℝ) - 1)) a b) ∂Q) =
        feCovarianceEntry X v a b + (((T : ℝ) - 1) * ((T : ℝ) - 2))⁻¹ *
          feCovarianceEntry X (fun i (_ : Fin T) => (∑ s, v i s) / (T : ℝ)) a b := by
  have ht : (2 : ℝ) < T := by exact_mod_cast hT
  have ht1 : (T : ℝ) - 1 ≠ 0 := by linarith
  have ht2 : (T : ℝ) - 2 ≠ 0 := by linarith
  have ht0 : (T : ℝ) ≠ 0 := by linarith
  have hW := result_17_22_fixed_t_bias_white hT.le X e v hE hv
  have hm := hW.1
  beta_reduce at hm
  have hV := hW.2 a b
  beta_reduce at hV
  have hres : ∀ i t, Integrable (fun ω => panelResidual (e i) t ω ^ 2) Q := by
    intro i t
    have hSum : MemLp (fun ω => ∑ s, e i s ω) 2 Q :=
      memLp_finsetSum Finset.univ fun s _ => hE i s
    have hEq : panelResidual (e i) t = fun ω => e i t ω - (T : ℝ)⁻¹ * ∑ s, e i s ω := by
      funext ω
      simp only [panelResidual, div_eq_inv_mul]
    rw [hEq]
    exact ((hE i t).sub (hSum.const_mul _)).integrable_sq
  have hFi : ∀ w : Ω → Fin N → Fin T → ℝ, (∀ i t, Integrable (fun ω => w ω i t) Q) →
      Integrable (fun ω => feCovarianceEntry X (w ω) a b) Q ∧
      (∫ ω, feCovarianceEntry X (w ω) a b ∂Q) =
        feCovarianceEntry X (fun i t => ∫ ω, w ω i t ∂Q) a b := by
    intro w hw
    simp only [feCovarianceEntry]
    refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun t _ =>
      (hw i t).const_mul _, ?_⟩
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun t _ => (hw i t).const_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun t _ => (hw i t).const_mul _]
    exact Finset.sum_congr rfl fun _ _ => integral_const_mul _ _
  obtain ⟨hVi, -⟩ := hFi (fun ω i t => ((T : ℝ) / ((T : ℝ) - 1)) * panelResidual (e i) t ω ^ 2)
    (fun i t => (hres i t).const_mul _)
  obtain ⟨hBi, hBint⟩ := hFi
    (fun ω i _ => (∑ t, panelResidual (e i) t ω ^ 2) / ((T : ℝ) - 1))
    (fun i _ => (integrable_finsetSum _ fun t _ => hres i t).div_const _)
  have hfun : (fun i (_ : Fin T) =>
      ∫ ω, (∑ t, panelResidual (e i) t ω ^ 2) / ((T : ℝ) - 1) ∂Q) =
      fun i (_ : Fin T) => (∑ s, v i s) / (T : ℝ) := by
    funext i _
    rw [integral_div, integral_finsetSum _ fun t _ => hres i t]
    simp_rw [hm i]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  rw [hfun] at hBint
  constructor
  · rw [integral_sub (hVi.const_mul _) (hBi.const_mul _), integral_const_mul,
      integral_const_mul, hV, hBint]
    field_simp
    ring
  · rw [integral_sub (hVi.const_mul _) (hBi.const_mul _), integral_const_mul,
      integral_const_mul, hV, hBint]
    field_simp
    ring

private theorem twoPeriod_products {T k : ℕ} (h₂ : T = 2)
    (A : Matrix (Fin T) (Fin k) ℝ) (s t : Fin T) (a b : Fin k) :
    let B := withinOp T * A
    B s a * B s b = B t a * B t b := by
  subst T
  intro B
  have hOpp (a : Fin k) : B 0 a = -B 1 a := by
    simp [B, withinOp, meanProjection, vecMulVec, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.one_apply]
    ring
  fin_cases s <;> fin_cases t
  · rfl
  · change B 0 a * B 0 b = B 1 a * B 1 b
    rw [hOpp a, hOpp b, neg_mul_neg]
  · change B 1 a * B 1 b = B 0 a * B 0 b
    rw [hOpp a, hOpp b, neg_mul_neg]
  · rfl

def unbalancedPeriodVariance {Ω : Type*} {T : ℕ}
    (e : Fin T → Ω → ℝ) (t : Fin T) (ω : Ω) : ℝ :=
  if 2 < T then adjustedPeriodVariance e t ω else
    ((T : ℝ) / ((T : ℝ) - 1)) * panelResidual e t ω ^ 2

/-- ECON Result (17.23 unbiasedness of unbalanced-panel bias-corrected variance estimator).
The separately corrected unit contributions give the fixed-effects covariance
even with different observation counts. With two periods the within rows have
opposite signs, so their covariance weights are equal and the mean variance suffices. -/
theorem result_17_23_unbiasedness_unbalanced_panel_bias {Ω : Type*} [MeasurableSpace Ω]
    {Q : Measure Ω} [IsProbabilityMeasure Q] {N k : ℕ} {T : Fin N → ℕ}
    (hT : ∀ i, 2 ≤ T i) (X : ∀ i, Matrix (Fin (T i)) (Fin k) ℝ)
    (e : ∀ i, Fin (T i) → Ω → ℝ) (v : ∀ i, Fin (T i) → ℝ)
    (hE : ∀ i t, MemLp (e i t) 2 Q)
    (hv : ∀ i s t, (∫ ω, e i s ω * e i t ω ∂Q) = if s = t then v i t else 0) :
    (∀ i t, (∫ ω, panelResidual (e i) t ω ^ 2 ∂Q) =
      (((T i : ℝ) - 2) / T i) * v i t + ((∑ s, v i s) / (T i : ℝ)) / T i) ∧
    (∀ i, (∫ ω, varianceEstimateUnit (e i) ω ∂Q) = (∑ t, v i t) / (T i : ℝ)) ∧
    ∀ a b, (∫ ω, feCovarianceEntry X (fun i t => unbalancedPeriodVariance (e i) t ω) a b ∂Q) =
      feCovarianceEntry X v a b := by
  have hMom (i : Fin N) (t : Fin (T i)) :=
    panelResidual_secondMoment (by have := hT i; omega : 0 < T i) (e i) (v i) (hE i) (hv i) t
  have hInt (i : Fin N) (t : Fin (T i)) : Integrable (unbalancedPeriodVariance (e i) t) Q := by
    by_cases h : 2 < T i
    · have hEq : unbalancedPeriodVariance (e i) t = adjustedPeriodVariance (e i) t :=
        funext fun _ => ite_eq_left h
      rw [hEq]
      exact adjustedPeriodVariance_integrable (hE i) t
    · have hEq : unbalancedPeriodVariance (e i) t = fun ω =>
          ((T i : ℝ) / ((T i : ℝ) - 1)) * panelResidual (e i) t ω ^ 2 :=
        funext fun _ => ite_eq_right h
      rw [hEq]
      exact ((panelResidual_memLp (hE i) t).integrable_sq).const_mul _
  refine ⟨hMom, fun i => varianceEstimateUnit_unbiased (hT i) (e i) (v i) (hE i) (hv i), ?_⟩
  intro a b
  rw [integral_feCovarianceEntry X _ hInt]
  let Xt := fun i => withinOp (T i) * X i
  let A := (∑ i, (Xt i)ᵀ * Xt i)⁻¹
  let R := fun i => Xt i * A
  change (∑ i, ∑ t, (R i t a * R i t b) * (∫ ω, unbalancedPeriodVariance (e i) t ω ∂Q)) =
    ∑ i, ∑ t, (R i t a * R i t b) * v i t
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : 2 < T i
  · refine Finset.sum_congr rfl fun t _ => ?_
    rw [show (∫ ω, unbalancedPeriodVariance (e i) t ω ∂Q) = v i t from by
      simpa only [unbalancedPeriodVariance, ite_eq_left h] using
        adjustedPeriodVariance_unbiased h (e i) (v i) (hE i) (hv i) t]
  · have ht₂ : T i = 2 := by have := hT i; omega
    let t₀ : Fin (T i) := ⟨0, by omega⟩
    have hW (t : Fin (T i)) : R i t a * R i t b = R i t₀ a * R i t₀ b := by
      simpa only [R, Xt, Matrix.mul_assoc] using twoPeriod_products ht₂ (X i * A) t t₀ a b
    have h₂ (t : Fin (T i)) : (∫ ω, unbalancedPeriodVariance (e i) t ω ∂Q) =
        (∑ s, v i s) / (2 : ℝ) := by
      simp only [unbalancedPeriodVariance, ite_eq_right h, integral_const_mul, hMom]
      rw [show (T i : ℝ) = 2 by exact_mod_cast ht₂]
      ring
    simp_rw [hW, h₂]
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, (show (T i : ℝ) = 2 by exact_mod_cast ht₂)]
    ring

end Hansen_METRICS.Ch17
