import Hansen_METRICS.Ch29.HonestForestBinomialTail
import Mathlib.Probability.Moments.Basic

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal

namespace Hansen_METRICS.Ch29

private theorem forest_exp_indicator {Ω : Type*} {A : Set Ω} (t : ℝ) :
    (fun ω => exp (t * A.indicator (fun _ => (1 : ℝ)) ω)) =
      (fun ω => 1 + (exp t - 1) * A.indicator (fun _ => (1 : ℝ)) ω) := by
  classical
  funext ω
  by_cases hω : ω ∈ A
  · simp [hω]
  · simp [hω]

private theorem forest_bernoulli_mgf {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A : Set Ω} (hA : MeasurableSet A) (t : ℝ) :
    mgf (A.indicator (fun _ => (1 : ℝ))) μ t = 1 + (exp t - 1) * μ.real A := by
  have hInt : Integrable (A.indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hA
  rw [mgf, forest_exp_indicator t,
    integral_add (integrable_const (1 : ℝ)) (hInt.const_mul (exp t - 1)),
    integral_const_mul, integral_indicator hA, setIntegral_one_eq_measureReal]
  simp

/-- ECON Result (29.17 Wager and Athey asymptotic normality of honest random forests).
The rate coefficient in the relative Chernoff bound is strictly positive at
any positive ratio different from one. -/
theorem forest_relative_occupancy_rate_pos {c : ℝ} (hc : 0 < c) (h1 : c ≠ 1) :
    0 < c * log c - c + 1 := by
  have hInv : 0 < c⁻¹ := inv_pos.2 hc
  have hInvNe : c⁻¹ ≠ 1 := by simpa using h1
  have hl := mul_lt_mul_of_pos_left (log_lt_sub_one_of_pos hInv hInvNe) hc
  rw [log_inv, mul_sub, mul_inv_cancel₀ hc.ne', mul_one, mul_neg] at hl
  linarith only [hl]

/-- ECON Result (29.17 Wager and Athey asymptotic normality of honest random forests).
An independent sample has exponentially small probability of a fixed relative
deviation in the number of visits to a set. The exponent is proportional to
the expected number of visits even when the set itself is rare. -/
theorem forest_occupancy_relative_chernoff {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (s : Finset ι) (A : ι → Set Ω)
    (hA : ∀ i, MeasurableSet (A i))
    (hi : iIndepFun (fun i => (A i).indicator (fun _ => (1 : ℝ))) μ)
    {p : ℝ} (hp : ∀ i, μ.real (A i) = p) {c : ℝ} (hc : 0 < c) :
    let ν := (s.card : ℝ)*p
    let K (ω : Ω) := ∑ i ∈ s, (A i).indicator (fun _ => (1 : ℝ)) ω
    (1 ≤ c → μ.real {ω | c*ν ≤ K ω} ≤ exp (-ν*(c*log c-c+1))) ∧
      (c ≤ 1 → μ.real {ω | K ω ≤ c*ν} ≤ exp (-ν*(c*log c-c+1))) := by
  classical
  intro ν K
  let X (i : ι) := (A i).indicator (fun _ => (1 : ℝ))
  let t := log c
  have hM (i : ι) : Measurable (X i) := measurable_const.indicator (hA i)
  have hInt (i : ι) : Integrable (fun ω => exp (t * X i ω)) μ := by
    rw [show (fun ω => exp (t * X i ω)) = _ from forest_exp_indicator (A := A i) t]
    exact (integrable_const (1 : ℝ)).add
      (((integrable_const (1 : ℝ)).indicator (hA i)).const_mul (exp t-1))
  have hSumInt : Integrable (fun ω => exp (t * K ω)) μ := by
    simpa only [K,Finset.sum_apply] using hi.integrable_exp_mul_sum (s := s) hM (fun i _ => hInt i)
  have hMgf : mgf K μ t ≤ exp (ν * (exp t - 1)) := by
    have hK : K = ∑ i ∈ s, X i := by
      funext ω
      simp only [K,X,Finset.sum_apply]
    rw [hK,hi.mgf_sum hM s]
    have hOne (i : ι) : mgf (X i) μ t ≤ exp (p * (exp t - 1)) := by
      change mgf ((A i).indicator (fun _ => (1 : ℝ))) μ t ≤ _
      rw [forest_bernoulli_mgf (hA i),hp,mul_comm (exp t-1),add_comm]
      exact add_one_le_exp (p*(exp t-1))
    calc
      _ ≤ ∏ i ∈ s, exp (p * (exp t - 1)) :=
        Finset.prod_le_prod₀ (fun _ _ => mgf_nonneg) (fun i _ => hOne i)
      _ = _ := by
        simp only [Finset.prod_const, ← exp_nat_mul,ν]
        congr 1
        ring
  have hExp : exp (-t * (c*ν)) * exp (ν * (exp t-1)) =
      exp (-ν*(c*log c-c+1)) := by
    rw [← exp_add,show exp t = c from exp_log hc]
    congr 1
    simp only [t]
    ring
  constructor
  · intro h
    exact (measure_ge_le_exp_mul_mgf (c*ν) (log_nonneg h) hSumInt).trans
      ((mul_le_mul_of_nonneg_left hMgf (exp_pos _).le).trans_eq hExp)
  · intro h
    exact (measure_le_le_exp_mul_mgf (c*ν) (log_nonpos hc.le h) hSumInt).trans
      ((mul_le_mul_of_nonneg_left hMgf (exp_pos _).le).trans_eq hExp)

end Hansen_METRICS.Ch29
