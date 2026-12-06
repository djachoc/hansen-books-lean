import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Sharp point evaluation for polynomials on a closed interval.

The derivative of a polynomial with prescribed endpoint multiplicities
reproduces evaluation at one endpoint under the Lebesgue integral. The
endpoint estimate applies on both subintervals cut by the evaluation point. -/

noncomputable section
open Set MeasureTheory Polynomial Filter
open scoped Polynomial ENNReal
namespace Hansen_METRICS.Ch20

private theorem integral_eval_mul_derivative (p q : ℝ[X]) (a b : ℝ) :
    (∫ z in a..b, p.eval z * q.derivative.eval z) =
      p.eval b * q.eval b - p.eval a * q.eval a - ∫ z in a..b, p.derivative.eval z * q.eval z := by
  exact intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    p.continuous.continuousOn q.continuous.continuousOn (fun x _ => p.hasDerivAt x)
    (fun x _ => q.hasDerivAt x) (p.derivative.continuous.intervalIntegrable _ _)
    (q.derivative.continuous.intervalIntegrable _ _)

private theorem degree_derivative_lt_succ {q : ℝ[X]} {n : ℕ} (hq : q.degree < (n+2 : ℕ)) :
    q.derivative.degree < (n+1 : ℕ) := by
  by_cases hz : q = 0
  · simp [hz]
  have hnat := (Polynomial.natDegree_lt_iff_degree_lt hz).2 hq
  have hder := Polynomial.natDegree_derivative_le q
  have hnatDer : q.derivative.natDegree < n+1 := by omega
  exact Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.2 hnatDer)

private theorem integral_eval_mul_iterate_derivative
    (F q : ℝ[X]) (a b : ℝ) (n : ℕ) (hq : q.degree < (n+1 : ℕ))
    (hzero : ∀ j < n, (derivative^[j] F).eval a = 0 ∧ (derivative^[j] F).eval b = 0) :
    (∫ z in a..b, q.eval z * (derivative^[n+1] F).eval z) =
      q.eval b * (derivative^[n] F).eval b - q.eval a * (derivative^[n] F).eval a := by
  induction n generalizing q with
  | zero =>
    have hD : q.derivative = 0 := by
      simpa using Polynomial.iterate_derivative_eq_zero_of_degree_lt hq
    simpa only [Nat.zero_add, Function.iterate_zero_apply, Function.iterate_one, hD,
      Polynomial.eval_zero, zero_mul, intervalIntegral.integral_zero, sub_zero]
      using integral_eval_mul_derivative q F a b
  | succ n ih =>
    rw [Function.iterate_succ_apply', integral_eval_mul_derivative]
    rw [ih q.derivative (degree_derivative_lt_succ hq)
      (fun j hj => hzero j (hj.trans (Nat.lt_succ_self _)))]
    obtain ⟨ha,hb⟩ := hzero n (Nat.lt_succ_self _)
    simp only [ha,hb,mul_zero,sub_zero]

private theorem iterate_derivative_eval_taylor (q : ℝ[X]) (x : ℝ) (n : ℕ) :
    (derivative^[n] q).eval x = (n.factorial : ℝ) * (taylor x q).coeff n := by
  rw [← Polynomial.factorial_smul_hasseDeriv]
  change ((n.factorial • hasseDeriv n q)).eval x = _
  rw [nsmul_eq_mul, eval_mul, eval_natCast, taylor_coeff]

private theorem taylor_sub_const (a b : ℝ) :
    taylor b (X - C a) = X + C (b-a) := by
  rw [map_sub, taylor_X, taylor_C, map_sub]
  ring

private def endpointPrimitive (a b : ℝ) (n : ℕ) : ℝ[X] :=
  (X-C a)^(n+1) * (X-C b)^n

private theorem endpointPrimitive_taylor_left (a b : ℝ) (n : ℕ) :
    taylor a (endpointPrimitive a b n) = X^(n+1) * (X+C (a-b))^n := by
  simp only [endpointPrimitive, taylor_mul, taylor_pow, taylor_sub_const, sub_self, map_zero, add_zero]

private theorem endpointPrimitive_taylor_right (a b : ℝ) (n : ℕ) :
    taylor b (endpointPrimitive a b n) = (X+C (b-a))^(n+1) * X^n := by
  simp only [endpointPrimitive, taylor_mul, taylor_pow, taylor_sub_const, sub_self, map_zero, add_zero]

private theorem endpointPrimitive_eval_left (a b : ℝ) (n j : ℕ) (hj : j ≤ n) :
    (derivative^[j] (endpointPrimitive a b n)).eval a = 0 := by
  rw [iterate_derivative_eval_taylor, endpointPrimitive_taylor_left, coeff_X_pow_mul',
    ite_eq_right (by omega), mul_zero]

private theorem endpointPrimitive_eval_right_lower (a b : ℝ) (n j : ℕ) (hj : j < n) :
    (derivative^[j] (endpointPrimitive a b n)).eval b = 0 := by
  rw [iterate_derivative_eval_taylor, endpointPrimitive_taylor_right, coeff_mul_X_pow',
    ite_eq_right (not_le.mpr hj), mul_zero]

private theorem endpointPrimitive_eval_right (a b : ℝ) (n : ℕ) :
    (derivative^[n] (endpointPrimitive a b n)).eval b =
      (n.factorial : ℝ) * (b-a)^(n+1) := by
  rw [iterate_derivative_eval_taylor, endpointPrimitive_taylor_right,
    coeff_mul_X_pow', ite_eq_left le_rfl, Nat.sub_self]
  simp [Polynomial.coeff_zero_eq_eval_zero]

private theorem endpointPrimitive_eval_right_succ (a b : ℝ) (n : ℕ) :
    (derivative^[n+1] (endpointPrimitive a b n)).eval b =
      ((n+1).factorial : ℝ) * (n+1:ℝ) * (b-a)^n := by
  have hcoeff : (((X : ℝ[X])+C (b-a))^(n+1) * X^n).coeff (n+1) =
      (((X : ℝ[X])+C (b-a))^(n+1)).coeff 1 := by
    simpa only [Nat.add_comm 1 n] using (coeff_mul_X_pow (((X : ℝ[X])+C (b-a))^(n+1)) n 1)
  rw [iterate_derivative_eval_taylor, endpointPrimitive_taylor_right, hcoeff]
  rw [show (X+C (b-a))^(n+1) = taylor b ((X-C a)^(n+1)) by rw [taylor_pow, taylor_sub_const]]
  rw [taylor_coeff_one, derivative_pow_succ]
  simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X, map_sub, derivative_X, derivative_C,
    sub_zero, mul_one]
  ring

private def endpointKernel (a b : ℝ) (n : ℕ) : ℝ[X] :=
   C (((n.factorial : ℝ) * (b-a)^(n+1))⁻¹) * (derivative^[n+1] (endpointPrimitive a b n))

private theorem endpointKernel_degree (a b : ℝ) (n : ℕ) :
    (endpointKernel a b n).degree < (n+1 : ℕ) := by
  apply Polynomial.degree_le_natDegree.trans_lt
  exact WithBot.coe_lt_coe.2 (show (endpointKernel a b n).natDegree < n+1 from by
    unfold endpointKernel
    have hmul := Polynomial.natDegree_mul_le
      (p := C (((n.factorial : ℝ) * (b-a)^(n+1))⁻¹))
      (q := derivative^[n+1] (endpointPrimitive a b n))
    rw [Polynomial.natDegree_C, zero_add] at hmul
    refine lt_of_le_of_lt (hmul.trans (Polynomial.natDegree_iterate_derivative _ _)) ?_
    have hprim : (endpointPrimitive a b n).natDegree ≤ (n+1)+n := by
      unfold endpointPrimitive
      exact Polynomial.natDegree_mul_le.trans (by simp [Polynomial.natDegree_pow])
    omega)

private theorem endpointKernel_reproduces {a b : ℝ} (hab : a ≠ b)
    (n : ℕ) (q : ℝ[X]) (hq : q.degree < (n+1 : ℕ)) :
    (∫ x in a..b, q.eval x * (endpointKernel a b n).eval x) = q.eval b := by
  rw [show (fun x => q.eval x * (endpointKernel a b n).eval x) =
      (fun x => (((n.factorial : ℝ) * (b-a)^(n+1))⁻¹) *
        (q.eval x * (derivative^[n+1] (endpointPrimitive a b n)).eval x)) by
    funext x
    simp only [endpointKernel, eval_mul, eval_C]
    ring]
  rw [intervalIntegral.integral_const_mul, integral_eval_mul_iterate_derivative _ q _ _ n hq
    (fun j hj => ⟨endpointPrimitive_eval_left a b n j hj.le,
      endpointPrimitive_eval_right_lower a b n j hj⟩),
    endpointPrimitive_eval_right, endpointPrimitive_eval_left a b n n le_rfl, mul_zero, sub_zero]
  have hf : (n.factorial : ℝ) ≠ 0 := (Nat.cast_pos.2 (Nat.factorial_pos _)).ne'
  field_simp [hf, sub_ne_zero.mpr hab.symm]

private theorem endpointKernel_eval_right {a b : ℝ} (hab : a ≠ b) (n : ℕ) :
    (endpointKernel a b n).eval b = (n+1:ℝ)^2/(b-a) := by
  rw [endpointKernel, eval_mul, eval_C, endpointPrimitive_eval_right_succ,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ (b-a) n]
  have hf : (n.factorial : ℝ) ≠ 0 := (Nat.cast_pos.2 (Nat.factorial_pos _)).ne'
  field_simp [hf, sub_ne_zero.mpr hab.symm]

private theorem endpointKernel_eval_sq_integral {a b : ℝ} (hab : a ≠ b) (n : ℕ) :
    (∫ x in Set.uIoc a b, ((endpointKernel a b n).eval x)^2) =
      (n+1:ℝ)^2 / |b-a| := by
  let B := endpointKernel a b n
  have h : (∫ x in a..b, (B.eval x)^2) = (n+1:ℝ)^2/(b-a) := by
    simpa only [B, ← sq, endpointKernel_eval_right hab n] using
      endpointKernel_reproduces hab n B (endpointKernel_degree a b n)
  have h₀ := intervalIntegral.norm_integral_eq_norm_integral_uIoc
    (a := a) (b := b) (μ := volume) (fun x => (B.eval x)^2)
  rw [h, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg (n+1:ℝ)),
    abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at h₀
  exact h₀.symm

private theorem polynomial_eval_memLp_uIoc (q : ℝ[X]) (a b : ℝ) :
    MemLp (fun x => q.eval x) 2 (volume.restrict (Set.uIoc a b)) := by
  apply (memLp_two_iff_integrable_sq q.continuous.measurable.aestronglyMeasurable).2
  exact intervalIntegrable_iff.1 ((q.continuous.pow 2).intervalIntegrable a b)

private theorem polynomial_eval_endpoint_sq (q : ℝ[X]) (a b : ℝ) (n : ℕ)
    (hq : q.degree < (n+1 : ℕ)) :
    |b-a| * (q.eval b)^2 ≤ (n+1:ℝ)^2 * ∫ x in Set.uIoc a b, (q.eval x)^2 := by
  by_cases hne : a = b
  · subst b
    simp
  let B := endpointKernel a b n
  let μ := volume.restrict (Set.uIoc a b)
  let J := ∫ x, (q.eval x)^2 ∂μ
  have hJ : 0 ≤ J := integral_nonneg fun _ => sq_nonneg _
  have hd : 0 < |b-a| := abs_pos.2 (sub_ne_zero.mpr (fun h => hne h.symm))
  have hB := endpointKernel_eval_sq_integral hne n
  have hCS := integral_mul_norm_le_Lp_mul_Lq (μ := μ) Real.HolderConjugate.two_two
    (by simpa only [ENNReal.ofReal_ofNat] using polynomial_eval_memLp_uIoc q a b)
    (by simpa only [ENNReal.ofReal_ofNat] using polynomial_eval_memLp_uIoc B a b)
  have hSq : |q.eval b| ≤ Real.sqrt J * Real.sqrt ((n+1:ℝ)^2 / |b-a|) := by
    rw [← endpointKernel_reproduces hne n q hq, ← Real.norm_eq_abs]
    have h := intervalIntegral.norm_integral_le_integral_norm_uIoc
      (a := a) (b := b) (μ := volume) (f := fun x => q.eval x * B.eval x)
    simp only [norm_mul] at h
    have hC := h.trans hCS
    simp_rw [← Real.sqrt_eq_rpow, Real.rpow_two, Real.norm_eq_abs, sq_abs] at hC
    exact hC.trans_eq (congrArg (Real.sqrt J * Real.sqrt ·) hB)
  have hle := pow_le_pow_left₀ (abs_nonneg _) hSq 2
  rw [sq_abs, mul_pow, Real.sq_sqrt hJ, Real.sq_sqrt (by positivity)] at hle
  change _ ≤ (n+1:ℝ)^2 * J
  calc
    _ ≤ |b-a| * (J * ((n+1:ℝ)^2 / |b-a|)) := mul_le_mul_of_nonneg_left hle hd.le
    _ = _ := by field_simp [hd.ne']

/-- A polynomial of degree below K has a sharp L² point evaluation bound on a bounded interval. -/
theorem polynomial_interval_pointEvaluation {a b : ℝ} (hab : a < b) (K : ℕ) (hK : 0 < K)
    (q : ℝ[X]) (hq : q.degree < K) (x : ℝ) (hx : x ∈ Icc a b) :
    |q.eval x| ≤ (K : ℝ) * Real.sqrt ((∫ z in Icc a b, (q.eval z)^2) / (b-a)) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
  let f (t : ℝ) := (q.eval t)^2
  have hf : Continuous f := q.continuous.pow 2
  have hL := polynomial_eval_endpoint_sq q a x n hq
  have hR := polynomial_eval_endpoint_sq q b x n hq
  rw [abs_of_nonneg (sub_nonneg.mpr hx.1), uIoc_of_le hx.1, ← intervalIntegral.integral_of_le hx.1] at hL
  rw [abs_of_nonpos (sub_nonpos.mpr hx.2), neg_sub, uIoc_of_ge hx.2,
    ← intervalIntegral.integral_of_le hx.2] at hR
  have hBoth := add_le_add hL hR
  change (x-a) * (q.eval x)^2 + (b-x) * (q.eval x)^2 ≤
    (n+1:ℝ)^2 * (∫ z in a..x, f z) + (n+1:ℝ)^2 * (∫ z in x..b, f z) at hBoth
  rw [← add_mul, ← mul_add, intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable a x) (hf.intervalIntegrable x b),
    intervalIntegral.integral_of_le hab.le, restrict_Ioc_eq_restrict_Icc,
    show x-a+(b-x) = b-a by ring] at hBoth
  have hnn : 0 ≤ (∫ z in Icc a b, f z) / (b-a) :=
    div_nonneg (integral_nonneg fun _ => sq_nonneg _) (sub_nonneg.mpr hab.le)
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).1
  rw [sq_abs, mul_pow, Real.sq_sqrt hnn, ← mul_div_assoc]
  apply (le_div_iff₀ (sub_pos.mpr hab)).2
  simpa only [mul_comm ((q.eval x)^2), Nat.cast_succ] using hBoth

end Hansen_METRICS.Ch20
