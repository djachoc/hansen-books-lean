import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Topology.Order.Compact

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace Hansen_PSE.Ch09.SmoothEdgeworth

private theorem edgeworth_polynomial_gaussian_scalar_bound
    {a : ℝ} (ha : 0 < a) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, (1 + |x|)^p * Real.exp (-a*x^2) ≤ C := by
  let f := fun x : ℝ => (1 + |x|)^p * Real.exp (-a*x^2)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hlim : Tendsto f (cocompact ℝ) (𝓝 0) := by
    have h₀ : Tendsto (fun x : ℝ => |x|^p * Real.exp (-a*x^2)) (cocompact ℝ) (𝓝 0) := by
      simpa only [Real.rpow_natCast] using
        tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact ha (p : ℝ)
    refine squeeze_zero' (Eventually.of_forall fun _ => by dsimp [f]; positivity) ?_ (by
      simpa only [mul_zero] using h₀.const_mul ((2 : ℝ)^p))
    filter_upwards [(tendsto_norm_cocompact_atTop (E := ℝ)).eventually_ge_atTop (1 : ℝ)] with x hx
    dsimp [f]
    rw [← mul_assoc, ← mul_pow]
    have h : 1 + |x| ≤ 2 * |x| := by linarith [show 1 ≤ |x| from hx]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h _) (Real.exp_nonneg _)
  obtain ⟨x, hx⟩ := hf.exists_forall_ge' (0 : ℝ) (by
    have h := hlim.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)
    filter_upwards [h] with x hx
    simpa [f] using hx.le)
  exact ⟨f x, by dsimp [f]; positivity, hx⟩

/-- PSE Theorem 9.11.
Polynomial envelopes multiplied by any positive Gaussian damping are
integrable in every fixed finite-dimensional Fourier space. -/
theorem edgeworth_integrable_polynomial_gaussian_radial
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {a : ℝ} (ha : 0 < a) (p : ℕ) :
    Integrable (fun t : E => (1 + ‖t‖)^p * Real.exp (-a*‖t‖^2)) μ := by
  let k := Module.finrank ℝ E + 1
  obtain ⟨C, hC, hb⟩ := edgeworth_polynomial_gaussian_scalar_bound ha (p+k)
  have hWi : Integrable (fun t : E => ((1 + ‖t‖)^k)⁻¹) μ := by
    convert integrable_one_add_norm (μ := μ) (r := (k : ℝ)) (by
      exact_mod_cast (Nat.lt_succ_self (Module.finrank ℝ E))) using 1
    funext x
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  apply (hWi.const_mul C).mono' (by fun_prop)
  apply Eventually.of_forall
  intro t
  rw [Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have h := hb ‖t‖
  rw [abs_of_nonneg (norm_nonneg t), pow_add] at h
  convert h using 1
  ring

/-- PSE Theorem 9.11.
Outside a suitable radius proportional to the square root of log sample
size, every fixed polynomial Gaussian envelope has integrated
(o(n^{-1})) mass. -/
theorem edgeworth_polynomial_gaussian_tail_rate
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {a : ℝ} (ha : 0 < a) (p : ℕ) :
    let r := fun n : ℕ => Real.sqrt ((4/a)*Real.log ((n : ℝ)+1))
    Tendsto (fun n : ℕ => (n : ℝ) * ∫ t in {t : E | r n ≤ ‖t‖},
      (1+‖t‖)^p * Real.exp (-a*‖t‖^2) ∂μ) atTop (𝓝 0) := by
  intro r
  let M := ∫ t : E, (1+‖t‖)^p * Real.exp (-(a/2)*‖t‖^2) ∂μ
  have hM : 0 ≤ M := integral_nonneg fun _ => by positivity
  let R (n : ℕ) := {t : E | r n ≤ ‖t‖}
  have hB (n : ℕ) : (∫ t in R n, (1+‖t‖)^p * Real.exp (-a*‖t‖^2) ∂μ) ≤
      (((n : ℝ)+1)⁻¹)^2 * M := by
    have hRe : Real.exp (-(a/2)*(r n)^2) = (((n : ℝ)+1)⁻¹)^2 := by
      have hlog : 0 ≤ Real.log ((n : ℝ)+1) := Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg n))
      have hr : 0 ≤ (4/a)*Real.log ((n : ℝ)+1) := by positivity
      change Real.exp (-(a/2)*(Real.sqrt ((4/a)*Real.log ((n : ℝ)+1)))^2) = _
      rw [Real.sq_sqrt hr, show -(a/2)*(4/a*Real.log ((n : ℝ)+1)) =
        -(2 * Real.log ((n : ℝ)+1)) by field_simp; ring, Real.exp_neg, two_mul, Real.exp_add,
        Real.exp_log (by positivity), ← pow_two, inv_pow]
    have hRi : MeasurableSet (R n) := measurableSet_le measurable_const measurable_norm
    have hGoal (t : E) (ht : t ∈ R n) :
        (1+‖t‖)^p * Real.exp (-a*‖t‖^2) ≤
          (((n : ℝ)+1)⁻¹)^2 * ((1+‖t‖)^p * Real.exp (-(a/2)*‖t‖^2)) := by
      rw [← hRe, mul_left_comm, ← Real.exp_add]
      have h : (r n)^2 ≤ ‖t‖^2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) ht 2
      have hhalf : 0 ≤ a / 2 := by positivity
      have hmul := mul_le_mul_of_nonneg_left h hhalf
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) (by positivity)
    let D := (((n : ℝ)+1)⁻¹)^2
    have hi₁ := edgeworth_integrable_polynomial_gaussian_radial (μ := μ) ha p
    have hi₂ := (edgeworth_integrable_polynomial_gaussian_radial (μ := μ) (half_pos ha) p).const_mul D
    refine (setIntegral_mono_on hi₁.integrableOn hi₂.integrableOn hRi hGoal).trans ?_
    rw [integral_const_mul]
    have h : (∫ t in R n, (1+‖t‖)^p * Real.exp (-(a/2)*‖t‖^2) ∂μ) ≤ M := integral_mono_measure Measure.restrict_le_self (Eventually.of_forall fun _ => by positivity)
      (edgeworth_integrable_polynomial_gaussian_radial (μ := μ) (half_pos ha) p)
    exact mul_le_mul_of_nonneg_left h (by dsimp [D]; positivity)
  have hRate : Tendsto (fun n : ℕ => ((n : ℝ)+1)⁻¹ * M) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    simpa only [Function.comp_apply, zero_mul] using (tendsto_inv_atTop_zero.comp ht).mul_const M
  refine squeeze_zero (fun n => mul_nonneg (Nat.cast_nonneg n) (integral_nonneg fun _ => by positivity))
    (fun n => ?_) hRate
  refine (mul_le_mul_of_nonneg_left (hB n) (Nat.cast_nonneg n)).trans ?_
  have h : (n : ℝ) * (((n : ℝ)+1)⁻¹)^2 ≤ ((n : ℝ)+1)⁻¹ := by
    have hnon : 0 ≤ ((n : ℝ) + 1)⁻¹ := by positivity
    rw [pow_two, ← mul_assoc]
    have hfrac : (n : ℝ) * ((n : ℝ)+1)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv]
      exact (div_le_one (by positivity)).2 (by linarith)
    exact (mul_le_mul_of_nonneg_right hfrac hnon).trans_eq (one_mul _)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h hM

end Hansen_PSE.Ch09.SmoothEdgeworth
