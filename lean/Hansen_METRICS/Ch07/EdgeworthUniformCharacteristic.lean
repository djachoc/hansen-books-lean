import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Exp

noncomputable section

open Set Filter MeasureTheory Complex Asymptotics
open scoped Topology RealInnerProductSpace

namespace Hansen_METRICS.Ch07

private def edgeworthExpFourth (y : ℝ) : ℂ :=
  ∑ j ∈ Finset.range 5, ((y : ℂ) * I)^j / (j.factorial : ℂ)

private theorem norm_edgeworthExpFourth_error (y : ℝ) :
    ‖exp ((y : ℂ) * I) - edgeworthExpFourth y‖ ≤ 6 * |y|^4 * min 1 |y| := by
  have hy : ‖(y : ℂ) * I‖ = |y| := by simp [Real.norm_eq_abs]
  by_cases h : |y| ≤ 1
  · rw [min_eq_right h, edgeworthExpFourth]
    have h' := Complex.exp_bound (n := 5) (x := (y : ℂ) * I) (hy ▸ h) (by decide)
    rw [hy] at h'
    norm_num at h'
    exact h'.trans (calc
      _ ≤ |y|^5 * 6 := mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
      _ = _ := by ring)
  · have h₁ : 1 ≤ |y| := by linarith
    rw [min_eq_left h₁, mul_one]
    have hpow (j : ℕ) (hj : j ∈ Finset.range 5) :
        ‖((y : ℂ) * I)^j / (j.factorial : ℂ)‖ ≤ |y|^4 := by
      rw [norm_div, norm_pow, hy, Complex.norm_natCast]
      have hjf : 1 ≤ (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
      exact (div_le_self (by positivity) hjf).trans (pow_le_pow_right₀ h₁ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
    calc
      _ ≤ ‖exp ((y : ℂ) * I)‖ + ‖edgeworthExpFourth y‖ := norm_sub_le _ _
      _ ≤ |y|^4 + ∑ _j ∈ Finset.range 5, |y|^4 := by
        apply add_le_add
        · have he : ‖exp ((y : ℂ) * I)‖ = 1 := by simp [norm_exp, mul_re]
          simpa [he] using (one_le_pow₀ h₁ (n := 4))
        · exact (norm_sum_le _ _).trans (Finset.sum_le_sum hpow)
      _ = _ := by simp [nsmul_eq_mul]; ring

/-- ECON Theorem 7.15.
The fourth-order characteristic-function remainder is little-o of the
fourth power of the argument norm in the full vector topology. The
estimate is uniform in the choice of direction at each radius. -/
theorem edgeworth_charFun_fourth_uniform_directions
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure E} [IsFiniteMeasure μ] (h4 : MemLp id 4 μ) :
    (fun t : E => charFun μ t - ∫ x, ∑ j ∈ Finset.range 5,
      (((⟪x,t⟫ : ℝ) : ℂ) * I)^j / (j.factorial : ℂ) ∂μ) =o[𝓝 0] (fun t : E => ‖t‖^4) := by
  let B : E → ℝ := fun x => 6 * ‖x‖ ^ 4
  let M (t : E) (x : E) := B x * min 1 (‖x‖ * ‖t‖)
  have hBint : Integrable B μ := h4.integrable_norm_pow'.const_mul _
  have hMm (t : E) : AEStronglyMeasurable (M t) μ := by
    apply Continuous.aestronglyMeasurable
    dsimp [M,B]
    fun_prop
  have hMbound (t x : E) : ‖M t x‖ ≤ B x := by
    have hnon : 0 ≤ min 1 (‖x‖ * ‖t‖) := le_min zero_le_one (by positivity)
    dsimp [M,B]
    rw [abs_of_nonneg (mul_nonneg (by positivity) hnon)]
    exact mul_le_of_le_one_right (by positivity) (min_le_left _ _)
  have hM0 (x : E) : Tendsto (fun t => M t x) (𝓝 0) (𝓝 0) := by
    have hcon : Continuous (fun t => M t x) := by dsimp [M]; fun_prop
    simpa [M] using hcon.continuousAt (x := (0 : E)).tendsto
  have hT0 : Tendsto (fun t => ∫ x, M t x ∂μ) (𝓝 0) (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence B
      (Eventually.of_forall hMm) (Eventually.of_forall fun t => Eventually.of_forall (hMbound t))
      hBint (Eventually.of_forall hM0)
  have hE (t : E) : Integrable (fun x : E => exp (((⟪x,t⟫ : ℝ) : ℂ) * I)) μ := by
    exact Integrable.of_bound (by fun_prop) 1
      (Eventually.of_forall fun x => by simp [norm_exp, mul_re])
  have hP (t : E) : Integrable (fun x : E => edgeworthExpFourth ⟪x,t⟫) μ := by
    simp only [edgeworthExpFourth]
    apply integrable_finsetSum
    intro j hj
    have hj4 : j ≤ 4 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hjmom : Integrable (fun x : E => ‖x‖^j) μ :=
      (h4.mono_exponent (by exact_mod_cast hj4)).integrable_norm_pow'
    apply (hjmom.mul_const (‖t‖^j)).mono'
    · fun_prop
    · apply Eventually.of_forall
      intro x
      rw [norm_div, norm_pow, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, Complex.norm_natCast]
      have hfac : 1 ≤ (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
      calc
        _ ≤ |⟪x,t⟫|^j := div_le_self (by positivity) hfac
        _ ≤ (‖x‖ * ‖t‖)^j := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) _
        _ = _ := mul_pow _ _ _
  apply isLittleO_iff.2
  intro ε hε
  filter_upwards [hT0.eventually_lt_const hε] with t ht
  change ‖charFun μ t - ∫ x, edgeworthExpFourth ⟪x,t⟫ ∂μ‖ ≤ ε * ‖‖t‖ ^ 4‖
  rw [charFun_apply, ← integral_sub (hE t) (hP t), Real.norm_of_nonneg (by positivity)]
  have hMt : Integrable (M t) μ := hBint.mono' (hMm t)
    (Eventually.of_forall (hMbound t))
  calc
    _ ≤ ∫ x, ‖t‖^4 * M t x ∂μ := by
      apply norm_integral_le_of_norm_le (hMt.const_mul _)
      apply Eventually.of_forall
      intro x
      calc
        _ ≤ 6 * |⟪x,t⟫|^4 * min 1 |⟪x,t⟫| := norm_edgeworthExpFourth_error _
        _ ≤ 6 * (‖x‖ * ‖t‖)^4 * min 1 (‖x‖ * ‖t‖) := by
          gcongr <;> exact abs_real_inner_le_norm _ _
        _ = _ := by dsimp [M,B]; rw [mul_pow]; ring
    _ = ‖t‖^4 * (∫ x, M t x ∂μ) := integral_const_mul _ _
    _ ≤ _ := by rw [mul_comm ε]; gcongr

end Hansen_METRICS.Ch07
