import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section

open Set Filter MeasureTheory Complex
open scoped Topology

namespace Hansen_PSE.Ch09.SmoothEdgeworth

private def edgeworthDirectionalKernel (a b : ℝ) (z : ℂ) : ℂ :=
  exp (((a : ℂ) + z * (b : ℂ)) * I)

private theorem norm_edgeworthDirectionalKernel_le (a b : ℝ) (z : ℂ) :
    ‖edgeworthDirectionalKernel a b z‖ ≤ Real.exp (‖z‖ * |b|) := by
  rw [edgeworthDirectionalKernel, norm_exp, Real.exp_le_exp]
  simp only [mul_re, I_re, mul_zero, I_im, mul_one, zero_sub, add_im, ofReal_im,
    zero_add, mul_im, ofReal_re]
  calc
    _ ≤ |z.im * b| := neg_le_abs _
    _ = |z.im| * |b| := abs_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right (abs_im_le_norm _) (abs_nonneg _)

private theorem integrable_edgeworthDirectionalKernel
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {a b : Ω → ℝ}
    (ha : Measurable a) (hb : Measurable b) (hB : ∀ᵐ x ∂μ, |b x| ≤ 1) (z : ℂ) :
    Integrable (fun x => edgeworthDirectionalKernel (a x) (b x) z) μ := by
  apply Integrable.of_bound (C := Real.exp ‖z‖)
  · dsimp [edgeworthDirectionalKernel]
    fun_prop
  · filter_upwards [hB] with x hx
    exact (norm_edgeworthDirectionalKernel_le _ _ _).trans (Real.exp_le_exp.2
      (mul_le_of_le_one_right (norm_nonneg _) hx))

/-- PSE Theorem 9.11.
The characteristic function along each real Fourier direction has an
entire complex extension after normalization and clipping. -/
theorem edgeworth_directional_characteristic_entire
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {a b : Ω → ℝ}
    (ha : Measurable a) (hb : Measurable b) (hB : ∀ᵐ x ∂μ, |b x| ≤ 1) :
    Differentiable ℂ (fun z => ∫ x, exp (((a x : ℂ) + z * (b x : ℂ)) * I) ∂μ) := by
  intro z₀
  let F (z : ℂ) (x : Ω) := edgeworthDirectionalKernel (a x) (b x) z
  let D (z : ℂ) (x : Ω) := F z x * ((b x : ℂ) * I)
  have hmeas (z : ℂ) : AEStronglyMeasurable (F z) μ := by
    dsimp [F,edgeworthDirectionalKernel]
    fun_prop
  have hDmeas : AEStronglyMeasurable (D z₀) μ := by
    dsimp [D,F,edgeworthDirectionalKernel]
    fun_prop
  have hBound : ∀ᵐ x ∂μ, ∀ z ∈ Metric.ball z₀ 1, ‖D z x‖ ≤ Real.exp (‖z₀‖ + 1) := by
    filter_upwards [hB] with x hx
    intro z hz
    have ht : ‖z‖ ≤ ‖z₀‖+1 := by
      have hdist : ‖z-z₀‖ ≤ 1 := le_of_lt (by simpa only [Metric.mem_ball, dist_eq_norm] using hz)
      calc
        ‖z‖ = ‖z₀+(z-z₀)‖ := by rw [add_sub_cancel]
        _ ≤ ‖z₀‖ + ‖z-z₀‖ := norm_add_le _ _
        _ ≤ _ := add_le_add le_rfl hdist
    have hf : ‖F z x‖ ≤ Real.exp (‖z₀‖ + 1) :=
      (norm_edgeworthDirectionalKernel_le _ _ _).trans
        (Real.exp_le_exp.2 ((mul_le_of_le_one_right (norm_nonneg _) hx).trans ht))
    simp only [D, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_I, mul_one]
    exact (mul_le_of_le_one_right (norm_nonneg _) hx).trans hf
  have hDeriv (x : Ω) (z : ℂ) : HasDerivAt (F · x) (D z x) z := by
    have h := (((hasDerivAt_id z).mul_const (b x : ℂ)).const_add (a x : ℂ)).mul_const I
    simpa [F, D, edgeworthDirectionalKernel] using h.cexp
  exact ((hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds z₀ one_pos) (Eventually.of_forall hmeas)
    (integrable_edgeworthDirectionalKernel ha hb hB z₀) hDmeas hBound (integrable_const _)
    (Eventually.of_forall fun x z _ => hDeriv x z)).2).differentiableAt

/-- PSE Theorem 9.11.
On the unit disk the entire extension differs from its real center
by at most twice the average absolute scaled directional increment. -/
theorem edgeworth_directional_characteristic_disk_error
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {a b : Ω → ℝ}
    (ha : Measurable a) (hb : Measurable b) (hB : ∀ᵐ x ∂μ, |b x| ≤ 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖(∫ x, exp (((a x : ℂ) + z * (b x : ℂ)) * I) ∂μ) -
      (∫ x, exp ((a x : ℂ) * I) ∂μ)‖ ≤ 2 * ‖z‖ * ∫ x, |b x| ∂μ := by
  let F (z : ℂ) (x : Ω) := edgeworthDirectionalKernel (a x) (b x) z
  have h₀ (x : Ω) : F 0 x = exp ((a x : ℂ) * I) := by simp [F,edgeworthDirectionalKernel]
  have hBint : Integrable (fun x => |b x|) μ :=
    Integrable.of_bound (by fun_prop) 1 (hB.mono fun _ hx => by simpa using hx)
  change ‖(∫ x, F z x ∂μ) - (∫ x, exp ((a x : ℂ) * I) ∂μ)‖ ≤ _
  simp_rw [← h₀]
  rw [← integral_sub (integrable_edgeworthDirectionalKernel ha hb hB z)
    (integrable_edgeworthDirectionalKernel ha hb hB 0), ← integral_const_mul]
  apply norm_integral_le_of_norm_le (hBint.const_mul _)
  filter_upwards [hB] with x hx
  have hf : F z x - F 0 x =
      exp ((a x : ℂ) * I) * (exp ((z * (b x : ℂ)) * I) - 1) := by
    rw [h₀]
    dsimp [F,edgeworthDirectionalKernel]
    rw [add_mul, exp_add]
    ring
  rw [hf, norm_mul, show ‖exp ((a x : ℂ) * I)‖ = 1 by simp [norm_exp, mul_re], one_mul]
  have hZ : ‖z * (b x : ℂ) * I‖ ≤ 1 := by
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_I, mul_one]
    exact (mul_le_of_le_one_right (norm_nonneg _) hx).trans hz
  exact (norm_exp_sub_one_le hZ).trans_eq (by
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_I, mul_one]
    ring)

/-- PSE Theorem 9.11.
On the unit disk the directional perturbation separates into its mean,
a mixed second moment, and a quadratic increment. The better bound near
the origin uses the cancellation of the centered linear term. -/
theorem edgeworth_directional_characteristic_disk_error_centered
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {a b : Ω → ℝ}
    (ha : Measurable a) (hb : Measurable b) (haI : Integrable a μ)
    (hB : ∀ᵐ x ∂μ, |b x| ≤ 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖(∫ x, exp (((a x : ℂ) + z * (b x : ℂ)) * I) ∂μ) -
      (∫ x, exp ((a x : ℂ) * I) ∂μ)‖ ≤
      ‖z‖ * |∫ x, b x ∂μ| + ‖z‖ * (∫ x, |a x| * |b x| ∂μ) +
        ‖z‖^2 * (∫ x, (b x)^2 ∂μ) := by
  let F (u : ℂ) (x : Ω) := edgeworthDirectionalKernel (a x) (b x) u
  let phase (x : Ω) := exp ((a x : ℂ) * I)
  let q (x : Ω) := z * (b x : ℂ) * I
  let R₁ (x : Ω) := phase x * (exp (q x) - 1 - q x)
  let R₂ (x : Ω) := (phase x - 1) * q x
  have hq (x : Ω) : ‖q x‖ = ‖z‖ * |b x| := by simp [q, Real.norm_eq_abs]
  have hphase (x : Ω) : ‖phase x‖ = 1 := by simp [phase, norm_exp, mul_re]
  have hF₀ (x : Ω) : F 0 x = phase x := by simp [F, phase, edgeworthDirectionalKernel]
  have hR₁ : ∀ᵐ x ∂μ, ‖R₁ x‖ ≤ ‖z‖^2 * (b x)^2 := by
    filter_upwards [hB] with x hx
    have hq₁ : ‖q x‖ ≤ 1 := by
      rw [hq]
      exact (mul_le_of_le_one_right (norm_nonneg _) hx).trans hz
    dsimp only [R₁]
    rw [norm_mul, hphase, one_mul]
    apply (Complex.norm_exp_sub_one_sub_id_le hq₁).trans_eq
    rw [hq, mul_pow, sq_abs]
  have hR₂ : ∀ᵐ x ∂μ, ‖R₂ x‖ ≤ ‖z‖ * (|a x| * |b x|) := by
    apply Eventually.of_forall
    intro x
    have h : ‖phase x - 1‖ ≤ |a x| := by
      simpa [phase, mul_comm (a x : ℂ) I] using
        (Real.norm_exp_I_mul_ofReal_sub_one_le (x := a x))
    dsimp only [R₂]
    rw [norm_mul, hq]
    calc
      _ ≤ |a x| * (‖z‖ * |b x|) := mul_le_mul_of_nonneg_right h (by positivity)
      _ = _ := by ring
  have hb2 : Integrable (fun x => (b x)^2) μ := by
    refine Integrable.of_bound (by fun_prop) 1 (hB.mono fun x hx => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (b x)]
    exact pow_le_one₀ (abs_nonneg _) hx
  have hab : Integrable (fun x => |a x| * |b x|) μ := by
    apply haI.norm.mono' (by fun_prop)
    filter_upwards [hB] with x hx
    simp only [Real.norm_eq_abs, abs_mul, abs_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) hx
  have hI₁ : Integrable R₁ μ := (hb2.const_mul _).mono' (by dsimp [R₁, phase, q]; fun_prop) hR₁
  have hI₂ : Integrable R₂ μ := (hab.const_mul _).mono' (by dsimp [R₂, phase, q]; fun_prop) hR₂
  have hIq : Integrable q μ := by
    apply Integrable.of_bound (C := ‖z‖) (by dsimp [q]; fun_prop)
    filter_upwards [hB] with x hx
    rw [hq]
    exact mul_le_of_le_one_right (norm_nonneg _) hx
  have hEq (x : Ω) : F z x - F 0 x = (q x + R₂ x) + R₁ x := by
    rw [hF₀]
    dsimp [F, q, R₁, R₂, phase, edgeworthDirectionalKernel]
    rw [add_mul, exp_add]
    ring
  have hQ : ‖∫ x, q x ∂μ‖ = ‖z‖ * |∫ x, b x ∂μ| := by
    dsimp only [q]
    rw [integral_mul_const, integral_const_mul, integral_complex_ofReal]
    simp [Real.norm_eq_abs]
  have hR₁int : ‖∫ x, R₁ x ∂μ‖ ≤ ‖z‖^2 * (∫ x, (b x)^2 ∂μ) := by
    rw [← integral_const_mul]
    exact norm_integral_le_of_norm_le (hb2.const_mul _) hR₁
  have hR₂int : ‖∫ x, R₂ x ∂μ‖ ≤ ‖z‖ * (∫ x, |a x| * |b x| ∂μ) := by
    rw [← integral_const_mul]
    exact norm_integral_le_of_norm_le (hab.const_mul _) hR₂
  change ‖(∫ x, F z x ∂μ) - (∫ x, phase x ∂μ)‖ ≤ _
  simp_rw [← hF₀]
  rw [← integral_sub (integrable_edgeworthDirectionalKernel ha hb hB z)
    (integrable_edgeworthDirectionalKernel ha hb hB 0)]
  change ‖∫ x, F z x - F 0 x ∂μ‖ ≤ _
  simp_rw [hEq]
  have hQR : Integrable (fun x => q x + R₂ x) μ := hIq.add hI₂
  rw [integral_add hQR hI₁, integral_add hIq hI₂]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (le_of_eq hQ) hR₂int)) hR₁int)

end Hansen_PSE.Ch09.SmoothEdgeworth
