import Hansen_PSE.Ch09.Edgeworth.NormalizedGaussianDensity
import Hansen_PSE.Ch09.Edgeworth.SmoothedDiskEnvelope

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Hansen_PSE.Ch09.SmoothEdgeworth

theorem edgeworth_gaussian_kernel_integrable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {b : ℝ} (hb : 0 < b) :
    Integrable (edgeworthGaussianKernel (E := E) b) := by
  by_contra h
  have hOne := edgeworth_gaussian_kernel_integral_one (E := E) hb
  rw [integral_undef h] at hOne
  exact zero_ne_one hOne

/-- PSE Theorem 9.11. The Gaussian perturbation has a radial exponential tail, with a
constant depending only on the fixed dimension. -/
theorem edgeworth_gaussian_smoothing_tail
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {b r : ℝ} (hb : 0 < b) (hr : 0 ≤ r) :
    (edgeworthGaussianSmoothingLaw (E := E) b).real {x : E | r ≤ ‖x‖} ≤
      (2 : ℝ)^(Module.finrank ℝ E / 2 : ℝ) * Real.exp (-(r^2/(8*b))) := by
  let R := {x : E | r ≤ ‖x‖}
  let C := (2 : ℝ)^(Module.finrank ℝ E / 2 : ℝ) * Real.exp (-(r^2/(8*b)))
  change (edgeworthGaussianSmoothingLaw b).real R ≤ C
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hR : MeasurableSet R := measurableSet_le measurable_const measurable_norm
  have hb₂ : 0 < 2*b := by positivity
  have hI₁ := edgeworth_gaussian_kernel_integrable (E := E) hb
  have hI₂ := edgeworth_gaussian_kernel_integrable (E := E) hb₂
  have h₀ {q : ℝ} (hq : 0 < q) (x : E) : 0 ≤ edgeworthGaussianKernel q x := by
    dsimp [edgeworthGaussianKernel]
    positivity
  rw [edgeworthGaussianSmoothingLaw,measureReal_def,withDensity_apply _ hR,
    ← ofReal_integral_eq_lintegral_ofReal hI₁.integrableOn
      (Eventually.of_forall (h₀ hb)),
    ENNReal.toReal_ofReal (integral_nonneg fun _ => h₀ hb _)]
  have hBound (x : E) (hx : x ∈ R) : edgeworthGaussianKernel b x ≤
      C*edgeworthGaussianKernel (2*b) x := by
    have hxSq : r^2 ≤ ‖x‖^2 := pow_le_pow_left₀ hr hx 2
    have hBase : Real.pi / b = 2 * (Real.pi / (2*b)) := by field_simp [hb.ne']
    have hExp : -(‖x‖^2/(4*b)) ≤ -(r^2/(8*b)) + -(‖x‖^2/(4*(2*b))) := by
      rw [show -(‖x‖^2/(4*b)) = -(‖x‖^2/(8*b)) + -(‖x‖^2/(4*(2*b))) by
        field_simp [hb.ne']; ring]
      exact add_le_add (neg_le_neg (div_le_div_of_nonneg_right hxSq
        (show 0 ≤ 8*b by positivity))) le_rfl
    simp only [edgeworthGaussianKernel,C]
    nth_rewrite 1 [hBase]
    rw [Real.mul_rpow (by positivity) (by positivity)]
    have hExp' := Real.exp_le_exp.mpr hExp
    calc
      _ = (((2*Real.pi)^Module.finrank ℝ E)⁻¹ *
          (2 : ℝ)^(Module.finrank ℝ E / 2 : ℝ) *
          (Real.pi/(2*b))^(Module.finrank ℝ E / 2 : ℝ)) * Real.exp (-(‖x‖^2/(4*b))) := by ring
      _ ≤ (((2*Real.pi)^Module.finrank ℝ E)⁻¹ *
          (2 : ℝ)^(Module.finrank ℝ E / 2 : ℝ) *
          (Real.pi/(2*b))^(Module.finrank ℝ E / 2 : ℝ)) *
          Real.exp (-(r^2/(8*b)) + -(‖x‖^2/(4*(2*b)))) := by
            exact mul_le_mul_of_nonneg_left hExp' (by positivity)
      _ = _ := by rw [Real.exp_add]; ring
  have hI₃ := hI₂.const_mul C
  refine (setIntegral_mono_on hI₁.integrableOn hI₃.integrableOn hR hBound).trans ?_
  have h := integral_mono_measure (μ := volume.restrict R) (ν := volume)
    Measure.restrict_le_self (Eventually.of_forall (h₀ hb₂)) hI₂
  rw [integral_const_mul]
  rw [edgeworth_gaussian_kernel_integral_one hb₂] at h
  simpa only [mul_one] using mul_le_mul_of_nonneg_left h hC

/-- PSE Theorem 9.11. At the smoothing bandwidth used for the two-term expansion, the
probability of a normalized perturbation larger than n⁻² is o(n⁻¹). -/
theorem edgeworth_gaussian_smoothing_exception_rate
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] :
    Tendsto (fun n : ℕ => (n : ℝ) *
      (edgeworthGaussianSmoothingLaw (E := E) ((edgeworthSmoothingBandwidth n)^2/2)).real
        {x : E | ((n : ℝ)⁻¹)^2 ≤ ‖x‖}) atTop (𝓝 0) := by
  let D := (2 : ℝ)^(Module.finrank ℝ E / 2 : ℝ)
  have hExp : Tendsto (fun n : ℕ => (n : ℝ) * Real.exp (-((n : ℝ)^2/4))) atTop (𝓝 0) := by
    have h := tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact
      (a := 1/4) (by norm_num) (1 : ℝ)
    rw [cocompact_eq_atBot_atTop] at h
    have hN : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    refine ((h.mono_left le_sup_right).comp hN).congr fun n => ?_
    simp only [Function.comp_apply,Real.rpow_one,abs_of_nonneg (show 0 ≤ (n : ℝ) by positivity)]
    congr 1
    congr 1
    ring
  have hUpper : Tendsto (fun n : ℕ => D *((n : ℝ)*Real.exp (-((n : ℝ)^2/4)))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hExp.const_mul D
  apply squeeze_zero' (Eventually.of_forall fun n => by positivity) _ hUpper
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hN : 0 < (n : ℝ) := by exact_mod_cast hn
  have hb : 0 < (edgeworthSmoothingBandwidth n)^2/2 := by dsimp [edgeworthSmoothingBandwidth]; positivity
  have h := edgeworth_gaussian_smoothing_tail (E := E) hb
    (show 0 ≤ ((n : ℝ)⁻¹)^2 by positivity)
  have hEq : (((n : ℝ)⁻¹)^2)^2/(8*((edgeworthSmoothingBandwidth n)^2/2)) = (n : ℝ)^2/4 := by
    dsimp [edgeworthSmoothingBandwidth]
    field_simp [hN.ne']
    ring
  rw [hEq] at h
  calc
    _ ≤ (n : ℝ)*(D*Real.exp (-((n : ℝ)^2/4))) := mul_le_mul_of_nonneg_left h hN.le
    _ = _ := by ring

end Hansen_PSE.Ch09.SmoothEdgeworth
