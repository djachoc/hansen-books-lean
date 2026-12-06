import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
PSE Appendix A, Part 3: Integration, Gaussian Integral, and the Gamma Function
(Sections A.8-A.10).
-/

noncomputable section

open Set Function Filter MeasureTheory Finset Nat Asymptotics
open scoped ENNReal NNReal Topology Interval Nat

namespace Hansen_PSE.AppA

/-! ### Section A.8: Integration -/

/-- PSE Theorem A.17.
Linearity of Integration (interval form): for interval-integrable `g` and `f` on `a..b` and
constants `c, d : ℝ`, `∫ x in a..b, (c * g x + d * f x) = c * ∫ x in a..b, g x + d * ∫ x in a..b, f x`. -/
theorem theorem_A_17 {f g : ℝ → ℝ} {a b : ℝ} (c d : ℝ)
    (hg : IntervalIntegrable g volume a b) (hf : IntervalIntegrable f volume a b) :
    ∫ x in a..b, (c * g x + d * f x) = c * (∫ x in a..b, g x) + d * (∫ x in a..b, f x) := by
  rw [intervalIntegral.integral_add (hg.const_mul c) (hf.const_mul d),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- PSE Theorem A.17.
Linearity of Integration (general measure-space Bochner form). -/
theorem theorem_A_17_measure {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (c d : ℝ) (hg : Integrable g μ) (hf : Integrable f μ) :
    ∫ x, (c * g x + d * f x) ∂μ = c * (∫ x, g x ∂μ) + d * (∫ x, f x ∂μ) := by
  rw [integral_add (hg.const_mul c) (hf.const_mul d), integral_const_mul, integral_const_mul]

/-- PSE Theorem A.18.
Part 1: antiderivative of `x ^ a` for `a ≠ -1` and `x > 0`. -/
theorem theorem_A_18_part1 {a x : ℝ} (C : ℝ) (ha : a ≠ -1) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => 1 / (a + 1) * t ^ (a + 1) + C) (x ^ a) x := by
  have ha1 : a + 1 ≠ 0 := fun h => ha (by linarith)
  have hd := ((Real.hasDerivAt_rpow_const (Or.inl hx.ne') (p := a + 1)).const_mul
    (1 / (a + 1))).add_const C
  refine hd.congr_deriv ?_
  have hsub : a + 1 - 1 = a := by ring
  rw [hsub]
  field_simp [ha1]

/-- PSE Theorem A.18.
Part 2: antiderivative of `exp x` on `ℝ`. -/
theorem theorem_A_18_part2 (C x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp t + C) (Real.exp x) x := by
  simpa using (Real.hasDerivAt_exp x).add_const C

/-- PSE Theorem A.18.
Part 3: antiderivative of `1 / x` is `log |x| + C` for `x ≠ 0`. -/
theorem theorem_A_18_part3 {x : ℝ} (C : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ => Real.log |t| + C) (1 / x) x := by
  simp_rw [Real.log_abs]
  simpa [one_div] using (Real.hasDerivAt_log hx).add_const C

/-- PSE Theorem A.18.
Part 4: antiderivative of `log x` is `x * log x - x + C` for `x > 0`. -/
theorem theorem_A_18_part4 {x : ℝ} (C : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => t * Real.log t - t + C) (Real.log x) x := by
  have hd := ((Real.hasDerivAt_mul_log hx.ne').sub (hasDerivAt_id' x)).add_const C
  refine hd.congr_deriv ?_
  ring

/-- PSE Theorem A.18.
Combined indefinite antiderivative formulas for common functions. -/
theorem theorem_A_18 :
    (∀ {a x : ℝ} (C : ℝ), a ≠ -1 → 0 < x →
      HasDerivAt (fun t : ℝ => 1 / (a + 1) * t ^ (a + 1) + C) (x ^ a) x) ∧
    (∀ C x : ℝ, HasDerivAt (fun t : ℝ => Real.exp t + C) (Real.exp x) x) ∧
    (∀ {x : ℝ} (C : ℝ), x ≠ 0 → HasDerivAt (fun t : ℝ => Real.log |t| + C) (1 / x) x) ∧
    (∀ {x : ℝ} (C : ℝ), 0 < x →
      HasDerivAt (fun t : ℝ => t * Real.log t - t + C) (Real.log x) x) :=
  ⟨fun C ha hx => theorem_A_18_part1 C ha hx,
   theorem_A_18_part2,
   fun C hx => theorem_A_18_part3 C hx,
   fun C hx => theorem_A_18_part4 C hx⟩

/-- PSE Theorem A.19.
First Fundamental Theorem of Calculus: if `f` is continuous on `[a, b]` and `x ∈ (a, b)`, then
`F(u) = ∫ t in a..u, f t` has derivative `f x` at `x`. -/
theorem theorem_A_19 {f : ℝ → ℝ} {a b x : ℝ}
    (hfc : ContinuousOn f (Icc a b)) (hx : x ∈ Ioo a b) :
    HasDerivAt (fun u : ℝ => ∫ t in a..u, f t) (f x) x := by
  have hint : IntervalIntegrable f volume a x :=
    (hfc.mono (Icc_subset_Icc_right hx.2.le)).intervalIntegrable_of_Icc hx.1.le
  have hnhds : Icc a b ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
  have hmeas : StronglyMeasurableAtFilter f (𝓝 x) volume :=
    ⟨Icc a b, hnhds, hfc.aestronglyMeasurable measurableSet_Icc⟩
  have hcont : ContinuousAt f x := hfc.continuousAt hnhds
  exact intervalIntegral.integral_hasDerivAt_right hint hmeas hcont

/-- PSE Theorem A.20.
Second Fundamental Theorem of Calculus (with the mandatory integrability and continuity
hypotheses): if `a ≤ b`, `F` is continuous on `[a, b]`, `F` has derivative `f x` at every
`x ∈ (a, b)`, and `f` is interval-integrable on `a..b`, then `∫ x in a..b, f x = F b - F a`. -/
theorem theorem_A_20 {F f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hFc : ContinuousOn F (Icc a b))
    (hFd : ∀ x ∈ Ioo a b, HasDerivAt F (f x) x)
    (hf_int : IntervalIntegrable f volume a b) :
    ∫ x in a..b, f x = F b - F a :=
  intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab hFc
    (fun x hx => (hFd x hx).hasDerivWithinAt) hf_int

/-- PSE Theorem A.21.
Integration by Parts: if `u, v` are continuous on `[[a, b]]`, have derivatives `u', v'` on the
open interval between `a` and `b`, and `u', v'` are interval-integrable on `a..b`, then
`∫ x in a..b, u x * v' x = u b * v b - u a * v a - ∫ x in a..b, u' x * v x`. -/
theorem theorem_A_21 {u v u' v' : ℝ → ℝ} {a b : ℝ}
    (hu : ContinuousOn u [[a, b]]) (hv : ContinuousOn v [[a, b]])
    (huu' : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt u (u' x) x)
    (hvv' : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt v (v' x) x)
    (hu' : IntervalIntegrable u' volume a b) (hv' : IntervalIntegrable v' volume a b) :
    ∫ x in a..b, u x * v' x = u b * v b - u a * v a - ∫ x in a..b, u' x * v x :=
  intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hu hv huu' hvv' hu' hv'

/-- PSE Theorem A.22.
Leibniz Rule (measure-theoretic constant-limits version via dominated differentiation under the
integral sign). -/
theorem theorem_A_22_const_limits_measure {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F F' : ℝ → α → ℝ} {bound : α → ℝ} {x₀ : ℝ} {s : Set ℝ}
    (hs : s ∈ 𝓝 x₀)
    (hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) μ)
    (hF_int : Integrable (F x₀) μ)
    (hF'_meas : AEStronglyMeasurable (F' x₀) μ)
    (h_bound : ∀ᵐ t ∂μ, ∀ x ∈ s, |F' x t| ≤ bound t)
    (bound_integrable : Integrable bound μ)
    (h_diff : ∀ᵐ t ∂μ, ∀ x ∈ s, HasDerivAt (fun x => F x t) (F' x t) x) :
    Integrable (F' x₀) μ ∧
      HasDerivAt (fun x => ∫ t, F x t ∂μ) (∫ t, F' x₀ t ∂μ) x₀ := by
  have h_bound' : ∀ᵐ t ∂μ, ∀ x ∈ s, ‖F' x t‖ ≤ bound t := by
    simpa only [Real.norm_eq_abs] using h_bound
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas
    h_bound' bound_integrable h_diff

/-- PSE Theorem A.22.
Leibniz Rule (interval constant-limits version). -/
theorem theorem_A_22_const_limits {F F' : ℝ → ℝ → ℝ} {bound : ℝ → ℝ} {a b x₀ : ℝ} {s : Set ℝ}
    (hs : s ∈ 𝓝 x₀)
    (hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) (volume.restrict (Ι a b)))
    (hF_int : IntervalIntegrable (F x₀) volume a b)
    (hF'_meas : AEStronglyMeasurable (F' x₀) (volume.restrict (Ι a b)))
    (h_bound : ∀ᵐ t ∂volume, t ∈ Ι a b → ∀ x ∈ s, |F' x t| ≤ bound t)
    (bound_integrable : IntervalIntegrable bound volume a b)
    (h_diff : ∀ᵐ t ∂volume, t ∈ Ι a b → ∀ x ∈ s, HasDerivAt (fun x => F x t) (F' x t) x) :
    IntervalIntegrable (F' x₀) volume a b ∧
      HasDerivAt (fun x => ∫ t in a..b, F x t) (∫ t in a..b, F' x₀ t) x₀ := by
  have h_bound' : ∀ᵐ t ∂volume, t ∈ Ι a b → ∀ x ∈ s, ‖F' x t‖ ≤ bound t := by
    simpa only [Real.norm_eq_abs] using h_bound
  exact intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int
    hF'_meas h_bound' bound_integrable h_diff

private lemma hasDerivAt_leibniz_upper {f f' : ℝ → ℝ → ℝ} {y : ℝ → ℝ} {c x₀ y' : ℝ}
    (hf_cont : Continuous (Function.uncurry f))
    (hf'_cont : Continuous (Function.uncurry f'))
    (hf_deriv : ∀ x t : ℝ, HasDerivAt (fun s => f s t) (f' x t) x)
    (hy : HasDerivAt y y' x₀) :
    HasDerivAt (fun x => ∫ t in c..y x, f x t)
      (f x₀ (y x₀) * y' + ∫ t in c..y x₀, f' x₀ t) x₀ := by
  have hfx_cont : ∀ x : ℝ, Continuous (f x) := fun x =>
    hf_cont.comp (continuous_const.prodMk continuous_id)
  have hf'x_cont : ∀ x : ℝ, Continuous (f' x) := fun x =>
    hf'_cont.comp (continuous_const.prodMk continuous_id)
  -- Term 1: x ↦ ∫ t in c..y x₀, f x t
  let K₁ : Set (ℝ × ℝ) := Icc (x₀ - 1) (x₀ + 1) ×ˢ [[c, y x₀]]
  have hK₁_comp : IsCompact K₁ := isCompact_Icc.prod isCompact_uIcc
  obtain ⟨M₁, hM₁⟩ := hK₁_comp.exists_bound_of_continuousOn hf'_cont.continuousOn
  have h_term1 : HasDerivAt (fun x => ∫ t in c..y x₀, f x t) (∫ t in c..y x₀, f' x₀ t) x₀ := by
    have hs : Icc (x₀ - 1) (x₀ + 1) ∈ 𝓝 x₀ := Icc_mem_nhds (by linarith) (by linarith)
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => M₁)
      hs
      (Eventually.of_forall fun x => (hfx_cont x).aestronglyMeasurable)
      ((hfx_cont x₀).intervalIntegrable c (y x₀))
      ((hf'x_cont x₀).aestronglyMeasurable)
      (Eventually.of_forall fun t ht x hx => ?_)
      intervalIntegrable_const
      (Eventually.of_forall fun t _ x _ => hf_deriv x t)).2
    exact hM₁ (x, t) ⟨hx, uIoc_subset_uIcc ht⟩
  -- Term 2: x ↦ ∫ t in y x₀..y x, f x₀ t
  have h_term2 : HasDerivAt (fun x => ∫ t in y x₀..y x, f x₀ t) (f x₀ (y x₀) * y') x₀ := by
    exact (((hfx_cont x₀).integral_hasStrictDerivAt (y x₀) (y x₀)).hasDerivAt).comp x₀ hy
  -- Term 3: R(x) = ∫ t in y x₀..y x, (f x t - f x₀ t) has derivative 0 at x₀
  let R : ℝ → ℝ := fun x => ∫ t in y x₀..y x, (f x t - f x₀ t)
  have h_term3 : HasDerivAt R 0 x₀ := by
    have hRx₀ : R x₀ = 0 := by simp [R]
    rw [hasDerivAt_iff_isLittleO, hRx₀]
    simp only [smul_zero, sub_zero]
    let K₂ : Set (ℝ × ℝ) := Icc (x₀ - 1) (x₀ + 1) ×ˢ Icc (y x₀ - 1) (y x₀ + 1)
    have hK₂_comp : IsCompact K₂ := isCompact_Icc.prod isCompact_Icc
    obtain ⟨B, hB⟩ := hK₂_comp.exists_bound_of_continuousOn hf'_cont.continuousOn
    have hB0 : 0 ≤ B := le_trans (norm_nonneg _)
      (hB (x₀, y x₀) ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    have hy_cont : Tendsto (fun x => |y x - y x₀|) (𝓝 x₀) (𝓝 0) := by
      have h := (hy.continuousAt.tendsto.sub_const (y x₀)).abs
      simpa using h
    have hδ_pos : 0 < ε / (B + 1) := div_pos hε (by linarith)
    have hy_small : ∀ᶠ x in 𝓝 x₀, |y x - y x₀| < min 1 (ε / (B + 1)) :=
      hy_cont.eventually (gt_mem_nhds (lt_min zero_lt_one hδ_pos))
    filter_upwards [Ioo_mem_nhds (by linarith : x₀ - 1 < x₀) (by linarith : x₀ < x₀ + 1),
      hy_small] with x hx hyx
    have hyx1 : |y x - y x₀| ≤ 1 := le_of_lt (lt_of_lt_of_le hyx (min_le_left _ _))
    have hyxε : |y x - y x₀| ≤ ε / (B + 1) := le_of_lt (lt_of_lt_of_le hyx (min_le_right _ _))
    have h_mvt : ∀ t ∈ Ι (y x₀) (y x), ‖f x t - f x₀ t‖ ≤ B * ‖x - x₀‖ := by
      intro t ht
      have ht_uIcc : t ∈ [[y x₀, y x]] := uIoc_subset_uIcc ht
      have ht_Icc : t ∈ Icc (y x₀ - 1) (y x₀ + 1) := by
        rcases le_total (y x₀) (y x) with hle | hle
        · rw [uIcc_of_le hle] at ht_uIcc
          have h1 := abs_le.mp hyx1
          exact ⟨by linarith [ht_uIcc.1, h1.1], by linarith [ht_uIcc.2, h1.2]⟩
        · rw [uIcc_of_ge hle] at ht_uIcc
          have h1 := abs_le.mp hyx1
          exact ⟨by linarith [ht_uIcc.1, h1.1], by linarith [ht_uIcc.2, h1.2]⟩
      refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun s => f s t) (f' := fun s => f' s t) (s := Icc (x₀ - 1) (x₀ + 1))
        (fun s hs => (hf_deriv s t).hasDerivWithinAt)
        (fun s hs => hB (s, t) ⟨hs, ht_Icc⟩)
        (convex_Icc _ _) ⟨by linarith, by linarith⟩ ⟨hx.1.le, hx.2.le⟩
    have hR_le : ‖R x‖ ≤ (B * ‖x - x₀‖) * |y x - y x₀| :=
      intervalIntegral.norm_integral_le_of_norm_le_const h_mvt
    calc ‖R x‖
      _ ≤ (B * ‖x - x₀‖) * |y x - y x₀| := hR_le
      _ = (B * |y x - y x₀|) * ‖x - x₀‖ := by ring
      _ ≤ ((B + 1) * (ε / (B + 1))) * ‖x - x₀‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have h1 : B * |y x - y x₀| ≤ (B + 1) * |y x - y x₀| :=
          mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        exact h1.trans (mul_le_mul_of_nonneg_left hyxε (by linarith))
      _ = ε * ‖x - x₀‖ := by
        have hB1 : B + 1 ≠ 0 := by linarith
        congr 1
        field_simp [hB1]
  -- Combine Terms 1, 2, 3
  have hsum := h_term1.fun_add (h_term2.fun_add h_term3)
  refine (hsum.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)).congr_deriv (by ring)
  dsimp only [R]
  have hi1 : IntervalIntegrable (f x) volume c (y x₀) := (hfx_cont x).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (f x) volume (y x₀) (y x) := (hfx_cont x).intervalIntegrable _ _
  have hi0 : IntervalIntegrable (f x₀) volume (y x₀) (y x) := (hfx_cont x₀).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hi2 hi0]
  have hadj := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  linarith

/-- PSE Theorem A.22.
Leibniz Rule (variable-limits version): if `f` and `∂_x f = f'` are jointly continuous and
`a, b` are differentiable at `x₀`, then
`(d/dx) ∫_{a(x)}^{b(x)} f(x, t) dt = f(x₀, b(x₀)) b'(x₀) - f(x₀, a(x₀)) a'(x₀) + ∫_{a(x₀)}^{b(x₀)} f'(x₀, t) dt`. -/
theorem theorem_A_22_var_limits {f f' : ℝ → ℝ → ℝ} {a b : ℝ → ℝ} {x₀ a' b' : ℝ}
    (hf_cont : Continuous (Function.uncurry f))
    (hf'_cont : Continuous (Function.uncurry f'))
    (hf_deriv : ∀ x t : ℝ, HasDerivAt (fun s => f s t) (f' x t) x)
    (ha : HasDerivAt a a' x₀) (hb : HasDerivAt b b' x₀) :
    HasDerivAt (fun x => ∫ t in a x..b x, f x t)
      (f x₀ (b x₀) * b' - f x₀ (a x₀) * a' + ∫ t in a x₀..b x₀, f' x₀ t) x₀ := by
  have hb_up := hasDerivAt_leibniz_upper (c := a x₀) hf_cont hf'_cont hf_deriv hb
  have ha_up := hasDerivAt_leibniz_upper (c := a x₀) hf_cont hf'_cont hf_deriv ha
  have hfx_cont : ∀ x : ℝ, Continuous (f x) := fun x =>
    hf_cont.comp (continuous_const.prodMk continuous_id)
  have hdiff := hb_up.fun_sub ha_up
  refine (hdiff.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)).congr_deriv ?_
  · have hi1 : IntervalIntegrable (f x) volume (a x₀) (a x) := (hfx_cont x).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (f x) volume (a x) (b x) := (hfx_cont x).intervalIntegrable _ _
    have hadj := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    linarith
  · rw [intervalIntegral.integral_same]
    ring

/-- PSE Theorem A.22.
Combined Leibniz Rule (variable limits under joint continuity, and constant limits under integrable
domination). -/
theorem theorem_A_22 :
    (∀ {f f' : ℝ → ℝ → ℝ} {a b : ℝ → ℝ} {x₀ a' b' : ℝ},
      Continuous (Function.uncurry f) → Continuous (Function.uncurry f') →
      (∀ x t : ℝ, HasDerivAt (fun s => f s t) (f' x t) x) →
      HasDerivAt a a' x₀ → HasDerivAt b b' x₀ →
      HasDerivAt (fun x => ∫ t in a x..b x, f x t)
        (f x₀ (b x₀) * b' - f x₀ (a x₀) * a' + ∫ t in a x₀..b x₀, f' x₀ t) x₀) ∧
    (∀ {F F' : ℝ → ℝ → ℝ} {bound : ℝ → ℝ} {a b x₀ : ℝ} {s : Set ℝ},
      s ∈ 𝓝 x₀ →
      (∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) (volume.restrict (Ι a b))) →
      IntervalIntegrable (F x₀) volume a b →
      AEStronglyMeasurable (F' x₀) (volume.restrict (Ι a b)) →
      (∀ᵐ t ∂volume, t ∈ Ι a b → ∀ x ∈ s, |F' x t| ≤ bound t) →
      IntervalIntegrable bound volume a b →
      (∀ᵐ t ∂volume, t ∈ Ι a b → ∀ x ∈ s, HasDerivAt (fun x => F x t) (F' x t) x) →
      IntervalIntegrable (F' x₀) volume a b ∧
        HasDerivAt (fun x => ∫ t in a..b, F x t) (∫ t in a..b, F' x₀ t) x₀) :=
  ⟨fun hfc hf'c hfd ha hb => theorem_A_22_var_limits hfc hf'c hfd ha hb,
   fun hs hFm hFi hF'm hb hbi hd => theorem_A_22_const_limits hs hFm hFi hF'm hb hbi hd⟩

/-- PSE Theorem A.23.
Fubini's Theorem: on σ-finite measure spaces, if `uncurry f` is jointly integrable with respect to
`μ.prod ν`, then the two iterated integrals coincide. -/
theorem theorem_A_23 {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {f : α → β → ℝ} (hf : Integrable (Function.uncurry f) (μ.prod ν)) :
    (∫ y, ∫ x, f x y ∂μ ∂ν) = ∫ x, ∫ y, f x y ∂ν ∂μ :=
  (MeasureTheory.integral_integral_swap hf).symm

/-- PSE Theorem A.23.
Tonelli's Theorem companion for nonnegative measurable functions (`ℝ≥0∞` lintegral). -/
theorem theorem_A_23_tonelli {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {f : α × β → ℝ≥0∞} (hf : AEMeasurable f (μ.prod ν)) :
    ∫⁻ z, f z ∂(μ.prod ν) = ∫⁻ x, ∫⁻ y, f (x, y) ∂ν ∂μ :=
  MeasureTheory.lintegral_prod f hf

/-- PSE Theorem A.24.
Fatou's Lemma: for any sequence of `AEMeasurable` nonnegative extended-real functions `f n`,
`∫⁻ x, liminf f_n(x) ∂μ ≤ liminf (∫⁻ x, f_n(x) ∂μ)`. -/
theorem theorem_A_24 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℝ≥0∞} (hf : ∀ n : ℕ, AEMeasurable (f n) μ) :
    ∫⁻ x, liminf (fun n => f n x) atTop ∂μ ≤ liminf (fun n => ∫⁻ x, f n x ∂μ) atTop :=
  MeasureTheory.lintegral_liminf_le' hf

/-- PSE Theorem A.25.
Monotone Convergence Theorem (`ℝ≥0∞` Lebesgue form): if `f n` is an a.e.-measurable, a.e.-monotone
sequence converging a.e. to `F`, then `∫⁻ f n ∂μ → ∫⁻ F ∂μ`. -/
theorem theorem_A_25 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℝ≥0∞} {F : α → ℝ≥0∞}
    (hf : ∀ n : ℕ, AEMeasurable (f n) μ)
    (h_mono : ∀ᵐ x ∂μ, Monotone fun n => f n x)
    (h_lim : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (F x))) :
    Tendsto (fun n => ∫⁻ x, f n x ∂μ) atTop (𝓝 (∫⁻ x, F x ∂μ)) :=
  MeasureTheory.lintegral_tendsto_of_tendsto_of_monotone hf h_mono h_lim

/-- PSE Theorem A.25.
Monotone Convergence Theorem (real Bochner form under integrability). -/
theorem theorem_A_25_bochner {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℝ} {F : α → ℝ}
    (hf_int : ∀ n : ℕ, Integrable (f n) μ) (hF_int : Integrable F μ)
    (h_mono : ∀ᵐ x ∂μ, Monotone fun n => f n x)
    (h_lim : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (F x))) :
    Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 (∫ x, F x ∂μ)) :=
  MeasureTheory.integral_tendsto_of_tendsto_of_monotone hf_int hF_int h_mono h_lim

/-- PSE Theorem A.26.
Dominated Convergence Theorem: if `F n` are a.e.-strongly measurable, `|F n x| ≤ g x` a.e. for an
integrable `g`, and `F n → f` a.e., then `f` is integrable and `∫ F n ∂μ → ∫ f ∂μ`. -/
theorem theorem_A_26 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : ℕ → α → ℝ} {f g : α → ℝ}
    (hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) μ)
    (hg_int : Integrable g μ)
    (h_dom : ∀ n : ℕ, ∀ᵐ x ∂μ, |F n x| ≤ g x)
    (h_lim : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    Integrable f μ ∧ Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
  have h_dom_norm : ∀ n : ℕ, ∀ᵐ x ∂μ, ‖F n x‖ ≤ g x := by
    simpa only [Real.norm_eq_abs] using h_dom
  have hf_meas : AEStronglyMeasurable f μ := aestronglyMeasurable_of_tendsto_ae atTop hF_meas h_lim
  have hf_le : ∀ᵐ x ∂μ, ‖f x‖ ≤ g x := by
    filter_upwards [ae_all_iff.mpr h_dom_norm, h_lim] with x hx hlim
    exact le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hlim) (Eventually.of_forall hx)
  exact ⟨hg_int.mono' hf_meas hf_le,
    MeasureTheory.tendsto_integral_of_dominated_convergence g hF_meas hg_int h_dom_norm h_lim⟩

/-! ### Section A.9: Gaussian Integral -/

/-- PSE Theorem A.27.
Gaussian Integral: `∫_{-∞}^{∞} exp(-x^2) dx = √π`. -/
theorem theorem_A_27 :
    (∫ x : ℝ, Real.exp (-x ^ 2)) = Real.sqrt Real.pi := by
  simpa using integral_gaussian (1 : ℝ)

/-! ### Section A.10: Gamma Function -/

/-- PSE Theorem A.28.
Part 1: for every positive integer `n ≥ 1`, `Γ(n) = (n - 1)!`. -/
theorem theorem_A_28_part1 {n : ℕ} (hn : 1 ≤ n) :
    Real.Gamma (n : ℝ) = ((n - 1)! : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using Real.Gamma_nat_eq_factorial k

/-- PSE Theorem A.28.
Part 2: for `x > 1`, `Γ(x) = (x - 1) * Γ(x - 1)`. -/
theorem theorem_A_28_part2 {x : ℝ} (hx : 1 < x) :
    Real.Gamma x = (x - 1) * Real.Gamma (x - 1) := by
  have hx1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx.ne'
  have h := Real.Gamma_add_one hx1
  rwa [sub_add_cancel] at h

/-- PSE Theorem A.28.
Part 3 (corrected from `β ^ (-α)` to `β ^ (-x)`): for `x > 0` and `β > 0`,
`∫_{0}^{∞} t ^ (x - 1) * exp (-β * t) dt = β ^ (-x) * Γ(x)`. -/
theorem theorem_A_28_part3 {x β : ℝ} (hx : 0 < x) (hβ : 0 < β) :
    (∫ t in Ioi (0 : ℝ), t ^ (x - 1) * Real.exp (-β * t)) = β ^ (-x) * Real.Gamma x := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi hx hβ
  have hneg : ∀ t : ℝ, -β * t = -(β * t) := fun t => neg_mul β t
  simp_rw [hneg]
  rw [h, one_div, Real.inv_rpow hβ.le, Real.rpow_neg hβ.le]

/-- PSE Theorem A.28.
Part 4: `Γ(1) = 1`. -/
theorem theorem_A_28_part4 :
    Real.Gamma 1 = 1 :=
  Real.Gamma_one

/-- PSE Theorem A.28.
Part 5: `Γ(1 / 2) = √π`. -/
theorem theorem_A_28_part5 :
    Real.Gamma (1 / 2) = Real.sqrt Real.pi :=
  Real.Gamma_one_half_eq

-- Key convexity sandwich on `log (Gamma (u + r))` for `u ≥ 2` and `r ∈ [0, 1)` derived from
-- Bohr-Mollerup log-convexity `Real.convexOn_log_Gamma`.
private lemma log_gamma_add_fract_bounds {u r : ℝ} (hu : 2 ≤ u) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Real.log (Real.Gamma u) + r * Real.log (u - 1) ≤ Real.log (Real.Gamma (u + r)) ∧
      Real.log (Real.Gamma (u + r)) ≤ Real.log (Real.Gamma u) + r * Real.log u := by
  have hu_pos : 0 < u := by linarith
  have hu1_pos : 0 < u - 1 := by linarith
  have hur_pos : 0 < u + r := by linarith
  have hconv := Real.convexOn_log_Gamma
  have hg_succ : ∀ z : ℝ, 0 < z →
      Real.log (Real.Gamma (z + 1)) = Real.log z + Real.log (Real.Gamma z) := by
    intro z hz
    rw [Real.Gamma_add_one hz.ne', Real.log_mul hz.ne' (Real.Gamma_pos_of_pos hz).ne']
  constructor
  · -- Lower bound via u = (1 / (1 + r)) * (u + r) + (r / (1 + r)) * (u - 1)
    have h1r : 0 < 1 + r := by linarith
    have ha : 0 ≤ 1 / (1 + r) := by positivity
    have hb : 0 ≤ r / (1 + r) := by positivity
    have hab : 1 / (1 + r) + r / (1 + r) = 1 := by field_simp [h1r.ne']
    have hcomb : (1 / (1 + r)) • (u + r) + (r / (1 + r)) • (u - 1) = u := by
      simp only [smul_eq_mul]
      field_simp [h1r.ne']
      ring
    have hle := hconv.2 hur_pos hu1_pos ha hb hab
    rw [hcomb] at hle
    simp only [Function.comp_apply, smul_eq_mul] at hle
    have hmul := mul_le_mul_of_nonneg_left hle h1r.le
    have hsimp : (1 + r) * (1 / (1 + r) * Real.log (Real.Gamma (u + r)) +
        r / (1 + r) * Real.log (Real.Gamma (u - 1))) =
        Real.log (Real.Gamma (u + r)) + r * Real.log (Real.Gamma (u - 1)) := by
      field_simp [h1r.ne']
    rw [hsimp] at hmul
    have hgu : Real.log (Real.Gamma u) = Real.log (u - 1) + Real.log (Real.Gamma (u - 1)) := by
      have h := hg_succ (u - 1) hu1_pos
      rwa [sub_add_cancel] at h
    have hgu' : Real.log (Real.Gamma (u - 1)) = Real.log (Real.Gamma u) - Real.log (u - 1) := by
      linarith
    rw [hgu'] at hmul
    nlinarith
  · -- Upper bound via u + r = (1 - r) * u + r * (u + 1)
    have ha : 0 ≤ 1 - r := by linarith
    have hab : (1 - r) + r = 1 := by ring
    have hcomb : (1 - r) • u + r • (u + 1) = u + r := by
      simp only [smul_eq_mul]; ring
    have hle := hconv.2 hu_pos (by linarith : (0 : ℝ) < u + 1) ha hr0 hab
    rw [hcomb] at hle
    simp only [Function.comp_apply, smul_eq_mul] at hle
    rw [hg_succ u hu_pos] at hle
    nlinarith

private lemma gamma_ratio_tendsto_fract {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (fun u : ℝ => Real.Gamma (u + r) / (Real.Gamma u * u ^ r)) atTop (𝓝 1) := by
  have h_lower : Tendsto (fun u : ℝ => ((u - 1) / u) ^ r) atTop (𝓝 1) := by
    have h1 : Tendsto (fun u : ℝ => 1 - u⁻¹) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub tendsto_inv_atTop_zero
    rw [sub_zero] at h1
    have h2 : Tendsto (fun u : ℝ => (1 - u⁻¹) ^ r) atTop (𝓝 ((1 : ℝ) ^ r)) :=
      (Real.continuousAt_rpow_const 1 r (Or.inl one_ne_zero)).tendsto.comp h1
    rw [Real.one_rpow] at h2
    refine h2.congr' ?_
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with u (hu : 0 < u)
    congr 1
    field_simp [hu.ne']
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lower tendsto_const_nhds ?_ ?_
  · filter_upwards [Ici_mem_atTop (2 : ℝ)] with u (hu : 2 ≤ u)
    have hu_pos : 0 < u := by linarith
    have hu1_pos : 0 < u - 1 := by linarith
    have hur_pos : 0 < u + r := by linarith
    have hbd := (log_gamma_add_fract_bounds hu hr0 hr1).1
    have hratio_pos : 0 < Real.Gamma (u + r) / (Real.Gamma u * u ^ r) := by positivity
    have hbase_pos : 0 < ((u - 1) / u) ^ r := Real.rpow_pos_of_pos (div_pos hu1_pos hu_pos) r
    rw [← Real.log_le_log_iff hbase_pos hratio_pos,
      Real.log_rpow (div_pos hu1_pos hu_pos), Real.log_div hu1_pos.ne' hu_pos.ne',
      Real.log_div (Real.Gamma_pos_of_pos hur_pos).ne' (by positivity),
      Real.log_mul (Real.Gamma_pos_of_pos hu_pos).ne' (Real.rpow_pos_of_pos hu_pos r).ne',
      Real.log_rpow hu_pos]
    linarith
  · filter_upwards [Ici_mem_atTop (2 : ℝ)] with u (hu : 2 ≤ u)
    have hu_pos : 0 < u := by linarith
    have hur_pos : 0 < u + r := by linarith
    have hbd := (log_gamma_add_fract_bounds hu hr0 hr1).2
    have hratio_pos : 0 < Real.Gamma (u + r) / (Real.Gamma u * u ^ r) := by positivity
    rw [← Real.log_le_log_iff hratio_pos zero_lt_one, Real.log_one,
      Real.log_div (Real.Gamma_pos_of_pos hur_pos).ne' (by positivity),
      Real.log_mul (Real.Gamma_pos_of_pos hu_pos).ne' (Real.rpow_pos_of_pos hu_pos r).ne',
      Real.log_rpow hu_pos]
    linarith

private lemma gamma_ratio_tendsto_nat :
    ∀ k : ℕ, Tendsto (fun u : ℝ => Real.Gamma (u + (k : ℝ)) / (Real.Gamma u * u ^ (k : ℝ)))
      atTop (𝓝 1)
  | 0 => by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with u (hu : 0 < u)
    have hgu : Real.Gamma u ≠ 0 := (Real.Gamma_pos_of_pos hu).ne'
    simp [hgu]
  | k + 1 => by
    have ih := gamma_ratio_tendsto_nat k
    have hlin : Tendsto (fun u : ℝ => 1 + (k : ℝ) * u⁻¹) atTop (𝓝 (1 + (k : ℝ) * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_atTop_zero)
    rw [mul_zero, add_zero] at hlin
    have hmul := ih.mul hlin
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with u (hu : 0 < u)
    have hu0 : u ≠ 0 := hu.ne'
    have huk : 0 < u + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hgu : Real.Gamma u ≠ 0 := (Real.Gamma_pos_of_pos hu).ne'
    push_cast
    rw [← add_assoc, Real.Gamma_add_one huk.ne', Real.rpow_add hu, Real.rpow_one]
    field_simp [hu0, hgu]

private lemma gamma_ratio_tendsto_nonneg {y : ℝ} (hy : 0 ≤ y) :
    Tendsto (fun u : ℝ => Real.Gamma (u + y) / (Real.Gamma u * u ^ y)) atTop (𝓝 1) := by
  let k : ℕ := ⌊y⌋₊
  let r : ℝ := y - (k : ℝ)
  have hr0 : 0 ≤ r := sub_nonneg.mpr (Nat.floor_le hy)
  have hr1 : r < 1 := by
    dsimp only [r, k]
    linarith [Nat.lt_floor_add_one y]
  have hy_eq : y = r + (k : ℝ) := by dsimp only [r]; ring
  rw [hy_eq]
  have h1 := gamma_ratio_tendsto_fract hr0 hr1
  have h2 := (gamma_ratio_tendsto_nat k).comp (tendsto_atTop_add_const_right atTop r tendsto_id)
  have h3 : Tendsto (fun u : ℝ => ((u + r) / u) ^ (k : ℝ)) atTop (𝓝 1) := by
    have ha : Tendsto (fun u : ℝ => 1 + r * u⁻¹) atTop (𝓝 (1 + r * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_atTop_zero)
    rw [mul_zero, add_zero] at ha
    have hb := (Real.continuousAt_rpow_const 1 (k : ℝ) (Or.inl one_ne_zero)).tendsto.comp ha
    rw [Real.one_rpow] at hb
    refine hb.congr' ?_
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with u (hu : 0 < u)
    dsimp only [Function.comp_apply]
    congr 1
    field_simp [hu.ne']
  have hprod := (h1.mul h2).mul h3
  simp only [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [Ioi_mem_atTop (1 : ℝ)] with u (hu : 1 < u)
  have hu_pos : 0 < u := by linarith
  have hur_pos : 0 < u + r := by linarith
  have hgu : Real.Gamma u ≠ 0 := (Real.Gamma_pos_of_pos hu_pos).ne'
  have hgur : Real.Gamma (u + r) ≠ 0 := (Real.Gamma_pos_of_pos hur_pos).ne'
  have hur_k : (u + r) ^ (k : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hur_pos _).ne'
  have hu_r : u ^ r ≠ 0 := (Real.rpow_pos_of_pos hu_pos _).ne'
  have hu_k : u ^ (k : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hu_pos _).ne'
  dsimp only [Function.comp_apply, id_eq]
  rw [← add_assoc, Real.rpow_add hu_pos, Real.div_rpow hur_pos.le hu_pos.le]
  field_simp [hgu, hgur, hur_k, hu_r, hu_k]

/-- PSE Theorem A.28.
Real-variable asymptotic ratio `lim_{u → ∞} Γ(u + x) / (Γ(u) * u ^ x) = 1` for all `x : ℝ`. -/
theorem theorem_A_28_part6_real (x : ℝ) :
    Tendsto (fun u : ℝ => Real.Gamma (u + x) / (Real.Gamma u * u ^ x)) atTop (𝓝 1) := by
  rcases le_or_gt 0 x with hx | hx
  · exact gamma_ratio_tendsto_nonneg hx
  · let y : ℝ := -x
    have hy : 0 ≤ y := by dsimp [y]; linarith
    have h1 := (gamma_ratio_tendsto_nonneg hy).comp
      (tendsto_atTop_add_const_right atTop (-y) tendsto_id)
    have hinv := h1.inv₀ one_ne_zero
    rw [inv_one] at hinv
    have hpow : Tendsto (fun u : ℝ => ((u - y) / u) ^ x) atTop (𝓝 1) := by
      have ha : Tendsto (fun u : ℝ => 1 - y * u⁻¹) atTop (𝓝 (1 - y * 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_inv_atTop_zero)
      rw [mul_zero, sub_zero] at ha
      have hb := (Real.continuousAt_rpow_const 1 x (Or.inl one_ne_zero)).tendsto.comp ha
      rw [Real.one_rpow] at hb
      refine hb.congr' ?_
      filter_upwards [Ioi_mem_atTop (0 : ℝ)] with u (hu : 0 < u)
      dsimp only [Function.comp_apply]
      congr 1
      field_simp [hu.ne']
    have hprod := hinv.mul hpow
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [Ioi_mem_atTop (y + 1)] with u (hu : y + 1 < u)
    have hu_pos : 0 < u := by linarith
    have huy_pos : 0 < u - y := by linarith
    have hgu : Real.Gamma u ≠ 0 := (Real.Gamma_pos_of_pos hu_pos).ne'
    have hguy : Real.Gamma (u - y) ≠ 0 := (Real.Gamma_pos_of_pos huy_pos).ne'
    have hu_x : u ^ x ≠ 0 := (Real.rpow_pos_of_pos hu_pos _).ne'
    have huy_x : (u - y) ^ x ≠ 0 := (Real.rpow_pos_of_pos huy_pos _).ne'
    dsimp only [Function.comp_apply, id_eq, y] at *
    simp only [neg_neg, sub_neg_eq_add] at *
    have hux_y : u + x + -x = u := by ring
    rw [hux_y, Real.div_rpow huy_pos.le hu_pos.le, Real.rpow_neg huy_pos.le]
    field_simp [hgu, hu_x, hguy, huy_x]

/-- PSE Theorem A.28.
Part 6: `lim_{n → ∞} Γ(n + x) / (Γ(n) * n ^ x) = 1` for every `x : ℝ`. -/
theorem theorem_A_28_part6 (x : ℝ) :
    Tendsto (fun n : ℕ => Real.Gamma ((n : ℝ) + x) / (Real.Gamma (n : ℝ) * (n : ℝ) ^ x))
      atTop (𝓝 1) :=
  (theorem_A_28_part6_real x).comp tendsto_natCast_atTop_atTop

/-- PSE Theorem A.28.
Part 7 (Legendre's Duplication Formula):
`Γ(x) * Γ(x + 1 / 2) = 2 ^ (1 - 2 * x) * √π * Γ(2 * x)`. -/
theorem theorem_A_28_part7 (x : ℝ) :
    Real.Gamma x * Real.Gamma (x + 1 / 2) =
      (2 : ℝ) ^ (1 - 2 * x) * Real.sqrt Real.pi * Real.Gamma (2 * x) := by
  rw [Real.Gamma_mul_Gamma_add_half x]
  ring

private lemma robbins_log_stirling_bounds {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ Real.log (Stirling.stirlingSeq n) - Real.log (Real.sqrt Real.pi) ∧
      Real.log (Stirling.stirlingSeq n) - Real.log (Real.sqrt Real.pi) ≤ 1 / (12 * (n : ℝ)) := by
  have hn0 : n ≠ 0 := by omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hseq_pos : 0 < Stirling.stirlingSeq (m + 1) := Stirling.stirlingSeq'_pos m
  constructor
  · exact sub_nonneg.mpr (Real.log_le_log hpi_pos (Stirling.sqrt_pi_le_stirlingSeq hn0))
  · let f : ℕ → ℝ := fun k => Real.log (Stirling.stirlingSeq (m + 1 + k))
    let g : ℕ → ℝ := fun k => 1 / (12 * ((m + 1 + k : ℕ) : ℝ))
    have hstep : ∀ N : ℕ, f 0 - f N ≤ 1 / (12 * ((m + 1 : ℕ) : ℝ)) := by
      intro N
      have hsum : ∑ k ∈ Finset.range N, (f k - f (k + 1)) ≤
          ∑ k ∈ Finset.range N, (g k - g (k + 1)) := by
        refine Finset.sum_le_sum fun k _ => ?_
        have hs := Stirling.log_stirlingSeq_sdiff_le (m + 1 + k)
        have hgk : g k - g (k + 1) =
            1 / (12 * ((m + 1 + k : ℕ) : ℝ) * (((m + 1 + k : ℕ) : ℝ) + 1)) := by
          dsimp only [g]
          have h1 : ((m + 1 + k : ℕ) : ℝ) ≠ 0 := by positivity
          have h2 : ((m + 1 + (k + 1) : ℕ) : ℝ) = ((m + 1 + k : ℕ) : ℝ) + 1 := by
            push_cast; ring
          rw [h2]
          have h3 : ((m + 1 + k : ℕ) : ℝ) + 1 ≠ 0 := by positivity
          field_simp [h1, h3]
          ring
        dsimp only [f]
        have hidx : m + 1 + (k + 1) = m + 1 + k + 1 := by omega
        rw [hidx, hgk]
        exact hs
      rw [Finset.sum_range_sub', Finset.sum_range_sub'] at hsum
      have hgN : 0 ≤ g N := by dsimp [g]; positivity
      have hg0 : g 0 = 1 / (12 * ((m + 1 : ℕ) : ℝ)) := by simp [g]
      linarith
    have hlim : Tendsto (fun N : ℕ => f 0 - f N) atTop
        (𝓝 (f 0 - Real.log (Real.sqrt Real.pi))) := by
      refine tendsto_const_nhds.sub ?_
      have ht := Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat (m + 1))
      have hlog := (Real.continuousAt_log hpi_pos.ne').tendsto.comp ht
      refine hlog.congr fun N => ?_
      simp [f, add_comm]
    have hle := le_of_tendsto hlim (Eventually.of_forall hstep)
    simpa [f] using hle

private lemma log_one_add_quad_bounds {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 2 ≤ Real.log (1 + u) ∧ Real.log (1 + u) ≤ u := by
  have h1u : 0 < 1 + u := by linarith
  constructor
  · have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1u)
    rw [Real.log_inv] at hinv
    have halg : u - u ^ 2 ≤ 1 - (1 + u)⁻¹ := by
      have hprod : (u - u ^ 2) * (1 + u) ≤ (1 - (1 + u)⁻¹) * (1 + u) := by
        have heq : (1 - (1 + u)⁻¹) * (1 + u) = u := by field_simp [h1u.ne']; ring
        rw [heq]
        nlinarith [sq_nonneg u]
      exact le_of_mul_le_mul_right hprod h1u
    linarith
  · linarith [Real.log_le_sub_one_of_pos h1u]

/-- PSE Theorem A.28.
Part 8 (Stirling's Approximation, relative error `O(1 / x)` form):
`Γ(x + 1) / (√(2πx) * (x / e) ^ x) - 1 = O(1 / x)` as `x → ∞`. -/
theorem theorem_A_28_part8_div :
    (fun x : ℝ =>
      Real.Gamma (x + 1) / (Real.sqrt (2 * Real.pi * x) * (x / Real.exp 1) ^ x) - 1)
      =O[atTop] (fun x : ℝ => 1 / x) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨6 * Real.exp 3, ?_⟩
  filter_upwards [Ici_mem_atTop (2 : ℝ)] with x (hx : 2 ≤ x)
  have hx_pos : 0 < x := by linarith
  let n : ℕ := ⌊x⌋₊
  have hn2 : 2 ≤ n := Nat.le_floor hx
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let t : ℝ := x - (n : ℝ)
  have ht0 : 0 ≤ t := sub_nonneg.mpr (Nat.floor_le hx_pos.le)
  have ht1 : t < 1 := by
    dsimp only [t, n]
    linarith [Nat.lt_floor_add_one x]
  have hx_eq : x = (n : ℝ) + t := by dsimp only [t]; ring
  -- Define S(y) = log (√(2πy) * (y / e) ^ y)
  let S : ℝ → ℝ := fun y => (y + 1 / 2) * Real.log y - y + 1 / 2 * Real.log (2 * Real.pi)
  have hS_exp : ∀ y : ℝ, 0 < y →
      Real.log (Real.sqrt (2 * Real.pi * y) * (y / Real.exp 1) ^ y) = S y := by
    intro y hy
    have h2pi : 0 < 2 * Real.pi := by positivity
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_sqrt (by positivity), Real.log_mul h2pi.ne' hy.ne',
      Real.log_rpow (div_pos hy (Real.exp_pos 1)),
      Real.log_div hy.ne' (Real.exp_pos 1).ne', Real.log_exp]
    dsimp only [S]
    ring
  -- Integer Stirling error δ_n
  have h_rob := robbins_log_stirling_bounds hn1
  have h_stirl_n : Real.log (Stirling.stirlingSeq n) - Real.log (Real.sqrt Real.pi) =
      Real.log (Real.Gamma ((n : ℝ) + 1)) - S (n : ℝ) := by
    dsimp only [S]
    rw [Stirling.log_stirlingSeq_formula n, ← Real.Gamma_nat_eq_factorial n,
      Real.log_sqrt Real.pi_pos.le,
      Real.log_mul two_ne_zero hn_pos.ne',
      Real.log_div hn_pos.ne' (Real.exp_pos 1).ne', Real.log_exp,
      Real.log_mul two_ne_zero Real.pi_pos.ne']
    ring
  rw [h_stirl_n] at h_rob
  -- Convexity sandwich at u = n + 1, r = t
  have hu2 : (2 : ℝ) ≤ (n : ℝ) + 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    linarith
  have h_conv := log_gamma_add_fract_bounds hu2 ht0 ht1
  have hur_eq : (n : ℝ) + 1 + t = x + 1 := by linarith [hx_eq]
  have hu1_eq : (n : ℝ) + 1 - 1 = (n : ℝ) := by ring
  rw [hur_eq, hu1_eq] at h_conv
  -- Gap between upper and lower convexity bounds
  have h_gap : t * Real.log ((n : ℝ) + 1) - t * Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
    have hlog1 : Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) = Real.log (1 + 1 / (n : ℝ)) := by
      rw [← Real.log_div (by positivity) hn_pos.ne']
      congr 1; field_simp [hn_pos.ne']
    have hle1 : Real.log (1 + 1 / (n : ℝ)) ≤ 1 / (n : ℝ) :=
      (log_one_add_quad_bounds (by positivity)).2
    have h1n_ge1 : (1 : ℝ) ≤ 1 + 1 / (n : ℝ) := by linarith [div_pos zero_lt_one hn_pos]
    calc t * Real.log ((n : ℝ) + 1) - t * Real.log (n : ℝ)
      _ = t * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) := by ring
      _ = t * Real.log (1 + 1 / (n : ℝ)) := by rw [hlog1]
      _ ≤ 1 * (1 / (n : ℝ)) := mul_le_mul ht1.le hle1 (Real.log_nonneg h1n_ge1) zero_le_one
      _ = 1 / (n : ℝ) := one_mul _
  -- Compare S n + t * log n with S x
  have h_Sdiff_eq : S (n : ℝ) + t * Real.log (n : ℝ) - S x =
      t - ((n : ℝ) + t + 1 / 2) * Real.log (1 + t / (n : ℝ)) := by
    dsimp only [S]
    have hlogx : Real.log x = Real.log (n : ℝ) + Real.log (1 + t / (n : ℝ)) := by
      rw [← Real.log_mul hn_pos.ne' (by positivity)]
      congr 1; rw [hx_eq]; field_simp [hn_pos.ne']
    rw [hlogx, hx_eq]
    ring
  have h_quad := log_one_add_quad_bounds (div_nonneg ht0 hn_pos.le)
  have h_S_upper : S (n : ℝ) + t * Real.log (n : ℝ) - S x ≤ 1 / (n : ℝ) := by
    rw [h_Sdiff_eq]
    have htn1 : t / (n : ℝ) ≤ 1 := by
      rw [div_le_one hn_pos]; linarith
    have hnonneg : 0 ≤ t / (n : ℝ) - (t / (n : ℝ)) ^ 2 := by
      nlinarith [div_nonneg ht0 hn_pos.le]
    have h1 : (n : ℝ) * (t / (n : ℝ) - (t / (n : ℝ)) ^ 2) ≤
        ((n : ℝ) + t + 1 / 2) * Real.log (1 + t / (n : ℝ)) := by
      calc (n : ℝ) * (t / (n : ℝ) - (t / (n : ℝ)) ^ 2)
        _ ≤ ((n : ℝ) + t + 1 / 2) * (t / (n : ℝ) - (t / (n : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith) hnonneg
        _ ≤ ((n : ℝ) + t + 1 / 2) * Real.log (1 + t / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left h_quad.1 (by positivity)
    have h2 : (n : ℝ) * (t / (n : ℝ) - (t / (n : ℝ)) ^ 2) = t - t ^ 2 / (n : ℝ) := by
      field_simp [hn_pos.ne']
    have h3 : t ^ 2 / (n : ℝ) ≤ 1 / (n : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ hn_pos.le
      nlinarith
    linarith
  have h_S_lower : -(3 / 2 / (n : ℝ)) ≤ S (n : ℝ) + t * Real.log (n : ℝ) - S x := by
    rw [h_Sdiff_eq]
    have h1 : ((n : ℝ) + t + 1 / 2) * Real.log (1 + t / (n : ℝ)) ≤
        ((n : ℝ) + t + 1 / 2) * (t / (n : ℝ)) :=
      mul_le_mul_of_nonneg_left h_quad.2 (by positivity)
    have h2 : ((n : ℝ) + t + 1 / 2) * (t / (n : ℝ)) = t + ((t + 1 / 2) * t) / (n : ℝ) := by
      field_simp [hn_pos.ne']; ring
    have h3 : ((t + 1 / 2) * t) / (n : ℝ) ≤ 3 / 2 / (n : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ hn_pos.le
      nlinarith
    linarith
  -- Combine into |Δ| ≤ 3 / n ≤ 6 / x
  let Δ : ℝ := Real.log (Real.Gamma (x + 1)) - S x
  have hΔ_upper : Δ ≤ 3 / (n : ℝ) := by
    dsimp only [Δ]
    have h12 : 1 / (12 * (n : ℝ)) ≤ 1 / (n : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hn_pos]
      linarith
    have hsum3 : (1 : ℝ) / (n : ℝ) + 1 / (n : ℝ) + 1 / (n : ℝ) = 3 / (n : ℝ) := by ring
    linarith [h_conv.2, h_gap, h_rob.2, h_S_upper, hsum3]
  have hΔ_lower : -(3 / (n : ℝ)) ≤ Δ := by
    dsimp only [Δ]
    have h32 : 3 / 2 / (n : ℝ) ≤ 3 / (n : ℝ) :=
      div_le_div_of_nonneg_right (by norm_num) hn_pos.le
    linarith [h_conv.1, h_rob.1, h_S_lower, h32]
  have hΔ_abs : |Δ| ≤ 6 / x := by
    have h1 : |Δ| ≤ 3 / (n : ℝ) := abs_le.mpr ⟨hΔ_lower, hΔ_upper⟩
    have hx_le_2n : x ≤ 2 * (n : ℝ) := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      linarith [hx_eq, ht1]
    have h2 : 3 / (n : ℝ) ≤ 6 / x := by
      rw [div_le_div_iff₀ hn_pos hx_pos]
      linarith
    exact h1.trans h2
  have hΔ_le3 : |Δ| ≤ 3 := by
    calc |Δ| ≤ 6 / x := hΔ_abs
      _ ≤ 6 / 2 := div_le_div_of_nonneg_left (by norm_num) zero_lt_two hx
      _ = 3 := by norm_num
  -- Exponentiate: ratio - 1 = exp Δ - 1, bounded by exp 3 * |Δ|
  have h_ratio_eq :
      Real.Gamma (x + 1) / (Real.sqrt (2 * Real.pi * x) * (x / Real.exp 1) ^ x) = Real.exp Δ := by
    have hgx1 : 0 < Real.Gamma (x + 1) := Real.Gamma_pos_of_pos (by linarith)
    have hden : 0 < Real.sqrt (2 * Real.pi * x) * (x / Real.exp 1) ^ x := by positivity
    dsimp only [Δ]
    rw [← hS_exp x hx_pos, Real.exp_sub, Real.exp_log hgx1, Real.exp_log hden]
  have hexp_mvt : ‖Real.exp Δ - 1‖ ≤ Real.exp 3 * |Δ| := by
    have h0_mem : (0 : ℝ) ∈ Icc (-3 : ℝ) 3 := ⟨by norm_num, by norm_num⟩
    have hΔ_mem : Δ ∈ Icc (-3 : ℝ) 3 := abs_le.mp hΔ_le3
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := Real.exp) (f' := Real.exp) (s := Icc (-3 : ℝ) 3)
      (fun s _ => (Real.hasDerivAt_exp s).hasDerivWithinAt)
      (fun s hs => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos s)]
        exact Real.exp_le_exp.mpr hs.2)
      (convex_Icc _ _) h0_mem hΔ_mem
    simpa [Real.exp_zero, Real.norm_eq_abs] using hmvt
  rw [h_ratio_eq]
  calc ‖Real.exp Δ - 1‖
    _ ≤ Real.exp 3 * |Δ| := hexp_mvt
    _ ≤ Real.exp 3 * (6 / x) := mul_le_mul_of_nonneg_left hΔ_abs (Real.exp_pos 3).le
    _ = (6 * Real.exp 3) * ‖1 / x‖ := by
      rw [Real.norm_eq_abs, abs_of_pos (div_pos zero_lt_one hx_pos)]
      ring

/-- PSE Theorem A.28.
Part 8 (Stirling's Approximation for real `x → ∞` with `O(1 / x)` remainder):
there exists `r : ℝ → ℝ` with `r(x) = O(1 / x)` as `x → ∞` such that
`Γ(x + 1) = √(2πx) * (x / e) ^ x * (1 + r(x))` for all `x > 0`. -/
theorem theorem_A_28_part8 :
    ∃ r : ℝ → ℝ, r =O[atTop] (fun x : ℝ => 1 / x) ∧
      ∀ x : ℝ, 0 < x →
        Real.Gamma (x + 1) = Real.sqrt (2 * Real.pi * x) * (x / Real.exp 1) ^ x * (1 + r x) := by
  refine ⟨fun x => Real.Gamma (x + 1) / (Real.sqrt (2 * Real.pi * x) * (x / Real.exp 1) ^ x) - 1,
    theorem_A_28_part8_div, fun x hx => ?_⟩
  have hden : Real.sqrt (2 * Real.pi * x) * (x / Real.exp 1) ^ x ≠ 0 := by positivity
  field_simp [hden]
  ring

/-- PSE Theorem A.28.
Combined eight properties of the Gamma function (including Legendre's duplication formula, the
asymptotic ratio limit, and Stirling's approximation with `O(1 / x)` remainder). -/
theorem theorem_A_28 :
    (∀ {n : ℕ}, 1 ≤ n → Real.Gamma (n : ℝ) = ((n - 1)! : ℝ)) ∧
    (∀ {x : ℝ}, 1 < x → Real.Gamma x = (x - 1) * Real.Gamma (x - 1)) ∧
    (∀ {x β : ℝ}, 0 < x → 0 < β →
      (∫ t in Ioi (0 : ℝ), t ^ (x - 1) * Real.exp (-β * t)) = β ^ (-x) * Real.Gamma x) ∧
    Real.Gamma 1 = 1 ∧
    Real.Gamma (1 / 2) = Real.sqrt Real.pi ∧
    (∀ x : ℝ, Tendsto (fun n : ℕ => Real.Gamma ((n : ℝ) + x) / (Real.Gamma (n : ℝ) * (n : ℝ) ^ x))
      atTop (𝓝 1)) ∧
    (∀ x : ℝ, Real.Gamma x * Real.Gamma (x + 1 / 2) =
      (2 : ℝ) ^ (1 - 2 * x) * Real.sqrt Real.pi * Real.Gamma (2 * x)) ∧
    (∃ r : ℝ → ℝ, r =O[atTop] (fun x : ℝ => 1 / x) ∧
      ∀ x : ℝ, 0 < x →
        Real.Gamma (x + 1) = Real.sqrt (2 * Real.pi * x) * (x / Real.exp 1) ^ x * (1 + r x)) :=
  ⟨fun hn => theorem_A_28_part1 hn,
   fun hx => theorem_A_28_part2 hx,
   fun hx hβ => theorem_A_28_part3 hx hβ,
   theorem_A_28_part4,
   theorem_A_28_part5,
   theorem_A_28_part6,
   theorem_A_28_part7,
   theorem_A_28_part8⟩

end Hansen_PSE.AppA
