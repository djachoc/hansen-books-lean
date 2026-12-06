import Hansen_PSE.Common.Cumulants
import Mathlib.Probability.CDF
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Convex.Deriv

/-!
PSE Chapter 5, Part 1: Univariate Normal, Inverse Mills Ratio, Truncation, and Censoring.

Formalizes Sections 5.2-5.6 of Hansen (2022):
- `theorem_5_1`, `result_5_2_standard_normal_symmetry`, `theorem_5_2`, `theorem_5_3`,
  `theorem_5_4`, `theorem_5_5`, `theorem_5_6`, `result_5_4_standard_normal_cumulants`,
- `theorem_5_7` (inverse Mills ratio `invMills`, Sampford's inequality, and convexity),
- `theorem_5_8` (truncated normal probabilities, conditional expectations, and variances),
- `theorem_5_9` (censored normal expectations and variances, with part 4 corrected).
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Real
open Hansen_PSE.Common
open scoped ENNReal NNReal Topology ProbabilityTheory Nat

namespace Hansen_PSE.Ch05

/-! ### Definitions for Univariate Normal, Inverse Mills Ratio, and Censoring -/

/-- PSE Theorem 5.1.
Standard normal density `φ(x) = (2π)^{-1/2} exp(-x^2 / 2)`. -/
abbrev stdNormalPDF : ℝ → ℝ :=
  gaussianPDFReal 0 1

/-- PSE Result (5.2 standard normal symmetry).
Standard normal cumulative distribution function `Φ(x) = P_{Z ~ N(0, 1)}(Z ≤ x)`. -/
def stdNormalCDF (x : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) x

/-- PSE Theorem 5.7.
Inverse Mills ratio `λ(x) = φ(x) / Φ(x)` (Definition 5.3). -/
def invMills (x : ℝ) : ℝ :=
  stdNormalPDF x / stdNormalCDF x

/-- PSE Theorem 5.9.
Censoring from above at cutoff `c`: `X^* = min(X, c)`. -/
def censorAbove {Ω : Type*} (X : Ω → ℝ) (c : ℝ) (ω : Ω) : ℝ :=
  min (X ω) c

/-- PSE Theorem 5.9.
Censoring from below at cutoff `c`: `X_* = max(X, c)`. -/
def censorBelow {Ω : Type*} (X : Ω → ℝ) (c : ℝ) (ω : Ω) : ℝ :=
  max (X ω) c

/-! ### Sections 5.2-5.4: Univariate Normal Density, MGF, Moments, and Cumulants -/

/-- PSE Theorem 5.1.
`∫_{-∞}^∞ φ(x) dx = 1`. -/
theorem theorem_5_1 :
    ∫ x : ℝ, gaussianPDFReal 0 1 x = 1 :=
  integral_gaussianPDFReal_eq_one 0 (by norm_num : (1 : ℝ≥0) ≠ 0)

/-- PSE Result (5.2 standard normal symmetry).
Reflection identities for the standard normal density and CDF:
`φ(-x) = φ(x)` and `Φ(x) = 1 - Φ(-x)`. -/
theorem result_5_2_standard_normal_symmetry (x : ℝ) :
    gaussianPDFReal 0 1 (-x) = gaussianPDFReal 0 1 x ∧
      cdf (gaussianReal 0 1) x = 1 - cdf (gaussianReal 0 1) (-x) := by
  refine ⟨by simp [gaussianPDFReal_def], ?_⟩
  have hv1 : (1 : ℝ≥0) ≠ 0 := by norm_num
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal hv1
  rw [cdf_eq_real, cdf_eq_real]
  have hsym : (gaussianReal 0 1).map (fun u : ℝ => -u) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  have hneg_Iic : (gaussianReal 0 1).real (Iic (-x)) = (gaussianReal 0 1).real (Ioi x) := by
    conv_lhs => rw [← hsym]
    rw [map_measureReal_apply measurable_neg measurableSet_Iic]
    have hpre : (fun u : ℝ => -u) ⁻¹' Iic (-x) = Ici x := by
      ext u; simp
    have hIci : Ici x = {x} ∪ Ioi x := by
      ext u; simp [le_iff_eq_or_lt]
    rw [hpre, hIci,
      measureReal_union (by simp) measurableSet_Ioi,
      measureReal_def, measure_singleton x, ENNReal.toReal_zero, zero_add]
  have htot : (gaussianReal 0 1).real (Iic x) + (gaussianReal 0 1).real (Ioi x) = 1 := by
    rw [← measureReal_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi,
      Iic_union_Ioi, probReal_univ]
  linarith

private lemma stdNormalCDF_zero : stdNormalCDF 0 = 1 / 2 := by
  have h := (result_5_2_standard_normal_symmetry 0).2
  simp only [neg_zero] at h
  change stdNormalCDF 0 = 1 - stdNormalCDF 0 at h
  linarith

/-- PSE Theorem 5.2.
If `Z ~ N(0, 1)` under `P` and `0 < σ`, then `X = μ + σ * Z` has Lebesgue density
`gaussianPDF μ ⟨σ^2, _⟩` (`volume.withDensity (gaussianPDF μ ⟨σ^2, _⟩)`). -/
theorem theorem_5_2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P)
    (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    HasLaw (fun ω => μ + σ * Z ω)
      ((volume : Measure ℝ).withDensity (gaussianPDF μ ⟨σ ^ 2, sq_nonneg σ⟩)) P := by
  have hv : (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) ≠ 0 := by
    intro h0
    have hc : σ ^ 2 = 0 := congrArg NNReal.toReal h0
    exact pow_ne_zero 2 hσ.ne' hc
  have hm_eq : σ * 0 + μ = μ := by ring
  have hv_eq : NNReal.mk (σ ^ 2) (sq_nonneg σ) * 1 = (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) := by
    ext; simp; rfl
  have h1 := gaussianReal_const_add (gaussianReal_const_mul hZ σ) μ
  rw [hm_eq, hv_eq] at h1
  exact ⟨h1.aemeasurable, by rw [h1.map_eq, gaussianReal_of_var_ne_zero μ hv]⟩

/-- PSE Theorem 5.2.
`gaussianReal` version of Theorem 5.2 valid for all `σ ≥ 0`. -/
theorem theorem_5_2_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P)
    (μ : ℝ) {σ : ℝ} (_hσ : 0 ≤ σ) :
    HasLaw (fun ω => μ + σ * Z ω) (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P := by
  have hm_eq : σ * 0 + μ = μ := by ring
  have hv_eq : NNReal.mk (σ ^ 2) (sq_nonneg σ) * 1 = (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) := by
    ext; simp; rfl
  have h1 := gaussianReal_const_add (gaussianReal_const_mul hZ σ) μ
  rwa [hm_eq, hv_eq] at h1

/-- PSE Theorem 5.3.
Moment generating function of `N(μ, v)`:
`mgf id (gaussianReal μ v) t = exp(μ * t + v * t^2 / 2)`. -/
theorem theorem_5_3 (μ : ℝ) (v : ℝ≥0) (t : ℝ) :
    mgf id (gaussianReal μ v) t = Real.exp (μ * t + (v : ℝ) * t ^ 2 / 2) :=
  congrFun mgf_id_gaussianReal t

/-- PSE Theorem 5.3.
Random-variable `HasLaw` version of Theorem 5.3. -/
theorem theorem_5_3_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {μ : ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal μ v) P) (t : ℝ) :
    mgf X P t = Real.exp (μ * t + (v : ℝ) * t ^ 2 / 2) :=
  mgf_gaussianReal hX t

/-- PSE Theorem 5.4.
Absolute moments of `Z ~ N(0, 1)`: for any real `0 < r`, `|x|^r` is integrable under
`gaussianReal 0 1` and `∫ |x|^r ∂N(0, 1) = 2^(r / 2) / √π * Γ((r + 1) / 2)`. -/
theorem theorem_5_4 {r : ℝ} (hr : 0 < r) :
    Integrable (fun x : ℝ => |x| ^ r) (gaussianReal 0 1) ∧
      ∫ x : ℝ, |x| ^ r ∂(gaussianReal 0 1) =
        (2 : ℝ) ^ (r / 2) / Real.sqrt Real.pi * Real.Gamma ((r + 1) / 2) := by
  have hv1 : (1 : ℝ≥0) ≠ 0 := by norm_num
  have hint : Integrable (fun x : ℝ => |x| ^ r) (gaussianReal 0 1) := by
    let p : ℝ≥0 := ⟨r, hr.le⟩
    have hp_ne : (p : ℝ≥0∞) ≠ 0 := by
      intro h0
      have hc : (p : ℝ) = 0 := by exact_mod_cast h0
      exact hr.ne' hc
    have hmem : MemLp (id : ℝ → ℝ) (p : ℝ≥0∞) (gaussianReal 0 1) :=
      memLp_id_gaussianReal p
    have hn := hmem.integrable_norm_rpow hp_ne ENNReal.coe_ne_top
    have hmeas : AEStronglyMeasurable (fun x : ℝ => |x| ^ r) (gaussianReal 0 1) :=
      (continuous_abs.rpow_const fun _ => Or.inr hr.le).aestronglyMeasurable
    refine Integrable.mono' hn hmeas (ae_of_all _ fun x => ?_)
    have hp_tr : ((p : ℝ≥0∞).toReal) = r := by simp [p]; rfl
    simp [hp_tr, Real.abs_rpow_of_nonneg (abs_nonneg x)]
  refine ⟨hint, ?_⟩
  rw [integral_gaussianReal_eq_integral_smul hv1]
  have hpt : (fun x : ℝ => gaussianPDFReal 0 1 x • |x| ^ r) =
      fun x => (Real.sqrt (2 * Real.pi))⁻¹ * (|x| ^ r * Real.exp (-(1 / 2 : ℝ) * |x| ^ (2 : ℝ))) := by
    ext x
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul,
      Real.rpow_two, sq_abs]
    have hexp : -x ^ 2 / 2 = -(1 / 2 : ℝ) * x ^ 2 := by ring
    rw [hexp]
    ring
  rw [hpt, integral_const_mul]
  have heven := integral_comp_abs (f := fun u : ℝ => u ^ r * Real.exp (-(1 / 2 : ℝ) * u ^ (2 : ℝ)))
  rw [heven, integral_rpow_mul_exp_neg_mul_rpow (by norm_num : (0 : ℝ) < 2)
    (by linarith : -1 < r) (by norm_num : (0 : ℝ) < 1 / 2)]
  have hrpow : ((1 / 2 : ℝ) ^ (-(r + 1) / 2)) = (2 : ℝ) ^ ((r + 1) / 2) := by
    have h12 : (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
    rw [h12, ← Real.rpow_mul zero_le_two]
    congr 1; ring
  have hsplit2 : (2 : ℝ) ^ ((r + 1) / 2) = (2 : ℝ) ^ (r / 2) * Real.sqrt 2 := by
    rw [show (r + 1) / 2 = r / 2 + (1 : ℝ) / 2 from by ring,
      Real.rpow_add two_pos, ← Real.sqrt_eq_rpow]
  rw [hrpow, hsplit2, Real.sqrt_mul zero_le_two Real.pi]
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hs2, hspi]

/-- PSE Theorem 5.4.
Extension to every real `r > -1`: for `-1 < r`, `|x|^r` is integrable under
`gaussianReal 0 1` and `∫ |x|^r ∂N(0, 1) = 2^(r / 2) / √π * Γ((r + 1) / 2)`. This covers `r = 0`
and the negative orders `-1 < r < 0` that `theorem_5_4` (stated for `0 < r`) leaves out. -/
theorem theorem_5_4_of_neg_one_lt {r : ℝ} (hr : -1 < r) :
    Integrable (fun x : ℝ => |x| ^ r) (gaussianReal 0 1) ∧
      ∫ x : ℝ, |x| ^ r ∂(gaussianReal 0 1) =
        (2 : ℝ) ^ (r / 2) / Real.sqrt Real.pi * Real.Gamma ((r + 1) / 2) := by
  have hv1 : (1 : ℝ≥0) ≠ 0 := by norm_num
  have hformula : ∫ x : ℝ, |x| ^ r ∂(gaussianReal 0 1) =
      (2 : ℝ) ^ (r / 2) / Real.sqrt Real.pi * Real.Gamma ((r + 1) / 2) := by
    rw [integral_gaussianReal_eq_integral_smul hv1]
    have hpt : (fun x : ℝ => gaussianPDFReal 0 1 x • |x| ^ r) =
        fun x => (Real.sqrt (2 * Real.pi))⁻¹ *
          (|x| ^ r * Real.exp (-(1 / 2 : ℝ) * |x| ^ (2 : ℝ))) := by
      ext x
      simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul,
        Real.rpow_two, sq_abs]
      have hexp : -x ^ 2 / 2 = -(1 / 2 : ℝ) * x ^ 2 := by ring
      rw [hexp]
      ring
    rw [hpt, integral_const_mul]
    have heven := integral_comp_abs
      (f := fun u : ℝ => u ^ r * Real.exp (-(1 / 2 : ℝ) * u ^ (2 : ℝ)))
    rw [heven, integral_rpow_mul_exp_neg_mul_rpow (by norm_num : (0 : ℝ) < 2)
      hr (by norm_num : (0 : ℝ) < 1 / 2)]
    have hrpow : ((1 / 2 : ℝ) ^ (-(r + 1) / 2)) = (2 : ℝ) ^ ((r + 1) / 2) := by
      have h12 : (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
      rw [h12, ← Real.rpow_mul zero_le_two]
      congr 1; ring
    have hsplit2 : (2 : ℝ) ^ ((r + 1) / 2) = (2 : ℝ) ^ (r / 2) * Real.sqrt 2 := by
      rw [show (r + 1) / 2 = r / 2 + (1 : ℝ) / 2 from by ring,
        Real.rpow_add two_pos, ← Real.sqrt_eq_rpow]
    rw [hrpow, hsplit2, Real.sqrt_mul zero_le_two Real.pi]
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hs2, hspi]
  refine ⟨?_, hformula⟩
  by_contra hni
  have hpos : 0 < (2 : ℝ) ^ (r / 2) / Real.sqrt Real.pi * Real.Gamma ((r + 1) / 2) :=
    mul_pos (div_pos (Real.rpow_pos_of_pos two_pos _) (Real.sqrt_pos.mpr Real.pi_pos))
      (Real.Gamma_pos_of_pos (by linarith))
  rw [integral_undef hni] at hformula
  linarith

/-- PSE Theorem 5.4.
Sharpness of the range `r > -1`: for `r ≤ -1`, `|x|^r` is not integrable
under `gaussianReal 0 1`, so `𝔼|Z|^r = +∞`. -/
theorem theorem_5_4_not_integrable_of_le_neg_one {r : ℝ} (hr : r ≤ -1) :
    ¬ Integrable (fun x : ℝ => |x| ^ r) (gaussianReal 0 1) := by
  intro hint
  rw [gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : ℝ≥0) ≠ 0),
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)] at hint
  simp only [toReal_gaussianPDF, smul_eq_mul] at hint
  have hc : 0 < gaussianPDFReal 0 1 1 := gaussianPDFReal_pos 0 1 1 (by norm_num)
  have hon : IntegrableOn (fun x : ℝ => x ^ r) (Ioo 0 1) := by
    refine Integrable.mono' (hint.const_mul (gaussianPDFReal 0 1 1)⁻¹).integrableOn
      (measurable_id.pow_const r).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun x hx => ?_)
    have hxr : 0 < x ^ r := Real.rpow_pos_of_pos hx.1 r
    have hpdf : gaussianPDFReal 0 1 1 ≤ gaussianPDFReal 0 1 x := by
      simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      nlinarith [hx.1, hx.2]
    have h1 : 1 ≤ (gaussianPDFReal 0 1 1)⁻¹ * gaussianPDFReal 0 1 x := by
      rw [inv_mul_eq_div]
      exact (one_le_div hc).mpr hpdf
    show ‖x ^ r‖ ≤ (gaussianPDFReal 0 1 1)⁻¹ * (gaussianPDFReal 0 1 x * |x| ^ r)
    rw [Real.norm_eq_abs, abs_of_pos hxr, abs_of_pos hx.1, ← mul_assoc]
    calc x ^ r = 1 * x ^ r := (one_mul _).symm
      _ ≤ (gaussianPDFReal 0 1 1)⁻¹ * gaussianPDFReal 0 1 x * x ^ r :=
        mul_le_mul_of_nonneg_right h1 hxr.le
  have hlt := (intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).mp hon
  linarith

/-- PSE Theorem 5.5.
Mean and variance of `Z ~ N(0, 1)`: `𝔼[Z] = 0` and `Var[Z] = 1`. -/
theorem theorem_5_5 :
    ∫ x : ℝ, x ∂(gaussianReal 0 1) = 0 ∧ variance id (gaussianReal 0 1) = 1 :=
  ⟨integral_id_gaussianReal, by simp⟩

/-- PSE Theorem 5.6.
Even moments of `Z ~ N(0, 1)`: `∫ x^(2 * m) ∂N(0, 1) = (2 * m - 1)‼` for all `m : ℕ`. -/
theorem theorem_5_6 (m : ℕ) :
    ∫ x : ℝ, x ^ (2 * m) ∂(gaussianReal 0 1) = ((2 * m - 1)‼ : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hr : (0 : ℝ) < (2 * m : ℕ) := by exact_mod_cast (Nat.mul_pos two_pos hm)
    have hrew : (fun x : ℝ => x ^ (2 * m)) = fun x => |x| ^ ((2 * m : ℕ) : ℝ) := by
      ext x
      rw [Real.rpow_natCast, pow_mul, pow_mul, sq_abs]
    rw [hrew, (theorem_5_4 hr).2]
    have h1 : ((2 * m : ℕ) : ℝ) / 2 = (m : ℝ) := by push_cast; ring
    have h2 : (((2 * m : ℕ) : ℝ) + 1) / 2 = (m : ℝ) + 1 / 2 := by push_cast; ring
    rw [h1, h2, Real.Gamma_nat_add_half m, Real.rpow_natCast]
    have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hpow : (2 : ℝ) ^ m ≠ 0 := by positivity
    field_simp [hspi, hpow]

/-- PSE Result (5.4 standard normal cumulants).
The CGF of `N(0, 1)` is `K(t) = t^2 / 2`, so for every `j ≥ 1`, `κ_2 = 1` and `κ_j = 0` (`j ≠ 2`). -/
theorem result_5_4_standard_normal_cumulants :
    (∀ t : ℝ, cgf id (gaussianReal 0 1) t = t ^ 2 / 2) ∧
      ∀ j : ℕ, 1 ≤ j → cumulant id (gaussianReal 0 1) j = if j = 2 then 1 else 0 := by
  have hcgf : ∀ t : ℝ, cgf id (gaussianReal 0 1) t = t ^ 2 / 2 := by
    intro t
    have h := cgf_gaussianReal (X := id) (p := gaussianReal 0 1) (μ := 0) (v := 1)
      ⟨aemeasurable_id, Measure.map_id⟩ t
    simpa using h
  refine ⟨hcgf, fun j hj => ?_⟩
  rw [cumulant, show cgf id (gaussianReal 0 1) = fun t : ℝ => t ^ 2 / 2 from funext hcgf]
  have hd1 : deriv (fun t : ℝ => t ^ 2 / 2) = fun t : ℝ => t := by
    ext t
    have hd : HasDerivAt (fun u : ℝ => u ^ 2 / 2) t t := by
      convert (hasDerivAt_pow 2 t).div_const 2 using 1
      ring
    exact hd.deriv
  have hd2 : deriv (fun t : ℝ => t) = fun _ : ℝ => (1 : ℝ) := by
    ext t; exact deriv_id t
  match j with
  | 1 =>
    rw [iteratedDeriv_one, hd1]
    simp
  | 2 =>
    rw [iteratedDeriv_succ', hd1, iteratedDeriv_one, hd2]
    simp
  | k + 3 =>
    have hstep1 : iteratedDeriv (k + 3) (fun t : ℝ => t ^ 2 / 2) 0 =
        iteratedDeriv (k + 2) (deriv (fun t : ℝ => t ^ 2 / 2)) 0 :=
      congrFun iteratedDeriv_succ' 0
    have hstep2 : iteratedDeriv (k + 2) (fun t : ℝ => t) 0 =
        iteratedDeriv (k + 1) (deriv (fun t : ℝ => t)) 0 :=
      congrFun iteratedDeriv_succ' 0
    rw [hstep1, hd1, hstep2, hd2, iteratedDeriv_const]
    have hne2 : k + 3 ≠ 2 := by omega
    simp [hne2]

/-! ### Section 5.6: Inverse Mills Ratio, Truncated Normal, and Censored Normal -/

/-- PSE Theorem 5.7.
Positivity of `Φ(x)`: `0 < stdNormalCDF x` for every `x : ℝ`. -/
theorem stdNormalCDF_pos (x : ℝ) : 0 < stdNormalCDF x := by
  by_contra hle
  have h0 : stdNormalCDF x = 0 := le_antisymm (not_lt.mp hle) (cdf_nonneg _ x)
  have hm0 : gaussianReal 0 1 (Iic x) = 0 := by
    rw [← ofReal_cdf, ← stdNormalCDF, h0, ENNReal.ofReal_zero]
  have hv0 : volume (Iic x) = 0 :=
    gaussianReal_absolutelyContinuous' 0 (by norm_num : (1 : ℝ≥0) ≠ 0) hm0
  simp at hv0

/-- PSE Theorem 5.7.
Upper bound `stdNormalCDF x < 1` for every `x : ℝ`. -/
theorem stdNormalCDF_lt_one (x : ℝ) : stdNormalCDF x < 1 := by
  have hsym := (result_5_2_standard_normal_symmetry x).2
  change stdNormalCDF x = 1 - stdNormalCDF (-x) at hsym
  linarith [stdNormalCDF_pos (-x)]

/-- PSE Theorem 5.7.
Integral representation `Φ(x) = ∫ u in Iic x, φ(u)`. -/
theorem stdNormalCDF_eq_integral_Iic (x : ℝ) :
    stdNormalCDF x = ∫ u in Iic x, stdNormalPDF u := by
  rw [stdNormalCDF, cdf_eq_real, measureReal_def,
    gaussianReal_apply_eq_integral 0 (by norm_num : (1 : ℝ≥0) ≠ 0) (Iic x),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun u _ =>
      gaussianPDFReal_nonneg 0 1 u)]

/-- PSE Theorem 5.7.
Upper-tail integral representation `1 - Φ(x) = ∫ u in Ioi x, φ(u)`. -/
theorem one_sub_stdNormalCDF_eq_integral_Ioi (x : ℝ) :
    1 - stdNormalCDF x = ∫ u in Ioi x, stdNormalPDF u := by
  have htot : (∫ u in Iic x, stdNormalPDF u) + (∫ u in Ioi x, stdNormalPDF u) = 1 := by
    rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      (integrable_gaussianPDFReal 0 1).integrableOn
      (integrable_gaussianPDFReal 0 1).integrableOn,
      Iic_union_Ioi, Measure.restrict_univ]
    exact theorem_5_1
  linarith [stdNormalCDF_eq_integral_Iic x]

/-- PSE Theorem 5.7.
Derivative of the standard normal density: `HasDerivAt φ (-x * φ(x)) x`. -/
theorem hasDerivAt_stdNormalPDF' (x : ℝ) :
    HasDerivAt stdNormalPDF (-x * stdNormalPDF x) x := by
  have heq : stdNormalPDF =
      fun y : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(y ^ 2 / 2)) := by
    ext y; simp [stdNormalPDF, gaussianPDFReal_def, neg_div]
  rw [heq]
  have hd : HasDerivAt (fun y : ℝ => -(y ^ 2 / 2)) (-x) x := by
    have h1 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x)
    convert (h1.div_const 2).neg using 1; ring
  convert (hd.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹) using 1; ring

/-- PSE Theorem 5.7.
Fundamental Theorem of Calculus for `Φ`: `HasDerivAt Φ (φ(x)) x`. -/
theorem hasDerivAt_stdNormalCDF (x : ℝ) :
    HasDerivAt stdNormalCDF (stdNormalPDF x) x := by
  set a := x - 1
  have hcont : Continuous stdNormalPDF := by
    unfold stdNormalPDF gaussianPDFReal
    fun_prop
  have hint_all : Integrable stdNormalPDF volume := integrable_gaussianPDFReal 0 1
  have hev : (fun y => stdNormalCDF a + ∫ u in a..y, stdNormalPDF u) =ᶠ[𝓝 x] stdNormalCDF := by
    have hmem : Ioi a ∈ 𝓝 x := Ioi_mem_nhds (by linarith)
    filter_upwards [hmem] with y hy
    rw [mem_Ioi] at hy
    rw [stdNormalCDF_eq_integral_Iic a, stdNormalCDF_eq_integral_Iic y]
    have hsub := intervalIntegral.integral_Iic_sub_Iic (a := a) (b := y)
      hint_all.integrableOn hint_all.integrableOn
    linarith
  have hd_int : HasDerivAt (fun y => ∫ u in a..y, stdNormalPDF u) (stdNormalPDF x) x :=
    intervalIntegral.integral_hasDerivAt_right hint_all.intervalIntegrable
      (hcont.stronglyMeasurableAtFilter volume (𝓝 x)) hcont.continuousAt
  exact (hd_int.const_add (stdNormalCDF a)).congr_of_eventuallyEq hev.symm

private lemma integrable_pow_mul_stdNormalPDF (k : ℕ) :
    Integrable (fun u : ℝ => u ^ k * stdNormalPDF u) volume := by
  have hg : Integrable (fun u : ℝ => u ^ k) (gaussianReal 0 1) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have hmem : MemLp (id : ℝ → ℝ) (k : ℝ≥0) (gaussianReal 0 1) := memLp_id_gaussianReal k
      exact Integrable.mono' (hmem.integrable_norm_pow hk.ne') (by fun_prop)
        (ae_of_all _ fun u => by simp)
  rw [gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : ℝ≥0) ≠ 0),
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)] at hg
  exact hg.congr (ae_of_all _ fun u => by simp [toReal_gaussianPDF, smul_eq_mul, mul_comm])

private lemma integral_Ioi_id_mul_stdNormalPDF (c : ℝ) :
    ∫ u in Ioi c, u * stdNormalPDF u = stdNormalPDF c := by
  have hderiv : ∀ u ∈ Ici c, HasDerivAt (fun v => -stdNormalPDF v) (u * stdNormalPDF u) u := by
    intro u _
    convert (hasDerivAt_stdNormalPDF' u).neg using 1
    ring
  have hf'_int : IntegrableOn (fun u => u * stdNormalPDF u) (Ioi c) volume := by
    simpa using (integrable_pow_mul_stdNormalPDF 1).integrableOn
  have hf_int : IntegrableOn (fun u => -stdNormalPDF u) (Ioi c) volume :=
    (integrable_gaussianPDFReal 0 1).neg.integrableOn
  have htend : Tendsto (fun v => -stdNormalPDF v) atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi
      (fun u (hu : c < u) => hderiv u (le_of_lt hu)) hf'_int hf_int
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hf'_int htend, sub_neg_eq_add, zero_add]

private lemma integral_Iic_id_mul_stdNormalPDF (c : ℝ) :
    ∫ u in Iic c, u * stdNormalPDF u = -stdNormalPDF c := by
  have hint : Integrable (fun u => u * stdNormalPDF u) volume := by
    simpa using integrable_pow_mul_stdNormalPDF 1
  have htot : (∫ u in Iic c, u * stdNormalPDF u) + (∫ u in Ioi c, u * stdNormalPDF u) = 0 := by
    rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint.integrableOn hint.integrableOn, Iic_union_Ioi, Measure.restrict_univ]
    have h0 := theorem_5_5.1
    rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)] at h0
    simpa [smul_eq_mul, mul_comm] using h0
  linarith [integral_Ioi_id_mul_stdNormalPDF c]

private lemma integral_Ioi_sq_mul_stdNormalPDF (c : ℝ) :
    ∫ u in Ioi c, u ^ 2 * stdNormalPDF u = c * stdNormalPDF c + (1 - stdNormalCDF c) := by
  have hderiv : ∀ u ∈ Ici c,
      HasDerivAt (fun v => -v * stdNormalPDF v) ((u ^ 2 - 1) * stdNormalPDF u) u := by
    intro u _
    have hneg_id : HasDerivAt (fun v : ℝ => -v) (-1) u := (hasDerivAt_id' u).neg
    have hmul := hneg_id.fun_mul (hasDerivAt_stdNormalPDF' u)
    exact hmul.congr_deriv (by ring)
  have hf'_int : IntegrableOn (fun u => (u ^ 2 - 1) * stdNormalPDF u) (Ioi c) volume := by
    have h2 := integrable_pow_mul_stdNormalPDF 2
    have h0 : Integrable stdNormalPDF volume := integrable_gaussianPDFReal 0 1
    refine ((h2.sub h0).congr (ae_of_all _ fun u => by simp; ring)).integrableOn
  have hf_int : IntegrableOn (fun u => -u * stdNormalPDF u) (Ioi c) volume := by
    have h1 := integrable_pow_mul_stdNormalPDF 1
    refine (h1.neg.congr (ae_of_all _ fun u => by simp)).integrableOn
  have htend : Tendsto (fun v => -v * stdNormalPDF v) atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi
      (fun u (hu : c < u) => hderiv u (le_of_lt hu)) hf'_int hf_int
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hf'_int htend
  have hsplit : (∫ u in Ioi c, (u ^ 2 - 1) * stdNormalPDF u) =
      (∫ u in Ioi c, u ^ 2 * stdNormalPDF u) - (∫ u in Ioi c, stdNormalPDF u) := by
    have hrew : (fun u => (u ^ 2 - 1) * stdNormalPDF u) =
        fun u => u ^ 2 * stdNormalPDF u - stdNormalPDF u := by ext u; ring
    rw [hrew, integral_sub (integrable_pow_mul_stdNormalPDF 2).integrableOn
      (integrable_gaussianPDFReal 0 1).integrableOn]
  linarith [hftc, hsplit, one_sub_stdNormalCDF_eq_integral_Ioi c]

private lemma integral_Iic_sq_mul_stdNormalPDF (c : ℝ) :
    ∫ u in Iic c, u ^ 2 * stdNormalPDF u = stdNormalCDF c - c * stdNormalPDF c := by
  have hint := integrable_pow_mul_stdNormalPDF 2
  have htot : (∫ u in Iic c, u ^ 2 * stdNormalPDF u) +
      (∫ u in Ioi c, u ^ 2 * stdNormalPDF u) = 1 := by
    rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint.integrableOn hint.integrableOn, Iic_union_Ioi, Measure.restrict_univ]
    have h2 := theorem_5_6 1
    rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)] at h2
    simpa [smul_eq_mul, mul_comm] using h2
  linarith [htot, integral_Ioi_sq_mul_stdNormalPDF c]

private lemma setIntegral_Icc_stdNormalPDF_pos {a b : ℝ} (hab : a < b) :
    0 < ∫ u in Icc a b, stdNormalPDF u := by
  have hval : ∫ u in Icc a b, stdNormalPDF u = (gaussianReal 0 1).real (Icc a b) := by
    rw [measureReal_def,
      gaussianReal_apply_eq_integral 0 (by norm_num : (1 : ℝ≥0) ≠ 0) (Icc a b),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc fun u _ =>
        gaussianPDFReal_nonneg 0 1 u)]
  rw [hval]
  by_contra hle
  have h0 : (gaussianReal 0 1).real (Icc a b) = 0 :=
    le_antisymm (not_lt.mp hle) measureReal_nonneg
  have hm0 : gaussianReal 0 1 (Icc a b) = 0 :=
    (measureReal_eq_zero_iff (s := Icc a b)).mp h0
  have hv0 : volume (Icc a b) = 0 :=
    gaussianReal_absolutelyContinuous' 0 (by norm_num : (1 : ℝ≥0) ≠ 0) hm0
  rw [Real.volume_Icc, ENNReal.ofReal_eq_zero] at hv0
  linarith

private lemma add_invMills_pos (x : ℝ) : 0 < x + invMills x := by
  have hident : ∫ u in Iic x, (x - u) * stdNormalPDF u =
      stdNormalCDF x * (x + invMills x) := by
    have hrew : (fun u => (x - u) * stdNormalPDF u) =
        fun u => x * stdNormalPDF u - u * stdNormalPDF u := by ext u; ring
    have hint1 : IntegrableOn (fun u => x * stdNormalPDF u) (Iic x) volume :=
      ((integrable_gaussianPDFReal 0 1).const_mul x).integrableOn
    have hint2 : IntegrableOn (fun u => u * stdNormalPDF u) (Iic x) volume := by
      simpa using (integrable_pow_mul_stdNormalPDF 1).integrableOn
    rw [hrew, integral_sub hint1 hint2, integral_const_mul,
      ← stdNormalCDF_eq_integral_Iic x, integral_Iic_id_mul_stdNormalPDF x, invMills]
    have hcpos := (stdNormalCDF_pos x).ne'
    field_simp [hcpos]
    ring
  have hsub_pos : 0 < ∫ u in Iic x, (x - u) * stdNormalPDF u := by
    have hsub : Icc (x - 2) (x - 1) ⊆ Iic x := by
      intro u hu
      rw [mem_Icc] at hu
      rw [mem_Iic]
      linarith [hu.2]
    have hint_rhs : IntegrableOn (fun u => (x - u) * stdNormalPDF u) (Iic x) volume := by
      have hrew : (fun u => (x - u) * stdNormalPDF u) =
          fun u => x * stdNormalPDF u - u * stdNormalPDF u := by ext u; ring
      rw [hrew]
      exact (((integrable_gaussianPDFReal 0 1).const_mul x).sub
        (by simpa using integrable_pow_mul_stdNormalPDF 1)).integrableOn
    have h1 : ∫ u in Icc (x - 2) (x - 1), stdNormalPDF u ≤
        ∫ u in Icc (x - 2) (x - 1), (x - u) * stdNormalPDF u := by
      refine setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn
        (hint_rhs.mono_set hsub) measurableSet_Icc fun u hu => ?_
      rw [mem_Icc] at hu
      have hge1 : 1 ≤ x - u := by linarith [hu.2]
      nlinarith [gaussianPDFReal_nonneg 0 1 u, hge1]
    have h2 : ∫ u in Icc (x - 2) (x - 1), (x - u) * stdNormalPDF u ≤
        ∫ u in Iic x, (x - u) * stdNormalPDF u := by
      refine setIntegral_mono_set hint_rhs ?_ hsub.eventuallyLE
      filter_upwards [ae_restrict_mem measurableSet_Iic] with u hu
      rw [mem_Iic] at hu
      exact mul_nonneg (by linarith) (gaussianPDFReal_nonneg 0 1 u)
    exact lt_of_lt_of_le (setIntegral_Icc_stdNormalPDF_pos (by linarith)) (h1.trans h2)
  rw [hident] at hsub_pos
  exact pos_of_mul_pos_right hsub_pos (stdNormalCDF_pos x).le

private lemma sampford_var_pos (x : ℝ) :
    0 < 1 - x * invMills x - (invMills x) ^ 2 := by
  set lam := invMills x
  have h1int : Integrable (fun u => u * stdNormalPDF u) volume := by
    simpa using integrable_pow_mul_stdNormalPDF 1
  have hint2 : IntegrableOn (fun u => u ^ 2 * stdNormalPDF u) (Iic x) volume :=
    (integrable_pow_mul_stdNormalPDF 2).integrableOn
  have hint1 : IntegrableOn (fun u => 2 * lam * (u * stdNormalPDF u)) (Iic x) volume :=
    (h1int.const_mul (2 * lam)).integrableOn
  have hint0 : IntegrableOn (fun u => lam ^ 2 * stdNormalPDF u) (Iic x) volume :=
    ((integrable_gaussianPDFReal 0 1).const_mul (lam ^ 2)).integrableOn
  have hident : ∫ u in Iic x, (u + lam) ^ 2 * stdNormalPDF u =
      stdNormalCDF x * (1 - x * lam - lam ^ 2) := by
    have hrew1 : (fun u => (u + lam) ^ 2 * stdNormalPDF u) =
        fun u => (u ^ 2 * stdNormalPDF u + 2 * lam * (u * stdNormalPDF u)) +
          lam ^ 2 * stdNormalPDF u := by ext u; ring
    have hint21 : IntegrableOn
        (fun u => u ^ 2 * stdNormalPDF u + 2 * lam * (u * stdNormalPDF u)) (Iic x) volume :=
      hint2.add hint1
    rw [hrew1, integral_add hint21 hint0, integral_add hint2 hint1,
      integral_const_mul, integral_const_mul,
      integral_Iic_sq_mul_stdNormalPDF x, integral_Iic_id_mul_stdNormalPDF x,
      ← stdNormalCDF_eq_integral_Iic x]
    have hlam : stdNormalPDF x = stdNormalCDF x * lam := by
      simp only [lam, invMills]
      field_simp [(stdNormalCDF_pos x).ne']
    rw [hlam]
    ring
  have hint_sq : IntegrableOn (fun u => (u + lam) ^ 2 * stdNormalPDF u) (Iic x) volume := by
    refine ((hint2.add hint1).add hint0).congr_fun (fun u _ => ?_) measurableSet_Iic
    simp only [Pi.add_apply]; ring
  set r0 := min (x - 1) (-lam - 1)
  have hsub : Icc (r0 - 1) r0 ⊆ Iic x := by
    intro u hu
    rw [mem_Icc] at hu
    have hr0 : r0 ≤ x - 1 := min_le_left _ _
    rw [mem_Iic]; linarith [hu.2, hr0]
  have h1 : ∫ u in Icc (r0 - 1) r0, stdNormalPDF u ≤
      ∫ u in Icc (r0 - 1) r0, (u + lam) ^ 2 * stdNormalPDF u := by
    refine setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn
      (hint_sq.mono_set hsub) measurableSet_Icc fun u hu => ?_
    rw [mem_Icc] at hu
    have hr0 : r0 ≤ -lam - 1 := min_le_right _ _
    have hle : u + lam ≤ -1 := by linarith [hu.2, hr0]
    have hsq1 : 1 ≤ (u + lam) ^ 2 := by nlinarith
    nlinarith [gaussianPDFReal_nonneg 0 1 u, hsq1]
  have h2 : ∫ u in Icc (r0 - 1) r0, (u + lam) ^ 2 * stdNormalPDF u ≤
      ∫ u in Iic x, (u + lam) ^ 2 * stdNormalPDF u := by
    refine setIntegral_mono_set hint_sq ?_ hsub.eventuallyLE
    filter_upwards with u
    exact mul_nonneg (sq_nonneg _) (gaussianPDFReal_nonneg 0 1 u)
  have hpos_int : 0 < ∫ u in Iic x, (u + lam) ^ 2 * stdNormalPDF u :=
    lt_of_lt_of_le (setIntegral_Icc_stdNormalPDF_pos (by linarith)) (h1.trans h2)
  rw [hident] at hpos_int
  exact pos_of_mul_pos_right hpos_int (stdNormalCDF_pos x).le

/-- PSE Theorem 5.7.
Derivative of the inverse Mills ratio: `HasDerivAt λ (-λ(x) * (x + λ(x))) x`. -/
theorem hasDerivAt_invMills (x : ℝ) :
    HasDerivAt invMills (-invMills x * (x + invMills x)) x := by
  have hpos := (stdNormalCDF_pos x).ne'
  have hdiv := (hasDerivAt_stdNormalPDF' x).div (hasDerivAt_stdNormalCDF x) hpos
  refine hdiv.congr_deriv ?_
  simp only [invMills]
  field_simp [hpos]
  ring

private lemma mills_upper_bound {y : ℝ} (hy : 0 < y) :
    1 - stdNormalCDF y ≤ stdNormalPDF y / y := by
  rw [one_sub_stdNormalCDF_eq_integral_Ioi y, le_div_iff₀ hy, mul_comm,
    ← integral_const_mul y _, ← integral_Ioi_id_mul_stdNormalPDF y]
  refine setIntegral_mono_on ((integrable_gaussianPDFReal 0 1).const_mul y).integrableOn
    (by simpa using (integrable_pow_mul_stdNormalPDF 1).integrableOn)
    measurableSet_Ioi fun u hu => ?_
  rw [mem_Ioi] at hu
  exact mul_le_mul_of_nonneg_right hu.le (gaussianPDFReal_nonneg 0 1 u)

private lemma sampford_convex_factor_pos (x : ℝ) :
    0 < (x + invMills x) * (x + 2 * invMills x) - 1 := by
  let G : ℝ → ℝ := fun t =>
    (t ^ 2 - 1) * stdNormalCDF t ^ 3 + 3 * t * stdNormalCDF t ^ 2 * stdNormalPDF t +
      2 * stdNormalCDF t * stdNormalPDF t ^ 2
  let F : ℝ → ℝ := fun t => Real.exp (t ^ 2) * G t
  have hF_deriv : ∀ t : ℝ,
      HasDerivAt F (2 * Real.exp (t ^ 2) * (t * stdNormalCDF t + stdNormalPDF t) ^ 3) t := by
    intro t
    have hP := hasDerivAt_stdNormalCDF t
    have hp := hasDerivAt_stdNormalPDF' t
    have ht2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (s ^ 2)) (Real.exp (t ^ 2) * (2 * t)) t :=
      ht2.exp
    have hG1 : HasDerivAt (fun s => (s ^ 2 - 1) * stdNormalCDF s ^ 3)
        (2 * t * stdNormalCDF t ^ 3 + (t ^ 2 - 1) * (3 * stdNormalCDF t ^ 2 * stdNormalPDF t)) t := by
      have hp3 : HasDerivAt (fun s => stdNormalCDF s ^ 3)
          (3 * stdNormalCDF t ^ 2 * stdNormalPDF t) t := by
        simpa using hP.fun_pow 3
      exact ((ht2.sub_const 1).fun_mul hp3).congr_deriv (by ring)
    have hG2 : HasDerivAt (fun s => 3 * s * stdNormalCDF s ^ 2 * stdNormalPDF s)
        ((3 * stdNormalCDF t ^ 2 + 3 * t * (2 * stdNormalCDF t * stdNormalPDF t)) * stdNormalPDF t +
          3 * t * stdNormalCDF t ^ 2 * (-t * stdNormalPDF t)) t := by
      have hp2 : HasDerivAt (fun s => stdNormalCDF s ^ 2)
          (2 * stdNormalCDF t * stdNormalPDF t) t := by
        simpa using hP.fun_pow 2
      have h3s : HasDerivAt (fun s : ℝ => 3 * s) 3 t := by
        simpa using (hasDerivAt_id' t).const_mul 3
      exact ((h3s.fun_mul hp2).fun_mul hp).congr_deriv (by ring)
    have hG3 : HasDerivAt (fun s => 2 * stdNormalCDF s * stdNormalPDF s ^ 2)
        (2 * stdNormalPDF t * stdNormalPDF t ^ 2 +
          2 * stdNormalCDF t * (2 * stdNormalPDF t * (-t * stdNormalPDF t))) t := by
      have hpdf2 : HasDerivAt (fun s => stdNormalPDF s ^ 2)
          (2 * stdNormalPDF t * (-t * stdNormalPDF t)) t := by
        simpa using hp.fun_pow 2
      exact ((hP.const_mul 2).fun_mul hpdf2).congr_deriv (by ring)
    have hG := (hG1.fun_add hG2).fun_add hG3
    exact (hexp.fun_mul hG).congr_deriv (by ring)
  have hF_mono : StrictMono F := by
    refine strictMono_of_deriv_pos fun t => ?_
    rw [(hF_deriv t).deriv]
    have hxP_pos : 0 < t * stdNormalCDF t + stdNormalPDF t := by
      have ha := add_invMills_pos t
      have hc := stdNormalCDF_pos t
      have hmul : 0 < stdNormalCDF t * (t + invMills t) := mul_pos hc ha
      have heq : stdNormalCDF t * (t + invMills t) = t * stdNormalCDF t + stdNormalPDF t := by
        simp only [invMills]; field_simp [hc.ne']
      rwa [heq] at hmul
    positivity
  have hF_bot : Tendsto F atBot (𝓝 0) := by
    have hbound : ∀ᶠ t : ℝ in atBot,
        ‖F t‖ ≤ 7 * (Real.sqrt (2 * Real.pi))⁻¹ ^ 3 * Real.exp (-(t ^ 2) / 2) := by
      filter_upwards [Iio_mem_atBot (-1 : ℝ)] with t ht
      rw [mem_Iio] at ht
      have hy : 1 < -t := by linarith
      have hy0 : 0 < -t := by linarith
      have hcdf_le : stdNormalCDF t ≤ stdNormalPDF t / (-t) := by
        have hm := mills_upper_bound hy0
        have hc_eq : stdNormalCDF t = 1 - stdNormalCDF (-t) :=
          (result_5_2_standard_normal_symmetry t).2
        have hp_eq : stdNormalPDF (-t) = stdNormalPDF t :=
          (result_5_2_standard_normal_symmetry t).1
        rw [hc_eq, ← hp_eq]
        exact hm
      have hcdf_nn : 0 ≤ stdNormalCDF t := (stdNormalCDF_pos t).le
      have hpdf_nn : 0 ≤ stdNormalPDF t := gaussianPDFReal_nonneg 0 1 t
      have ht_cdf : (-t) * stdNormalCDF t ≤ stdNormalPDF t :=
        (le_div_iff₀' hy0).mp hcdf_le
      have hcdf_le_pdf : stdNormalCDF t ≤ stdNormalPDF t := by
        nlinarith [ht_cdf, hcdf_nn]
      have ht2_cdf2 : t ^ 2 * stdNormalCDF t ^ 2 ≤ stdNormalPDF t ^ 2 := by
        have hsq : ((-t) * stdNormalCDF t) ^ 2 ≤ stdNormalPDF t ^ 2 :=
          pow_le_pow_left₀ (by positivity) ht_cdf 2
        linarith [show ((-t) * stdNormalCDF t) ^ 2 = t ^ 2 * stdNormalCDF t ^ 2 from by ring]
      have hG_abs : |G t| ≤ 7 * stdNormalPDF t ^ 3 := by
        have htri : |G t| ≤ |(t ^ 2 - 1) * stdNormalCDF t ^ 3| +
            |3 * t * stdNormalCDF t ^ 2 * stdNormalPDF t| +
            |2 * stdNormalCDF t * stdNormalPDF t ^ 2| := by
          dsimp only [G]
          linarith [abs_add_le
            ((t ^ 2 - 1) * stdNormalCDF t ^ 3 + 3 * t * stdNormalCDF t ^ 2 * stdNormalPDF t)
            (2 * stdNormalCDF t * stdNormalPDF t ^ 2),
            abs_add_le ((t ^ 2 - 1) * stdNormalCDF t ^ 3)
            (3 * t * stdNormalCDF t ^ 2 * stdNormalPDF t)]
        have hb1 : |(t ^ 2 - 1) * stdNormalCDF t ^ 3| ≤ stdNormalPDF t ^ 3 := by
          have ht2m1 : 0 ≤ t ^ 2 - 1 := by nlinarith
          rw [abs_of_nonneg (by positivity)]
          calc
            (t ^ 2 - 1) * stdNormalCDF t ^ 3
              ≤ t ^ 2 * stdNormalCDF t ^ 3 := by nlinarith [pow_nonneg hcdf_nn 3]
            _ = (t ^ 2 * stdNormalCDF t ^ 2) * stdNormalCDF t := by ring
            _ ≤ stdNormalPDF t ^ 2 * stdNormalPDF t :=
                mul_le_mul ht2_cdf2 hcdf_le_pdf hcdf_nn (by positivity)
            _ = stdNormalPDF t ^ 3 := by ring
        have hb2 : |3 * t * stdNormalCDF t ^ 2 * stdNormalPDF t| ≤ 3 * stdNormalPDF t ^ 3 := by
          have hneg : 3 * t * stdNormalCDF t ^ 2 * stdNormalPDF t ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)) hpdf_nn
          rw [abs_of_nonpos hneg]
          calc
            -(3 * t * stdNormalCDF t ^ 2 * stdNormalPDF t)
              = 3 * ((-t) * stdNormalCDF t) * stdNormalCDF t * stdNormalPDF t := by ring
            _ ≤ 3 * stdNormalPDF t * stdNormalPDF t * stdNormalPDF t := by
                have h3a : 3 * ((-t) * stdNormalCDF t) ≤ 3 * stdNormalPDF t := by linarith
                have h3b : 3 * ((-t) * stdNormalCDF t) * stdNormalCDF t ≤
                    3 * stdNormalPDF t * stdNormalPDF t :=
                  mul_le_mul h3a hcdf_le_pdf hcdf_nn (by positivity)
                exact mul_le_mul_of_nonneg_right h3b hpdf_nn
            _ = 3 * stdNormalPDF t ^ 3 := by ring
        have hb3 : |2 * stdNormalCDF t * stdNormalPDF t ^ 2| ≤ 2 * stdNormalPDF t ^ 3 := by
          rw [abs_of_nonneg (by positivity)]
          nlinarith [sq_nonneg (stdNormalPDF t), hcdf_le_pdf]
        linarith [htri, hb1, hb2, hb3, pow_nonneg hpdf_nn 3]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp_pdf3 : Real.exp (t ^ 2) * (7 * stdNormalPDF t ^ 3) =
          7 * (Real.sqrt (2 * Real.pi))⁻¹ ^ 3 * Real.exp (-(t ^ 2) / 2) := by
        simp only [stdNormalPDF, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
        rw [mul_pow, ← Real.exp_nat_mul]
        have hexp_combine : Real.exp (t ^ 2) * Real.exp ((3 : ℕ) * (-t ^ 2 / 2)) =
            Real.exp (-(t ^ 2) / 2) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring
        calc
          Real.exp (t ^ 2) * (7 * ((Real.sqrt (2 * Real.pi))⁻¹ ^ 3 *
              Real.exp ((3 : ℕ) * (-t ^ 2 / 2))))
            = 7 * (Real.sqrt (2 * Real.pi))⁻¹ ^ 3 *
                (Real.exp (t ^ 2) * Real.exp ((3 : ℕ) * (-t ^ 2 / 2))) := by ring
          _ = 7 * (Real.sqrt (2 * Real.pi))⁻¹ ^ 3 * Real.exp (-(t ^ 2) / 2) := by
                rw [hexp_combine]
      calc
        Real.exp (t ^ 2) * |G t| ≤ Real.exp (t ^ 2) * (7 * stdNormalPDF t ^ 3) :=
          mul_le_mul_of_nonneg_left hG_abs (Real.exp_pos _).le
        _ = 7 * (Real.sqrt (2 * Real.pi))⁻¹ ^ 3 * Real.exp (-(t ^ 2) / 2) := hexp_pdf3
    have hrhs0 : Tendsto
        (fun t : ℝ => 7 * (Real.sqrt (2 * Real.pi))⁻¹ ^ 3 * Real.exp (-(t ^ 2) / 2))
        atBot (𝓝 0) := by
      have hsq_top : Tendsto (fun t : ℝ => t ^ 2) atBot atTop := by
        have h1 : (fun t : ℝ => t ^ 2) = (fun u : ℝ => u ^ 2) ∘ (fun t : ℝ => -t) := by
          ext t; simp
        rw [h1]
        exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_neg_atBot_atTop
      have hneg_bot : Tendsto (fun t : ℝ => -(t ^ 2) / 2) atBot atBot := by
        have h1 : (fun t : ℝ => -(t ^ 2) / 2) = fun t => (-1 / 2 : ℝ) * t ^ 2 := by ext t; ring
        rw [h1]
        exact Tendsto.const_mul_atTop_of_neg (by norm_num) hsq_top
      have hm := (Real.tendsto_exp_atBot.comp hneg_bot).const_mul
        (7 * (Real.sqrt (2 * Real.pi))⁻¹ ^ 3)
      simpa [mul_zero] using hm
    exact squeeze_zero_norm' hbound hrhs0
  have hFx_pos : 0 < F x := by
    by_contra hle
    have hle0 : F x ≤ 0 := not_lt.mp hle
    have hlt0 : F (x - 1) < 0 := lt_of_lt_of_le (hF_mono (by linarith)) hle0
    have hev : ∀ᶠ t : ℝ in atBot, F t ≤ F (x - 1) := by
      filter_upwards [Iio_mem_atBot (x - 1)] with t ht
      exact (hF_mono ht).le
    have hlim_le : (0 : ℝ) ≤ F (x - 1) :=
      le_of_tendsto hF_bot hev
    linarith
  have hrel : F x = Real.exp (x ^ 2) * stdNormalCDF x ^ 3 *
      ((x + invMills x) * (x + 2 * invMills x) - 1) := by
    simp only [F, G, invMills]
    field_simp [(stdNormalCDF_pos x).ne']
    ring
  rw [hrel] at hFx_pos
  exact pos_of_mul_pos_right hFx_pos (mul_pos (Real.exp_pos _) (pow_pos (stdNormalCDF_pos x) 3)).le

/-- PSE Theorem 5.7.
Properties of the inverse Mills ratio `λ = invMills`:
1. `λ(-x) = φ(x) / (1 - Φ(x))`,
2. `0 < λ(x)`,
3. `λ(0) = √(2 / π)`,
4. `0 < x → λ(x) < √(2 / π) * exp(-x^2 / 2)`,
5. `x < 0 → 0 < x + λ(x) ∧ x + λ(x) < 1`,
6. `λ(x) < 1 + |x|`,
7. `HasDerivAt λ (-λ(x) * (x + λ(x))) x` and `-1 < λ'(x) < 0`,
8. `StrictAnti λ` and `ConvexOn ℝ univ λ`. -/
theorem theorem_5_7 :
    (∀ x : ℝ, invMills (-x) = stdNormalPDF x / (1 - stdNormalCDF x)) ∧
    (∀ x : ℝ, 0 < invMills x) ∧
    (invMills 0 = Real.sqrt (2 / Real.pi)) ∧
    (∀ x : ℝ, 0 < x → invMills x < Real.sqrt (2 / Real.pi) * Real.exp (-x ^ 2 / 2)) ∧
    (∀ x : ℝ, x < 0 → 0 < x + invMills x ∧ x + invMills x < 1) ∧
    (∀ x : ℝ, invMills x < 1 + |x|) ∧
    (∀ x : ℝ, HasDerivAt invMills (-invMills x * (x + invMills x)) x ∧
      -1 < -invMills x * (x + invMills x) ∧ -invMills x * (x + invMills x) < 0) ∧
    (StrictAnti invMills ∧ ConvexOn ℝ univ invMills) := by
  have h1 : ∀ x : ℝ, invMills (-x) = stdNormalPDF x / (1 - stdNormalCDF x) := by
    intro x
    have hsym := result_5_2_standard_normal_symmetry (-x)
    simp only [neg_neg] at hsym
    change stdNormalPDF x = stdNormalPDF (-x) ∧ stdNormalCDF (-x) = 1 - stdNormalCDF x at hsym
    rw [invMills, ← hsym.1, hsym.2]
  have h2 : ∀ x : ℝ, 0 < invMills x := fun x =>
    div_pos (by rw [stdNormalPDF, gaussianPDFReal_def]; positivity) (stdNormalCDF_pos x)
  have h3 : invMills 0 = Real.sqrt (2 / Real.pi) := by
    rw [invMills, stdNormalCDF_zero]
    simp only [stdNormalPDF, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div, Real.exp_zero]
    rw [Real.sqrt_div zero_le_two, Real.sqrt_mul zero_le_two Real.pi]
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hs2, hspi]
    nlinarith [Real.sq_sqrt zero_le_two]
  have hcdf_strict : StrictMono stdNormalCDF :=
    strictMono_of_deriv_pos fun x => by
      rw [(hasDerivAt_stdNormalCDF x).deriv, stdNormalPDF, gaussianPDFReal_def]
      positivity
  have h4 : ∀ x : ℝ, 0 < x → invMills x < Real.sqrt (2 / Real.pi) * Real.exp (-x ^ 2 / 2) := by
    intro x hx
    have hc_gt : 1 / 2 < stdNormalCDF x := by
      rw [← stdNormalCDF_zero]; exact hcdf_strict hx
    have hpdf_pos : 0 < stdNormalPDF x := by
      rw [stdNormalPDF, gaussianPDFReal_def]; positivity
    have hlt_div : stdNormalPDF x / stdNormalCDF x < stdNormalPDF x / (1 / 2) :=
      div_lt_div_of_pos_left hpdf_pos (by norm_num) hc_gt
    rw [invMills]
    refine hlt_div.trans_eq ?_
    have h0_eq : stdNormalPDF x / (1 / 2) = invMills 0 * Real.exp (-x ^ 2 / 2) := by
      rw [invMills, stdNormalCDF_zero]
      simp only [stdNormalPDF, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero,
        zero_pow (by norm_num : 2 ≠ 0), neg_zero, zero_div, Real.exp_zero]
      ring
    rw [h0_eq, h3]
  have h7 : ∀ x : ℝ, HasDerivAt invMills (-invMills x * (x + invMills x)) x ∧
      -1 < -invMills x * (x + invMills x) ∧ -invMills x * (x + invMills x) < 0 := by
    intro x
    refine ⟨hasDerivAt_invMills x, ?_, ?_⟩
    · have hs := sampford_var_pos x
      linarith [show 1 + (-invMills x * (x + invMills x)) =
        1 - x * invMills x - invMills x ^ 2 from by ring]
    · exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (h2 x)) (add_invMills_pos x)
  have hanti : StrictAnti invMills :=
    strictAnti_of_deriv_neg fun x => by
      rw [(hasDerivAt_invMills x).deriv]
      exact (h7 x).2.2
  have ha_mono : StrictMono (fun x : ℝ => x + invMills x) :=
    strictMono_of_deriv_pos fun x => by
      have hd := (hasDerivAt_id' x).fun_add (hasDerivAt_invMills x)
      rw [hd.deriv]
      linarith [(h7 x).2.1]
  have hsqrt_lt_one : Real.sqrt (2 / Real.pi) < 1 := by
    rw [← Real.sqrt_one]
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    rw [div_lt_one Real.pi_pos]
    linarith [Real.pi_gt_d2]
  have h5 : ∀ x : ℝ, x < 0 → 0 < x + invMills x ∧ x + invMills x < 1 := by
    intro x hx
    refine ⟨add_invMills_pos x, ?_⟩
    have hlt0 : x + invMills x < 0 + invMills 0 := ha_mono hx
    rw [zero_add, h3] at hlt0
    exact hlt0.trans hsqrt_lt_one
  have h6 : ∀ x : ℝ, invMills x < 1 + |x| := by
    intro x
    rcases lt_or_ge x 0 with hx | hx
    · rw [abs_of_neg hx]
      linarith [(h5 x hx).2]
    · rw [abs_of_nonneg hx]
      have hle0 : invMills x ≤ invMills 0 := hanti.antitone hx
      rw [h3] at hle0
      linarith [hsqrt_lt_one]
  have hconv : ConvexOn ℝ univ invMills := by
    have hdiff1 : Differentiable ℝ invMills := fun x => (hasDerivAt_invMills x).differentiableAt
    have hd_eq : deriv invMills = fun x => -invMills x * (x + invMills x) := by
      ext x; exact (hasDerivAt_invMills x).deriv
    have hd2_pos : StrictMono (deriv invMills) := by
      rw [hd_eq]
      refine strictMono_of_deriv_pos fun x => ?_
      have hm := (hasDerivAt_invMills x).fun_neg.fun_mul
        ((hasDerivAt_id' x).fun_add (hasDerivAt_invMills x))
      have hd_d : HasDerivAt (fun t => -invMills t * (t + invMills t))
          (invMills x * ((x + invMills x) * (x + 2 * invMills x) - 1)) x :=
        hm.congr_deriv (by ring)
      rw [hd_d.deriv]
      exact mul_pos (h2 x) (sampford_convex_factor_pos x)
    exact (hd2_pos.monotone.monotoneOn _).convexOn_of_deriv convex_univ
      hdiff1.continuous.continuousOn hdiff1.differentiableOn
  exact ⟨h1, h2, h3, h4, h5, h6, h7, hanti, hconv⟩

/-- PSE Theorem 5.7.
Strict convexity of the inverse Mills ratio: `StrictConvexOn ℝ univ λ`, since
`λ''(x) = λ(x) * ((x + λ(x)) * (x + 2 * λ(x)) - 1) > 0` for every real `x`. -/
theorem theorem_5_7_strictConvexOn : StrictConvexOn ℝ univ invMills := by
  have hdiff1 : Differentiable ℝ invMills := fun x => (hasDerivAt_invMills x).differentiableAt
  have hd_eq : deriv invMills = fun x => -invMills x * (x + invMills x) := by
    ext x; exact (hasDerivAt_invMills x).deriv
  have hd2_pos : StrictMono (deriv invMills) := by
    rw [hd_eq]
    refine strictMono_of_deriv_pos fun x => ?_
    have hm := (hasDerivAt_invMills x).fun_neg.fun_mul
      ((hasDerivAt_id' x).fun_add (hasDerivAt_invMills x))
    have hd_d : HasDerivAt (fun t => -invMills t * (t + invMills t))
        (invMills x * ((x + invMills x) * (x + 2 * invMills x) - 1)) x :=
      hm.congr_deriv (by ring)
    rw [hd_d.deriv]
    exact mul_pos (theorem_5_7.2.1 x) (sampford_convex_factor_pos x)
  exact hd2_pos.strictConvexOn_univ_of_deriv hdiff1.continuous

private lemma standardized_stdNormal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {μ : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hX : HasLaw X (gaussianReal μ v) P) :
    HasLaw (fun ω => (X ω - μ) / Real.sqrt (v : ℝ)) (gaussianReal 0 1) P := by
  have hv_pos : (0 : ℝ) < v := lt_of_le_of_ne v.coe_nonneg (Ne.symm (NNReal.coe_ne_zero.mpr hv))
  have h1 := gaussianReal_div_const (gaussianReal_sub_const hX μ) (Real.sqrt (v : ℝ))
  have hmean : (μ - μ) / Real.sqrt (v : ℝ) = 0 := by simp
  have hvar : v / NNReal.mk (Real.sqrt (v : ℝ) ^ 2) (sq_nonneg _) = 1 := by
    ext
    simp [Real.sq_sqrt hv_pos.le, div_self hv_pos.ne']
  rw [← hmean, ← hvar]
  exact h1

/-- PSE Theorem 5.8.
Moments of the truncated normal distribution (`X ~ N(μ, v)`, `v ≠ 0`, `σ = √v`, `c* = (c - μ) / σ`):
(1) `P.real {X < c} = Φ(c*)`,
(2) `P.real {X > c} = 1 - Φ(c*)`,
(3) `∫_{X < c} X ∂P = μ * Φ(c*) - σ * φ(c*)`,
(4) `∫_{X > c} X ∂P = μ * (1 - Φ(c*)) + σ * φ(c*)`,
(5) `𝔼[X | X < c] = μ - σ * λ(c*)`,
(6) `𝔼[X | X > c] = μ + σ * λ(-c*)`,
(7) `Var[X | X < c] = v * (1 - c* * λ(c*) - λ(c*)^2)`,
(8) `Var[X | X > c] = v * (1 + c* * λ(-c*) - λ(-c*)^2)`. -/
theorem theorem_5_8 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} {μ : ℝ} {v : ℝ≥0} (hv : v ≠ 0) (c : ℝ)
    (hX : HasLaw X (gaussianReal μ v) P) :
    let σ : ℝ := Real.sqrt (v : ℝ)
    let cStar : ℝ := (c - μ) / σ
    P.real {ω | X ω < c} = stdNormalCDF cStar ∧
    P.real {ω | c < X ω} = 1 - stdNormalCDF cStar ∧
    (∫ ω in {ω | X ω < c}, X ω ∂P) = μ * stdNormalCDF cStar - σ * stdNormalPDF cStar ∧
    (∫ ω in {ω | c < X ω}, X ω ∂P) = μ * (1 - stdNormalCDF cStar) + σ * stdNormalPDF cStar ∧
    (∫ ω, X ω ∂P[|{ω | X ω < c}]) = μ - σ * invMills cStar ∧
    (∫ ω, X ω ∂P[|{ω | c < X ω}]) = μ + σ * invMills (-cStar) ∧
    variance X (P[|{ω | X ω < c}]) = (v : ℝ) * (1 - cStar * invMills cStar - invMills cStar ^ 2) ∧
    variance X (P[|{ω | c < X ω}]) =
      (v : ℝ) * (1 + cStar * invMills (-cStar) - invMills (-cStar) ^ 2) := by
  intro σ cStar
  have hv_pos : (0 : ℝ) < v := lt_of_le_of_ne v.coe_nonneg (Ne.symm (NNReal.coe_ne_zero.mpr hv))
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hv_pos
  have hσ_sq : σ ^ 2 = (v : ℝ) := Real.sq_sqrt hv_pos.le
  let Z : Ω → ℝ := fun ω => (X ω - μ) / σ
  have hZ : HasLaw Z (gaussianReal 0 1) P := standardized_stdNormal hv hX
  have hX_eq : ∀ ω, X ω = μ + σ * Z ω := fun ω => by
    simp only [Z]; field_simp [hσ_pos.ne']; ring
  have hlt_eq : {ω | X ω < c} = Z ⁻¹' Iio cStar := by
    ext ω
    simp only [mem_ofPred_eq, mem_preimage, mem_Iio, Z, cStar]
    rw [div_lt_div_iff_of_pos_right hσ_pos]
    constructor <;> intro h <;> linarith
  have hgt_eq : {ω | c < X ω} = Z ⁻¹' Ioi cStar := by
    ext ω
    simp only [mem_ofPred_eq, mem_preimage, mem_Ioi, Z, cStar]
    rw [div_lt_div_iff_of_pos_right hσ_pos]
    constructor <;> intro h <;> linarith
  have hv1 : (1 : ℝ≥0) ≠ 0 := by norm_num
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal hv1
  -- (1) & (2): event probabilities
  have hp1 : P.real {ω | X ω < c} = stdNormalCDF cStar := by
    rw [measureReal_def, hlt_eq,
      ← Measure.map_apply_of_aemeasurable hZ.aemeasurable measurableSet_Iio,
      hZ.map_eq, ← measureReal_def, stdNormalCDF, cdf_eq_real]
    have hIic : Iic cStar = Iio cStar ∪ {cStar} := Iio_union_right.symm
    rw [hIic, measureReal_union (by simp) (measurableSet_singleton cStar),
      measureReal_def (gaussianReal 0 1) {cStar}, measure_singleton, ENNReal.toReal_zero, add_zero]
  have hp2 : P.real {ω | c < X ω} = 1 - stdNormalCDF cStar := by
    rw [measureReal_def, hgt_eq,
      ← Measure.map_apply_of_aemeasurable hZ.aemeasurable measurableSet_Ioi,
      hZ.map_eq, gaussianReal_apply_eq_integral 0 hv1 (Ioi cStar),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi fun u _ =>
        gaussianPDFReal_nonneg 0 1 u),
      ← one_sub_stdNormalCDF_eq_integral_Ioi cStar]
  -- Helper to transport indicator integrals via `Z`
  have hZ_lt_int : ∀ g : ℝ → ℝ, Continuous g →
      (∫ ω in {ω | X ω < c}, g (Z ω) ∂P) = ∫ u in Iic cStar, g u * stdNormalPDF u := by
    intro g hg
    rw [hlt_eq, ← setIntegral_map measurableSet_Iio hg.aestronglyMeasurable hZ.aemeasurable,
      hZ.map_eq]
    have hsingleton0 : (gaussianReal 0 1) {cStar} = 0 := measure_singleton cStar
    have hIio_Iic : ∫ u in Iio cStar, g u ∂(gaussianReal 0 1) =
        ∫ u in Iic cStar, g u ∂(gaussianReal 0 1) := by
      have hsub : Iio cStar =ᵐ[gaussianReal 0 1] Iic cStar := by
        have hdiff : Iic cStar \ Iio cStar = {cStar} := Iic_sdiff_Iio_same
        exact ae_eq_set.mpr ⟨by rw [sdiff_eq_empty.mpr Iio_subset_Iic_self, measure_empty],
          by rw [hdiff, hsingleton0]⟩
      exact setIntegral_congr_set hsub
    rw [hIio_Iic, ← integral_indicator measurableSet_Iic,
      integral_gaussianReal_eq_integral_smul hv1]
    have hind : (fun u => gaussianPDFReal 0 1 u • (Iic cStar).indicator g u) =
        (Iic cStar).indicator (fun u => g u * stdNormalPDF u) := by
      ext u
      by_cases hu : u ∈ Iic cStar <;> simp [hu, stdNormalPDF, smul_eq_mul, mul_comm]
    rw [hind, integral_indicator measurableSet_Iic]
  have hZ_gt_int : ∀ g : ℝ → ℝ, Continuous g →
      (∫ ω in {ω | c < X ω}, g (Z ω) ∂P) = ∫ u in Ioi cStar, g u * stdNormalPDF u := by
    intro g hg
    rw [hgt_eq, ← setIntegral_map measurableSet_Ioi hg.aestronglyMeasurable hZ.aemeasurable,
      hZ.map_eq, ← integral_indicator measurableSet_Ioi,
      integral_gaussianReal_eq_integral_smul hv1]
    have hind : (fun u => gaussianPDFReal 0 1 u • (Ioi cStar).indicator g u) =
        (Ioi cStar).indicator (fun u => g u * stdNormalPDF u) := by
      ext u
      by_cases hu : u ∈ Ioi cStar <;> simp [hu, stdNormalPDF, smul_eq_mul, mul_comm]
    rw [hind, integral_indicator measurableSet_Ioi]
  -- (3) & (4): first truncated moments
  have hp3 : (∫ ω in {ω | X ω < c}, X ω ∂P) = μ * stdNormalCDF cStar - σ * stdNormalPDF cStar := by
    have hcongr : (∫ ω in {ω | X ω < c}, X ω ∂P) =
        ∫ ω in {ω | X ω < c}, (μ + σ * Z ω) ∂P :=
      integral_congr_ae (ae_of_all _ fun ω => hX_eq ω)
    rw [hcongr, hZ_lt_int (fun u => μ + σ * u) (by fun_prop)]
    have hsplit : (fun u => (μ + σ * u) * stdNormalPDF u) =
        fun u => μ * stdNormalPDF u + σ * (u * stdNormalPDF u) := by ext u; ring
    rw [hsplit, integral_add
      ((integrable_gaussianPDFReal 0 1).const_mul μ).integrableOn
      (((by simpa using integrable_pow_mul_stdNormalPDF 1 :
        Integrable (fun u => u * stdNormalPDF u) volume).const_mul σ)).integrableOn,
      integral_const_mul, integral_const_mul, ← stdNormalCDF_eq_integral_Iic cStar,
      integral_Iic_id_mul_stdNormalPDF cStar]
    ring
  have hp4 : (∫ ω in {ω | c < X ω}, X ω ∂P) =
      μ * (1 - stdNormalCDF cStar) + σ * stdNormalPDF cStar := by
    have hcongr : (∫ ω in {ω | c < X ω}, X ω ∂P) =
        ∫ ω in {ω | c < X ω}, (μ + σ * Z ω) ∂P :=
      integral_congr_ae (ae_of_all _ fun ω => hX_eq ω)
    rw [hcongr, hZ_gt_int (fun u => μ + σ * u) (by fun_prop)]
    have hsplit : (fun u => (μ + σ * u) * stdNormalPDF u) =
        fun u => μ * stdNormalPDF u + σ * (u * stdNormalPDF u) := by ext u; ring
    rw [hsplit, integral_add
      ((integrable_gaussianPDFReal 0 1).const_mul μ).integrableOn
      (((by simpa using integrable_pow_mul_stdNormalPDF 1 :
        Integrable (fun u => u * stdNormalPDF u) volume).const_mul σ)).integrableOn,
      integral_const_mul, integral_const_mul, ← one_sub_stdNormalCDF_eq_integral_Ioi cStar,
      integral_Ioi_id_mul_stdNormalPDF cStar]
  -- Helper for conditional expectation on an event
  have hcond_int : ∀ (s : Set Ω) (f : Ω → ℝ),
      ∫ ω, f ω ∂P[|s] = (P.real s)⁻¹ * ∫ ω in s, f ω ∂P := by
    intro s f
    rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv,
      ← measureReal_def, smul_eq_mul]
  -- (5) & (6): conditional means
  have hp5 : (∫ ω, X ω ∂P[|{ω | X ω < c}]) = μ - σ * invMills cStar := by
    rw [hcond_int, hp1, hp3, invMills]
    field_simp [(stdNormalCDF_pos cStar).ne']
  have hp6 : (∫ ω, X ω ∂P[|{ω | c < X ω}]) = μ + σ * invMills (-cStar) := by
    have hpos_up : 1 - stdNormalCDF cStar ≠ 0 := by linarith [stdNormalCDF_lt_one cStar]
    rw [hcond_int, hp2, hp4, theorem_5_7.1 cStar]
    field_simp [hpos_up]
  -- Probability measure & MemLp 2 on both conditioned spaces
  have hlt_ne0 : P {ω | X ω < c} ≠ 0 := by
    intro h0
    have hr0 : P.real {ω | X ω < c} = 0 := by simp [measureReal_def, h0]
    linarith [hp1, stdNormalCDF_pos cStar]
  have hgt_ne0 : P {ω | c < X ω} ≠ 0 := by
    intro h0
    have hr0 : P.real {ω | c < X ω} = 0 := by simp [measureReal_def, h0]
    linarith [hp2, stdNormalCDF_lt_one cStar]
  have hprob_lt : IsProbabilityMeasure (P[|{ω | X ω < c}]) :=
    ProbabilityTheory.cond_isProbabilityMeasure hlt_ne0
  have hprob_gt : IsProbabilityMeasure (P[|{ω | c < X ω}]) :=
    ProbabilityTheory.cond_isProbabilityMeasure hgt_ne0
  have hZ_memLp2 : MemLp Z 2 P :=
    (memLp_map_measure_iff (p := 2) aestronglyMeasurable_id hZ.aemeasurable).mp
      (by rw [hZ.map_eq]; exact memLp_id_gaussianReal 2)
  have hZ_memLp2_lt : MemLp Z 2 (P[|{ω | X ω < c}]) :=
    (hZ_memLp2.restrict _).smul_measure (ENNReal.inv_ne_top.mpr hlt_ne0)
  have hZ_memLp2_gt : MemLp Z 2 (P[|{ω | c < X ω}]) :=
    (hZ_memLp2.restrict _).smul_measure (ENNReal.inv_ne_top.mpr hgt_ne0)
  -- (7) & (8): conditional variances via `X = μ + σ * Z`
  have hp7 : variance X (P[|{ω | X ω < c}]) =
      (v : ℝ) * (1 - cStar * invMills cStar - invMills cStar ^ 2) := by
    have hX_fun : X = fun ω => μ + σ * Z ω := funext hX_eq
    conv_lhs => arg 1; rw [hX_fun]
    rw [variance_const_add (hZ_memLp2_lt.const_mul σ).aestronglyMeasurable μ,
      variance_const_mul, hσ_sq, variance_eq_sub hZ_memLp2_lt]
    change (v : ℝ) * ((∫ ω, Z ω ^ 2 ∂P[|{ω | X ω < c}]) - (∫ ω, Z ω ∂P[|{ω | X ω < c}]) ^ 2) = _
    rw [hcond_int _ (fun ω => Z ω ^ 2), hcond_int _ Z, hp1,
      hZ_lt_int (fun u => u ^ 2) (by fun_prop), hZ_lt_int (fun u => u) continuous_id,
      integral_Iic_sq_mul_stdNormalPDF cStar, integral_Iic_id_mul_stdNormalPDF cStar, invMills]
    field_simp [(stdNormalCDF_pos cStar).ne']
  have hp8 : variance X (P[|{ω | c < X ω}]) =
      (v : ℝ) * (1 + cStar * invMills (-cStar) - invMills (-cStar) ^ 2) := by
    have hX_fun : X = fun ω => μ + σ * Z ω := funext hX_eq
    conv_lhs => arg 1; rw [hX_fun]
    rw [variance_const_add (hZ_memLp2_gt.const_mul σ).aestronglyMeasurable μ,
      variance_const_mul, hσ_sq, variance_eq_sub hZ_memLp2_gt]
    change (v : ℝ) * ((∫ ω, Z ω ^ 2 ∂P[|{ω | c < X ω}]) - (∫ ω, Z ω ∂P[|{ω | c < X ω}]) ^ 2) = _
    rw [hcond_int _ (fun ω => Z ω ^ 2), hcond_int _ Z, hp2,
      hZ_gt_int (fun u => u ^ 2) (by fun_prop), hZ_gt_int (fun u => u) continuous_id,
      integral_Ioi_sq_mul_stdNormalPDF cStar, integral_Ioi_id_mul_stdNormalPDF cStar]
    have hpos_up : 1 - stdNormalCDF cStar ≠ 0 := by linarith [stdNormalCDF_lt_one cStar]
    rw [theorem_5_7.1 cStar]
    field_simp [hpos_up]
    ring
  exact ⟨hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8⟩

private lemma integral_min_stdNormal (c : ℝ) :
    ∫ u : ℝ, min u c ∂(gaussianReal 0 1) = c * (1 - stdNormalCDF c) - stdNormalPDF c := by
  have hv1 : (1 : ℝ≥0) ≠ 0 := by norm_num
  have hmem : MemLp (fun u : ℝ => min u c) 2 (gaussianReal 0 1) := by
    refine MemLp.mono' ((memLp_id_gaussianReal 2).norm.add (memLp_const |c|)) (by fun_prop)
      (ae_of_all _ fun u => ?_)
    simp only [Real.norm_eq_abs, Pi.add_apply, id_eq]
    rcases le_total u c with h | h
    · rw [min_eq_left h]; linarith [abs_nonneg c]
    · rw [min_eq_right h]; linarith [abs_nonneg u]
  have hint : Integrable (fun u : ℝ => min u c * stdNormalPDF u) volume := by
    have hi := hmem.integrable one_le_two
    rw [gaussianReal_of_var_ne_zero 0 hv1,
      integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
        (ae_of_all _ fun _ => gaussianPDF_lt_top)] at hi
    exact hi.congr (ae_of_all _ fun u => by simp [toReal_gaussianPDF, smul_eq_mul, mul_comm])
  rw [integral_gaussianReal_eq_integral_smul hv1]
  have hcongr : ∫ u, gaussianPDFReal 0 1 u • min u c = ∫ u, min u c * stdNormalPDF u :=
    integral_congr_ae (ae_of_all _ fun u => by simp [smul_eq_mul, mul_comm, stdNormalPDF])
  rw [hcongr, ← Measure.restrict_univ (μ := volume), ← Iic_union_Ioi (a := c),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint.integrableOn hint.integrableOn]
  have hL : ∫ u in Iic c, min u c * stdNormalPDF u = -stdNormalPDF c := by
    rw [setIntegral_congr_fun measurableSet_Iic fun u hu => by rw [min_eq_left hu]]
    exact integral_Iic_id_mul_stdNormalPDF c
  have hR : ∫ u in Ioi c, min u c * stdNormalPDF u = c * (1 - stdNormalCDF c) := by
    rw [setIntegral_congr_fun measurableSet_Ioi fun u hu => by
      rw [min_eq_right (le_of_lt hu)],
      integral_const_mul, ← one_sub_stdNormalCDF_eq_integral_Ioi c]
  linarith [hL, hR]

private lemma integral_sq_min_stdNormal (c : ℝ) :
    ∫ u : ℝ, (min u c) ^ 2 ∂(gaussianReal 0 1) =
      1 + (c ^ 2 - 1) * (1 - stdNormalCDF c) - c * stdNormalPDF c := by
  have hv1 : (1 : ℝ≥0) ≠ 0 := by norm_num
  have hmem : MemLp (fun u : ℝ => min u c) 2 (gaussianReal 0 1) := by
    refine MemLp.mono' ((memLp_id_gaussianReal 2).norm.add (memLp_const |c|)) (by fun_prop)
      (ae_of_all _ fun u => ?_)
    simp only [Real.norm_eq_abs, Pi.add_apply, id_eq]
    rcases le_total u c with h | h
    · rw [min_eq_left h]; linarith [abs_nonneg c]
    · rw [min_eq_right h]; linarith [abs_nonneg u]
  have hint : Integrable (fun u : ℝ => (min u c) ^ 2 * stdNormalPDF u) volume := by
    have hi := hmem.integrable_sq
    rw [gaussianReal_of_var_ne_zero 0 hv1,
      integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
        (ae_of_all _ fun _ => gaussianPDF_lt_top)] at hi
    exact hi.congr (ae_of_all _ fun u => by simp [toReal_gaussianPDF, smul_eq_mul, mul_comm])
  rw [integral_gaussianReal_eq_integral_smul hv1]
  have hcongr : ∫ u, gaussianPDFReal 0 1 u • (min u c) ^ 2 =
      ∫ u, (min u c) ^ 2 * stdNormalPDF u :=
    integral_congr_ae (ae_of_all _ fun u => by simp [smul_eq_mul, mul_comm, stdNormalPDF])
  rw [hcongr, ← Measure.restrict_univ (μ := volume), ← Iic_union_Ioi (a := c),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint.integrableOn hint.integrableOn]
  have hL : ∫ u in Iic c, (min u c) ^ 2 * stdNormalPDF u =
      stdNormalCDF c - c * stdNormalPDF c := by
    rw [setIntegral_congr_fun measurableSet_Iic fun u hu => by rw [min_eq_left hu]]
    exact integral_Iic_sq_mul_stdNormalPDF c
  have hR : ∫ u in Ioi c, (min u c) ^ 2 * stdNormalPDF u = c ^ 2 * (1 - stdNormalCDF c) := by
    rw [setIntegral_congr_fun measurableSet_Ioi fun u hu => by
      rw [min_eq_right (le_of_lt hu)],
      integral_const_mul, ← one_sub_stdNormalCDF_eq_integral_Ioi c]
  linarith [hL, hR]

/-- PSE Theorem 5.9.
Moments of the censored normal distribution (`X ~ N(μ, v)`, `v ≠ 0`, `σ = √v`, `c* = (c - μ) / σ`),
with part 4 corrected:
(1) `𝔼[min(X, c)] = μ + σ * c* * (1 - Φ(c*)) - σ * φ(c*)`,
(2) `𝔼[max(X, c)] = μ + σ * c* * Φ(c*) + σ * φ(c*)`,
(3) `Var[min(X, c)] = v * (1 + (c*^2 - 1) * (1 - Φ(c*)) - c* * φ(c*) - (c* * (1 - Φ(c*)) - φ(c*))^2)`,
(4) `Var[max(X, c)] = v * (1 + (c*^2 - 1) * Φ(c*) + c* * φ(c*) - (c* * Φ(c*) + φ(c*))^2)`. -/
theorem theorem_5_9 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} {μ : ℝ} {v : ℝ≥0} (hv : v ≠ 0) (c : ℝ)
    (hX : HasLaw X (gaussianReal μ v) P) :
    let σ : ℝ := Real.sqrt (v : ℝ)
    let cStar : ℝ := (c - μ) / σ
    (∫ ω, min (X ω) c ∂P) = μ + σ * cStar * (1 - stdNormalCDF cStar) - σ * stdNormalPDF cStar ∧
    (∫ ω, max (X ω) c ∂P) = μ + σ * cStar * stdNormalCDF cStar + σ * stdNormalPDF cStar ∧
    variance (fun ω => min (X ω) c) P =
      (v : ℝ) * (1 + (cStar ^ 2 - 1) * (1 - stdNormalCDF cStar) - cStar * stdNormalPDF cStar -
        (cStar * (1 - stdNormalCDF cStar) - stdNormalPDF cStar) ^ 2) ∧
    variance (fun ω => max (X ω) c) P =
      (v : ℝ) * (1 + (cStar ^ 2 - 1) * stdNormalCDF cStar + cStar * stdNormalPDF cStar -
        (cStar * stdNormalCDF cStar + stdNormalPDF cStar) ^ 2) := by
  intro σ cStar
  have hv_pos : (0 : ℝ) < v := lt_of_le_of_ne v.coe_nonneg (Ne.symm (NNReal.coe_ne_zero.mpr hv))
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hv_pos
  have hσ_sq : σ ^ 2 = (v : ℝ) := Real.sq_sqrt hv_pos.le
  let Z : Ω → ℝ := fun ω => (X ω - μ) / σ
  have hZ : HasLaw Z (gaussianReal 0 1) P := standardized_stdNormal hv hX
  have hmono : Monotone (fun t : ℝ => μ + σ * t) :=
    fun a b hab => add_le_add_right (mul_le_mul_of_nonneg_left hab hσ_pos.le) μ
  have hc_eq : c = μ + σ * cStar := by
    simp only [cStar]; field_simp [hσ_pos.ne']; ring
  have hmin_eq : (fun ω => min (X ω) c) = fun ω => μ + σ * min (Z ω) cStar := by
    ext ω
    have hx : X ω = μ + σ * Z ω := by simp only [Z]; field_simp [hσ_pos.ne']; ring
    rw [hx, hc_eq, ← hmono.map_min]
  have hmax_eq : (fun ω => max (X ω) c) = fun ω => μ - σ * min (-Z ω) (-cStar) := by
    ext ω
    have hx : X ω = μ + σ * Z ω := by simp only [Z]; field_simp [hσ_pos.ne']; ring
    have hmax_min : max (Z ω) cStar = -min (-Z ω) (-cStar) := by
      simp [min_neg_neg]
    rw [hx, hc_eq, ← hmono.map_max, hmax_min]
    ring
  have hnegZ : HasLaw (fun ω => -Z ω) (gaussianReal 0 1) P := by
    change HasLaw (-Z) (gaussianReal 0 1) P
    simpa using gaussianReal_neg hZ
  have hmem_min_std : ∀ a : ℝ, MemLp (fun u : ℝ => min u a) 2 (gaussianReal 0 1) := by
    intro a
    refine MemLp.mono' ((memLp_id_gaussianReal 2).norm.add (memLp_const |a|)) (by fun_prop)
      (ae_of_all _ fun u => ?_)
    simp only [Real.norm_eq_abs, Pi.add_apply, id_eq]
    rcases le_total u a with h | h
    · rw [min_eq_left h]; linarith [abs_nonneg a]
    · rw [min_eq_right h]; linarith [abs_nonneg u]
  have hmem_Zmin : MemLp (fun ω => min (Z ω) cStar) 2 P := by
    change MemLp ((fun u : ℝ => min u cStar) ∘ Z) 2 P
    exact (memLp_map_measure_iff (p := 2) (g := fun u : ℝ => min u cStar)
      (by fun_prop) hZ.aemeasurable).mp (by rw [hZ.map_eq]; exact hmem_min_std cStar)
  have hmem_negZmin : MemLp (fun ω => min (-Z ω) (-cStar)) 2 P := by
    change MemLp ((fun u : ℝ => min u (-cStar)) ∘ (fun ω => -Z ω)) 2 P
    exact (memLp_map_measure_iff (p := 2) (g := fun u : ℝ => min u (-cStar))
      (by fun_prop) hnegZ.aemeasurable).mp (by rw [hnegZ.map_eq]; exact hmem_min_std (-cStar))
  -- Part 1
  have hp1 : (∫ ω, min (X ω) c ∂P) =
      μ + σ * cStar * (1 - stdNormalCDF cStar) - σ * stdNormalPDF cStar := by
    rw [hmin_eq, integral_add (integrable_const μ)
      ((hmem_Zmin.integrable one_le_two).const_mul σ),
      integral_const, probReal_univ, one_smul, integral_const_mul]
    have hmap_int : (∫ ω, min (Z ω) cStar ∂P) = ∫ u, min u cStar ∂(gaussianReal 0 1) := by
      rw [← hZ.map_eq]
      exact (integral_map hZ.aemeasurable (f := fun u : ℝ => min u cStar) (by fun_prop)).symm
    rw [hmap_int, integral_min_stdNormal cStar]
    ring
  -- Part 2 (via reflection `-Z ~ N(0, 1)` at `-cStar`)
  have hsym := result_5_2_standard_normal_symmetry (-cStar)
  simp only [neg_neg] at hsym
  change stdNormalPDF cStar = stdNormalPDF (-cStar) ∧
    stdNormalCDF (-cStar) = 1 - stdNormalCDF cStar at hsym
  have hp2 : (∫ ω, max (X ω) c ∂P) =
      μ + σ * cStar * stdNormalCDF cStar + σ * stdNormalPDF cStar := by
    have hrew : (fun ω => μ - σ * min (-Z ω) (-cStar)) =
        fun ω => μ + (-σ) * min (-Z ω) (-cStar) := by ext ω; ring
    rw [hmax_eq, hrew, integral_add (integrable_const μ)
      ((hmem_negZmin.integrable one_le_two).const_mul (-σ)),
      integral_const, probReal_univ, one_smul, integral_const_mul]
    have hmap_int : (∫ ω, min (-Z ω) (-cStar) ∂P) = ∫ u, min u (-cStar) ∂(gaussianReal 0 1) := by
      rw [← hnegZ.map_eq]
      exact (integral_map hnegZ.aemeasurable (f := fun u : ℝ => min u (-cStar)) (by fun_prop)).symm
    rw [hmap_int, integral_min_stdNormal (-cStar), ← hsym.1, hsym.2]
    ring
  -- Part 3
  have hp3 : variance (fun ω => min (X ω) c) P =
      (v : ℝ) * (1 + (cStar ^ 2 - 1) * (1 - stdNormalCDF cStar) - cStar * stdNormalPDF cStar -
        (cStar * (1 - stdNormalCDF cStar) - stdNormalPDF cStar) ^ 2) := by
    rw [hmin_eq, variance_const_add (hmem_Zmin.const_mul σ).aestronglyMeasurable μ,
      variance_const_mul, hσ_sq]
    have hmap_var : variance (fun ω => min (Z ω) cStar) P =
        variance (fun u : ℝ => min u cStar) (gaussianReal 0 1) := by
      rw [← hZ.map_eq]
      exact (variance_map (X := fun u : ℝ => min u cStar) (by fun_prop) hZ.aemeasurable).symm
    rw [hmap_var, variance_eq_sub (hmem_min_std cStar)]
    change (v : ℝ) * ((∫ u, (min u cStar) ^ 2 ∂gaussianReal 0 1) -
      (∫ u, min u cStar ∂gaussianReal 0 1) ^ 2) = _
    rw [integral_sq_min_stdNormal cStar, integral_min_stdNormal cStar]
  -- Part 4 (via reflection `-Z ~ N(0, 1)` at `-cStar`)
  have hp4 : variance (fun ω => max (X ω) c) P =
      (v : ℝ) * (1 + (cStar ^ 2 - 1) * stdNormalCDF cStar + cStar * stdNormalPDF cStar -
        (cStar * stdNormalCDF cStar + stdNormalPDF cStar) ^ 2) := by
    have hrew : (fun ω => μ - σ * min (-Z ω) (-cStar)) =
        fun ω => μ + (-σ) * min (-Z ω) (-cStar) := by ext ω; ring
    rw [hmax_eq, hrew, variance_const_add (hmem_negZmin.const_mul (-σ)).aestronglyMeasurable μ,
      variance_const_mul, neg_sq, hσ_sq]
    have hmap_var : variance (fun ω => min (-Z ω) (-cStar)) P =
        variance (fun u : ℝ => min u (-cStar)) (gaussianReal 0 1) := by
      rw [← hnegZ.map_eq]
      exact (variance_map (X := fun u : ℝ => min u (-cStar)) (by fun_prop) hnegZ.aemeasurable).symm
    rw [hmap_var, variance_eq_sub (hmem_min_std (-cStar))]
    change (v : ℝ) * ((∫ u, (min u (-cStar)) ^ 2 ∂gaussianReal 0 1) -
      (∫ u, min u (-cStar) ∂gaussianReal 0 1) ^ 2) = _
    rw [integral_sq_min_stdNormal (-cStar), integral_min_stdNormal (-cStar),
      ← hsym.1, hsym.2]
    ring
  exact ⟨hp1, hp2, hp3, hp4⟩

end Hansen_PSE.Ch05
