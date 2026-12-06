import Hansen_PSE.Common.StudentT
import Hansen_PSE.AppA.IntegrationAndGamma
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.CDF
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.ZetaValues
import StatLean.MultipleTesting.ForMathlib.GammaMoments

/-!
PSE Chapter 3, Part 3: Student t, Logistic, and Chi-Square Distributions
(Sections 3.14-3.16).
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Topology Nat

namespace Hansen_PSE.Ch03

open Hansen_PSE.Common

/-! ### Section 3.16: Chi-Square Distribution (Moments, Special Case, MGF, Inverse Moment) -/

/-- PSE Result (3.16 chi-square moments).
For `0 < r`, the chi-square distribution `chiSqReal r` (`gammaMeasure (r / 2) (1 / 2)`) has
mean `r` and variance `2 * r`. -/
theorem result_3_16_chi_square_moments {r : ℝ} (hr : 0 < r) :
    ∫ x, x ∂(chiSqReal r) = r ∧ Var[id; chiSqReal r] = 2 * r := by
  have hr2 : 0 < r / 2 := by linarith
  have h12 : (0 : ℝ) < 1 / 2 := by norm_num
  have : IsProbabilityMeasure (chiSqReal r) := isProbabilityMeasure_chiSqReal hr
  have hmean : ∫ x, x ∂(chiSqReal r) = r := by
    change ∫ x, x ∂(gammaMeasure (r / 2) (1 / 2)) = r
    rw [StatLean.MultipleTesting.integral_id_gammaMeasure hr2 h12]
    ring
  refine ⟨hmean, ?_⟩
  rw [variance_eq_integral aemeasurable_id]
  simp only [id_eq, hmean]
  have hv := StatLean.MultipleTesting.variance_gammaMeasure hr2 h12
  have hrr : (r / 2) / (1 / 2 : ℝ) = r := by ring
  rw [hrr] at hv
  change ∫ x, (x - r) ^ 2 ∂(gammaMeasure (r / 2) (1 / 2)) = 2 * r
  rw [hv]
  ring

/-- PSE Result (3.16 chi-square moments).
`HasLaw` companion for `chiSqReal r`: if `0 < r` and `HasLaw Q (chiSqReal r) P`, then
`𝔼[Q] = r` and `Var[Q] = 2 * r`. -/
theorem result_3_16_chi_square_moments_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Q : Ω → ℝ} {r : ℝ} (hr : 0 < r) (hQ : HasLaw Q (chiSqReal r) P) :
    P[Q] = r ∧ Var[Q; P] = 2 * r := by
  obtain ⟨hmean, hvar⟩ := result_3_16_chi_square_moments hr
  exact ⟨hQ.integral_eq.trans hmean, hQ.variance_eq.trans hvar⟩

/-- PSE Result (3.16 exponential special case of chi-square).
When `r = 2`, the chi-square distribution `chiSqReal 2` (`gammaMeasure (2 / 2) (1 / 2)`) equals
`expMeasure (1 / 2)` (the exponential distribution with scale `λ = 2`). -/
theorem result_3_16_exponential_special_case_chi :
    chiSqReal 2 = expMeasure (1 / 2) ∧
      gammaMeasure (2 / 2) (1 / 2) = expMeasure (1 / 2) := by
  unfold chiSqReal expMeasure
  norm_num

/-- PSE Theorem 3.2.
Moment generating function of `chiSqReal r`: for `0 < r` and `t < 1 / 2`,
`mgf id (chiSqReal r) t = (1 - 2 * t) ^ (-(r / 2))`. -/
theorem theorem_3_2 {r t : ℝ} (hr : 0 < r) (ht : t < 1 / 2) :
    mgf id (chiSqReal r) t = (1 - 2 * t) ^ (-(r / 2)) := by
  have hr2 : 0 < r / 2 := by linarith
  have hb : 0 < 1 - 2 * t := by linarith
  have h12t : 0 < (1 / 2 : ℝ) - t := by linarith
  simp only [mgf, id_eq, chiSqReal]
  rw [StatLean.MultipleTesting.mgf_gammaMeasure hr2 (by norm_num) ht]
  have hbase : (1 / 2 : ℝ) / (1 / 2 - t) = (1 - 2 * t) ^ (-1 : ℝ) := by
    rw [Real.rpow_neg hb.le, Real.rpow_one]
    field_simp [hb.ne', h12t.ne']
  rw [hbase, ← Real.rpow_mul hb.le]
  congr 1
  ring

/-- PSE Theorem 3.2.
`HasLaw` companion for the chi-square MGF: if `0 < r`, `t < 1 / 2`, and `HasLaw Q (chiSqReal r) P`,
then `mgf Q P t = (1 - 2 * t) ^ (-(r / 2))`. -/
theorem theorem_3_2_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Q : Ω → ℝ} {r t : ℝ} (hr : 0 < r) (ht : t < 1 / 2) (hQ : HasLaw Q (chiSqReal r) P) :
    mgf Q P t = (1 - 2 * t) ^ (-(r / 2)) := by
  rw [← mgf_id_map hQ.aemeasurable, hQ.map_eq, theorem_3_2 hr ht]

/-- PSE Theorem 3.2.
Necessity of `t < 1 / 2`: for `0 < r` and `1 / 2 ≤ t`, `x ↦ exp (t * x)` is not
integrable under `chiSqReal r`, so `𝔼[exp (t Q)] = +∞` and the closed form has no finite
counterpart there. -/
theorem theorem_3_2_not_integrable {r t : ℝ} (hr : 0 < r) (ht : 1 / 2 ≤ t) :
    ¬ Integrable (fun x : ℝ => Real.exp (t * x)) (chiSqReal r) := by
  intro hint
  have hr2 : 0 < r / 2 := by linarith
  have h12 : (0 : ℝ) < 1 / 2 := by norm_num
  have hmeasG : Measurable (gammaPDF (r / 2) (1 / 2)) :=
    (measurable_gammaPDFReal (r / 2) (1 / 2)).ennreal_ofReal
  rw [chiSqReal, gammaMeasure, integrable_withDensity_iff hmeasG
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hint
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = (1 / 2 : ℝ) ^ (r / 2) / Real.Gamma (r / 2) := ⟨_, rfl⟩
  have hCpos : 0 < C := by
    rw [hC]; exact div_pos (by positivity) (Real.Gamma_pos_of_pos hr2)
  have hlow : IntegrableOn (fun x : ℝ => C * x ^ (r / 2 - 1)) (Ioi 1) volume := by
    refine hint.integrableOn.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [mem_Ioi] at hx
    have hx0 : 0 < x := lt_trans zero_lt_one hx
    have hnn : 0 ≤ C * x ^ (r / 2 - 1) := mul_nonneg hCpos.le (Real.rpow_pos_of_pos hx0 _).le
    rw [Real.norm_of_nonneg hnn, gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg hr2 h12 x),
      gammaPDFReal, ite_eq_left hx0.le]
    have hexp : 1 ≤ Real.exp (t * x) * Real.exp (-(1 / 2 * x)) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    calc C * x ^ (r / 2 - 1) = C * x ^ (r / 2 - 1) * 1 := (mul_one _).symm
      _ ≤ C * x ^ (r / 2 - 1) * (Real.exp (t * x) * Real.exp (-(1 / 2 * x))) :=
          mul_le_mul_of_nonneg_left hexp hnn
      _ = Real.exp (t * x) * ((1 / 2 : ℝ) ^ (r / 2) / Real.Gamma (r / 2) * x ^ (r / 2 - 1) *
            Real.exp (-(1 / 2 * x))) := by rw [hC]; ring
  have hpow : IntegrableOn (fun x : ℝ => x ^ (r / 2 - 1)) (Ioi 1) volume := by
    refine IntegrableOn.congr_fun (hlow.const_mul C⁻¹) (fun x _ => ?_) measurableSet_Ioi
    exact inv_mul_cancel_left₀ hCpos.ne' _
  rw [integrableOn_Ioi_rpow_iff zero_lt_one] at hpow
  linarith

/-- PSE Theorem 3.3.
Inverse moment of the chi-square distribution: for `2 < r` (correcting the printed `r ≥ 2`),
`x ↦ x⁻¹` is integrable under `chiSqReal r` and `∫ x, x⁻¹ ∂(chiSqReal r) = 1 / (r - 2)`. -/
theorem theorem_3_3 {r : ℝ} (hr : 2 < r) :
    Integrable (fun x : ℝ => x⁻¹) (chiSqReal r) ∧
      ∫ x : ℝ, x⁻¹ ∂(chiSqReal r) = 1 / (r - 2) := by
  have hr0 : 0 < r := by linarith
  have hr2 : 0 < r / 2 := by linarith
  have hr21 : 0 < r / 2 - 1 := by linarith
  have h12 : (0 : ℝ) < 1 / 2 := by norm_num
  have hmeasG : Measurable (gammaPDF (r / 2) (1 / 2)) :=
    (measurable_gammaPDFReal (r / 2) (1 / 2)).ennreal_ofReal
  set C : ℝ := (1 / 2 : ℝ) ^ (r / 2) / Real.Gamma (r / 2) with hC
  have hpt : EqOn (fun x : ℝ => x⁻¹ * gammaPDFReal (r / 2) (1 / 2) x)
      (fun x : ℝ => C * (x ^ ((r / 2 - 1) - 1) * Real.exp (-(1 / 2 * x)))) (Ioi 0) := by
    intro x hx
    rw [mem_Ioi] at hx
    dsimp only
    rw [gammaPDFReal, ite_eq_left hx.le, ← Real.rpow_neg_one x]
    have hpow : x ^ (-1 : ℝ) * x ^ (r / 2 - 1) = x ^ ((r / 2 - 1) - 1) := by
      rw [← Real.rpow_add hx]; congr 1; ring
    calc
      x ^ (-1 : ℝ) * ((1 / 2) ^ (r / 2) / Real.Gamma (r / 2) *
          x ^ (r / 2 - 1) * Real.exp (-(1 / 2 * x)))
        = C * ((x ^ (-1 : ℝ) * x ^ (r / 2 - 1)) * Real.exp (-(1 / 2 * x))) := by
            rw [hC]; ring
      _ = C * (x ^ ((r / 2 - 1) - 1) * Real.exp (-(1 / 2 * x))) := by rw [hpow]
  have hbase := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (r / 2 - 1) - 1)
    (b := 1 / 2) (by linarith) (by norm_num) h12
  have hint_rhs : IntegrableOn
      (fun x : ℝ => C * (x ^ ((r / 2 - 1) - 1) * Real.exp (-(1 / 2 * x)))) (Ioi 0) volume := by
    refine IntegrableOn.congr_fun (hbase.const_mul C) (fun x _ => ?_) measurableSet_Ioi
    change C * (x ^ ((r / 2 - 1) - 1) * Real.exp (-(1 / 2 : ℝ) * x ^ (1 : ℝ))) = _
    rw [Real.rpow_one, neg_mul]
  have hint_Ioi : IntegrableOn (fun x : ℝ => x⁻¹ * gammaPDFReal (r / 2) (1 / 2) x) (Ioi 0) volume :=
    hint_rhs.congr_fun hpt.symm measurableSet_Ioi
  have hint_Iio : IntegrableOn (fun x : ℝ => x⁻¹ * gammaPDFReal (r / 2) (1 / 2) x) (Iio 0) volume := by
    refine integrableOn_zero.congr_fun (fun x hx => ?_) measurableSet_Iio
    rw [mem_Iio] at hx
    dsimp only
    rw [gammaPDFReal, ite_eq_right (not_le.mpr hx), mul_zero]
  have hint_Iic : IntegrableOn (fun x : ℝ => x⁻¹ * gammaPDFReal (r / 2) (1 / 2) x) (Iic 0) volume :=
    (integrableOn_Iic_iff_integrableOn_Iio).mpr hint_Iio
  have hint_vol : Integrable (fun x : ℝ => x⁻¹ * gammaPDFReal (r / 2) (1 / 2) x) volume := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
    exact ⟨hint_Iic, hint_Ioi⟩
  have hint_chi : Integrable (fun x : ℝ => x⁻¹) (chiSqReal r) := by
    rw [chiSqReal, gammaMeasure, integrable_withDensity_iff hmeasG
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine hint_vol.congr (ae_of_all _ fun x => ?_)
    dsimp only
    rw [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg hr2 h12 x)]
  refine ⟨hint_chi, ?_⟩
  rw [chiSqReal, gammaMeasure,
    integral_withDensity_eq_integral_toReal_smul hmeasG (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have htoReal : (fun x : ℝ => (gammaPDF (r / 2) (1 / 2) x).toReal • x⁻¹) =
      fun x : ℝ => x⁻¹ * gammaPDFReal (r / 2) (1 / 2) x := by
    ext x
    rw [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg hr2 h12 x), smul_eq_mul, mul_comm]
  rw [htoReal, ← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint_vol.integrableOn hint_vol.integrableOn,
    integral_Iic_eq_integral_Iio]
  have hzero_left : ∫ x in Iio (0 : ℝ), x⁻¹ * gammaPDFReal (r / 2) (1 / 2) x = 0 := by
    rw [setIntegral_congr_fun measurableSet_Iio (g := fun _ => 0)]
    · simp
    · intro x hx
      rw [mem_Iio] at hx
      dsimp only
      rw [gammaPDFReal, ite_eq_right (not_le.mpr hx), mul_zero]
  rw [hzero_left, zero_add, setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul,
    Real.integral_rpow_mul_exp_neg_mul_Ioi hr21 h12]
  have hdiv : (1 : ℝ) / (1 / 2) = 2 := by norm_num
  have hG : Real.Gamma (r / 2) = (r / 2 - 1) * Real.Gamma (r / 2 - 1) := by
    have h := Real.Gamma_add_one hr21.ne'
    rwa [sub_add_cancel] at h
  have htwo : (1 / 2 : ℝ) ^ (r / 2) * (2 : ℝ) ^ (r / 2 - 1) = 1 / 2 := by
    have h1 : (1 / 2 : ℝ) ^ (r / 2) = (2 : ℝ) ^ (-(r / 2)) := by
      rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]
    rw [h1, ← Real.rpow_add two_pos, show -(r / 2) + (r / 2 - 1) = (-1 : ℝ) from by ring,
      Real.rpow_neg_one]
    norm_num
  rw [hdiv, hC, hG]
  have hGr1 : Real.Gamma (r / 2 - 1) ≠ 0 := (Real.Gamma_pos_of_pos hr21).ne'
  have hGr2 : Real.Gamma ((r - 2) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hr_sub2 : r - 2 ≠ 0 := by linarith
  calc
    (1 / 2 : ℝ) ^ (r / 2) / ((r / 2 - 1) * Real.Gamma (r / 2 - 1)) *
        ((2 : ℝ) ^ (r / 2 - 1) * Real.Gamma (r / 2 - 1))
      = ((1 / 2 : ℝ) ^ (r / 2) * (2 : ℝ) ^ (r / 2 - 1)) / (r / 2 - 1) := by
          field_simp [hGr1, hGr2, hr21.ne']
    _ = 1 / (r - 2) := by
          rw [htwo]
          field_simp [hr21.ne', hr_sub2]

/-- PSE Theorem 3.3.
Converse of the integrability half: for `0 < r ≤ 2`, `x ↦ x⁻¹` is not
integrable under `chiSqReal r`, so `𝔼[1 / Q] = +∞`. In particular the printed case `r = 2`
fails, which is why `theorem_3_3` assumes `2 < r`. -/
theorem theorem_3_3_not_integrable {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 2) :
    ¬ Integrable (fun x : ℝ => x⁻¹) (chiSqReal r) := by
  intro hint
  have hr2 : 0 < r / 2 := by linarith
  have h12 : (0 : ℝ) < 1 / 2 := by norm_num
  have hmeasG : Measurable (gammaPDF (r / 2) (1 / 2)) :=
    (measurable_gammaPDFReal (r / 2) (1 / 2)).ennreal_ofReal
  rw [chiSqReal, gammaMeasure, integrable_withDensity_iff hmeasG
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hint
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = (1 / 2 : ℝ) ^ (r / 2) / Real.Gamma (r / 2) := ⟨_, rfl⟩
  have hCpos : 0 < C := by
    rw [hC]; exact div_pos (by positivity) (Real.Gamma_pos_of_pos hr2)
  have hcpos : 0 < C * Real.exp (-(1 / 2 : ℝ)) := mul_pos hCpos (Real.exp_pos _)
  have hlow : IntegrableOn (fun x : ℝ => C * Real.exp (-(1 / 2 : ℝ)) * x ^ (-1 : ℝ))
      (Ioo 0 1) volume := by
    refine hint.integrableOn.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    obtain ⟨hx0, hx1⟩ := hx
    have hnn : 0 ≤ C * Real.exp (-(1 / 2 : ℝ)) * x ^ (-1 : ℝ) :=
      mul_nonneg hcpos.le (Real.rpow_pos_of_pos hx0 _).le
    rw [Real.norm_of_nonneg hnn, gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg hr2 h12 x),
      gammaPDFReal, ite_eq_left hx0.le]
    have hpow : x ^ (-1 : ℝ) ≤ x ^ (r / 2 - 2) :=
      Real.rpow_le_rpow_of_exponent_ge hx0 hx1.le (by linarith)
    have hexp : Real.exp (-(1 / 2 : ℝ)) ≤ Real.exp (-(1 / 2 * x)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hmul : x ^ (-1 : ℝ) * x ^ (r / 2 - 1) = x ^ (r / 2 - 2) := by
      rw [← Real.rpow_add hx0]; congr 1; ring
    have hsplit : x⁻¹ * ((1 / 2 : ℝ) ^ (r / 2) / Real.Gamma (r / 2) * x ^ (r / 2 - 1) *
        Real.exp (-(1 / 2 * x))) = C * (x ^ (r / 2 - 2) * Real.exp (-(1 / 2 * x))) := by
      rw [← Real.rpow_neg_one x, hC, ← hmul]; ring
    rw [hsplit]
    have h1 : x ^ (-1 : ℝ) * Real.exp (-(1 / 2 : ℝ)) ≤
        x ^ (r / 2 - 2) * Real.exp (-(1 / 2 * x)) :=
      mul_le_mul hpow hexp (Real.exp_pos _).le (Real.rpow_pos_of_pos hx0 _).le
    calc C * Real.exp (-(1 / 2 : ℝ)) * x ^ (-1 : ℝ)
        = C * (x ^ (-1 : ℝ) * Real.exp (-(1 / 2 : ℝ))) := by ring
      _ ≤ C * (x ^ (r / 2 - 2) * Real.exp (-(1 / 2 * x))) := mul_le_mul_of_nonneg_left h1 hCpos.le
  have hinv : IntegrableOn (fun x : ℝ => x ^ (-1 : ℝ)) (Ioo 0 1) volume := by
    refine IntegrableOn.congr_fun (hlow.const_mul (C * Real.exp (-(1 / 2 : ℝ)))⁻¹)
      (fun x _ => ?_) measurableSet_Ioo
    exact inv_mul_cancel_left₀ hcpos.ne' _
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one] at hinv
  exact lt_irrefl _ hinv

/-! ### Section 3.14: Student t Distribution (Moments, Normal Limit, Scaled Variance) -/

/-- PSE Result (3.14 Student t moments).
Moment threshold for `studentT r`: for `0 < r` and `0 ≤ p`,
`Integrable (fun x => |x| ^ p) (studentT r) ↔ p < r`. -/
theorem result_3_14_student_t_moments_part3 {r p : ℝ} (hr : 0 < r) (hp : 0 ≤ p) :
    Integrable (fun x : ℝ => |x| ^ p) (studentT r) ↔ p < r := by
  let g : ℝ → ℝ := fun x => |x| ^ p * studentTPDFReal r x
  have hg_cont : Continuous g := by
    rcases eq_or_lt_of_le hp with rfl | hp_pos
    · have h0 : g = studentTPDFReal r := by
        ext x
        dsimp only [g]
        rw [Real.rpow_zero, one_mul]
      rw [h0]
      exact continuous_studentTPDFReal hr
    · exact (continuous_abs.rpow_const fun _ => Or.inr hp_pos.le).mul
        (continuous_studentTPDFReal hr)
  have hg_even : ∀ x : ℝ, g (-x) = g x := fun x => by simp [g]
  have hiff_vol : Integrable (fun x : ℝ => |x| ^ p) (studentT r) ↔ Integrable g volume := by
    rw [studentT, integrable_withDensity_iff (measurable_studentTPDF r)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integrable_congr (ae_of_all _ fun x => ?_)
    dsimp only [g]
    rw [studentTPDF, ENNReal.toReal_ofReal (studentTPDFReal_nonneg hr x)]
  have hiff_Ioi : Integrable g volume ↔ IntegrableOn g (Ioi 1) volume := by
    constructor
    · exact fun h => h.integrableOn
    · intro hIoi
      have hIcc : IntegrableOn g (Icc (-1) 1) volume :=
        hg_cont.continuousOn.integrableOn_compact isCompact_Icc
      have hIio : IntegrableOn g (Iio (-1)) volume := by
        have hmp : MeasurePreserving (fun x : ℝ => -x) volume volume :=
          Measure.measurePreserving_neg volume
        have hpre : (fun x : ℝ => -x) ⁻¹' Ioi (1 : ℝ) = Iio (-1) := by
          ext x; simp
        have hc := (hmp.integrableOn_comp_preimage
          (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr hIoi
        rw [hpre] at hc
        exact hc.congr_fun (fun x _ => hg_even x) measurableSet_Iio
      have h_univ : (univ : Set ℝ) = (Iio (-1) ∪ Icc (-1) 1) ∪ Ioi 1 := by
        ext x
        simp only [mem_univ, mem_union, mem_Iio, mem_Icc, mem_Ioi, true_iff]
        rcases lt_or_ge x (-1) with h1 | h1
        · exact Or.inl (Or.inl h1)
        · rcases le_or_gt x 1 with h2 | h2
          · exact Or.inl (Or.inr ⟨h1, h2⟩)
          · exact Or.inr h2
      rw [← integrableOn_univ, h_univ, integrableOn_union, integrableOn_union]
      exact ⟨⟨hIio, hIcc⟩, hIoi⟩
  set K : ℝ := Real.Gamma ((r + 1) / 2) / (Real.sqrt (r * Real.pi) * Real.Gamma (r / 2))
  have hK : 0 < K := by
    have : 0 < (r + 1) / 2 := by linarith
    have : 0 < r / 2 := by linarith
    positivity
  set c₁ : ℝ := K * (1 + 1 / r) ^ (-(r + 1) / 2)
  set c₂ : ℝ := K * (1 / r) ^ (-(r + 1) / 2)
  have hc₁ : 0 < c₁ := by positivity
  have hc₂ : 0 < c₂ := by positivity
  have hbds : ∀ x ∈ Ioi (1 : ℝ),
      c₁ * x ^ (p - r - 1) ≤ g x ∧ g x ≤ c₂ * x ^ (p - r - 1) := by
    intro x hx
    rw [mem_Ioi] at hx
    have hx0 : 0 < x := lt_trans zero_lt_one hx
    have hxsq : 1 < x ^ 2 := by nlinarith
    have hexp_np : -(r + 1) / 2 ≤ 0 := by linarith
    have hlo_base : (1 / r) * x ^ 2 ≤ 1 + x ^ 2 / r := by ring_nf; linarith
    have hhi_base : 1 + x ^ 2 / r ≤ (1 + 1 / r) * x ^ 2 := by
      have : 1 ≤ x ^ 2 := hxsq.le
      ring_nf; linarith
    have hb1 : 0 < (1 / r) * x ^ 2 := by positivity
    have hb2 : 0 < 1 + x ^ 2 / r := by positivity
    have hrpow_lo :
        ((1 + 1 / r) * x ^ 2) ^ (-(r + 1) / 2) ≤ (1 + x ^ 2 / r) ^ (-(r + 1) / 2) :=
      Real.rpow_le_rpow_of_nonpos hb2 hhi_base hexp_np
    have hrpow_hi :
        (1 + x ^ 2 / r) ^ (-(r + 1) / 2) ≤ ((1 / r) * x ^ 2) ^ (-(r + 1) / 2) :=
      Real.rpow_le_rpow_of_nonpos hb1 hlo_base hexp_np
    have hsimp_x2 : (x ^ 2) ^ (-(r + 1) / 2) = x ^ (-(r + 1)) := by
      rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx0.le]
      congr 1; ring
    have hrpow_lo' :
        (1 + 1 / r) ^ (-(r + 1) / 2) * x ^ (-(r + 1)) ≤ (1 + x ^ 2 / r) ^ (-(r + 1) / 2) := by
      rwa [Real.mul_rpow (by positivity) (sq_nonneg x), hsimp_x2] at hrpow_lo
    have hrpow_hi' :
        (1 + x ^ 2 / r) ^ (-(r + 1) / 2) ≤ (1 / r) ^ (-(r + 1) / 2) * x ^ (-(r + 1)) := by
      rwa [Real.mul_rpow (by positivity) (sq_nonneg x), hsimp_x2] at hrpow_hi
    have hxp_mul : x ^ p * x ^ (-(r + 1)) = x ^ (p - r - 1) := by
      rw [← Real.rpow_add hx0]; congr 1; ring
    have hgx : g x = K * x ^ p * (1 + x ^ 2 / r) ^ (-(r + 1) / 2) := by
      dsimp only [g, studentTPDFReal, K]
      rw [abs_of_pos hx0]
      ring
    rw [hgx]
    have hKxp : 0 ≤ K * x ^ p := by positivity
    constructor
    · calc
        c₁ * x ^ (p - r - 1)
          = (K * x ^ p) * ((1 + 1 / r) ^ (-(r + 1) / 2) * x ^ (-(r + 1))) := by
              rw [← hxp_mul]; dsimp only [c₁]; ring
        _ ≤ (K * x ^ p) * (1 + x ^ 2 / r) ^ (-(r + 1) / 2) :=
              mul_le_mul_of_nonneg_left hrpow_lo' hKxp
    · calc
        (K * x ^ p) * (1 + x ^ 2 / r) ^ (-(r + 1) / 2)
          ≤ (K * x ^ p) * ((1 / r) ^ (-(r + 1) / 2) * x ^ (-(r + 1))) :=
              mul_le_mul_of_nonneg_left hrpow_hi' hKxp
        _ = c₂ * x ^ (p - r - 1) := by
              rw [← hxp_mul]; dsimp only [c₂]; ring
  rw [hiff_vol, hiff_Ioi]
  have hiff_rpow : IntegrableOn g (Ioi 1) volume ↔
      IntegrableOn (fun x : ℝ => x ^ (p - r - 1)) (Ioi 1) volume := by
    constructor
    · intro hg_int
      have hc1_int : IntegrableOn (fun x : ℝ => c₁ * x ^ (p - r - 1)) (Ioi 1) volume := by
        refine hg_int.mono' (by fun_prop) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hx0 : 0 < x := lt_trans zero_lt_one hx
        have hnn : 0 ≤ c₁ * x ^ (p - r - 1) := by positivity
        rw [Real.norm_of_nonneg hnn]
        exact (hbds x hx).1
      have hmul : IntegrableOn (fun x : ℝ => c₁⁻¹ * (c₁ * x ^ (p - r - 1))) (Ioi 1) volume :=
        hc1_int.const_mul c₁⁻¹
      refine hmul.congr_fun (fun x _ => ?_) measurableSet_Ioi
      dsimp only
      field_simp [hc₁.ne']
    · intro hr_int
      refine (hr_int.const_mul c₂).mono' hg_cont.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hnn : 0 ≤ g x := mul_nonneg (by positivity) (studentTPDFReal_nonneg hr x)
      rw [Real.norm_of_nonneg hnn]
      exact (hbds x hx).2
  rw [hiff_rpow, integrableOn_Ioi_rpow_iff zero_lt_one]
  constructor <;> intro h <;> linarith

/-- PSE Result (3.14 Student t moments).
Mean of `studentT r`: for `1 < r`, `id` is integrable and `∫ x, x ∂(studentT r) = 0`. -/
theorem result_3_14_student_t_moments_part1 {r : ℝ} (hr : 1 < r) :
    Integrable (id : ℝ → ℝ) (studentT r) ∧ ∫ x, x ∂(studentT r) = 0 := by
  have hr0 : 0 < r := by linarith
  have habs : Integrable (fun x : ℝ => |x| ^ (1 : ℝ)) (studentT r) :=
    (result_3_14_student_t_moments_part3 hr0 zero_le_one).mpr hr
  have hint : Integrable (id : ℝ → ℝ) (studentT r) := by
    rw [← integrable_norm_iff aestronglyMeasurable_id]
    refine habs.congr (ae_of_all _ fun x => ?_)
    simp [Real.norm_eq_abs]
  refine ⟨hint, ?_⟩
  have hsym : ∫ x, x ∂(studentT r) = -∫ x, x ∂(studentT r) := by
    calc
      ∫ x, x ∂(studentT r) = ∫ x, x ∂((studentT r).map (fun y => -y)) := by
        rw [studentT_map_neg]
      _ = ∫ y, (-y) ∂(studentT r) := integral_map measurable_neg.aemeasurable aestronglyMeasurable_id
      _ = -∫ y, y ∂(studentT r) := integral_neg _
  linarith

/-- PSE Result (3.14 Student t moments).
Variance of `studentT r`: for `2 < r`, `MemLp id 2 (studentT r)` and
`Var[id; studentT r] = r / (r - 2)`. -/
theorem result_3_14_student_t_moments_part2 {r : ℝ} (hr : 2 < r) :
    MemLp (id : ℝ → ℝ) 2 (studentT r) ∧ Var[id; studentT r] = r / (r - 2) := by
  have hr1 : 1 < r := by linarith
  have hr0 : 0 < r := by linarith
  have : IsProbabilityMeasure (studentT r) := isProbabilityMeasure_studentT hr0
  have : IsProbabilityMeasure (chiSqReal r) := isProbabilityMeasure_chiSqReal hr0
  have habs2 : Integrable (fun x : ℝ => |x| ^ (2 : ℝ)) (studentT r) :=
    (result_3_14_student_t_moments_part3 hr0 zero_le_two).mpr hr
  have hint2 : Integrable (fun x : ℝ => x ^ 2) (studentT r) := by
    refine habs2.congr (ae_of_all _ fun x => ?_)
    dsimp only
    rw [Real.rpow_ofNat, sq_abs]
  have hmem2 : MemLp (id : ℝ → ℝ) 2 (studentT r) :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr hint2
  refine ⟨hmem2, ?_⟩
  have hmean := (result_3_14_student_t_moments_part1 hr1).2
  rw [variance_eq_sub hmem2]
  change (∫ x, x ^ 2 ∂studentT r) - (∫ x, x ∂studentT r) ^ 2 = r / (r - 2)
  rw [hmean, zero_pow two_ne_zero, sub_zero]
  -- Evaluate E[T^2] via Student t representation Z / √(Q / r) on (gaussianReal 0 1).prod (chiSqReal r)
  let P := (gaussianReal 0 1).prod (chiSqReal r)
  have hind : IndepFun Prod.fst Prod.snd P := indepFun_prod measurable_id measurable_id
  have hZ : HasLaw Prod.fst (gaussianReal 0 1) P :=
    ⟨measurable_fst.aemeasurable, Measure.map_fst_prod.trans (by simp)⟩
  have hQ : HasLaw Prod.snd (chiSqReal r) P :=
    ⟨measurable_snd.aemeasurable, Measure.map_snd_prod.trans (by simp)⟩
  have hT := hasLaw_studentT_of_stdNormal_chiSq hr0 hind hZ hQ
  rw [← hT.map_eq, integral_map hT.aemeasurable (by fun_prop)]
  have hae_pos : ∀ᵐ p ∂P, 0 < p.2 := by
    have hnull : P (Prod.snd ⁻¹' Iic (0 : ℝ)) = 0 := by
      rw [← Measure.map_apply measurable_snd measurableSet_Iic, hQ.map_eq]
      exact chiSqReal_Iic_zero hr0
    rw [ae_iff]
    refine measure_mono_null (fun p hp => ?_) hnull
    simp only [not_lt] at hp
    exact hp
  have hae_eq :
      (fun p : ℝ × ℝ => (p.1 / Real.sqrt (p.2 / r)) ^ 2) =ᵐ[P]
        fun p : ℝ × ℝ => p.1 ^ 2 * (r * p.2⁻¹) := by
    filter_upwards [hae_pos] with p hp
    have hqr : 0 ≤ p.2 / r := div_nonneg hp.le hr0.le
    rw [div_pow, Real.sq_sqrt hqr]
    field_simp [hp.ne', hr0.ne']
  rw [integral_congr_ae hae_eq]
  have hprod_mul := integral_prod_mul (μ := gaussianReal 0 1) (ν := chiSqReal r)
    (fun z : ℝ => z ^ 2) (fun q : ℝ => r * q⁻¹)
  dsimp only [P]
  rw [hprod_mul]
  have hZ2 : ∫ z : ℝ, z ^ 2 ∂gaussianReal 0 1 = 1 := by
    have hv := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral aemeasurable_id] at hv
    simpa using hv
  rw [hZ2, one_mul, integral_const_mul, (theorem_3_3 hr).2]
  ring

/-- PSE Result (3.14 Student t moments).
Combined mean (`r > 1`), variance (`r > 2`), and absolute moment threshold (`0 < r`, `0 ≤ p`)
for the Student `t` distribution `studentT r`. -/
theorem result_3_14_student_t_moments :
    (∀ {r : ℝ}, 1 < r → Integrable (id : ℝ → ℝ) (studentT r) ∧ ∫ x, x ∂(studentT r) = 0) ∧
    (∀ {r : ℝ}, 2 < r → MemLp (id : ℝ → ℝ) 2 (studentT r) ∧
      Var[id; studentT r] = r / (r - 2)) ∧
    (∀ {r p : ℝ}, 0 < r → 0 ≤ p →
      (Integrable (fun x : ℝ => |x| ^ p) (studentT r) ↔ p < r)) :=
  ⟨fun hr => result_3_14_student_t_moments_part1 hr,
   fun hr => result_3_14_student_t_moments_part2 hr,
   fun hr hp => result_3_14_student_t_moments_part3 hr hp⟩

/-- PSE Theorem 3.1.
Pointwise convergence of the Student `t` density to the standard normal density as `r → ∞`:
`∀ x : ℝ, Tendsto (fun r => studentTPDFReal r x) atTop (𝓝 (gaussianPDFReal 0 1 x))`. -/
theorem theorem_3_1 (x : ℝ) :
    Tendsto (fun r : ℝ => studentTPDFReal r x) atTop (𝓝 (gaussianPDFReal 0 1 x)) := by
  have hr_half : Tendsto (fun r : ℝ => r / 2) atTop atTop :=
    tendsto_id.atTop_div_const two_pos
  have hgamma_ratio :
      Tendsto (fun r : ℝ => Real.Gamma (r / 2 + 1 / 2) /
        (Real.Gamma (r / 2) * (r / 2) ^ (1 / 2 : ℝ))) atTop (𝓝 1) :=
    (Hansen_PSE.AppA.theorem_A_28_part6_real (1 / 2)).comp hr_half
  have hpref :
      Tendsto (fun r : ℝ =>
        Real.Gamma ((r + 1) / 2) / (Real.sqrt (r * Real.pi) * Real.Gamma (r / 2)))
        atTop (𝓝 ((Real.sqrt (2 * Real.pi))⁻¹)) := by
    have hmul := hgamma_ratio.const_mul ((Real.sqrt (2 * Real.pi))⁻¹)
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with r (hr : 0 < r)
    have hr2 : 0 < r / 2 := by linarith
    have h1 : (r + 1) / 2 = r / 2 + 1 / 2 := by ring
    have h2 : Real.sqrt (2 * Real.pi) * (Real.Gamma (r / 2) * (r / 2) ^ (1 / 2 : ℝ)) =
        Real.sqrt (r * Real.pi) * Real.Gamma (r / 2) := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_div hr.le, Real.sqrt_mul zero_le_two Real.pi,
        Real.sqrt_mul hr.le Real.pi]
      have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
      field_simp [hs2]
    rw [h1, inv_mul_eq_div, div_div, mul_comm _ (Real.sqrt (2 * Real.pi)), h2]
  have hpow1 : Tendsto (fun r : ℝ => ((1 + x ^ 2 / r) ^ r) ^ (-(1 / 2 : ℝ))) atTop
      (𝓝 ((Real.exp (x ^ 2)) ^ (-(1 / 2 : ℝ)))) :=
    (Real.continuousAt_rpow_const _ _ (Or.inl (Real.exp_pos _).ne')).tendsto.comp
      (Real.tendsto_one_add_div_rpow_exp (x ^ 2))
  have hpow2 : Tendsto (fun r : ℝ => (1 + x ^ 2 / r) ^ (-(1 / 2 : ℝ))) atTop
      (𝓝 ((1 : ℝ) ^ (-(1 / 2 : ℝ)))) := by
    have hbase : Tendsto (fun r : ℝ => 1 + x ^ 2 / r) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    rw [add_zero] at hbase
    exact (Real.continuousAt_rpow_const 1 _ (Or.inl one_ne_zero)).tendsto.comp hbase
  have hpow :
      Tendsto (fun r : ℝ => (1 + x ^ 2 / r) ^ (-(r + 1) / 2)) atTop
        (𝓝 (Real.exp (-x ^ 2 / 2))) := by
    have hprod := hpow1.mul hpow2
    have hlim_eq : (Real.exp (x ^ 2)) ^ (-(1 / 2 : ℝ)) * (1 : ℝ) ^ (-(1 / 2 : ℝ)) =
        Real.exp (-x ^ 2 / 2) := by
      rw [Real.one_rpow, mul_one, ← Real.exp_mul]
      congr 1; ring
    rw [hlim_eq] at hprod
    refine hprod.congr' ?_
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with r (hr : 0 < r)
    have hb : 0 < 1 + x ^ 2 / r := by positivity
    rw [← Real.rpow_mul hb.le, ← Real.rpow_add hb]
    congr 1; ring
  have hfull := hpref.mul hpow
  have hgauss : (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) =
      gaussianPDFReal 0 1 x := by
    simp [gaussianPDFReal_def]
  rw [hgauss] at hfull
  exact hfull

/-- PSE Result (3.14 scaled Student t variance).
If `2 < r`, `0 < v`, and `T` has law `studentT r` under `P`, then for any location `μ : ℝ`,
`Var[fun ω => μ + √v * T ω; P] = v * r / (r - 2)`. -/
theorem result_3_14_scaled_student_t_variance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : Ω → ℝ} {r v : ℝ} (μ : ℝ) (hr : 2 < r) (hv : 0 < v)
    (hT : HasLaw T (studentT r) P) :
    Var[fun ω => μ + Real.sqrt v * T ω; P] = v * r / (r - 2) := by
  have : IsProbabilityMeasure (studentT r) := isProbabilityMeasure_studentT (by linarith)
  have : IsProbabilityMeasure (P.map T) := by rw [hT.map_eq]; infer_instance
  have : IsProbabilityMeasure P := P.isProbabilityMeasure_of_map hT.aemeasurable
  rw [variance_const_add ((hT.aemeasurable.const_mul _).aestronglyMeasurable) μ,
    variance_const_mul, hT.variance_eq,
    (result_3_14_student_t_moments_part2 hr).2, Real.sq_sqrt hv.le]
  ring

/-- PSE Result (3.14 scaled Student t variance).
Scaled Student `t` density `f(x | r, v)` from Definition 3.14 (`0 < r`, `0 < v`). -/
def scaledStudentTPDFReal (r v x : ℝ) : ℝ :=
  Real.Gamma ((r + 1) / 2) / (Real.sqrt (r * Real.pi * v) * Real.Gamma (r / 2)) *
    (1 + x ^ 2 / (r * v)) ^ (-(r + 1) / 2)

/-- PSE Result (3.14 scaled Student t variance).
Scaled Student `t` probability measure defined as the pushforward `(studentT r).map (√v * ·)`. -/
def scaledStudentT (r v : ℝ) : Measure ℝ :=
  (studentT r).map (fun t => Real.sqrt v * t)

/-- PSE Result (3.14 scaled Student t variance).
Measure-level variance of `scaledStudentT r v`: for `2 < r` and `0 < v`,
`Var[id; scaledStudentT r v] = v * r / (r - 2)`. -/
theorem result_3_14_scaled_student_t_variance_measure {r v : ℝ} (hr : 2 < r) (hv : 0 < v) :
    Var[id; scaledStudentT r v] = v * r / (r - 2) := by
  have hid : HasLaw (id : ℝ → ℝ) (studentT r) (studentT r) := ⟨aemeasurable_id, Measure.map_id⟩
  have h := result_3_14_scaled_student_t_variance 0 hr hv hid
  rw [scaledStudentT, variance_map aemeasurable_id (measurable_const_mul _).aemeasurable]
  simpa [Function.comp_def] using h

/-- PSE Result (3.14 scaled Student t variance).
Density of the scaled Student `t` law: for `0 < r` and `0 < v`, the pushforward
`scaledStudentT r v = (studentT r).map (√v * ·)` has Lebesgue density `scaledStudentTPDFReal r v`,
the density `f(x | r, v)` of Definition (3.14 scaled Student t distribution). -/
theorem scaledStudentT_eq_withDensity {r v : ℝ} (hr : 0 < r) (hv : 0 < v) :
    scaledStudentT r v =
      volume.withDensity (fun x => ENNReal.ofReal (scaledStudentTPDFReal r v x)) := by
  obtain ⟨s, hs_def⟩ : ∃ s : ℝ, s = Real.sqrt v := ⟨_, rfl⟩
  have hs : 0 < s := by rw [hs_def]; exact Real.sqrt_pos.mpr hv
  have hs_sq : s ^ 2 = v := by rw [hs_def]; exact Real.sq_sqrt hv.le
  have hmul_meas : Measurable (fun t : ℝ => s * t) := measurable_const_mul s
  have hpdf_meas : Measurable (fun x : ℝ => ENNReal.ofReal (scaledStudentTPDFReal r v x)) := by
    unfold scaledStudentTPDFReal
    fun_prop
  have hcomp : ∀ {F : ℝ → ℝ≥0∞}, Measurable F →
      ∫⁻ u, F u = ∫⁻ x, ENNReal.ofReal s * F (s * x) := by
    intro F hF
    conv_lhs => rw [← Real.smul_map_volume_mul_left hs.ne']
    rw [lintegral_smul_measure, lintegral_map hF (measurable_const_mul s), abs_of_pos hs,
      smul_eq_mul]
    exact (lintegral_const_mul _ (hF.comp (measurable_const_mul s))).symm
  ext B hB
  rw [scaledStudentT, ← hs_def, Measure.map_apply hmul_meas hB, studentT,
    withDensity_apply _ (hmul_meas hB), withDensity_apply _ hB,
    ← lintegral_indicator (hmul_meas hB), ← lintegral_indicator hB,
    hcomp (hpdf_meas.indicator hB)]
  refine lintegral_congr fun t => ?_
  by_cases ht : s * t ∈ B
  · have ht' : t ∈ (fun t : ℝ => s * t) ⁻¹' B := ht
    simp only [indicator_of_mem ht', indicator_of_mem ht]
    rw [studentTPDF, ← ENNReal.ofReal_mul hs.le]
    congr 1
    have hbase : 1 + (s * t) ^ 2 / (r * v) = 1 + t ^ 2 / r := by
      rw [mul_pow, hs_sq, mul_comm r v, mul_div_mul_left _ _ hv.ne']
    have hsqrt : Real.sqrt (r * Real.pi * v) = Real.sqrt (r * Real.pi) * s := by
      rw [hs_def, Real.sqrt_mul (by positivity) v]
    have hG : 0 < Real.Gamma (r / 2) := Real.Gamma_pos_of_pos (by linarith)
    have hsrpi : 0 < Real.sqrt (r * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    unfold scaledStudentTPDFReal studentTPDFReal
    rw [hbase, hsqrt]
    field_simp [hs.ne', hsrpi.ne', hG.ne']
  · have ht' : t ∉ (fun t : ℝ => s * t) ⁻¹' B := ht
    rw [indicator_of_notMem ht', indicator_of_notMem ht, mul_zero]

/-- PSE Result (3.14 scaled Student t variance).
The book's statement for the scaled density itself: for `2 < r` and `0 < v`, the law with
Lebesgue density `scaledStudentTPDFReal r v` has variance `v * r / (r - 2)`. -/
theorem result_3_14_scaled_student_t_variance_density {r v : ℝ} (hr : 2 < r) (hv : 0 < v) :
    Var[id; volume.withDensity (fun x => ENNReal.ofReal (scaledStudentTPDFReal r v x))] =
      v * r / (r - 2) := by
  rw [← scaledStudentT_eq_withDensity (by linarith) hv]
  exact result_3_14_scaled_student_t_variance_measure hr hv

/-! ### Section 3.15: Logistic Distribution (Moments and Transformations) -/

/-- PSE Result (3.15 logistic moments).
Cumulative distribution function `F(x) = (1 + exp (-x))⁻¹` of the standard Logistic distribution. -/
def logisticCDFReal (x : ℝ) : ℝ :=
  (1 + Real.exp (-x))⁻¹

/-- PSE Result (3.15 logistic moments).
Probability density function `f(x) = exp (-x) / (1 + exp (-x)) ^ 2 = F(x) * (1 - F(x))` of the
standard Logistic distribution. -/
def logisticPDFReal (x : ℝ) : ℝ :=
  Real.exp (-x) / (1 + Real.exp (-x)) ^ 2

/-- PSE Result (3.15 logistic moments).
`ℝ≥0∞`-valued density of the standard Logistic distribution. -/
def logisticPDF (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (logisticPDFReal x)

/-- PSE Result (3.15 logistic moments).
Standard Logistic probability measure on `ℝ`. -/
def logistic : Measure ℝ :=
  volume.withDensity logisticPDF

/-- PSE Result (3.15 logistic moments).
Identity `logisticPDFReal x = logisticCDFReal x * (1 - logisticCDFReal x)`. -/
theorem logisticPDFReal_eq_cdf_mul_one_sub (x : ℝ) :
    logisticPDFReal x = logisticCDFReal x * (1 - logisticCDFReal x) := by
  unfold logisticPDFReal logisticCDFReal
  have hpos : (1 + Real.exp (-x)) ≠ 0 := by positivity
  field_simp [hpos]
  ring

/-- PSE Result (3.15 logistic moments).
Strict positivity of `logisticPDFReal x`. -/
theorem logisticPDFReal_pos (x : ℝ) : 0 < logisticPDFReal x := by
  unfold logisticPDFReal
  positivity

/-- PSE Result (3.15 logistic moments).
Nonnegativity of `logisticPDFReal x`. -/
theorem logisticPDFReal_nonneg (x : ℝ) : 0 ≤ logisticPDFReal x :=
  (logisticPDFReal_pos x).le

/-- PSE Result (3.15 logistic moments).
Symmetry (evenness) of `logisticPDFReal`: `logisticPDFReal (-x) = logisticPDFReal x`. -/
@[simp]
theorem logisticPDFReal_neg (x : ℝ) : logisticPDFReal (-x) = logisticPDFReal x := by
  unfold logisticPDFReal
  rw [neg_neg]
  have h1 : 1 + Real.exp x ≠ 0 := by positivity
  have h2 : 1 + Real.exp (-x) ≠ 0 := by positivity
  have hexp : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  field_simp [h1, h2]
  calc
    Real.exp x * (1 + Real.exp (-x)) ^ 2
      = Real.exp x * (1 + 2 * Real.exp (-x) + (Real.exp (-x)) ^ 2) := by ring
    _ = Real.exp x + 2 * (Real.exp x * Real.exp (-x)) +
          (Real.exp x * Real.exp (-x)) * Real.exp (-x) := by ring
    _ = Real.exp x + 2 + Real.exp (-x) := by rw [hexp]; ring
    _ = Real.exp (-x) + 2 * (Real.exp x * Real.exp (-x)) +
          Real.exp x * (Real.exp x * Real.exp (-x)) := by rw [hexp]; ring
    _ = (1 + Real.exp x) ^ 2 * Real.exp (-x) := by ring

/-- PSE Result (3.15 logistic moments).
Measurability of `logisticCDFReal`. -/
@[fun_prop]
theorem measurable_logisticCDFReal : Measurable logisticCDFReal := by
  unfold logisticCDFReal
  fun_prop

/-- PSE Result (3.15 logistic moments).
Measurability of `logisticPDFReal`. -/
@[fun_prop]
theorem measurable_logisticPDFReal : Measurable logisticPDFReal := by
  unfold logisticPDFReal
  fun_prop

/-- PSE Result (3.15 logistic moments).
Measurability of `logisticPDF`. -/
@[fun_prop]
theorem measurable_logisticPDF : Measurable logisticPDF := by
  unfold logisticPDF
  fun_prop

/-- PSE Result (3.15 logistic moments).
Derivative of `logisticCDFReal` is `logisticPDFReal`. -/
theorem hasDerivAt_logisticCDFReal (x : ℝ) :
    HasDerivAt logisticCDFReal (logisticPDFReal x) x := by
  unfold logisticCDFReal logisticPDFReal
  have hd_inner : HasDerivAt (fun t : ℝ => 1 + Real.exp (-t)) (-Real.exp (-x)) x := by
    simpa using ((hasDerivAt_neg x).exp).const_add 1
  have hne : 1 + Real.exp (-x) ≠ 0 := by positivity
  exact (hd_inner.inv hne).congr_deriv (by ring)

private lemma logisticPDFReal_le_exp_neg_abs (x : ℝ) :
    logisticPDFReal x ≤ Real.exp (-|x|) := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    unfold logisticPDFReal
    have hden : 1 ≤ (1 + Real.exp (-x)) ^ 2 := by
      have : 0 < Real.exp (-x) := Real.exp_pos _
      nlinarith
    exact div_le_self (Real.exp_pos _).le hden
  · have hx' : 0 ≤ -x := by linarith
    rw [← logisticPDFReal_neg x, abs_of_neg hx, neg_neg]
    unfold logisticPDFReal
    rw [neg_neg]
    have hden : 1 ≤ (1 + Real.exp x) ^ 2 := by
      have : 0 < Real.exp x := Real.exp_pos _
      nlinarith
    exact div_le_self (Real.exp_pos _).le hden

/-- PSE Result (3.15 logistic moments).
Integrability of `logisticPDFReal` on `ℝ`. -/
theorem integrable_logisticPDFReal : Integrable logisticPDFReal volume := by
  have hpos : IntegrableOn (fun x : ℝ => Real.exp (-|x|)) (Ioi 0) volume := by
    refine (integrableOn_exp_neg_Ioi 0).congr_fun (fun x hx => ?_) measurableSet_Ioi
    rw [mem_Ioi] at hx
    simp [abs_of_pos hx]
  have hneg : IntegrableOn (fun x : ℝ => Real.exp (-|x|)) (Iio 0) volume := by
    refine (integrableOn_exp_Iic 0).mono_set Iio_subset_Iic_self |>.congr_fun
      (fun x hx => ?_) measurableSet_Iio
    rw [mem_Iio] at hx
    simp [abs_of_neg hx]
  have hdom : Integrable (fun x : ℝ => Real.exp (-|x|)) volume := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
    exact ⟨(integrableOn_Iic_iff_integrableOn_Iio).mpr hneg, hpos⟩
  refine hdom.mono' measurable_logisticPDFReal.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (logisticPDFReal_nonneg x)]
  exact logisticPDFReal_le_exp_neg_abs x

private lemma tendsto_logisticCDFReal_atBot :
    Tendsto logisticCDFReal atBot (𝓝 0) := by
  unfold logisticCDFReal
  have h1 : Tendsto (fun x : ℝ => -x) atBot atTop := tendsto_neg_atBot_atTop
  have h2 : Tendsto (fun x : ℝ => 1 + Real.exp (-x)) atBot atTop :=
    tendsto_atTop_add_const_left atBot 1 (Real.tendsto_exp_atTop.comp h1)
  exact tendsto_inv_atTop_zero.comp h2

private lemma tendsto_logisticCDFReal_atTop :
    Tendsto logisticCDFReal atTop (𝓝 1) := by
  unfold logisticCDFReal
  have h1 : Tendsto (fun x : ℝ => Real.exp (-x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have h2 : Tendsto (fun x : ℝ => 1 + Real.exp (-x)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add h1
  rw [add_zero] at h2
  simpa using h2.inv₀ one_ne_zero

/-- PSE Result (3.15 logistic moments).
`logistic` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_logistic : IsProbabilityMeasure logistic := by
  refine ⟨?_⟩
  rw [logistic, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simp only [logisticPDF]
  rw [← ofReal_integral_eq_lintegral_ofReal integrable_logisticPDFReal
    (ae_of_all _ logisticPDFReal_nonneg)]
  have hint := integral_of_hasDerivAt_of_tendsto hasDerivAt_logisticCDFReal
    integrable_logisticPDFReal tendsto_logisticCDFReal_atBot tendsto_logisticCDFReal_atTop
  rw [sub_zero] at hint
  rw [hint, ENNReal.ofReal_one]

/-- PSE Result (3.15 logistic moments).
The cumulative distribution function of `logistic` is `logisticCDFReal x = (1 + exp (-x))⁻¹`. -/
theorem cdf_logistic_eq (x : ℝ) : cdf logistic x = logisticCDFReal x := by
  have : IsProbabilityMeasure logistic := isProbabilityMeasure_logistic
  rw [cdf_eq_real, measureReal_def, logistic, withDensity_apply _ measurableSet_Iic]
  simp only [logisticPDF]
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrable_logisticPDFReal.integrableOn (s := Iic x))
    (ae_of_all _ logisticPDFReal_nonneg)]
  have hftc := integral_Iic_of_hasDerivAt_of_tendsto' (a := x)
    (fun y _ => hasDerivAt_logisticCDFReal y)
    (integrable_logisticPDFReal.integrableOn (s := Iic x))
    tendsto_logisticCDFReal_atBot
  rw [sub_zero] at hftc
  have hc_nn : 0 ≤ logisticCDFReal x := by unfold logisticCDFReal; positivity
  rw [hftc, ENNReal.toReal_ofReal hc_nn]

/-- PSE Result (3.15 logistic moments).
Symmetry of `logistic`: `logistic.map (fun x => -x) = logistic`. -/
theorem logistic_map_neg : logistic.map (fun x : ℝ => -x) = logistic := by
  ext B hB
  rw [Measure.map_apply measurable_neg hB, logistic,
    withDensity_apply _ (measurable_neg hB), withDensity_apply _ hB,
    ← lintegral_indicator (measurable_neg hB), ← lintegral_indicator hB]
  have hmp : MeasurePreserving (fun x : ℝ => -x) volume volume :=
    Measure.measurePreserving_neg volume
  have hind_meas : Measurable (B.indicator logisticPDF) :=
    measurable_logisticPDF.indicator hB
  have h1 := hmp.lintegral_comp hind_meas
  refine (lintegral_congr fun x => ?_).trans h1
  by_cases hx : -x ∈ B <;> simp [hx, logisticPDF]

-- Alternating Basel sum: `∑' m : ℕ, (1 / (2m + 1)^2 - 1 / (2m + 2)^2) = π^2 / 12`.
private lemma hasSum_paired_alternating_zeta_two :
    HasSum (fun m : ℕ => (1 : ℝ) / ((2 * m + 1 : ℕ) : ℝ) ^ 2 -
      (1 : ℝ) / ((2 * m + 2 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 12) := by
  let f : ℕ → ℝ := fun n => (1 : ℝ) / (n : ℝ) ^ 2
  have hf : HasSum f (Real.pi ^ 2 / 6) := hasSum_zeta_two
  have heven : HasSum (fun k : ℕ => f (2 * k)) (Real.pi ^ 2 / 24) := by
    have hmul := hf.mul_left (1 / 4 : ℝ)
    have hval : (1 / 4 : ℝ) * (Real.pi ^ 2 / 6) = Real.pi ^ 2 / 24 := by ring
    rw [hval] at hmul
    refine hmul.congr_fun fun k => ?_
    dsimp only [f]
    push_cast
    ring
  have hodd_summable : Summable (fun k : ℕ => f (2 * k + 1)) :=
    hf.summable.comp_injective fun a b hab => by omega
  have hodd_hs := hodd_summable.hasSum
  have hall := heven.even_add_odd hodd_hs
  have htot := hf.unique hall
  have hodd_val : (∑' k : ℕ, f (2 * k + 1)) = Real.pi ^ 2 / 8 := by linarith
  have hodd : HasSum (fun m : ℕ => (1 : ℝ) / ((2 * m + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 8) := by
    rw [hodd_val] at hodd_hs
    exact hodd_hs
  have heven_shift : HasSum (fun m : ℕ => (1 : ℝ) / ((2 * m + 2 : ℕ) : ℝ) ^ 2)
      (Real.pi ^ 2 / 24) := by
    have hs := (hasSum_nat_add_iff' (f := fun k : ℕ => f (2 * k)) 1).mpr heven
    have hf0 : f 0 = 0 := by simp [f]
    simp only [Finset.range_one, Finset.sum_singleton, mul_zero, hf0, sub_zero] at hs
    refine hs.congr_fun fun m => ?_
    dsimp only [f]
    push_cast
    ring
  have hdiff := hodd.sub heven_shift
  have hpi : Real.pi ^ 2 / 8 - Real.pi ^ 2 / 24 = Real.pi ^ 2 / 12 := by ring
  rwa [hpi] at hdiff

/-- PSE Result (3.15 logistic moments).
The standard Logistic distribution `logistic` has mean `0` and variance `π ^ 2 / 3`. -/
theorem result_3_15_logistic_moments :
    ∫ x, x ∂logistic = 0 ∧ Var[id; logistic] = Real.pi ^ 2 / 3 := by
  have : IsProbabilityMeasure logistic := isProbabilityMeasure_logistic
  -- Dominating exponential moments on (0, ∞) and ℝ
  have hdom_pos : ∀ k : ℕ, IntegrableOn (fun x : ℝ => x ^ k * Real.exp (-x)) (Ioi 0) volume := by
    intro k
    have hb := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (k : ℝ) + 1 - 1) (b := 1)
      (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by norm_num) zero_lt_one
    refine hb.congr_fun (fun x hx => ?_) measurableSet_Ioi
    rw [mem_Ioi] at hx
    change x ^ ((k : ℝ) + 1 - 1) * Real.exp (-(1 : ℝ) * x ^ (1 : ℝ)) = _
    rw [add_sub_cancel_right, Real.rpow_natCast, Real.rpow_one, neg_one_mul]
  have hint_pow : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) logistic := by
    intro k
    rw [logistic, integrable_withDensity_iff measurable_logisticPDF
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have hpos_dom : IntegrableOn (fun x : ℝ => |x| ^ k * Real.exp (-|x|)) (Ioi 0) volume := by
      refine (hdom_pos k).congr_fun (fun x hx => ?_) measurableSet_Ioi
      rw [mem_Ioi] at hx
      simp [abs_of_pos hx]
    have hneg_dom : IntegrableOn (fun x : ℝ => |x| ^ k * Real.exp (-|x|)) (Iio 0) volume := by
      have hmp : MeasurePreserving (fun x : ℝ => -x) volume volume :=
        Measure.measurePreserving_neg volume
      have hpre : (fun x : ℝ => -x) ⁻¹' Ioi (0 : ℝ) = Iio 0 := by ext x; simp
      have hc := (hmp.integrableOn_comp_preimage
        (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr hpos_dom
      rw [hpre] at hc
      exact hc.congr_fun (fun x _ => by simp) measurableSet_Iio
    have hall_dom : Integrable (fun x : ℝ => |x| ^ k * Real.exp (-|x|)) volume := by
      rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
      exact ⟨(integrableOn_Iic_iff_integrableOn_Iio).mpr hneg_dom, hpos_dom⟩
    refine hall_dom.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [logisticPDF, ENNReal.toReal_ofReal (logisticPDFReal_nonneg x),
      Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (logisticPDFReal_nonneg x)]
    exact mul_le_mul_of_nonneg_left (logisticPDFReal_le_exp_neg_abs x) (by positivity)
  have hmem2 : MemLp (id : ℝ → ℝ) 2 logistic :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr (hint_pow 2)
  have hmean : ∫ x, x ∂logistic = 0 := by
    have hsym : ∫ x, x ∂logistic = -∫ x, x ∂logistic := by
      calc
        ∫ x, x ∂logistic = ∫ x, x ∂(logistic.map (fun y => -y)) := by rw [logistic_map_neg]
        _ = ∫ y, (-y) ∂logistic := integral_map measurable_neg.aemeasurable aestronglyMeasurable_id
        _ = -∫ y, y ∂logistic := integral_neg _
    linarith
  refine ⟨hmean, ?_⟩
  rw [variance_eq_sub hmem2]
  change (∫ x, x ^ 2 ∂logistic) - (∫ x, x ∂logistic) ^ 2 = Real.pi ^ 2 / 3
  rw [hmean, zero_pow two_ne_zero, sub_zero]
  -- Reduce ∫ x^2 ∂logistic to 2 * ∫_{0}^{∞} x^2 * logisticPDFReal x
  rw [logistic, integral_withDensity_eq_integral_toReal_smul measurable_logisticPDF
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have htoReal : (fun x : ℝ => (logisticPDF x).toReal • x ^ 2) =
      fun x : ℝ => x ^ 2 * logisticPDFReal x := by
    ext x
    rw [logisticPDF, ENNReal.toReal_ofReal (logisticPDFReal_nonneg x), smul_eq_mul, mul_comm]
  rw [htoReal]
  have hint_sq_vol : Integrable (fun x : ℝ => x ^ 2 * logisticPDFReal x) volume := by
    have h := (integrable_withDensity_iff measurable_logisticPDF
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp (hint_pow 2)
    refine h.congr (ae_of_all _ fun x => ?_)
    dsimp only
    rw [logisticPDF, ENNReal.toReal_ofReal (logisticPDFReal_nonneg x)]
  rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint_sq_vol.integrableOn hint_sq_vol.integrableOn,
    integral_Iic_eq_integral_Iio]
  have hneg_eq_pos :
      ∫ x in Iio (0 : ℝ), x ^ 2 * logisticPDFReal x =
        ∫ x in Ioi (0 : ℝ), x ^ 2 * logisticPDFReal x := by
    have hmp : MeasurePreserving (fun x : ℝ => -x) volume volume :=
      Measure.measurePreserving_neg volume
    have hpre : (fun x : ℝ => -x) ⁻¹' Ioi (0 : ℝ) = Iio 0 := by ext x; simp
    rw [← hpre, ← hmp.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding]
    simp
  rw [hneg_eq_pos, ← two_mul]
  -- Step 1: Integration by parts on Ioi 0 using F(x) = -x^2 * (1 - logisticCDFReal x)
  let tail : ℝ → ℝ := fun x => 1 - logisticCDFReal x
  have htail_eq : ∀ x : ℝ, tail x = Real.exp (-x) / (1 + Real.exp (-x)) := by
    intro x
    dsimp only [tail, logisticCDFReal]
    have hne : 1 + Real.exp (-x) ≠ 0 := by positivity
    field_simp [hne]
    ring
  let F : ℝ → ℝ := fun x => -x ^ 2 * tail x
  let F' : ℝ → ℝ := fun x => x ^ 2 * logisticPDFReal x - 2 * (x * tail x)
  have hF_deriv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt F (F' x) x := by
    intro x _
    have hdt : HasDerivAt tail (-logisticPDFReal x) x :=
      (hasDerivAt_logisticCDFReal x).const_sub 1
    have hd := (((hasDerivAt_pow 2 x).neg).mul hdt)
    have hd' : HasDerivAt F (-(↑2 * x ^ (2 - 1)) * tail x + (-x ^ 2) * (-logisticPDFReal x)) x := hd
    refine hd'.congr_deriv ?_
    dsimp only [F']
    ring
  have htail_meas : Measurable tail := measurable_const.sub measurable_logisticCDFReal
  have hint_xtail : IntegrableOn (fun x : ℝ => x * tail x) (Ioi 0) volume := by
    refine (hdom_pos 1).mono' (measurable_id.mul htail_meas).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [mem_Ioi] at hx
    have ht_nn : 0 ≤ tail x := by rw [htail_eq]; positivity
    have ht_le : tail x ≤ Real.exp (-x) := by
      rw [htail_eq]
      refine div_le_self (Real.exp_pos _).le ?_
      linarith [Real.exp_pos (-x)]
    rw [Real.norm_of_nonneg (mul_nonneg hx.le ht_nn), pow_one]
    exact mul_le_mul_of_nonneg_left ht_le hx.le
  have hint_F' : IntegrableOn F' (Ioi 0) volume :=
    hint_sq_vol.integrableOn.sub (hint_xtail.const_mul 2)
  have hint_F : IntegrableOn F (Ioi 0) volume := by
    refine (hdom_pos 2).mono' (((measurable_id.pow_const 2).neg).mul htail_meas).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [mem_Ioi] at hx
    have ht_nn : 0 ≤ tail x := by rw [htail_eq]; positivity
    have ht_le : tail x ≤ Real.exp (-x) := by
      rw [htail_eq]
      refine div_le_self (Real.exp_pos _).le ?_
      linarith [Real.exp_pos (-x)]
    dsimp only [F]
    rw [neg_mul, norm_neg, Real.norm_of_nonneg (mul_nonneg (sq_nonneg x) ht_nn)]
    exact mul_le_mul_of_nonneg_left ht_le (sq_nonneg x)
  have hF_top : Tendsto F atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := 0)
      (fun x hx => hF_deriv x (Ioi_subset_Ici_self hx)) hint_F' hint_F
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hF_deriv hint_F' hF_top
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF0, sub_zero] at hftc
  have hibp : ∫ x in Ioi (0 : ℝ), x ^ 2 * logisticPDFReal x =
      2 * ∫ x in Ioi (0 : ℝ), x * tail x := by
    have hsub := integral_sub hint_sq_vol.integrableOn (hint_xtail.const_mul 2)
    change ∫ x in Ioi (0 : ℝ), F' x = _ at hsub
    rw [hftc, integral_const_mul] at hsub
    linarith
  rw [hibp]
  -- Step 2: Evaluate ∫_{0}^{∞} x * tail x = π^2 / 12 via paired nonnegative Tonelli
  let gm : ℕ → ℝ → ℝ := fun m x =>
    x * (Real.exp (-((2 * m + 1 : ℕ) : ℝ) * x) - Real.exp (-((2 * m + 2 : ℕ) : ℝ) * x))
  have hgm_nn : ∀ (m : ℕ) {x : ℝ}, 0 < x → 0 ≤ gm m x := by
    intro m x hx
    dsimp only [gm]
    refine mul_nonneg hx.le (sub_nonneg.mpr (Real.exp_le_exp.mpr ?_))
    have hle : ((2 * m + 1 : ℕ) : ℝ) ≤ ((2 * m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega)
    nlinarith
  have hgm_sum : ∀ {x : ℝ}, 0 < x → HasSum (fun m : ℕ => gm m x) (x * tail x) := by
    intro x hx
    have hexp2_lt1 : Real.exp (-2 * x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hgeom := (hasSum_geometric_of_lt_one (Real.exp_pos _).le hexp2_lt1).mul_left
      (x * Real.exp (-x) * (1 - Real.exp (-x)))
    have hval : x * Real.exp (-x) * (1 - Real.exp (-x)) * (1 - Real.exp (-2 * x))⁻¹ =
        x * tail x := by
      rw [htail_eq]
      have hsq_exp : Real.exp (-2 * x) = (Real.exp (-x)) ^ 2 := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      have h1sub : 1 - Real.exp (-2 * x) = (1 - Real.exp (-x)) * (1 + Real.exp (-x)) := by
        rw [hsq_exp]; ring
      have hne1 : 1 - Real.exp (-x) ≠ 0 :=
        sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (by linarith)).ne'
      have hne2 : 1 + Real.exp (-x) ≠ 0 := by positivity
      rw [h1sub]
      field_simp [hne1, hne2]
    rw [hval] at hgeom
    refine hgeom.congr_fun fun m => ?_
    dsimp only [gm]
    have hp1 : Real.exp (-x) * (Real.exp (-2 * x)) ^ m =
        Real.exp (-((2 * m + 1 : ℕ) : ℝ) * x) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; push_cast; ring
    have hp2 : Real.exp (-x) * Real.exp (-x) * (Real.exp (-2 * x)) ^ m =
        Real.exp (-((2 * m + 2 : ℕ) : ℝ) * x) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1; push_cast; ring
    exact (calc
      x * Real.exp (-x) * (1 - Real.exp (-x)) * (Real.exp (-2 * x)) ^ m
        = x * (Real.exp (-x) * (Real.exp (-2 * x)) ^ m -
            Real.exp (-x) * Real.exp (-x) * (Real.exp (-2 * x)) ^ m) := by ring
      _ = x * (Real.exp (-((2 * m + 1 : ℕ) : ℝ) * x) -
            Real.exp (-((2 * m + 2 : ℕ) : ℝ) * x)) := by rw [hp1, hp2]).symm
  have hexp_int : ∀ a : ℝ, 0 < a →
      IntegrableOn (fun x : ℝ => x * Real.exp (-a * x)) (Ioi 0) volume ∧
        ∫ x in Ioi (0 : ℝ), x * Real.exp (-a * x) = 1 / a ^ 2 := by
    intro a ha
    have hb := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 2 - 1) (b := a)
      (by norm_num) (by norm_num) ha
    have hint_a : IntegrableOn (fun x : ℝ => x * Real.exp (-a * x)) (Ioi 0) volume := by
      refine hb.congr_fun (fun x hx => ?_) measurableSet_Ioi
      rw [mem_Ioi] at hx
      change x ^ ((2 : ℝ) - 1) * Real.exp (-a * x ^ (1 : ℝ)) = _
      norm_num
    refine ⟨hint_a, ?_⟩
    have hval := Real.integral_rpow_mul_exp_neg_mul_Ioi two_pos ha
    have hcongr : EqOn (fun x : ℝ => x * Real.exp (-a * x))
        (fun x : ℝ => x ^ ((2 : ℝ) - 1) * Real.exp (-(a * x))) (Ioi 0) := by
      intro x hx
      rw [mem_Ioi] at hx
      dsimp only
      rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, neg_mul]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, hval,
      Real.rpow_two, Real.Gamma_two, mul_one, div_pow, one_pow]
  have hgm_lint : ∀ m : ℕ,
      ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (gm m x) =
        ENNReal.ofReal ((1 : ℝ) / ((2 * m + 1 : ℕ) : ℝ) ^ 2 -
          (1 : ℝ) / ((2 * m + 2 : ℕ) : ℝ) ^ 2) := by
    intro m
    have ha1 : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by positivity
    have ha2 : (0 : ℝ) < ((2 * m + 2 : ℕ) : ℝ) := by positivity
    obtain ⟨hi1, hv1⟩ := hexp_int ((2 * m + 1 : ℕ) : ℝ) ha1
    obtain ⟨hi2, hv2⟩ := hexp_int ((2 * m + 2 : ℕ) : ℝ) ha2
    have hgm_int : IntegrableOn (gm m) (Ioi 0) volume := by
      refine (hi1.sub hi2).congr_fun (fun x _ => ?_) measurableSet_Ioi
      dsimp only [gm, Pi.sub_apply]; ring_nf
    have hgm_ae_nn : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ gm m x := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact hgm_nn m hx
    rw [← ofReal_integral_eq_lintegral_ofReal hgm_int hgm_ae_nn]
    congr 1
    have hcongr : EqOn (gm m)
        (fun x : ℝ => x * Real.exp (-((2 * m + 1 : ℕ) : ℝ) * x) -
          x * Real.exp (-((2 * m + 2 : ℕ) : ℝ) * x)) (Ioi 0) := by
      intro x _; dsimp only [gm]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_sub hi1 hi2, hv1, hv2]
  have hxtail_ae_nn : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ x * tail x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [mem_Ioi] at hx
    have ht_nn : 0 ≤ tail x := by rw [htail_eq]; positivity
    exact mul_nonneg hx.le ht_nn
  have htonelli :
      ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (x * tail x) =
        ENNReal.ofReal (Real.pi ^ 2 / 12) := by
    have hinner : EqOn (fun x : ℝ => ENNReal.ofReal (x * tail x))
        (fun x : ℝ => ∑' m : ℕ, ENNReal.ofReal (gm m x)) (Ioi 0) := by
      intro x hx
      rw [mem_Ioi] at hx
      dsimp only
      have hs := hgm_sum hx
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => hgm_nn m hx) hs.summable, hs.tsum_eq]
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner,
      lintegral_tsum (fun m => by fun_prop)]
    simp_rw [hgm_lint]
    have hterm_nn : ∀ m : ℕ,
        0 ≤ (1 : ℝ) / ((2 * m + 1 : ℕ) : ℝ) ^ 2 - (1 : ℝ) / ((2 * m + 2 : ℕ) : ℝ) ^ 2 := by
      intro m
      refine sub_nonneg.mpr ?_
      have ha1 : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by positivity
      have hle : ((2 * m + 1 : ℕ) : ℝ) ≤ ((2 * m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega)
      exact one_div_le_one_div_of_le (pow_pos ha1 2) (pow_le_pow_left₀ ha1.le hle 2)
    rw [← ENNReal.ofReal_tsum_of_nonneg hterm_nn hasSum_paired_alternating_zeta_two.summable,
      hasSum_paired_alternating_zeta_two.tsum_eq]
  have hxtail_val : ∫ x in Ioi (0 : ℝ), x * tail x = Real.pi ^ 2 / 12 := by
    have h := ofReal_integral_eq_lintegral_ofReal hint_xtail hxtail_ae_nn
    rw [htonelli] at h
    exact (ENNReal.ofReal_eq_ofReal_iff
      (setIntegral_nonneg measurableSet_Ioi fun x hx =>
        mul_nonneg hx.le (by rw [htail_eq]; positivity))
      (by positivity)).mp h
  rw [hxtail_val]
  ring

/-- PSE Result (3.15 logistic transformations).
Part (i): if `U₁` and `U₂` are independent `expMeasure 1` random variables, then
`log U₁ - log U₂` has the standard Logistic distribution `logistic`. -/
theorem result_3_15_logistic_transformations_part1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U₁ U₂ : Ω → ℝ}
    (hInd : IndepFun U₁ U₂ P)
    (hU₁ : HasLaw U₁ (expMeasure 1) P)
    (hU₂ : HasLaw U₂ (expMeasure 1) P) :
    HasLaw (fun ω => Real.log (U₁ ω) - Real.log (U₂ ω)) logistic P := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have : IsProbabilityMeasure logistic := isProbabilityMeasure_logistic
  have : IsProbabilityMeasure (P.map U₁) := by rw [hU₁.map_eq]; infer_instance
  have : IsProbabilityMeasure P := P.isProbabilityMeasure_of_map hU₁.aemeasurable
  let g : ℝ × ℝ → ℝ := fun p => Real.log p.1 - Real.log p.2
  have hg : Measurable g := (Real.measurable_log.comp measurable_fst).sub
    (Real.measurable_log.comp measurable_snd)
  have haem : AEMeasurable (fun ω => Real.log (U₁ ω) - Real.log (U₂ ω)) P :=
    hg.comp_aemeasurable (hU₁.aemeasurable.prodMk hU₂.aemeasurable)
  refine ⟨haem, ?_⟩
  have hprod : P.map (fun ω => (U₁ ω, U₂ ω)) = (expMeasure 1).prod (expMeasure 1) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hU₁.aemeasurable hU₂.aemeasurable).mp hInd,
      hU₁.map_eq, hU₂.map_eq]
  have hmap : P.map (fun ω => Real.log (U₁ ω) - Real.log (U₂ ω)) =
      ((expMeasure 1).prod (expMeasure 1)).map g := by
    change P.map (g ∘ fun ω => (U₁ ω, U₂ ω)) = _
    rw [← AEMeasurable.map_map_of_aemeasurable hg.aemeasurable
      (hU₁.aemeasurable.prodMk hU₂.aemeasurable), hprod]
  have : IsProbabilityMeasure (((expMeasure 1).prod (expMeasure 1)).map g) :=
    ⟨by rw [Measure.map_apply hg MeasurableSet.univ, preimage_univ, measure_univ]⟩
  rw [hmap]
  apply Measure.eq_of_cdf
  ext x
  rw [cdf_logistic_eq x, cdf_eq_real, measureReal_def,
    Measure.map_apply hg measurableSet_Iic, Measure.prod_swap.symm,
    Measure.map_apply measurable_swap (hg measurableSet_Iic),
    Measure.prod_apply (measurable_swap (hg measurableSet_Iic))]
  have h_meas_slice :
      Measurable (fun u₂ : ℝ => (expMeasure 1) (Prod.mk u₂ ⁻¹' (Prod.swap ⁻¹' (g ⁻¹' Iic x)))) :=
    measurable_measure_prodMk_left (measurable_swap (hg measurableSet_Iic))
  have h_meas_epdf : Measurable (exponentialPDF 1) :=
    (measurable_gammaPDFReal 1 1).ennreal_ofReal
  have hexp_def : expMeasure 1 = volume.withDensity (exponentialPDF 1) := rfl
  nth_rw 1 [hexp_def]
  rw [lintegral_withDensity_eq_lintegral_mul volume h_meas_epdf h_meas_slice]
  simp only [Pi.mul_apply]
  rw [← lintegral_add_compl _ (measurableSet_Iic (a := (0 : ℝ))), compl_Iic]
  have hneg0 :
      (∫⁻ u₂ in Iic (0 : ℝ),
        exponentialPDF 1 u₂ *
          (expMeasure 1)
            (Prod.mk u₂ ⁻¹' (Prod.swap ⁻¹' (g ⁻¹' Iic x)))) = 0 := by
    rw [setLIntegral_congr (Iio_ae_eq_Iic (a := (0 : ℝ))).symm,
      setLIntegral_congr_fun measurableSet_Iio (g := fun _ => 0)]
    · simp
    · intro u₂ hu₂
      rw [mem_Iio] at hu₂
      dsimp only
      rw [exponentialPDF_eq, ite_eq_right (not_le.mpr hu₂), ENNReal.ofReal_zero, zero_mul]
  rw [hneg0, zero_add]
  have hslice : EqOn
      (fun u₂ : ℝ =>
        exponentialPDF 1 u₂ *
          (expMeasure 1)
            (Prod.mk u₂ ⁻¹' (Prod.swap ⁻¹' (g ⁻¹' Iic x))))
      (fun u₂ : ℝ =>
        ENNReal.ofReal (Real.exp (-u₂) - Real.exp (-((1 + Real.exp x) * u₂)))) (Ioi 0) := by
    intro u₂ hu₂
    rw [mem_Ioi] at hu₂
    dsimp only
    have hnull0 : (expMeasure 1) (Iic 0) = 0 := by
      have hc := ofReal_cdf (expMeasure 1) 0
      rw [cdf_expMeasure_eq zero_lt_one 0] at hc
      simpa using hc.symm
    have hset_eq :
        (expMeasure 1) (Prod.mk u₂ ⁻¹' (Prod.swap ⁻¹' (g ⁻¹' Iic x))) =
          (expMeasure 1) (Iic (Real.exp x * u₂)) := by
      have hpos1 : (expMeasure 1) (Ioi 0 ∩ Prod.mk u₂ ⁻¹' (Prod.swap ⁻¹' (g ⁻¹' Iic x))) =
          (expMeasure 1) (Prod.mk u₂ ⁻¹' (Prod.swap ⁻¹' (g ⁻¹' Iic x))) := by
        have hdiff : Prod.mk u₂ ⁻¹' (Prod.swap ⁻¹' (g ⁻¹' Iic x)) \
            (Ioi 0 ∩ Prod.mk u₂ ⁻¹' (Prod.swap ⁻¹' (g ⁻¹' Iic x))) ⊆ Iic 0 := by
          intro u₁ hu₁
          simp only [Set.mem_sdiff, mem_inter_iff, mem_Ioi, not_and] at hu₁
          exact not_lt.mp (fun h => hu₁.2 h hu₁.1)
        exact measure_eq_measure_of_null_sdiff inter_subset_right (measure_mono_null hdiff hnull0)
      have hpos2 : (expMeasure 1) (Ioi 0 ∩ Iic (Real.exp x * u₂)) =
          (expMeasure 1) (Iic (Real.exp x * u₂)) := by
        have hdiff : Iic (Real.exp x * u₂) \ (Ioi 0 ∩ Iic (Real.exp x * u₂)) ⊆ Iic 0 := by
          intro u₁ hu₁
          simp only [Set.mem_sdiff, mem_inter_iff, mem_Ioi, not_and] at hu₁
          exact not_lt.mp (fun h => hu₁.2 h hu₁.1)
        exact measure_eq_measure_of_null_sdiff inter_subset_right (measure_mono_null hdiff hnull0)
      rw [← hpos1, ← hpos2]
      congr 1
      ext u₁
      simp only [mem_inter_iff, mem_Ioi, mem_preimage, Prod.swap_prod_mk, g, mem_Iic]
      constructor
      · rintro ⟨hu₁, hlog⟩
        have hdiv : Real.log (u₁ / u₂) ≤ x := by
          rw [Real.log_div hu₁.ne' hu₂.ne']
          exact hlog
        have hle := (Real.log_le_iff_le_exp (div_pos hu₁ hu₂)).mp hdiv
        exact ⟨hu₁, (div_le_iff₀ hu₂).mp hle⟩
      · rintro ⟨hu₁, hle⟩
        refine ⟨hu₁, ?_⟩
        rw [← Real.log_div hu₁.ne' hu₂.ne', Real.log_le_iff_le_exp (div_pos hu₁ hu₂),
          div_le_iff₀ hu₂]
        exact hle
    rw [hset_eq, ← ofReal_cdf, cdf_expMeasure_eq zero_lt_one (Real.exp x * u₂),
      ite_eq_left (by positivity), exponentialPDF_eq, ite_eq_left hu₂.le]
    simp only [one_mul]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    rw [mul_sub, mul_one, ← Real.exp_add]
    congr 2
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioi hslice]
  have ha2 : -(1 + Real.exp x) < 0 := by linarith [Real.exp_pos x]
  have hi1 : IntegrableOn (fun u : ℝ => Real.exp (-u)) (Ioi 0) volume := integrableOn_exp_neg_Ioi 0
  have hi2 : IntegrableOn (fun u : ℝ => Real.exp (-((1 + Real.exp x) * u))) (Ioi 0) volume := by
    refine (integrableOn_exp_mul_Ioi ha2 0).congr_fun (fun u _ => ?_) measurableSet_Ioi
    dsimp only
    rw [neg_mul]
  have hi_sub : IntegrableOn (fun u : ℝ => Real.exp (-u) - Real.exp (-((1 + Real.exp x) * u)))
      (Ioi 0) volume := hi1.sub hi2
  have hnn : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)),
      0 ≤ Real.exp (-u) - Real.exp (-((1 + Real.exp x) * u)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [mem_Ioi] at hu
    refine sub_nonneg.mpr (Real.exp_le_exp.mpr ?_)
    nlinarith [Real.exp_pos x]
  rw [← ofReal_integral_eq_lintegral_ofReal hi_sub hnn,
    integral_sub hi1 hi2, integral_exp_neg_Ioi_zero]
  have hv2 : ∫ u in Ioi (0 : ℝ), Real.exp (-((1 + Real.exp x) * u)) =
      (1 + Real.exp x)⁻¹ := by
    have h := integral_exp_mul_Ioi ha2 0
    simp only [mul_zero, Real.exp_zero, neg_div_neg_eq, one_div] at h
    exact (setIntegral_congr_fun measurableSet_Ioi fun u _ => by rw [neg_mul]).trans h
  rw [hv2]
  have hval_eq : 1 - (1 + Real.exp x)⁻¹ = logisticCDFReal x := by
    unfold logisticCDFReal
    have h1 : 1 + Real.exp x ≠ 0 := by positivity
    have h2 : 1 + Real.exp (-x) ≠ 0 := by positivity
    have hexp : Real.exp x * Real.exp (-x) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    field_simp [h1, h2]
    calc
      ((1 + Real.exp x) - 1) * (1 + Real.exp (-x))
        = Real.exp x + Real.exp x * Real.exp (-x) := by ring
      _ = 1 + Real.exp x := by rw [hexp]; ring
  rw [hval_eq, ENNReal.toReal_ofReal (by unfold logisticCDFReal; positivity)]

/-- PSE Result (3.15 logistic transformations).
Part (ii): if `U` is uniformly distributed on `[0, 1]` (`pdf.IsUniform U (Icc 0 1) P`), then
`log (U / (1 - U))` has the standard Logistic distribution `logistic`. -/
theorem result_3_15_logistic_transformations_part2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → ℝ} (hU : MeasureTheory.pdf.IsUniform U (Icc 0 1) P) :
    HasLaw (fun ω => Real.log (U ω / (1 - U ω))) logistic P := by
  have hvol : volume (Icc (0 : ℝ) 1) = 1 := by simp [Real.volume_Icc]
  have hns : volume (Icc (0 : ℝ) 1) ≠ 0 := by rw [hvol]; exact one_ne_zero
  have hnt : volume (Icc (0 : ℝ) 1) ≠ ⊤ := by rw [hvol]; exact ENNReal.one_ne_top
  have : IsProbabilityMeasure P := hU.isProbabilityMeasure hns hnt
  have : IsProbabilityMeasure logistic := isProbabilityMeasure_logistic
  let g : ℝ → ℝ := fun u => Real.log (u / (1 - u))
  have hg : Measurable g := Real.measurable_log.comp (measurable_id.div (measurable_const.sub measurable_id))
  have haem : AEMeasurable (fun ω => Real.log (U ω / (1 - U ω))) P :=
    hg.comp_aemeasurable hU.aemeasurable
  refine ⟨haem, ?_⟩
  have : IsProbabilityMeasure (P.map (fun ω => Real.log (U ω / (1 - U ω)))) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable haem MeasurableSet.univ, preimage_univ, measure_univ]⟩
  apply Measure.eq_of_cdf
  ext x
  rw [cdf_logistic_eq x, cdf_eq_real]
  have hmap : P.map (fun ω => Real.log (U ω / (1 - U ω))) = (P.map U).map g := by
    change P.map (g ∘ U) = _
    rw [← AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hU.aemeasurable]
  have hcond_eq : ProbabilityTheory.cond volume (Icc (0 : ℝ) 1) = volume.restrict (Icc 0 1) := by
    rw [ProbabilityTheory.cond, hvol, inv_one, one_smul]
  rw [hmap, hU.map_eq, hcond_eq, measureReal_def, Measure.map_apply hg measurableSet_Iic,
    Measure.restrict_apply (hg measurableSet_Iic), inter_comm]
  have hae : (Ioo (0 : ℝ) 1 : Set ℝ) =ᵐ[volume] Icc 0 1 := Ioo_ae_eq_Icc
  have hinter_ae : (Ioo (0 : ℝ) 1 ∩ g ⁻¹' Iic x : Set ℝ) =ᵐ[volume]
      (Icc (0 : ℝ) 1 ∩ g ⁻¹' Iic x : Set ℝ) :=
    hae.inter EventuallyEq.rfl
  rw [← measure_congr hinter_ae]
  have hc_pos : 0 < logisticCDFReal x := by unfold logisticCDFReal; positivity
  have hc_lt1 : logisticCDFReal x < 1 := by
    unfold logisticCDFReal
    exact inv_lt_one_of_one_lt₀ (by linarith [Real.exp_pos (-x)])
  have hset : Ioo (0 : ℝ) 1 ∩ g ⁻¹' Iic x = Ioc 0 (logisticCDFReal x) := by
    ext u
    simp only [mem_inter_iff, mem_Ioo, mem_preimage, mem_Iic, mem_Ioc, g]
    constructor
    · rintro ⟨⟨hu0, hu1⟩, hlog⟩
      have h1u : 0 < 1 - u := by linarith
      have hdiv_le := (Real.log_le_iff_le_exp (div_pos hu0 h1u)).mp hlog
      have hmul_le := (div_le_iff₀ h1u).mp hdiv_le
      refine ⟨hu0, ?_⟩
      unfold logisticCDFReal
      have h1ex : 0 < 1 + Real.exp x := by positivity
      have h1enx : 0 < 1 + Real.exp (-x) := by positivity
      have hrew : (1 + Real.exp (-x))⁻¹ = Real.exp x / (1 + Real.exp x) := by
        have hexp : Real.exp x * Real.exp (-x) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        field_simp [h1ex.ne', h1enx.ne']
        calc
          1 + Real.exp x = Real.exp x * Real.exp (-x) + Real.exp x := by rw [hexp]
          _ = (1 + Real.exp (-x)) * Real.exp x := by ring
      rw [hrew, le_div_iff₀ h1ex]
      linarith
    · rintro ⟨hu0, hle⟩
      have hu1 : u < 1 := lt_of_le_of_lt hle hc_lt1
      have h1u : 0 < 1 - u := by linarith
      refine ⟨⟨hu0, hu1⟩, ?_⟩
      rw [Real.log_le_iff_le_exp (div_pos hu0 h1u), div_le_iff₀ h1u]
      have h1ex : 0 < 1 + Real.exp x := by positivity
      have h1enx : 0 < 1 + Real.exp (-x) := by positivity
      have hrew : logisticCDFReal x = Real.exp x / (1 + Real.exp x) := by
        unfold logisticCDFReal
        have hexp : Real.exp x * Real.exp (-x) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        field_simp [h1ex.ne', h1enx.ne']
        calc
          1 + Real.exp x = Real.exp x * Real.exp (-x) + Real.exp x := by rw [hexp]
          _ = (1 + Real.exp (-x)) * Real.exp x := by ring
      rw [hrew, le_div_iff₀ h1ex] at hle
      linarith
  rw [hset, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hc_pos.le]

/-- PSE Result (3.15 logistic transformations).
Combined exponential-difference and uniform-logit representations of the Logistic distribution. -/
theorem result_3_15_logistic_transformations :
    (∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U₁ U₂ : Ω → ℝ},
      IndepFun U₁ U₂ P → HasLaw U₁ (expMeasure 1) P → HasLaw U₂ (expMeasure 1) P →
      HasLaw (fun ω => Real.log (U₁ ω) - Real.log (U₂ ω)) logistic P) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → ℝ},
      MeasureTheory.pdf.IsUniform U (Icc 0 1) P →
      HasLaw (fun ω => Real.log (U ω / (1 - U ω))) logistic P) :=
  ⟨fun hInd hU₁ hU₂ => result_3_15_logistic_transformations_part1 hInd hU₁ hU₂,
   fun hU => result_3_15_logistic_transformations_part2 hU⟩

/-- PSE Result (3.14 Student t moments).
Helper: the Student `t` density is non-increasing in `|x|`, i.e. for `0 < r`
and `|x| ≤ |y|`, `studentTPDFReal r y ≤ studentTPDFReal r x`. -/
theorem ch03_7_studentTPDFReal_antitone_abs {r x y : ℝ} (hr : 0 < r) (hxy : |x| ≤ |y|) :
    studentTPDFReal r y ≤ studentTPDFReal r x := by
  have hK : 0 < Real.Gamma ((r + 1) / 2) / (Real.sqrt (r * Real.pi) * Real.Gamma (r / 2)) := by
    have : 0 < (r + 1) / 2 := by linarith
    have : 0 < r / 2 := by linarith
    positivity
  have hsq : x ^ 2 ≤ y ^ 2 := sq_le_sq.mpr hxy
  have hbase : 1 + x ^ 2 / r ≤ 1 + y ^ 2 / r := by gcongr
  have hexp_np : -(r + 1) / 2 ≤ 0 := by linarith
  unfold studentTPDFReal
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (by positivity) hbase hexp_np) hK.le

/-- PSE Result (3.14 Student t moments).
Helper: for `0 < r` and a negative exponent `p < 0`, the absolute moment
`𝔼|X|^p` of `X ∼ studentT r` is finite exactly when `-1 < p`. The bound near `0` is
`f(1) x^p ≤ |x|^p f(x) ≤ f(0) x^p` on `(0, 1)`, and `|x|^p f(x) ≤ f(x)` for `|x| ≥ 1`. -/
theorem ch03_7_integrable_abs_rpow_studentT_iff_of_neg {r p : ℝ} (hr : 0 < r) (hp : p < 0) :
    Integrable (fun x : ℝ => |x| ^ p) (studentT r) ↔ -1 < p := by
  let g : ℝ → ℝ := fun x => |x| ^ p * studentTPDFReal r x
  have hiff_vol : Integrable (fun x : ℝ => |x| ^ p) (studentT r) ↔ Integrable g volume := by
    rw [studentT, integrable_withDensity_iff (measurable_studentTPDF r)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integrable_congr (ae_of_all _ fun x => ?_)
    dsimp only [g]
    rw [studentTPDF, ENNReal.toReal_ofReal (studentTPDFReal_nonneg hr x)]
  have hg_meas : Measurable g :=
    (continuous_abs.measurable.pow_const p).mul (measurable_studentTPDFReal r)
  have hg_nn : ∀ x, 0 ≤ g x := fun x =>
    mul_nonneg (Real.rpow_nonneg (abs_nonneg x) p) (studentTPDFReal_nonneg hr x)
  have hg_even : ∀ x : ℝ, g (-x) = g x := fun x => by simp [g]
  rw [hiff_vol]
  constructor
  · intro hint
    have hc : 0 < studentTPDFReal r 1 := studentTPDFReal_pos hr 1
    have hlow : IntegrableOn (fun x : ℝ => studentTPDFReal r 1 * x ^ p) (Ioo 0 1) volume := by
      refine hint.integrableOn.mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      obtain ⟨hx0, hx1⟩ := hx
      have hxp : 0 < x ^ p := Real.rpow_pos_of_pos hx0 p
      rw [Real.norm_of_nonneg (mul_nonneg hc.le hxp.le)]
      have hf : studentTPDFReal r 1 ≤ studentTPDFReal r x :=
        ch03_7_studentTPDFReal_antitone_abs hr (by
          rw [abs_of_pos hx0, abs_one]; exact hx1.le)
      dsimp only [g]
      rw [abs_of_pos hx0, mul_comm (studentTPDFReal r 1)]
      exact mul_le_mul_of_nonneg_left hf hxp.le
    have hpow : IntegrableOn (fun x : ℝ => x ^ p) (Ioo 0 1) volume := by
      refine IntegrableOn.congr_fun (hlow.const_mul (studentTPDFReal r 1)⁻¹)
        (fun x _ => ?_) measurableSet_Ioo
      exact inv_mul_cancel_left₀ hc.ne' _
    rwa [intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one] at hpow
  · intro hp1
    have hIoc : IntegrableOn g (Ioc 0 1) volume := by
      have hpow : IntegrableOn (fun x : ℝ => x ^ p) (Ioc 0 1) volume :=
        (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) hp1).1
      refine (hpow.const_mul (studentTPDFReal r 0)).mono' hg_meas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      obtain ⟨hx0, _⟩ := hx
      have hxp : 0 < x ^ p := Real.rpow_pos_of_pos hx0 p
      rw [Real.norm_of_nonneg (hg_nn x)]
      have hf : studentTPDFReal r x ≤ studentTPDFReal r 0 :=
        ch03_7_studentTPDFReal_antitone_abs hr (by rw [abs_zero]; exact abs_nonneg x)
      dsimp only [g]
      rw [abs_of_pos hx0, mul_comm (studentTPDFReal r 0)]
      exact mul_le_mul_of_nonneg_left hf hxp.le
    have hIoi1 : IntegrableOn g (Ioi 1) volume := by
      refine (integrable_studentTPDFReal hr).integrableOn.mono'
        hg_meas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [mem_Ioi] at hx
      rw [Real.norm_of_nonneg (hg_nn x)]
      have h1 : |x| ^ p ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
        (by rw [abs_of_pos (by linarith)]; exact hx.le) hp.le
      calc g x = |x| ^ p * studentTPDFReal r x := rfl
        _ ≤ 1 * studentTPDFReal r x :=
            mul_le_mul_of_nonneg_right h1 (studentTPDFReal_nonneg hr x)
        _ = studentTPDFReal r x := one_mul _
    have hIoi : IntegrableOn g (Ioi 0) volume := by
      rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
      exact hIoc.union hIoi1
    have hIio : IntegrableOn g (Iio 0) volume := by
      have hmp : MeasurePreserving (fun x : ℝ => -x) volume volume :=
        Measure.measurePreserving_neg volume
      have hpre : (fun x : ℝ => -x) ⁻¹' Ioi (0 : ℝ) = Iio 0 := by
        ext x; simp
      have hc := (hmp.integrableOn_comp_preimage
        (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr hIoi
      rw [hpre] at hc
      exact hc.congr_fun (fun x _ => hg_even x) measurableSet_Iio
    have hIci : IntegrableOn g (Ici 0) volume :=
      (integrableOn_Ici_iff_integrableOn_Ioi (f := g) (b := (0 : ℝ)) (μ := volume)
        enorm_ne_top).mpr hIoi
    rw [← integrableOn_univ, ← Iio_union_Ici (a := (0 : ℝ))]
    exact hIio.union hIci

/-- PSE Result (3.14 Student t moments).
Extends `result_3_14_student_t_moments_part3` from `0 ≤ p` to `-1 < p`, so it covers the
negative range `-1 < p < 0`: for `0 < r` and `-1 < p`,
`Integrable (fun x => |x| ^ p) (studentT r) ↔ p < r`. -/
theorem result_3_14_student_t_moments_part3_neg {r p : ℝ} (hr : 0 < r) (hp : -1 < p) :
    Integrable (fun x : ℝ => |x| ^ p) (studentT r) ↔ p < r := by
  rcases le_or_gt 0 p with hp0 | hp0
  · exact result_3_14_student_t_moments_part3 hr hp0
  · exact iff_of_true ((ch03_7_integrable_abs_rpow_studentT_iff_of_neg hr hp0).mpr hp)
      (by linarith)

/-- PSE Result (3.14 Student t moments).
The full moment threshold, over all real `p`: for `0 < r`,
`Integrable (fun x => |x| ^ p) (studentT r) ↔ -1 < p ∧ p < r`, i.e. `𝔼|X|^p < ∞` iff
`-1 < p < r`. -/
theorem result_3_14_student_t_moments_part3_iff {r p : ℝ} (hr : 0 < r) :
    Integrable (fun x : ℝ => |x| ^ p) (studentT r) ↔ -1 < p ∧ p < r := by
  rcases le_or_gt 0 p with hp0 | hp0
  · rw [result_3_14_student_t_moments_part3 hr hp0]
    exact ⟨fun h => ⟨by linarith, h⟩, fun h => h.2⟩
  · rw [ch03_7_integrable_abs_rpow_studentT_iff_of_neg hr hp0]
    exact ⟨fun h => ⟨h, by linarith⟩, fun h => h.1⟩

end Hansen_PSE.Ch03
