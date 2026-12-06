import Hansen_PSE.Common.StudentT
import Hansen_PSE.Ch02.MGFAndCumulants
import StatLean.MultipleTesting.ForMathlib.ChiSquared
import StatLean.HypothesisTesting.ForMathlib.NoncentralChiSquared
import StatLean.AsymptoticStatistics.ForMathlib.PiWithDensity
import Mathlib.Probability.Distributions.Poisson.Basic

/-!
Shared Piece: Noncentral Chi-Square Distribution and Poisson-Mixture Bridge.

Defines `ncChiSqReal` and `ncChiSqPDFReal` for real degrees of freedom `r > 0` and noncentrality
parameter `l : ℝ≥0` as the `Poisson(l / 2)` mixture of central chi-square laws (equation (3.4)),
computes the moment generating function `(1 - 2 * t) ^ (-r / 2) * exp(l * t / (1 - 2 * t))` on
`t < 1 / 2`, and proves PSE Theorem 5.22(b) (`noncentralChiSquared_eq_poisson_bind_chiSquared`)
identifying `StatLean.HypothesisTesting.noncentralChiSquared r l` with the `Poisson(l / 2)`
mixture of `chiSquared (r + 2 * i)` via `result_2_23_mgf_characterizes_distribution`. Reused by
Chapters 3, 5, 13, and 15.
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Topology Nat

namespace Hansen_PSE.Common

/-- PSE Theorem 5.22.
Noncentral chi-square distribution `χ²_r(λ)` for real degrees of freedom `r` and noncentrality
parameter `l : ℝ≥0`, defined as the `Poisson(l / 2)` mixture of central `chiSqReal (r + 2 * i)`
distributions (equation (3.4)). -/
def ncChiSqReal (r : ℝ) (l : ℝ≥0) : Measure ℝ :=
  (poissonMeasure (l / 2)).bind (fun i : ℕ => chiSqReal (r + 2 * (i : ℝ)))

/-- PSE Theorem 5.22.
Real-valued series density of `ncChiSqReal r l` (equation (3.4)):
`∑' i : ℕ, (exp(-l / 2) * (l / 2) ^ i / i!) * gammaPDFReal ((r + 2 * i) / 2) (1 / 2) x`. -/
def ncChiSqPDFReal (r : ℝ) (l : ℝ≥0) (x : ℝ) : ℝ :=
  ∑' i : ℕ, (Real.exp (-(l : ℝ) / 2) * ((l : ℝ) / 2) ^ i / (i ! : ℝ)) *
    gammaPDFReal ((r + 2 * (i : ℝ)) / 2) (1 / 2) x

/-- PSE Theorem 5.22.
`ncChiSqReal r l` is a probability measure whenever `0 < r`. -/
theorem isProbabilityMeasure_ncChiSqReal {r : ℝ} (hr : 0 < r) (l : ℝ≥0) :
    IsProbabilityMeasure (ncChiSqReal r l) := by
  have hprob : ∀ i : ℕ, IsProbabilityMeasure (chiSqReal (r + 2 * (i : ℝ))) := fun i =>
    isProbabilityMeasure_chiSqReal (by positivity)
  refine ⟨?_⟩
  rw [ncChiSqReal, Measure.bind_apply MeasurableSet.univ (Measurable.of_discrete.aemeasurable)]
  simp only [measure_univ, lintegral_const, one_mul]

/-- PSE Theorem 5.22.
Explicit countable sum representation of `ncChiSqReal r l`. -/
theorem ncChiSqReal_eq_sum (r : ℝ) (l : ℝ≥0) :
    ncChiSqReal r l =
      Measure.sum (fun i : ℕ =>
        ENNReal.ofReal (Real.exp (-(l : ℝ) / 2) * ((l : ℝ) / 2) ^ i / (i ! : ℝ)) •
          chiSqReal (r + 2 * (i : ℝ))) := by
  ext B hB
  rw [ncChiSqReal, Measure.bind_apply hB (Measurable.of_discrete.aemeasurable),
    Measure.sum_apply _ hB, poissonMeasure, lintegral_sum_measure]
  refine tsum_congr fun i => ?_
  rw [lintegral_smul_measure, lintegral_dirac, Measure.smul_apply]
  simp [NNReal.coe_div, NNReal.coe_ofNat, neg_div]

/-- PSE Theorem 5.22.
`ncChiSqPDFReal r l` (equation (3.4)) is a Lebesgue density of `ncChiSqReal r l` whenever
`0 < r`: `ncChiSqReal r l = volume.withDensity (fun x => ENNReal.ofReal (ncChiSqPDFReal r l x))`.
The series converges at almost every `x` because the mixture has total mass one. -/
theorem ncChiSqReal_eq_withDensity {r : ℝ} (hr : 0 < r) (l : ℝ≥0) :
    ncChiSqReal r l =
      volume.withDensity (fun x => ENNReal.ofReal (ncChiSqPDFReal r l x)) := by
  have hw : ∀ i : ℕ, 0 ≤ Real.exp (-(l : ℝ) / 2) * ((l : ℝ) / 2) ^ i / (i ! : ℝ) :=
    fun i => by positivity
  have hg : ∀ (i : ℕ) (x : ℝ), 0 ≤ gammaPDFReal ((r + 2 * (i : ℝ)) / 2) (1 / 2) x :=
    fun i x => gammaPDFReal_nonneg (by positivity) (by norm_num) x
  have hmeas : ∀ i : ℕ, Measurable (fun x : ℝ => ENNReal.ofReal
      (Real.exp (-(l : ℝ) / 2) * ((l : ℝ) / 2) ^ i / (i ! : ℝ) *
        gammaPDFReal ((r + 2 * (i : ℝ)) / 2) (1 / 2) x)) := fun i =>
    ((measurable_gammaPDFReal _ _).const_mul _).ennreal_ofReal
  have hsum : ncChiSqReal r l = volume.withDensity (fun x : ℝ => ∑' i : ℕ, ENNReal.ofReal
      (Real.exp (-(l : ℝ) / 2) * ((l : ℝ) / 2) ^ i / (i ! : ℝ) *
        gammaPDFReal ((r + 2 * (i : ℝ)) / 2) (1 / 2) x)) := by
    have hfun : (fun x : ℝ => ∑' i : ℕ, ENNReal.ofReal
        (Real.exp (-(l : ℝ) / 2) * ((l : ℝ) / 2) ^ i / (i ! : ℝ) *
          gammaPDFReal ((r + 2 * (i : ℝ)) / 2) (1 / 2) x)) =
        ∑' i : ℕ, fun x : ℝ => ENNReal.ofReal
          (Real.exp (-(l : ℝ) / 2) * ((l : ℝ) / 2) ^ i / (i ! : ℝ) *
            gammaPDFReal ((r + 2 * (i : ℝ)) / 2) (1 / 2) x) := by
      funext x
      rw [ENNReal.tsum_apply]
    rw [hfun, withDensity_tsum hmeas, ncChiSqReal_eq_sum]
    congr 1
    funext i
    rw [chiSqReal, gammaMeasure, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    funext x
    rw [Pi.smul_apply, smul_eq_mul, gammaPDF, ← ENNReal.ofReal_mul (hw i)]
  have hF_meas : Measurable (fun x : ℝ => ∑' i : ℕ, ENNReal.ofReal
      (Real.exp (-(l : ℝ) / 2) * ((l : ℝ) / 2) ^ i / (i ! : ℝ) *
        gammaPDFReal ((r + 2 * (i : ℝ)) / 2) (1 / 2) x)) := by
    simp_rw [ENNReal.tsum_eq_iSup_sum]
    exact .iSup fun s => s.measurable_fun_sum fun i _ => hmeas i
  have hF_int : ∫⁻ x, (∑' i : ℕ, ENNReal.ofReal
      (Real.exp (-(l : ℝ) / 2) * ((l : ℝ) / 2) ^ i / (i ! : ℝ) *
        gammaPDFReal ((r + 2 * (i : ℝ)) / 2) (1 / 2) x)) ≠ ∞ := by
    have := isProbabilityMeasure_ncChiSqReal hr l
    have h1 : ncChiSqReal r l univ = 1 := measure_univ
    rw [hsum, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
    rw [h1]
    exact ENNReal.one_ne_top
  have hae := ae_lt_top hF_meas hF_int
  rw [hsum]
  refine withDensity_congr_ae ?_
  filter_upwards [hae] with x hx
  have hsm : Summable (fun i : ℕ => Real.exp (-(l : ℝ) / 2) * ((l : ℝ) / 2) ^ i / (i ! : ℝ) *
      gammaPDFReal ((r + 2 * (i : ℝ)) / 2) (1 / 2) x) :=
    (ENNReal.summable_toReal hx.ne).congr fun i =>
      ENNReal.toReal_ofReal (mul_nonneg (hw i) (hg i x))
  rw [ncChiSqPDFReal, ENNReal.ofReal_tsum_of_nonneg (fun i => mul_nonneg (hw i) (hg i x)) hsm]

private lemma gaussianPDFReal_mul_exp_shifted_sq (m : ℝ) {t : ℝ} (ht : t < 1 / 2) (z : ℝ) :
    gaussianPDFReal 0 1 z * Real.exp (t * (m + z) ^ 2) =
      (1 - 2 * t) ^ (-(1 : ℝ) / 2) * Real.exp (m ^ 2 * t / (1 - 2 * t)) *
        gaussianPDFReal (2 * m * t / (1 - 2 * t))
          (⟨(1 - 2 * t)⁻¹, inv_nonneg.mpr (by linarith)⟩ : ℝ≥0) z := by
  have hb : 0 < 1 - 2 * t := by linarith
  have hb_ne : 1 - 2 * t ≠ 0 := hb.ne'
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
  have hpref :
      (1 - 2 * t) ^ (-(1 : ℝ) / 2) * (Real.sqrt (2 * Real.pi * (1 - 2 * t)⁻¹))⁻¹ =
        (Real.sqrt (2 * Real.pi))⁻¹ := by
    have h1 : (1 - 2 * t) ^ (-(1 : ℝ) / 2) = (Real.sqrt (1 - 2 * t))⁻¹ := by
      rw [neg_div, Real.rpow_neg hb.le, Real.sqrt_eq_rpow]
    have h2 : Real.sqrt (2 * Real.pi * (1 - 2 * t)⁻¹) =
        Real.sqrt (2 * Real.pi) * (Real.sqrt (1 - 2 * t))⁻¹ := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_inv]
    rw [h1, h2, mul_inv_rev]
    have hs2 : Real.sqrt (1 - 2 * t) ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
    field_simp [hs2]
  have hexp :
      -z ^ 2 / 2 + t * (m + z) ^ 2 =
        m ^ 2 * t / (1 - 2 * t) +
          -(z - 2 * m * t / (1 - 2 * t)) ^ 2 / (2 * (1 - 2 * t)⁻¹) := by
    field_simp [hb_ne]
    ring
  calc
    (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2) * Real.exp (t * (m + z) ^ 2)
      = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2 + t * (m + z) ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]
    _ = ((1 - 2 * t) ^ (-(1 : ℝ) / 2) * (Real.sqrt (2 * Real.pi * (1 - 2 * t)⁻¹))⁻¹) *
          (Real.exp (m ^ 2 * t / (1 - 2 * t)) *
            Real.exp (-(z - 2 * m * t / (1 - 2 * t)) ^ 2 / (2 * (1 - 2 * t)⁻¹))) := by
          rw [hpref, hexp, Real.exp_add]
    _ = (1 - 2 * t) ^ (-(1 : ℝ) / 2) * Real.exp (m ^ 2 * t / (1 - 2 * t)) *
          ((Real.sqrt (2 * Real.pi * (1 - 2 * t)⁻¹))⁻¹ *
            Real.exp (-(z - 2 * m * t / (1 - 2 * t)) ^ 2 / (2 * (1 - 2 * t)⁻¹))) := by
          ring

/-- PSE Theorem 5.22.
1D noncentral chi-square MGF: for `Z ~ N(0, 1)`, any shift `m : ℝ`, and `t < 1 / 2`,
`exp (t * (m + z)^2)` is integrable and integrates to `(1 - 2 * t)^{-1 / 2} * exp(m^2 * t / (1 - 2 * t))`. -/
theorem integrable_and_mgf_shifted_sq_stdGaussian (m : ℝ) {t : ℝ} (ht : t < 1 / 2) :
    Integrable (fun z => Real.exp (t * (m + z) ^ 2)) (gaussianReal 0 1) ∧
      ∫ z, Real.exp (t * (m + z) ^ 2) ∂(gaussianReal 0 1) =
        (1 - 2 * t) ^ (-(1 : ℝ) / 2) * Real.exp (m ^ 2 * t / (1 - 2 * t)) := by
  have hb : 0 < 1 - 2 * t := by linarith
  let v' : ℝ≥0 := ⟨(1 - 2 * t)⁻¹, inv_nonneg.mpr hb.le⟩
  have hv' : v' ≠ 0 := by
    rw [ne_eq, ← NNReal.coe_inj]
    exact inv_ne_zero hb.ne'
  set μ' : ℝ := 2 * m * t / (1 - 2 * t)
  set C : ℝ := (1 - 2 * t) ^ (-(1 : ℝ) / 2) * Real.exp (m ^ 2 * t / (1 - 2 * t))
  have hpt : (fun z => gaussianPDFReal 0 1 z * Real.exp (t * (m + z) ^ 2)) =
      fun z => C * gaussianPDFReal μ' v' z := by
    ext z
    exact gaussianPDFReal_mul_exp_shifted_sq m ht z
  constructor
  · rw [gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : ℝ≥0) ≠ 0),
      integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
        (ae_of_all _ fun _ => gaussianPDF_lt_top)]
    simp only [toReal_gaussianPDF, smul_eq_mul, hpt]
    exact (integrable_gaussianPDFReal μ' v').const_mul C
  · rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
    simp only [smul_eq_mul, hpt]
    rw [integral_const_mul, integral_gaussianPDFReal_eq_one μ' hv', mul_one]

/-- PSE Theorem 5.22.
MGF of `StatLean.HypothesisTesting.noncentralChiSquared r l` on `t < 1 / 2`:
`exp(t * x)` is integrable and its expectation equals
`(1 - 2 * t) ^ (-r / 2) * exp(l * t / (1 - 2 * t))`. -/
theorem integrable_and_mgf_noncentralChiSquared {r : ℕ} (hr : 0 < r) (l : ℝ≥0)
    {t : ℝ} (ht : t < 1 / 2) :
    Integrable (fun x => Real.exp (t * x))
        (StatLean.HypothesisTesting.noncentralChiSquared r l) ∧
      mgf id (StatLean.HypothesisTesting.noncentralChiSquared r l) t =
        (1 - 2 * t) ^ (-(r : ℝ) / 2) * Real.exp ((l : ℝ) * t / (1 - 2 * t)) := by
  have hb : 0 < 1 - 2 * t := by linarith
  let mVec : Fin r → ℝ := fun i => if (i : ℕ) = 0 then Real.sqrt (l : ℝ) else 0
  let Sfn : (Fin r → ℝ) → ℝ := fun z => ∑ i : Fin r, (mVec i + z i) ^ 2
  have hSfn_meas : Measurable Sfn :=
    Finset.measurable_sum _ fun i _ => (measurable_const.add (measurable_pi_apply i)).pow_const 2
  have hlaw : StatLean.HypothesisTesting.noncentralChiSquared r l =
      (Measure.pi (fun _ : Fin r => gaussianReal 0 1)).map Sfn := by
    rw [StatLean.HypothesisTesting.noncentralChiSquared, multivariateGaussian]
    simp only [CFC.sqrt_one, map_one, one_apply_eq_self]
    rw [← map_pi_eq_stdGaussian (ι := Fin r),
      Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    ext z
    simp only [Function.comp_apply, EuclideanSpace.real_norm_sq_eq,
      StatLean.HypothesisTesting.noncentralMean, WithLp.ofLp_add, Pi.add_apply, mVec, Sfn]
  let P0 : Measure (Fin r → ℝ) := Measure.pi (fun _ : Fin r => gaussianReal 0 1)
  have hprod_real : (fun z : Fin r → ℝ => Real.exp (t * Sfn z)) =
      fun z => ∏ i : Fin r, Real.exp (t * (mVec i + z i) ^ 2) := by
    ext z
    simp only [Sfn, Finset.mul_sum, Real.exp_sum]
  have hsum_int : Integrable (fun z : Fin r → ℝ => Real.exp (t * Sfn z)) P0 := by
    refine ⟨(Real.continuous_exp.comp (continuous_const.mul
      (continuous_finsetSum _ fun i _ =>
        (continuous_const.add (continuous_apply i)).pow 2))).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hen : (∫⁻ z, ‖Real.exp (t * Sfn z)‖ₑ ∂P0) =
        ∫⁻ z : Fin r → ℝ, ∏ i : Fin r,
          ENNReal.ofReal (Real.exp (t * (mVec i + z i) ^ 2)) ∂P0 := by
      refine lintegral_congr fun z => ?_
      rw [Real.enorm_eq_ofReal (Real.exp_pos _).le]
      have hp := congrArg ENNReal.ofReal (congrFun hprod_real z)
      rw [hp, ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
    rw [hen, MeasureTheory.lintegral_fintype_prod_eq_prod
      (f := fun i u => ENNReal.ofReal (Real.exp (t * (mVec i + u) ^ 2)))
      (fun i => by fun_prop)]
    refine ENNReal.prod_lt_top fun i _ => ?_
    have hi := (integrable_and_mgf_shifted_sq_stdGaussian (mVec i) ht).1
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_lt_top
  have hmap_int : Integrable (fun x => Real.exp (t * x))
      (StatLean.HypothesisTesting.noncentralChiSquared r l) := by
    rw [hlaw]
    exact (integrable_map_measure (by fun_prop) hSfn_meas.aemeasurable).mpr hsum_int
  refine ⟨hmap_int, ?_⟩
  simp only [mgf, id_eq]
  rw [hlaw, integral_map hSfn_meas.aemeasurable (by fun_prop)]
  simp_rw [hprod_real]
  rw [integral_fintype_prod_eq_prod (f := fun i u => Real.exp (t * (mVec i + u) ^ 2))]
  have h1d : ∀ i : Fin r,
      ∫ u, Real.exp (t * (mVec i + u) ^ 2) ∂gaussianReal 0 1 =
        (1 - 2 * t) ^ (-(1 : ℝ) / 2) * Real.exp (mVec i ^ 2 * t / (1 - 2 * t)) :=
    fun i => (integrable_and_mgf_shifted_sq_stdGaussian (mVec i) ht).2
  simp_rw [h1d]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.rpow_natCast _ r, ← Real.rpow_mul hb.le, ← Real.exp_sum]
  have hsum_m : ∑ i : Fin r, mVec i ^ 2 * t / (1 - 2 * t) = (l : ℝ) * t / (1 - 2 * t) := by
    have hsum_sq : ∑ i : Fin r, mVec i ^ 2 = (l : ℝ) := by
      have : NeZero r := ⟨hr.ne'⟩
      have h0 : ∀ i : Fin r, mVec i ^ 2 = if i = 0 then (l : ℝ) else 0 := by
        intro i
        by_cases hi : i = 0
        · subst hi
          simp [mVec, Real.sq_sqrt l.coe_nonneg]
        · simp [mVec, hi]
      simp_rw [h0]
      simp
    calc
      ∑ i : Fin r, mVec i ^ 2 * t / (1 - 2 * t)
        = (∑ i : Fin r, mVec i ^ 2) * (t / (1 - 2 * t)) := by
            simp_rw [mul_div_assoc, ← Finset.sum_mul]
      _ = (l : ℝ) * t / (1 - 2 * t) := by rw [hsum_sq, mul_div_assoc]
  rw [hsum_m]
  congr 2; ring

/-- PSE Theorem 5.22.
MGF of the Poisson-mixture `ncChiSqReal r l` on `t < 1 / 2`: for `0 < r`,
`exp(t * x)` is integrable and its expectation equals
`(1 - 2 * t) ^ (-r / 2) * exp(l * t / (1 - 2 * t))`. -/
theorem integrable_and_mgf_ncChiSqReal {r : ℝ} (hr : 0 < r) (l : ℝ≥0)
    {t : ℝ} (ht : t < 1 / 2) :
    Integrable (fun x => Real.exp (t * x)) (ncChiSqReal r l) ∧
      mgf id (ncChiSqReal r l) t =
        (1 - 2 * t) ^ (-r / 2) * Real.exp ((l : ℝ) * t / (1 - 2 * t)) := by
  have hb : 0 < 1 - 2 * t := by linarith
  have h12t : 0 < (1 / 2 : ℝ) - t := by linarith
  have hchi_lint : ∀ a : ℝ, 0 < a →
      ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂(chiSqReal a) =
        ENNReal.ofReal ((1 - 2 * t) ^ (-a / 2)) := by
    intro a ha
    have ha2 : 0 < a / 2 := by linarith
    have hint_g : Integrable (fun x => Real.exp (t * x)) (chiSqReal a) := by
      have hmeasG : Measurable (gammaPDF (a / 2) (1 / 2)) :=
        (measurable_gammaPDFReal (a / 2) (1 / 2)).ennreal_ofReal
      rw [chiSqReal, gammaMeasure, integrable_withDensity_iff hmeasG
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      have hpt : (fun x => Real.exp (t * x) * (gammaPDF (a / 2) (1 / 2) x).toReal) =
          fun x => Real.exp (t * x) * gammaPDFReal (a / 2) (1 / 2) x := by
        ext x
        rw [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha2 (by norm_num) x)]
      rw [hpt, ← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
      refine ⟨?_, ?_⟩
      · rw [integrableOn_congr_set_ae Iio_ae_eq_Iic.symm]
        refine integrableOn_zero.congr_fun (fun x hx => ?_) measurableSet_Iio
        rw [mem_Iio] at hx
        simp [gammaPDFReal, not_le.mpr hx]
      · have hmodel := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := a / 2 - 1)
          (b := 1 / 2 - t) (by linarith) (by norm_num) h12t
        refine IntegrableOn.congr_fun
          (hmodel.const_mul ((1 / 2 : ℝ) ^ (a / 2) / Real.Gamma (a / 2))) (fun x hx => ?_)
          measurableSet_Ioi
        rw [mem_Ioi] at hx
        change (1 / 2 : ℝ) ^ (a / 2) / Real.Gamma (a / 2) *
          (x ^ (a / 2 - 1) * Real.exp (-(1 / 2 - t) * x ^ (1 : ℝ))) = _
        rw [Real.rpow_one, gammaPDFReal, ite_eq_left hx.le,
          show -(1 / 2 - t) * x = t * x + -(1 / 2 * x) from by ring, Real.exp_add]
        ring
    rw [← ofReal_integral_eq_lintegral_ofReal hint_g (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    congr 1
    have hmgf := StatLean.MultipleTesting.mgf_gammaMeasure (a := a / 2) (r := 1 / 2)
      ha2 (by norm_num) ht
    change ∫ x, Real.exp (t * x) ∂gammaMeasure (a / 2) (1 / 2) = _
    rw [hmgf]
    have hbase : (1 / 2 : ℝ) / (1 / 2 - t) = (1 - 2 * t) ^ (-1 : ℝ) := by
      rw [Real.rpow_neg hb.le, Real.rpow_one]
      field_simp [hb.ne', h12t.ne']
    rw [hbase, ← Real.rpow_mul hb.le]
    congr 1; ring
  have hbind_lint :
      ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂(ncChiSqReal r l) =
        ENNReal.ofReal ((1 - 2 * t) ^ (-r / 2) * Real.exp ((l : ℝ) * t / (1 - 2 * t))) := by
    rw [ncChiSqReal,
      Measure.lintegral_bind Measurable.of_discrete.aemeasurable (by fun_prop)]
    have hcongr : (fun i : ℕ => ∫⁻ x, ENNReal.ofReal (Real.exp (t * x))
          ∂chiSqReal (r + 2 * (i : ℝ))) =
        fun i : ℕ => ENNReal.ofReal ((1 - 2 * t) ^ (-r / 2) * ((1 - 2 * t)⁻¹) ^ i) := by
      ext i
      rw [hchi_lint (r + 2 * (i : ℝ)) (by positivity)]
      congr 1
      have hexp_split : -(r + 2 * (i : ℝ)) / 2 = -r / 2 + -(i : ℝ) := by ring
      rw [hexp_split, Real.rpow_add hb, Real.rpow_neg hb.le, Real.rpow_natCast, inv_pow]
    rw [hcongr, poissonMeasure, lintegral_sum_measure]
    have hterm : (fun n : ℕ => ∫⁻ a,
          ENNReal.ofReal ((1 - 2 * t) ^ (-r / 2) * ((1 - 2 * t)⁻¹) ^ a)
          ∂(ENNReal.ofReal (Real.exp (-(l / 2 : ℝ≥0)) * (l / 2 : ℝ≥0) ^ n / (n ! : ℝ)) •
            Measure.dirac n)) =
        fun n : ℕ => ENNReal.ofReal
          (Real.exp (-(l : ℝ) / 2) * (1 - 2 * t) ^ (-r / 2) *
            (((l : ℝ) / (2 * (1 - 2 * t))) ^ n / (n ! : ℝ))) := by
      ext n
      rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      simp only [NNReal.coe_div, NNReal.coe_ofNat, neg_div]
      rw [div_pow, inv_pow, div_pow, mul_pow]
      field_simp [(Nat.factorial_ne_zero n), (pow_ne_zero n hb.ne')]
    rw [hterm]
    set u : ℝ := (l : ℝ) / (2 * (1 - 2 * t))
    have hsum_real : HasSum
        (fun n : ℕ => Real.exp (-(l : ℝ) / 2) * (1 - 2 * t) ^ (-r / 2) * (u ^ n / (n ! : ℝ)))
        (Real.exp (-(l : ℝ) / 2) * (1 - 2 * t) ^ (-r / 2) * Real.exp u) := by
      simpa [Real.exp_eq_exp_ℝ] using
        (NormedSpace.expSeries_div_hasSum_exp u).mul_left
          (Real.exp (-(l : ℝ) / 2) * (1 - 2 * t) ^ (-r / 2))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum_real.summable,
      hsum_real.tsum_eq]
    congr 1
    have hexp_alg : Real.exp (-(l : ℝ) / 2) * Real.exp u =
        Real.exp ((l : ℝ) * t / (1 - 2 * t)) := by
      rw [← Real.exp_add]
      congr 1
      simp only [u]
      field_simp [hb.ne']
      ring
    calc
      Real.exp (-(l : ℝ) / 2) * (1 - 2 * t) ^ (-r / 2) * Real.exp u
        = (1 - 2 * t) ^ (-r / 2) * (Real.exp (-(l : ℝ) / 2) * Real.exp u) := by ring
      _ = (1 - 2 * t) ^ (-r / 2) * Real.exp ((l : ℝ) * t / (1 - 2 * t)) := by rw [hexp_alg]
  have hint_nc : Integrable (fun x => Real.exp (t * x)) (ncChiSqReal r l) := by
    refine ⟨by fun_prop, ?_⟩
    rw [HasFiniteIntegral]
    have hen : (∫⁻ x, ‖Real.exp (t * x)‖ₑ ∂ncChiSqReal r l) =
        ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂ncChiSqReal r l := by
      refine lintegral_congr fun x => ?_
      exact Real.enorm_eq_ofReal (Real.exp_pos _).le
    rw [hen, hbind_lint]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint_nc, ?_⟩
  simp only [mgf, id_eq]
  have h := ofReal_integral_eq_lintegral_ofReal hint_nc (ae_of_all _ fun _ => (Real.exp_pos _).le)
  rw [hbind_lint] at h
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg fun _ => (Real.exp_pos _).le) (by positivity)).mp h

/-- PSE Theorem 5.22.
Poisson-mixture representation of the noncentral chi-square distribution (Theorem 5.22(b)):
for `0 < r` (`r : ℕ`) and `l : ℝ≥0`, StatLean's `noncentralChiSquared r l` (the law of `‖Z‖²`
for `Z ~ N(μ, I_r)` with `‖μ‖² = l`) equals the `Poisson(l / 2)` mixture of central chi-square
distributions `(poissonMeasure (l / 2)).bind (fun i => chiSquared (r + 2 * i))`. -/
theorem noncentralChiSquared_eq_poisson_bind_chiSquared {r : ℕ} (hr : 0 < r) (l : ℝ≥0) :
    StatLean.HypothesisTesting.noncentralChiSquared r l =
      (poissonMeasure (l / 2)).bind
        (fun i : ℕ => StatLean.MultipleTesting.chiSquared (r + 2 * i)) := by
  have hnc_eq : (poissonMeasure (l / 2)).bind
      (fun i : ℕ => StatLean.MultipleTesting.chiSquared (r + 2 * i)) = ncChiSqReal (r : ℝ) l := by
    unfold ncChiSqReal StatLean.MultipleTesting.chiSquared chiSqReal
    congr 1
    ext i
    push_cast
    rfl
  rw [hnc_eq]
  have hr_real : (0 : ℝ) < r := by exact_mod_cast hr
  have : IsProbabilityMeasure (ncChiSqReal (r : ℝ) l) :=
    isProbabilityMeasure_ncChiSqReal hr_real l
  have hmap := Hansen_PSE.Ch02.result_2_23_mgf_characterizes_distribution
    (μ := StatLean.HypothesisTesting.noncentralChiSquared r l)
    (μ' := ncChiSqReal (r : ℝ) l)
    (X := id) (Y := id) aemeasurable_id aemeasurable_id (δ := 1 / 4) (by norm_num)
    (fun t ht => (integrable_and_mgf_noncentralChiSquared hr l (by linarith [ht.2])).1)
    (fun t ht => by
      have ht' : t < 1 / 2 := by linarith [ht.2]
      rw [(integrable_and_mgf_noncentralChiSquared hr l ht').2,
        (integrable_and_mgf_ncChiSqReal hr_real l ht').2])
  simpa [Measure.map_id] using hmap

end Hansen_PSE.Common
