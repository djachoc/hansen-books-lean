import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Distributions.Cauchy
import Mathlib.Probability.CDF
import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import StatLean.MultipleTesting.ForMathlib.GammaMoments

/-!
PSE Chapter 3, Part 2: Basic Continuous Parametric Distributions
(Sections 3.8-3.13: Uniform, Exponential, Double Exponential / Laplace, Normal, Cauchy).
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Topology Nat

namespace Hansen_PSE.Ch03

/-! ### Section 3.8: Uniform Distribution -/

/-- PSE Result (3.8 uniform moments).
If `a < b` and `X` is uniformly distributed on `[a, b]` (`pdf.IsUniform X (Icc a b) P`), then
`𝔼[X] = (a + b) / 2` and `Var[X] = (b - a) ^ 2 / 12`. -/
theorem result_3_8_uniform_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {a b : ℝ} (hab : a < b)
    (hu : MeasureTheory.pdf.IsUniform X (Icc a b) P) :
    P[X] = (a + b) / 2 ∧ Var[X; P] = (b - a) ^ 2 / 12 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hvol : volume (Icc a b) = ENNReal.ofReal (b - a) := Real.volume_Icc
  have hns : volume (Icc a b) ≠ 0 := by
    rw [hvol, ne_eq, ENNReal.ofReal_eq_zero]
    linarith
  have hnt : volume (Icc a b) ≠ ⊤ := by
    rw [hvol]
    exact ENNReal.ofReal_ne_top
  have : IsProbabilityMeasure P := hu.isProbabilityMeasure hns hnt
  have hcond_prob : IsProbabilityMeasure (ProbabilityTheory.cond volume (Icc a b)) :=
    (MeasureTheory.pdf.IsUniform.cond (s := Icc a b) (μ := volume)).isProbabilityMeasure hns hnt
  have hinv_toReal : (volume (Icc a b))⁻¹.toReal = (b - a)⁻¹ := by
    rw [hvol, ENNReal.toReal_inv, ENNReal.toReal_ofReal hba.le]
  have hmean_cond : ∫ x, x ∂(ProbabilityTheory.cond volume (Icc a b)) = (a + b) / 2 := by
    have h1 := (MeasureTheory.pdf.IsUniform.cond (s := Icc a b) (μ := volume)).integral_eq
    simp only [id_eq] at h1
    rw [h1, hinv_toReal, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le,
      integral_id]
    field_simp [hba.ne']
    ring
  have hmean : P[X] = (a + b) / 2 := by
    have hlaw : HasLaw X (ProbabilityTheory.cond volume (Icc a b)) P := hu
    exact hlaw.integral_eq.trans hmean_cond
  refine ⟨hmean, ?_⟩
  have hlaw : HasLaw X (ProbabilityTheory.cond volume (Icc a b)) P := hu
  rw [hlaw.variance_eq, variance_eq_integral aemeasurable_id]
  simp only [id_eq, hmean_cond]
  rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, hinv_toReal,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le]
  have hint_shift := intervalIntegral.integral_comp_sub_right (fun u : ℝ => u ^ 2) ((a + b) / 2)
    (a := a) (b := b)
  rw [hint_shift, integral_pow]
  field_simp [hba.ne']
  ring

/-! ### Section 3.9: Exponential Distribution -/

/-- PSE Result (3.9 exponential moments).
If `0 < l` and `X` has the exponential distribution with scale `l` (`expMeasure (1 / l)`), then
`𝔼[X] = l` and `Var[X] = l ^ 2`. -/
theorem result_3_9_exponential_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {l : ℝ} (hl : 0 < l)
    (hX : HasLaw X (expMeasure (1 / l)) P) :
    P[X] = l ∧ Var[X; P] = l ^ 2 := by
  have hr : 0 < 1 / l := one_div_pos.mpr hl
  have : IsProbabilityMeasure (expMeasure (1 / l)) := isProbabilityMeasure_expMeasure hr
  have hmean_id : ∫ x, x ∂(expMeasure (1 / l)) = l := by
    change ∫ x, x ∂(gammaMeasure 1 (1 / l)) = l
    rw [StatLean.MultipleTesting.integral_id_gammaMeasure zero_lt_one hr]
    field_simp [hl.ne']
  have hvar_id : Var[id; expMeasure (1 / l)] = l ^ 2 := by
    rw [variance_eq_integral aemeasurable_id]
    simp only [id_eq, hmean_id]
    have hv := StatLean.MultipleTesting.variance_gammaMeasure (a := 1) (r := 1 / l) zero_lt_one hr
    have h1l : (1 : ℝ) / (1 / l) = l := by field_simp [hl.ne']
    rw [h1l] at hv
    change ∫ x, (x - l) ^ 2 ∂(gammaMeasure 1 (1 / l)) = l ^ 2
    rw [hv]
    field_simp [hl.ne']
  exact ⟨hX.integral_eq.trans hmean_id, hX.variance_eq.trans hvar_id⟩

/-- PSE Result (3.9 negative log of a uniform variable).
If `U` is uniformly distributed on `[0, 1]` (`pdf.IsUniform U (Icc 0 1) P`), then
`-log U` has the unit-scale exponential distribution `expMeasure 1`. -/
theorem result_3_9_negative_log_uniform_variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → ℝ} (hU : MeasureTheory.pdf.IsUniform U (Icc 0 1) P) :
    HasLaw (fun ω => -Real.log (U ω)) (expMeasure 1) P := by
  have hvol : volume (Icc (0 : ℝ) 1) = 1 := by simp [Real.volume_Icc]
  have hns : volume (Icc (0 : ℝ) 1) ≠ 0 := by rw [hvol]; exact one_ne_zero
  have hnt : volume (Icc (0 : ℝ) 1) ≠ ⊤ := by rw [hvol]; exact ENNReal.one_ne_top
  have : IsProbabilityMeasure P := hU.isProbabilityMeasure hns hnt
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hg : Measurable (fun u : ℝ => -Real.log u) := Real.measurable_log.neg
  have haem : AEMeasurable (fun ω => -Real.log (U ω)) P := hg.comp_aemeasurable hU.aemeasurable
  refine ⟨haem, ?_⟩
  have : IsProbabilityMeasure (P.map (fun ω => -Real.log (U ω))) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable haem MeasurableSet.univ, preimage_univ, measure_univ]⟩
  apply Measure.eq_of_cdf
  ext x
  rw [cdf_eq_real, cdf_expMeasure_eq zero_lt_one x]
  simp only [one_mul]
  have hmap : P.map (fun ω => -Real.log (U ω)) = (P.map U).map (fun u => -Real.log u) := by
    change P.map ((fun u => -Real.log u) ∘ U) = _
    rw [← AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hU.aemeasurable]
  have hcond_eq : ProbabilityTheory.cond volume (Icc (0 : ℝ) 1) = volume.restrict (Icc 0 1) := by
    rw [ProbabilityTheory.cond, hvol, inv_one, one_smul]
  rw [hmap, hU.map_eq, hcond_eq, measureReal_def, Measure.map_apply hg measurableSet_Iic,
    Measure.restrict_apply (hg measurableSet_Iic), inter_comm]
  have hae : (Ioc (0 : ℝ) 1 : Set ℝ) =ᵐ[volume] Icc 0 1 := Ioc_ae_eq_Icc
  have hinter_ae : (Ioc (0 : ℝ) 1 ∩ (fun u => -Real.log u) ⁻¹' Iic x : Set ℝ) =ᵐ[volume]
      (Icc (0 : ℝ) 1 ∩ (fun u => -Real.log u) ⁻¹' Iic x : Set ℝ) :=
    hae.inter EventuallyEq.rfl
  rw [← measure_congr hinter_ae]
  split_ifs with hx
  · have hset : Ioc (0 : ℝ) 1 ∩ (fun u => -Real.log u) ⁻¹' Iic x = Icc (Real.exp (-x)) 1 := by
      ext u
      simp only [mem_inter_iff, mem_Ioc, mem_preimage, mem_Iic, mem_Icc]
      constructor
      · rintro ⟨⟨hu0, hu1⟩, hlog⟩
        refine ⟨?_, hu1⟩
        rw [← Real.le_log_iff_exp_le hu0]
        linarith
      · rintro ⟨hexp, hu1⟩
        have hu0 : 0 < u := lt_of_lt_of_le (Real.exp_pos (-x)) hexp
        refine ⟨⟨hu0, hu1⟩, ?_⟩
        have hle := (Real.le_log_iff_exp_le hu0).mpr hexp
        linarith
    rw [hset, Real.volume_Icc, ENNReal.toReal_ofReal]
    have hexp1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  · have hx_neg : x < 0 := not_le.mp hx
    have hset : Ioc (0 : ℝ) 1 ∩ (fun u => -Real.log u) ⁻¹' Iic x = ∅ := by
      ext u
      simp only [mem_inter_iff, mem_Ioc, mem_preimage, mem_Iic, mem_empty_iff_false, iff_false,
        not_and]
      intro hu hlog
      have hnp : Real.log u ≤ 0 := Real.log_nonpos hu.1.le hu.2
      linarith
    rw [hset, measure_empty, ENNReal.toReal_zero]

/-! ### Section 3.10: Double Exponential (Laplace) Distribution -/

/-- PSE Result (3.10 double exponential moments).
Real-valued density `(2 * l)⁻¹ * exp (-|x| / l)` of the centered Laplace (double exponential)
distribution with scale `l > 0`. -/
def laplacePDFReal (l x : ℝ) : ℝ :=
  (2 * l)⁻¹ * Real.exp (-|x| / l)

/-- PSE Result (3.10 double exponential moments).
`ℝ≥0∞`-valued density of the centered Laplace distribution. -/
def laplacePDF (l x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (laplacePDFReal l x)

/-- PSE Result (3.10 double exponential moments).
Centered Laplace (double exponential) probability measure on `ℝ` with scale `l > 0`. -/
def laplace (l : ℝ) : Measure ℝ :=
  volume.withDensity (laplacePDF l)

/-- PSE Result (3.10 double exponential moments).
Measurability of `laplacePDFReal l`. -/
@[fun_prop]
theorem measurable_laplacePDFReal (l : ℝ) : Measurable (laplacePDFReal l) := by
  unfold laplacePDFReal
  fun_prop

/-- PSE Result (3.10 double exponential moments).
Measurability of `laplacePDF l`. -/
@[fun_prop]
theorem measurable_laplacePDF (l : ℝ) : Measurable (laplacePDF l) := by
  unfold laplacePDF
  fun_prop

/-- PSE Result (3.10 double exponential moments).
Nonnegativity of `laplacePDFReal l x` for `0 < l`. -/
theorem laplacePDFReal_nonneg {l : ℝ} (hl : 0 < l) (x : ℝ) :
    0 ≤ laplacePDFReal l x := by
  unfold laplacePDFReal
  positivity

@[simp]
private lemma laplacePDFReal_neg (l x : ℝ) :
    laplacePDFReal l (-x) = laplacePDFReal l x := by
  simp [laplacePDFReal]

/-- PSE Result (3.10 double exponential moments).
Symmetry of `laplace l`: `(laplace l).map (fun x => -x) = laplace l`. -/
theorem laplace_map_neg (l : ℝ) :
    (laplace l).map (fun x => -x) = laplace l := by
  ext B hB
  rw [Measure.map_apply measurable_neg hB, laplace,
    withDensity_apply _ (measurable_neg hB), withDensity_apply _ hB,
    ← lintegral_indicator (measurable_neg hB), ← lintegral_indicator hB]
  have hmp : MeasurePreserving (fun x : ℝ => -x) volume volume :=
    Measure.measurePreserving_neg volume
  have hind_meas : Measurable (B.indicator (laplacePDF l)) :=
    (measurable_laplacePDF l).indicator hB
  have h1 := hmp.lintegral_comp hind_meas
  refine (lintegral_congr fun x => ?_).trans h1
  by_cases hx : -x ∈ B <;> simp [hx, laplacePDF]

private lemma integrableOn_Iio_of_even {f : ℝ → ℝ}
    (hf_even : ∀ x : ℝ, f (-x) = f x)
    (hpos : IntegrableOn f (Ioi 0) volume) :
    IntegrableOn f (Iio 0) volume := by
  have hmp : MeasurePreserving (fun x : ℝ => -x) volume volume :=
    Measure.measurePreserving_neg volume
  have hpre : (fun x : ℝ => -x) ⁻¹' Ioi (0 : ℝ) = Iio 0 := by ext x; simp
  have hc := (hmp.integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr hpos
  rw [hpre] at hc
  exact hc.congr_fun (fun x _ => hf_even x) measurableSet_Iio

private lemma integrable_and_moment_laplace_pos {l : ℝ} (hl : 0 < l) (k : ℕ) :
    IntegrableOn (fun x : ℝ => x ^ k * laplacePDFReal l x) (Ioi 0) volume ∧
      ∫ x in Ioi (0 : ℝ), x ^ k * laplacePDFReal l x =
        (1 / 2 : ℝ) * l ^ k * (Nat.factorial k : ℝ) := by
  have hlinv : 0 < l⁻¹ := inv_pos.mpr hl
  have hk1 : 0 < (k : ℝ) + 1 := by positivity
  have hpt : EqOn (fun x : ℝ => x ^ k * laplacePDFReal l x)
      (fun x : ℝ => (2 * l)⁻¹ * (x ^ ((k : ℝ) + 1 - 1) * Real.exp (-(l⁻¹ * x)))) (Ioi 0) := by
    intro x hx
    rw [mem_Ioi] at hx
    simp only [laplacePDFReal, abs_of_pos hx, add_sub_cancel_right, Real.rpow_natCast]
    rw [show -x / l = -(l⁻¹ * x) from by ring]
    ring
  have hbase := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (k : ℝ) + 1 - 1) (b := l⁻¹)
    (by linarith) (by norm_num) hlinv
  have hint_rhs : IntegrableOn
      (fun x : ℝ => (2 * l)⁻¹ * (x ^ ((k : ℝ) + 1 - 1) * Real.exp (-(l⁻¹ * x)))) (Ioi 0) volume := by
    refine IntegrableOn.congr_fun (hbase.const_mul (2 * l)⁻¹) (fun x _ => ?_) measurableSet_Ioi
    change (2 * l)⁻¹ * (x ^ ((k : ℝ) + 1 - 1) * Real.exp (-l⁻¹ * x ^ (1 : ℝ))) = _
    rw [Real.rpow_one, neg_mul]
  have hint : IntegrableOn (fun x : ℝ => x ^ k * laplacePDFReal l x) (Ioi 0) volume :=
    hint_rhs.congr_fun hpt.symm measurableSet_Ioi
  refine ⟨hint, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul,
    Real.integral_rpow_mul_exp_neg_mul_Ioi hk1 hlinv]
  have hdiv : 1 / l⁻¹ = l := by rw [one_div, inv_inv]
  have hG : Real.Gamma ((k : ℝ) + 1) = (Nat.factorial k : ℝ) := by
    simpa [add_comm] using Real.Gamma_nat_eq_factorial k
  rw [hdiv, Real.rpow_add hl (k : ℝ) 1, Real.rpow_natCast l k, Real.rpow_one, hG]
  field_simp [hl.ne']

/-- PSE Result (3.10 double exponential moments).
For `0 < l`, `laplace l` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_laplace {l : ℝ} (hl : 0 < l) :
    IsProbabilityMeasure (laplace l) := by
  refine ⟨?_⟩
  rw [laplace, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  obtain ⟨hpos_int, hpos_val⟩ := integrable_and_moment_laplace_pos hl 0
  have hpos_int' : IntegrableOn (laplacePDFReal l) (Ioi 0) volume := by
    simpa using hpos_int
  have hneg : IntegrableOn (laplacePDFReal l) (Iio 0) volume :=
    integrableOn_Iio_of_even (laplacePDFReal_neg l) hpos_int'
  have hIic : IntegrableOn (laplacePDFReal l) (Iic 0) volume :=
    (integrableOn_Iic_iff_integrableOn_Iio).mpr hneg
  have hint : Integrable (laplacePDFReal l) volume := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
    exact ⟨hIic, hpos_int'⟩
  have hnn : ∀ᵐ x ∂volume, 0 ≤ laplacePDFReal l x :=
    ae_of_all _ (laplacePDFReal_nonneg hl)
  simp only [laplacePDF]
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  have hint_val : ∫ x, laplacePDFReal l x = 1 := by
    rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint.integrableOn hint.integrableOn,
      integral_Iic_eq_integral_Iio]
    have hneg_val : ∫ x in Iio (0 : ℝ), laplacePDFReal l x =
        ∫ x in Ioi (0 : ℝ), laplacePDFReal l x := by
      have hmp : MeasurePreserving (fun x : ℝ => -x) volume volume :=
        Measure.measurePreserving_neg volume
      have hpre : (fun x : ℝ => -x) ⁻¹' Ioi (0 : ℝ) = Iio 0 := by ext x; simp
      rw [← hpre, ← hmp.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding]
      simp
    have hpos_half : ∫ x in Ioi (0 : ℝ), laplacePDFReal l x = 1 / 2 := by
      simpa using hpos_val
    rw [hneg_val, hpos_half]
    norm_num
  rw [hint_val, ENNReal.ofReal_one]

/-- PSE Result (3.10 double exponential moments).
For `0 < l`, the double exponential (Laplace) distribution `laplace l` has finite first and
second moments (`Integrable id`, `MemLp id 2`), mean `0`, second raw moment `2 * l ^ 2`, and
variance `2 * l ^ 2`. -/
theorem result_3_10_double_exponential_moments {l : ℝ} (hl : 0 < l) :
    Integrable (id : ℝ → ℝ) (laplace l) ∧
      ∫ x, x ∂(laplace l) = 0 ∧
      MemLp (id : ℝ → ℝ) 2 (laplace l) ∧
      ∫ x, x ^ 2 ∂(laplace l) = 2 * l ^ 2 ∧
      Var[id; laplace l] = 2 * l ^ 2 := by
  have : IsProbabilityMeasure (laplace l) := isProbabilityMeasure_laplace hl
  have hpdf_nn := laplacePDFReal_nonneg hl
  have hint_pow : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) (laplace l) := by
    intro k
    rw [laplace, integrable_withDensity_iff (measurable_laplacePDF l)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have htoReal : (fun x : ℝ => x ^ k * (laplacePDF l x).toReal) =
        fun x : ℝ => x ^ k * laplacePDFReal l x := by
      ext x
      rw [laplacePDF, ENNReal.toReal_ofReal (hpdf_nn x)]
    rw [htoReal]
    have hpos := (integrable_and_moment_laplace_pos hl k).1
    have hpos_abs : IntegrableOn (fun x : ℝ => |x| ^ k * laplacePDFReal l x) (Ioi 0) volume := by
      refine hpos.congr_fun (fun x hx => ?_) measurableSet_Ioi
      rw [mem_Ioi] at hx
      rw [abs_of_pos hx]
    have hneg_abs : IntegrableOn (fun x : ℝ => |x| ^ k * laplacePDFReal l x) (Iio 0) volume :=
      integrableOn_Iio_of_even (fun x => by simp) hpos_abs
    have hIic_abs : IntegrableOn (fun x : ℝ => |x| ^ k * laplacePDFReal l x) (Iic 0) volume :=
      (integrableOn_Iic_iff_integrableOn_Iio).mpr hneg_abs
    have hall_abs : Integrable (fun x : ℝ => |x| ^ k * laplacePDFReal l x) volume := by
      rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
      exact ⟨hIic_abs, hpos_abs⟩
    refine hall_abs.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (hpdf_nn x)]
  have hint1 : Integrable (id : ℝ → ℝ) (laplace l) :=
    (hint_pow 1).congr (ae_of_all _ fun x => pow_one x)
  have hint2 : Integrable (fun x : ℝ => x ^ 2) (laplace l) := hint_pow 2
  have hmem2 : MemLp (id : ℝ → ℝ) 2 (laplace l) :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr hint2
  have hmean : ∫ x, x ∂(laplace l) = 0 := by
    have hsym : ∫ x, x ∂(laplace l) = -∫ x, x ∂(laplace l) := by
      calc
        ∫ x, x ∂(laplace l) = ∫ x, x ∂((laplace l).map (fun y => -y)) := by
          rw [laplace_map_neg]
        _ = ∫ y, (-y) ∂(laplace l) := integral_map measurable_neg.aemeasurable aestronglyMeasurable_id
        _ = -∫ y, y ∂(laplace l) := integral_neg _
    linarith
  have hsq : ∫ x, x ^ 2 ∂(laplace l) = 2 * l ^ 2 := by
    rw [laplace, integral_withDensity_eq_integral_toReal_smul (measurable_laplacePDF l)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have htoReal : (fun x : ℝ => (laplacePDF l x).toReal • x ^ 2) =
        fun x : ℝ => x ^ 2 * laplacePDFReal l x := by
      ext x
      rw [laplacePDF, ENNReal.toReal_ofReal (hpdf_nn x), smul_eq_mul, mul_comm]
    rw [htoReal]
    have hint_real : Integrable (fun x : ℝ => x ^ 2 * laplacePDFReal l x) volume := by
      have h := (integrable_withDensity_iff (measurable_laplacePDF l)
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp hint2
      refine h.congr (ae_of_all _ fun x => ?_)
      dsimp only
      rw [laplacePDF, ENNReal.toReal_ofReal (hpdf_nn x)]
    rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint_real.integrableOn hint_real.integrableOn,
      integral_Iic_eq_integral_Iio]
    have hneg_eq_pos :
        ∫ x in Iio (0 : ℝ), x ^ 2 * laplacePDFReal l x =
          ∫ x in Ioi (0 : ℝ), x ^ 2 * laplacePDFReal l x := by
      have hmp : MeasurePreserving (fun x : ℝ => -x) volume volume :=
        Measure.measurePreserving_neg volume
      have hpre : (fun x : ℝ => -x) ⁻¹' Ioi (0 : ℝ) = Iio 0 := by ext x; simp
      rw [← hpre, ← hmp.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding]
      simp
    rw [hneg_eq_pos, (integrable_and_moment_laplace_pos hl 2).2]
    norm_num
    ring
  have hvar : Var[id; laplace l] = 2 * l ^ 2 := by
    rw [variance_eq_sub hmem2]
    change (∫ x, x ^ 2 ∂laplace l) - (∫ x, x ∂laplace l) ^ 2 = _
    rw [hsq, hmean]
    ring
  exact ⟨hint1, hmean, hmem2, hsq, hvar⟩

/-- PSE Result (3.10 double exponential moments).
`HasLaw` companion for `laplace l`: if `HasLaw X (laplace l) P` (`0 < l`), then
`𝔼[X] = 0` and `Var[X] = 2 * l ^ 2`. -/
theorem result_3_10_double_exponential_moments_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {l : ℝ} (hl : 0 < l)
    (hX : HasLaw X (laplace l) P) :
    P[X] = 0 ∧ Var[X; P] = 2 * l ^ 2 := by
  obtain ⟨_, hmean, _, _, hvar⟩ := result_3_10_double_exponential_moments hl
  exact ⟨hX.integral_eq.trans hmean, hX.variance_eq.trans hvar⟩

/-! ### Section 3.12: Normal Distribution -/

/-- PSE Result (3.12 normal moments).
If `X` has the normal law `gaussianReal μ v` (`v ≠ 0`), then `𝔼[X] = μ` and `Var[X] = v`. -/
theorem result_3_12_normal_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {μ : ℝ} {v : ℝ≥0} (_hv : v ≠ 0)
    (hX : HasLaw X (gaussianReal μ v) P) :
    P[X] = μ ∧ Var[X; P] = (v : ℝ) :=
  ⟨hX.integral_eq.trans integral_id_gaussianReal,
   hX.variance_eq.trans variance_id_gaussianReal⟩

/-- PSE Result (3.12 normal moments).
Unrestricted version valid for all `v : ℝ≥0` (including the degenerate `v = 0` case). -/
theorem result_3_12_normal_moments_general {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {μ : ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal μ v) P) :
    P[X] = μ ∧ Var[X; P] = (v : ℝ) :=
  ⟨hX.integral_eq.trans integral_id_gaussianReal,
   hX.variance_eq.trans variance_id_gaussianReal⟩

/-! ### Section 3.13: Cauchy Distribution -/

/-- PSE Result (3.13 Cauchy integer moments).
The standard Cauchy distribution `cauchyMeasure 0 1` has no finite positive integer moments:
for every `k ≥ 1`, `x ↦ x ^ k` is not integrable with respect to `cauchyMeasure 0 1`. -/
theorem result_3_13_cauchy_integer_moments :
    ∀ k : ℕ, 1 ≤ k → ¬ Integrable (fun x : ℝ => x ^ k) (cauchyMeasure 0 1) := by
  intro k hk hint
  have hscale : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  rw [cauchyMeasure_of_scale_ne_zero 0 hscale,
    integrable_withDensity_iff (measurable_cauchyPDF 0 1)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hint
  have hint_Ioi : IntegrableOn (fun x : ℝ => x ^ k * cauchyPDFReal 0 1 x) (Ioi 1) volume := by
    refine hint.integrableOn.congr_fun (fun x _ => ?_) measurableSet_Ioi
    dsimp only
    rw [cauchyPDF_def, ENNReal.toReal_ofReal (cauchyPDF_pos 0 hscale x).le]
  have hinv_const : IntegrableOn (fun x : ℝ => (2 * Real.pi)⁻¹ * x⁻¹) (Ioi 1) volume := by
    refine hint_Ioi.mono' (measurable_inv.const_mul _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [mem_Ioi] at hx
    have hx0 : 0 < x := lt_trans zero_lt_one hx
    have hx_ge1 : 1 ≤ x := hx.le
    have hpow : x ≤ x ^ k := by
      simpa using pow_le_pow_right₀ hx_ge1 hk
    have hden_le : x ^ 2 + 1 ≤ 2 * x ^ 2 := by nlinarith
    have hden_pos : 0 < x ^ 2 + 1 := by positivity
    have hpdf_ge : (2 * Real.pi * x ^ 2)⁻¹ ≤ cauchyPDFReal 0 1 x := by
      rw [cauchyPDFReal_def]
      simp only [sub_zero, NNReal.coe_one, one_pow, mul_one]
      have h1 : (2 * x ^ 2)⁻¹ ≤ (x ^ 2 + 1)⁻¹ :=
        inv_anti₀ hden_pos hden_le
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr Real.pi_pos.le)
      simpa [mul_inv_rev, mul_comm, mul_left_comm, mul_assoc] using h2
    have hnn_lhs : 0 ≤ (2 * Real.pi)⁻¹ * x⁻¹ := by positivity
    rw [Real.norm_of_nonneg hnn_lhs]
    calc
      (2 * Real.pi)⁻¹ * x⁻¹ = x * (2 * Real.pi * x ^ 2)⁻¹ := by
        field_simp [hx0.ne', Real.pi_pos.ne']
      _ ≤ x ^ k * cauchyPDFReal 0 1 x :=
        mul_le_mul hpow hpdf_ge (by positivity) (by positivity)
  have hinv : IntegrableOn (fun x : ℝ => x⁻¹) (Ioi 1) volume := by
    have hmul : IntegrableOn (fun x : ℝ => 2 * Real.pi * ((2 * Real.pi)⁻¹ * x⁻¹)) (Ioi 1) volume :=
      hinv_const.const_mul (2 * Real.pi)
    refine hmul.congr_fun (fun x _ => ?_) measurableSet_Ioi
    dsimp only
    field_simp [Real.pi_pos.ne']
  exact not_integrableOn_Ioi_inv hinv

end Hansen_PSE.Ch03
