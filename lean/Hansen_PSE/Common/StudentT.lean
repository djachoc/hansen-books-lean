import Mathlib.Probability.Distributions.Gamma
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Measure.Prod
import StatLean.HypothesisTesting.ForMathlib.QuantileFunction

/-!
Shared Piece: Chi-Square (Real DoF) and Student t Distributions.

Defines `chiSqReal`, `chiSquared`, `studentTPDFReal`, `studentTPDF`, and `studentT` for positive
real degrees of freedom `r > 0`, and proves PSE Theorem 5.20 (`hasLaw_studentT_of_stdNormal_chiSq`:
`Z / √(Q / r) ~ studentT r` when `Z ~ N(0, 1)` and `Q ~ χ²_r` are independent), along with
probability-measure, integrability, symmetry, CDF continuity, strict monotonicity, and symmetric
quantile properties. Reused by Chapters 3, 5, 6, 13, 14, and 16.
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Topology

namespace Hansen_PSE.Common

/-- PSE Theorem 5.20.
Chi-square distribution `χ²_r` with real degrees of freedom `r`, defined as `Gamma(r / 2, 1 / 2)`. -/
def chiSqReal (r : ℝ) : Measure ℝ :=
  ProbabilityTheory.gammaMeasure (r / 2) (1 / 2)

/-- PSE Theorem 6.12.
Chi-square distribution `χ²_k` with natural degrees of freedom `k : ℕ`, equal to `chiSqReal k`
(and definitionally equal to `StatLean.MultipleTesting.chiSquared k`). -/
def chiSquared (k : ℕ) : Measure ℝ :=
  chiSqReal (k : ℝ)

/-- PSE Theorem 5.20.
`chiSqReal r` is a probability measure whenever `0 < r`. -/
theorem isProbabilityMeasure_chiSqReal {r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure (chiSqReal r) :=
  isProbabilityMeasure_gammaMeasure (by linarith) (by norm_num)

/-- PSE Theorem 6.12.
`chiSquared k` is a probability measure for `k ≥ 1` (`[NeZero k]`). -/
instance isProbabilityMeasure_chiSquared (k : ℕ) [NeZero k] :
    IsProbabilityMeasure (chiSquared k) := by
  have hk : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  exact isProbabilityMeasure_chiSqReal hk

/-- PSE Theorem 5.20.
The chi-square distribution `chiSqReal r` (`0 < r`) puts zero mass on `(-∞, 0]`. -/
theorem chiSqReal_Iic_zero {r : ℝ} (_hr : 0 < r) :
    chiSqReal r (Iic 0) = 0 := by
  rw [chiSqReal, gammaMeasure, withDensity_apply _ measurableSet_Iic,
    setLIntegral_congr (Iio_ae_eq_Iic (a := (0 : ℝ))).symm]
  exact lintegral_gammaPDF_of_nonpos le_rfl

/-- PSE Theorem 5.20.
Real-valued probability density function of the Student `t` distribution with `r` degrees of
freedom: `Γ((r + 1) / 2) / (√(r π) Γ(r / 2)) * (1 + x² / r)^{-(r + 1) / 2}`. -/
def studentTPDFReal (r x : ℝ) : ℝ :=
  Real.Gamma ((r + 1) / 2) / (Real.sqrt (r * Real.pi) * Real.Gamma (r / 2)) *
    (1 + x ^ 2 / r) ^ (-(r + 1) / 2)

/-- PSE Theorem 5.20.
`ℝ≥0∞`-valued density of the Student `t` distribution with `r` degrees of freedom. -/
def studentTPDF (r x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (studentTPDFReal r x)

/-- PSE Theorem 5.20.
The Student `t` probability measure on `ℝ` with `r` degrees of freedom. -/
def studentT (r : ℝ) : Measure ℝ :=
  volume.withDensity (studentTPDF r)

/-- PSE Theorem 5.20.
For `0 < r`, `studentTPDFReal r x` is strictly positive everywhere on `ℝ`. -/
theorem studentTPDFReal_pos {r : ℝ} (hr : 0 < r) (x : ℝ) :
    0 < studentTPDFReal r x := by
  unfold studentTPDFReal
  have h1 : 0 < (r + 1) / 2 := by linarith
  have h2 : 0 < r / 2 := by linarith
  have hbase : 0 < 1 + x ^ 2 / r := by positivity
  positivity

/-- PSE Theorem 5.20.
For `0 < r`, `studentTPDFReal r x` is nonnegative everywhere on `ℝ`. -/
theorem studentTPDFReal_nonneg {r : ℝ} (hr : 0 < r) (x : ℝ) :
    0 ≤ studentTPDFReal r x :=
  (studentTPDFReal_pos hr x).le

/-- PSE Theorem 5.20.
Symmetry (evenness) of the Student `t` density: `studentTPDFReal r (-x) = studentTPDFReal r x`. -/
@[simp]
theorem studentTPDFReal_neg (r x : ℝ) :
    studentTPDFReal r (-x) = studentTPDFReal r x := by
  simp [studentTPDFReal]

/-- PSE Theorem 5.20.
Continuity of `studentTPDFReal r` for `0 < r`. -/
@[fun_prop]
theorem continuous_studentTPDFReal {r : ℝ} (hr : 0 < r) :
    Continuous (studentTPDFReal r) := by
  unfold studentTPDFReal
  refine continuous_const.mul ?_
  refine Continuous.rpow_const ?_ (fun x => Or.inl ?_)
  · fun_prop
  · have : 0 < 1 + x ^ 2 / r := by positivity
    exact this.ne'

/-- PSE Theorem 5.20.
Measurability of `studentTPDFReal r`. -/
@[fun_prop]
theorem measurable_studentTPDFReal (r : ℝ) :
    Measurable (studentTPDFReal r) := by
  unfold studentTPDFReal
  exact measurable_const.mul
    (((measurable_const.add ((measurable_id.pow_const 2).div_const r))).pow_const _)

/-- PSE Theorem 5.20.
Measurability of `studentTPDF r`. -/
@[fun_prop]
theorem measurable_studentTPDF (r : ℝ) :
    Measurable (studentTPDF r) :=
  (measurable_studentTPDFReal r).ennreal_ofReal

private lemma studentT_inner_integral {r : ℝ} (hr : 0 < r) (x : ℝ) :
    (∫⁻ q in Ioi (0 : ℝ),
      ENNReal.ofReal
        (gammaPDFReal (r / 2) (1 / 2) q *
          (Real.sqrt (q / r) * gaussianPDFReal 0 1 (Real.sqrt (q / r) * x)))) =
      studentTPDF r x := by
  have ha : 0 < (r + 1) / 2 := by linarith
  have hb : 0 < (1 + x ^ 2 / r) / 2 := by positivity
  set C : ℝ :=
    (1 / 2 : ℝ) ^ (r / 2) /
      (Real.Gamma (r / 2) * Real.sqrt r * Real.sqrt (2 * Real.pi)) with hC
  have hpt : ∀ q : ℝ, 0 < q →
      gammaPDFReal (r / 2) (1 / 2) q *
        (Real.sqrt (q / r) * gaussianPDFReal 0 1 (Real.sqrt (q / r) * x)) =
      C * (q ^ ((r + 1) / 2 - 1) * Real.exp (-(((1 + x ^ 2 / r) / 2) * q))) := by
    intro q hq
    rw [gammaPDFReal, ite_eq_left hq.le, gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    have hsqrt_qr : Real.sqrt (q / r) = q ^ ((1 : ℝ) / 2) / Real.sqrt r := by
      rw [Real.sqrt_div hq.le, Real.sqrt_eq_rpow]
    have hsq : (Real.sqrt (q / r) * x) ^ 2 = (q / r) * x ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hpow : q ^ (r / 2 - 1) * q ^ ((1 : ℝ) / 2) = q ^ ((r + 1) / 2 - 1) := by
      rw [← Real.rpow_add hq]
      congr 1
      ring
    have hexp :
        Real.exp (-(1 / 2 * q)) * Real.exp (-(q / r * x ^ 2) / 2) =
          Real.exp (-(((1 + x ^ 2 / r) / 2) * q)) := by
      rw [← Real.exp_add]
      congr 1
      field_simp [hr.ne']
      ring
    rw [hsq, hsqrt_qr, hC]
    calc
      (1 / 2) ^ (r / 2) / Real.Gamma (r / 2) * q ^ (r / 2 - 1) * Real.exp (-(1 / 2 * q)) *
          (q ^ ((1 : ℝ) / 2) / Real.sqrt r *
            ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(q / r * x ^ 2) / 2)))
        = (1 / 2) ^ (r / 2) / (Real.Gamma (r / 2) * Real.sqrt r * Real.sqrt (2 * Real.pi)) *
            ((q ^ (r / 2 - 1) * q ^ ((1 : ℝ) / 2)) *
              (Real.exp (-(1 / 2 * q)) * Real.exp (-(q / r * x ^ 2) / 2))) := by
          field_simp [(Real.Gamma_pos_of_pos (by linarith : 0 < r / 2)).ne',
            (Real.sqrt_pos.mpr hr).ne', (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne']
      _ = C * (q ^ ((r + 1) / 2 - 1) * Real.exp (-(((1 + x ^ 2 / r) / 2) * q))) := by
          rw [← hC, hpow, hexp]
  have hcongr :
      (∫⁻ q in Ioi (0 : ℝ),
        ENNReal.ofReal
          (gammaPDFReal (r / 2) (1 / 2) q *
            (Real.sqrt (q / r) * gaussianPDFReal 0 1 (Real.sqrt (q / r) * x)))) =
      ∫⁻ q in Ioi (0 : ℝ),
        ENNReal.ofReal (C * (q ^ ((r + 1) / 2 - 1) * Real.exp (-(((1 + x ^ 2 / r) / 2) * q)))) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun q hq => ?_
    rw [hpt q hq]
  rw [hcongr]
  have hint : IntegrableOn
      (fun q : ℝ => C * (q ^ ((r + 1) / 2 - 1) * Real.exp (-(((1 + x ^ 2 / r) / 2) * q))))
      (Ioi 0) volume := by
    have hbase := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (r + 1) / 2 - 1)
      (b := (1 + x ^ 2 / r) / 2) (by linarith) (by norm_num) hb
    refine IntegrableOn.congr_fun (hbase.const_mul C) (fun q _ => ?_) measurableSet_Ioi
    change C * (q ^ ((r + 1) / 2 - 1) * Real.exp (-((1 + x ^ 2 / r) / 2) * q ^ (1 : ℝ))) = _
    rw [Real.rpow_one, neg_mul]
  have hnn : ∀ᵐ q ∂volume.restrict (Ioi (0 : ℝ)),
      0 ≤ C * (q ^ ((r + 1) / 2 - 1) * Real.exp (-(((1 + x ^ 2 / r) / 2) * q))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
    rw [mem_Ioi] at hq
    have h2 : 0 < r / 2 := by linarith
    have hC_pos : 0 < C := by rw [hC]; positivity
    positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_const_mul,
    integral_rpow_mul_exp_neg_mul_Ioi ha hb, studentTPDF]
  congr 1
  have hbase_pos : 0 < 1 + x ^ 2 / r := by positivity
  have hrpow_div :
      (1 / ((1 + x ^ 2 / r) / 2)) ^ ((r + 1) / 2) =
        (2 : ℝ) ^ ((r + 1) / 2) * (1 + x ^ 2 / r) ^ (-(r + 1) / 2) := by
    have hrew : 1 / ((1 + x ^ 2 / r) / 2) = 2 * (1 + x ^ 2 / r)⁻¹ := by
      field_simp [hbase_pos.ne']
    rw [hrew, Real.mul_rpow zero_le_two (inv_nonneg.mpr hbase_pos.le),
      Real.inv_rpow hbase_pos.le, ← Real.rpow_neg hbase_pos.le, neg_div]
  have htwo_pow : (1 / 2 : ℝ) ^ (r / 2) * (2 : ℝ) ^ ((r + 1) / 2) = Real.sqrt 2 := by
    have h12 : (1 / 2 : ℝ) ^ (r / 2) = (2 : ℝ) ^ (-(r / 2)) := by
      rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]
    rw [h12, ← Real.rpow_add two_pos,
      show -(r / 2) + (r + 1) / 2 = (1 : ℝ) / 2 from by ring, ← Real.sqrt_eq_rpow]
  have hsqrt_rpi : Real.sqrt r * Real.sqrt Real.pi = Real.sqrt (r * Real.pi) :=
    (Real.sqrt_mul hr.le Real.pi).symm
  rw [hrpow_div, hC, studentTPDFReal]
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  calc
    (1 / 2 : ℝ) ^ (r / 2) / (Real.Gamma (r / 2) * Real.sqrt r * Real.sqrt (2 * Real.pi)) *
        ((2 : ℝ) ^ ((r + 1) / 2) * (1 + x ^ 2 / r) ^ (-(r + 1) / 2) * Real.Gamma ((r + 1) / 2))
      = ((1 / 2 : ℝ) ^ (r / 2) * (2 : ℝ) ^ ((r + 1) / 2)) * Real.Gamma ((r + 1) / 2) /
          (Real.Gamma (r / 2) * Real.sqrt r * (Real.sqrt 2 * Real.sqrt Real.pi)) *
          (1 + x ^ 2 / r) ^ (-(r + 1) / 2) := by
        rw [Real.sqrt_mul zero_le_two Real.pi]
        ring
    _ = Real.Gamma ((r + 1) / 2) / (Real.sqrt (r * Real.pi) * Real.Gamma (r / 2)) *
          (1 + x ^ 2 / r) ^ (-(r + 1) / 2) := by
        rw [htwo_pow]
        have hden :
            Real.Gamma (r / 2) * Real.sqrt r * (Real.sqrt 2 * Real.sqrt Real.pi) =
              Real.sqrt 2 * (Real.sqrt (r * Real.pi) * Real.Gamma (r / 2)) := by
          rw [← hsqrt_rpi]
          ring
        rw [hden, mul_div_mul_left _ _ hs2]

/-- PSE Theorem 5.20.
Student `t` ratio representation: if `0 < r`, `Z` and `Q` are independent under `P`,
`Z ~ N(0, 1)` (`gaussianReal 0 1`), and `Q ~ χ²_r` (`chiSqReal r`), then
`Z / √(Q / r) ~ studentT r`. -/
theorem hasLaw_studentT_of_stdNormal_chiSq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z Q : Ω → ℝ} {r : ℝ} (hr : 0 < r)
    (hZQ : IndepFun Z Q P)
    (hZ : HasLaw Z (gaussianReal 0 1) P)
    (hQ : HasLaw Q (chiSqReal r) P) :
    HasLaw (fun ω => Z ω / Real.sqrt (Q ω / r)) (studentT r) P := by
  have : IsProbabilityMeasure (chiSqReal r) := isProbabilityMeasure_chiSqReal hr
  have : IsProbabilityMeasure (P.map Z) := by rw [hZ.map_eq]; infer_instance
  have : IsProbabilityMeasure P := P.isProbabilityMeasure_of_map hZ.aemeasurable
  let g : ℝ × ℝ → ℝ := fun p => p.2 / Real.sqrt (p.1 / r)
  have hg : Measurable g :=
    measurable_snd.div ((measurable_fst.div_const r).sqrt)
  have hcomp_aem : AEMeasurable (fun ω => Z ω / Real.sqrt (Q ω / r)) P :=
    hg.comp_aemeasurable (hQ.aemeasurable.prodMk hZ.aemeasurable)
  refine ⟨hcomp_aem, ?_⟩
  have hprod : P.map (fun ω => (Q ω, Z ω)) = (chiSqReal r).prod (gaussianReal 0 1) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hQ.aemeasurable hZ.aemeasurable).mp hZQ.symm,
      hQ.map_eq, hZ.map_eq]
  have hmap :
      P.map (fun ω => Z ω / Real.sqrt (Q ω / r)) =
        ((chiSqReal r).prod (gaussianReal 0 1)).map g := by
    change P.map (g ∘ fun ω => (Q ω, Z ω)) = _
    rw [← AEMeasurable.map_map_of_aemeasurable hg.aemeasurable
      (hQ.aemeasurable.prodMk hZ.aemeasurable), hprod]
  rw [hmap]
  ext B hB
  rw [Measure.map_apply hg hB, Measure.prod_apply (hg hB), studentT, withDensity_apply _ hB]
  have h_meas_slice : Measurable (fun q : ℝ => (gaussianReal 0 1) (Prod.mk q ⁻¹' (g ⁻¹' B))) :=
    measurable_measure_prodMk_left (hg hB)
  have h_meas_gpdf : Measurable (gammaPDF (r / 2) (1 / 2)) :=
    (measurable_gammaPDFReal (r / 2) (1 / 2)).ennreal_ofReal
  rw [chiSqReal, gammaMeasure,
    lintegral_withDensity_eq_lintegral_mul volume h_meas_gpdf h_meas_slice]
  simp only [Pi.mul_apply]
  rw [← lintegral_add_compl _ (measurableSet_Ici (a := (0 : ℝ))), compl_Ici]
  have hneg_zero :
      (∫⁻ q in Iio (0 : ℝ),
        gammaPDF (r / 2) (1 / 2) q * (gaussianReal 0 1) (Prod.mk q ⁻¹' (g ⁻¹' B))) = 0 := by
    rw [setLIntegral_congr_fun measurableSet_Iio (g := fun _ => 0)]
    · simp
    · intro q hq
      dsimp only
      rw [gammaPDF_of_neg hq, zero_mul]
  rw [hneg_zero, add_zero, setLIntegral_congr (Ioi_ae_eq_Ici (a := (0 : ℝ))).symm]
  have hslice : ∀ q : ℝ, 0 < q →
      gammaPDF (r / 2) (1 / 2) q * (gaussianReal 0 1) (Prod.mk q ⁻¹' (g ⁻¹' B)) =
        ∫⁻ x in B, ENNReal.ofReal
          (gammaPDFReal (r / 2) (1 / 2) q *
            (Real.sqrt (q / r) * gaussianPDFReal 0 1 (Real.sqrt (q / r) * x))) := by
    intro q hq
    set s : ℝ := Real.sqrt (q / r)
    have hs : 0 < s := Real.sqrt_pos.mpr (div_pos hq hr)
    have hs_inv : s⁻¹ ≠ 0 := inv_ne_zero hs.ne'
    have hpre : Prod.mk q ⁻¹' (g ⁻¹' B) = (fun z : ℝ => s⁻¹ * z) ⁻¹' B := by
      ext z
      simp [g, s, div_eq_inv_mul]
    have hvar_ne : (NNReal.mk (s⁻¹ ^ 2) (sq_nonneg _) * (1 : ℝ≥0)) ≠ 0 := by
      rw [mul_one, ne_eq, ← NNReal.coe_inj]
      simp [hs.ne']
    rw [hpre, ← Measure.map_apply (measurable_const_mul s⁻¹) hB,
      gaussianReal_map_const_mul s⁻¹, mul_zero,
      gaussianReal_apply 0 hvar_ne B, ← lintegral_const_mul _ (measurable_gaussianPDF _ _)]
    refine setLIntegral_congr_fun hB fun x _ => ?_
    rw [gammaPDF, gaussianPDF, mul_one,
      ← ENNReal.ofReal_mul (gammaPDFReal_nonneg (by linarith) (by norm_num) q)]
    congr 2
    have hinv := gaussianPDFReal_inv_mul (μ := 0) (v := 1) hs_inv x
    simp only [inv_inv, mul_zero, abs_inv, abs_of_pos hs, mul_one] at hinv
    rw [hinv, mul_inv_cancel_left₀ hs.ne']
  have hcongr :
      (∫⁻ q in Ioi (0 : ℝ),
        gammaPDF (r / 2) (1 / 2) q * (gaussianReal 0 1) (Prod.mk q ⁻¹' (g ⁻¹' B))) =
      ∫⁻ q in Ioi (0 : ℝ), ∫⁻ x in B,
        ENNReal.ofReal
          (gammaPDFReal (r / 2) (1 / 2) q *
            (Real.sqrt (q / r) * gaussianPDFReal 0 1 (Real.sqrt (q / r) * x))) :=
    setLIntegral_congr_fun measurableSet_Ioi fun q hq => hslice q hq
  rw [hcongr, lintegral_lintegral_swap]
  · refine setLIntegral_congr_fun hB fun x _ => studentT_inner_integral hr x
  · refine Measurable.aemeasurable (Measurable.ennreal_ofReal ?_)
    have hm1 : Measurable fun p : ℝ × ℝ => gammaPDFReal (r / 2) (1 / 2) p.1 :=
      (measurable_gammaPDFReal (r / 2) (1 / 2)).comp measurable_fst
    have hm2 : Measurable fun p : ℝ × ℝ => Real.sqrt (p.1 / r) :=
      (measurable_fst.div_const r).sqrt
    have hm3 : Measurable fun p : ℝ × ℝ => gaussianPDFReal 0 1 (Real.sqrt (p.1 / r) * p.2) :=
      (measurable_gaussianPDFReal 0 1).comp (hm2.mul measurable_snd)
    exact hm1.mul (hm2.mul hm3)

/-- PSE Theorem 5.20.
For `0 < r`, `studentT r` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_studentT {r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure (studentT r) := by
  have : IsProbabilityMeasure (chiSqReal r) := isProbabilityMeasure_chiSqReal hr
  let P := (gaussianReal 0 1).prod (chiSqReal r)
  have hind : IndepFun Prod.fst Prod.snd P := indepFun_prod measurable_id measurable_id
  have hZ : HasLaw Prod.fst (gaussianReal 0 1) P :=
    ⟨measurable_fst.aemeasurable, Measure.map_fst_prod.trans (by simp)⟩
  have hQ : HasLaw Prod.snd (chiSqReal r) P :=
    ⟨measurable_snd.aemeasurable, Measure.map_snd_prod.trans (by simp)⟩
  have hT := hasLaw_studentT_of_stdNormal_chiSq hr hind hZ hQ
  rw [← hT.map_eq]
  exact ⟨by rw [Measure.map_apply_of_aemeasurable hT.aemeasurable MeasurableSet.univ,
    preimage_univ, measure_univ]⟩

/-- PSE Theorem 5.20.
For `0 < r`, `∫⁻ x, studentTPDF r x = 1`. -/
@[simp]
theorem lintegral_studentTPDF_eq_one {r : ℝ} (hr : 0 < r) :
    ∫⁻ x, studentTPDF r x = 1 := by
  have := isProbabilityMeasure_studentT hr
  have h := measure_univ (μ := studentT r)
  simpa [studentT, withDensity_apply _ MeasurableSet.univ] using h

/-- PSE Theorem 5.20.
For `0 < r`, `studentTPDFReal r` is integrable on `ℝ`. -/
theorem integrable_studentTPDFReal {r : ℝ} (hr : 0 < r) :
    Integrable (studentTPDFReal r) volume := by
  refine ⟨(measurable_studentTPDFReal r).aestronglyMeasurable, ?_⟩
  have h := lintegral_studentTPDF_eq_one hr
  have hcongr : (∫⁻ x, ‖studentTPDFReal r x‖ₑ) = ∫⁻ x, studentTPDF r x := by
    refine lintegral_congr fun x => ?_
    rw [Real.enorm_eq_ofReal (studentTPDFReal_nonneg hr x), studentTPDF]
  rw [HasFiniteIntegral, hcongr, h]
  exact ENNReal.one_lt_top

/-- PSE Theorem 5.20.
For `0 < r`, `∫ x, studentTPDFReal r x = 1`. -/
@[simp]
theorem integral_studentTPDFReal_eq_one {r : ℝ} (hr : 0 < r) :
    ∫ x, studentTPDFReal r x = 1 := by
  have h := lintegral_studentTPDF_eq_one hr
  simp only [studentTPDF] at h
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_studentTPDFReal hr)
    (ae_of_all _ (studentTPDFReal_nonneg hr)), ← ENNReal.ofReal_one] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (studentTPDFReal_nonneg hr)) zero_le_one).mp h

/-- PSE Theorem 5.20.
Symmetry of `studentT r`: `(studentT r).map (fun x => -x) = studentT r`. -/
theorem studentT_map_neg (r : ℝ) :
    (studentT r).map (fun x => -x) = studentT r := by
  ext B hB
  rw [Measure.map_apply measurable_neg hB, studentT,
    withDensity_apply _ (measurable_neg hB), withDensity_apply _ hB,
    ← lintegral_indicator (measurable_neg hB), ← lintegral_indicator hB]
  have hmp : MeasurePreserving (fun x : ℝ => -x) volume volume :=
    Measure.measurePreserving_neg volume
  have hind_meas : Measurable (B.indicator (studentTPDF r)) :=
    (measurable_studentTPDF r).indicator hB
  have h1 := hmp.lintegral_comp hind_meas
  refine (lintegral_congr fun x => ?_).trans h1
  by_cases hx : -x ∈ B <;> simp [hx, studentTPDF, studentTPDFReal_neg]

/-- PSE Theorem 5.20.
Any atomless (`NullSingletonClass`) probability measure on `ℝ` has a continuous CDF. -/
theorem continuous_cdf_of_nullSingleton (ν : Measure ℝ) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] :
    Continuous (ProbabilityTheory.cdf ν) := by
  set f := ProbabilityTheory.cdf ν
  refine continuous_iff_continuousAt.2 fun x => ?_
  have hleft : Function.leftLim f x = f x := by
    have hsing : f.measure {x} = 0 := by
      rw [ProbabilityTheory.measure_cdf]
      exact measure_singleton x
    have hval := f.measure_singleton x
    rw [hsing] at hval
    have hle : Function.leftLim f x ≤ f x := f.mono.leftLim_le le_rfl
    have h0 : f x - Function.leftLim f x ≤ 0 := by
      by_contra h
      have hpos : 0 < f x - Function.leftLim f x := not_le.mp h
      exact (ENNReal.ofReal_pos.mpr hpos).ne' hval.symm
    linarith
  have hright : Function.rightLim f x = f x := (f.right_continuous x).rightLim_eq
  exact (f.mono.continuousAt_iff_leftLim_eq_rightLim).2 (hleft.trans hright.symm)

/-- PSE Theorem 5.20.
The chi-square distribution `chiSqReal r` is atomless (`NullSingletonClass`). -/
instance nullSingletonClass_chiSqReal (r : ℝ) :
    NullSingletonClass (chiSqReal r) :=
  ⟨fun x => withDensity_absolutelyContinuous volume _ (measure_singleton x)⟩

/-- PSE Theorem 6.12.
The chi-square distribution `chiSquared k` is atomless (`NullSingletonClass`). -/
instance nullSingletonClass_chiSquared (k : ℕ) :
    NullSingletonClass (chiSquared k) := by
  unfold chiSquared
  infer_instance

/-- PSE Theorem 5.20.
For `0 < r`, the CDF of `chiSqReal r` is continuous on `ℝ`. -/
theorem continuous_cdf_chiSqReal {r : ℝ} (hr : 0 < r) :
    Continuous (ProbabilityTheory.cdf (chiSqReal r)) := by
  have : IsProbabilityMeasure (chiSqReal r) := isProbabilityMeasure_chiSqReal hr
  exact continuous_cdf_of_nullSingleton (chiSqReal r)

/-- PSE Theorem 5.20.
For `0 < r`, the CDF of `chiSqReal r` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_cdf_chiSqReal {r : ℝ} (hr : 0 < r) :
    StrictMonoOn (ProbabilityTheory.cdf (chiSqReal r)) (Ici 0) := by
  have : IsProbabilityMeasure (chiSqReal r) := isProbabilityMeasure_chiSqReal hr
  intro a ha b _hab hlt
  rw [mem_Ici] at ha
  set m : ℝ := (a + b) / 2 with hm_def
  have ham : a < m := by rw [hm_def]; linarith
  have hmb : m < b := by rw [hm_def]; linarith
  have hm_pos : 0 < m := by linarith
  have hpos_Ioc : 0 < chiSqReal r (Ioc a b) := by
    have hsub : Icc m b ⊆ Ioc a b := fun x hx => ⟨lt_of_lt_of_le ham hx.1, hx.2⟩
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [chiSqReal, gammaMeasure, withDensity_apply _ measurableSet_Icc]
    have ha2 : 0 < r / 2 := by linarith
    have hb2 : 0 < (1 : ℝ) / 2 := by norm_num
    have hcont_on : ContinuousOn (gammaPDFReal (r / 2) (1 / 2)) (Icc m b) := by
      have hcongr : EqOn (fun x : ℝ => ((1 / 2 : ℝ) ^ (r / 2) / Real.Gamma (r / 2)) *
          x ^ (r / 2 - 1) * Real.exp (-(1 / 2 * x))) (gammaPDFReal (r / 2) (1 / 2)) (Icc m b) := by
        intro x hx
        have hx0 : 0 ≤ x := le_trans hm_pos.le hx.1
        simp [gammaPDFReal, hx0]
      refine ContinuousOn.congr ?_ hcongr.symm
      refine (continuousOn_const.mul ?_).mul ?_
      · refine ContinuousOn.rpow_const continuousOn_id fun x hx => Or.inl ?_
        linarith [hx.1]
      · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn
    obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hmb.le) hcont_on
    set δ : ℝ := gammaPDFReal (r / 2) (1 / 2) x₀
    have hx₀_pos : 0 < x₀ := lt_of_lt_of_le hm_pos hx₀.1
    have hδ_pos : 0 < δ := gammaPDFReal_pos ha2 hb2 hx₀_pos
    calc
      (0 : ℝ≥0∞) < ENNReal.ofReal δ * volume (Icc m b) := by
        rw [Real.volume_Icc]
        exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hδ_pos).ne'
          (ENNReal.ofReal_pos.mpr (by linarith)).ne'
      _ = ∫⁻ _x in Icc m b, ENNReal.ofReal δ := by simp
      _ ≤ ∫⁻ x in Icc m b, gammaPDF (r / 2) (1 / 2) x := by
        refine setLIntegral_mono (measurable_gammaPDFReal _ _).ennreal_ofReal fun x hx => ?_
        exact ENNReal.ofReal_le_ofReal (hmin hx)
  have hdisj : chiSqReal r (Iic b) = chiSqReal r (Iic a) + chiSqReal r (Ioc a b) := by
    rw [← measure_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc, Iic_union_Ioc_eq_Iic hlt.le]
  rw [ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_eq_real, measureReal_def, measureReal_def,
    hdisj, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  have hp : 0 < (chiSqReal r (Ioc a b)).toReal :=
    ENNReal.toReal_pos hpos_Ioc.ne' (measure_ne_top _ _)
  linarith

/-- PSE Theorem 5.20.
The Student `t` distribution `studentT r` is atomless (`NullSingletonClass`). -/
instance nullSingletonClass_studentT (r : ℝ) :
    NullSingletonClass (studentT r) :=
  ⟨fun x => withDensity_absolutelyContinuous volume _ (measure_singleton x)⟩

/-- PSE Theorem 5.20.
For `0 < r`, the CDF of `studentT r` is continuous everywhere on `ℝ`. -/
theorem continuous_cdf_studentT {r : ℝ} (hr : 0 < r) :
    Continuous (ProbabilityTheory.cdf (studentT r)) := by
  have : IsProbabilityMeasure (studentT r) := isProbabilityMeasure_studentT hr
  exact continuous_cdf_of_nullSingleton (studentT r)

/-- PSE Theorem 5.20.
For `0 < r`, the CDF of `studentT r` is strictly increasing everywhere on `ℝ`. -/
theorem strictMono_cdf_studentT {r : ℝ} (hr : 0 < r) :
    StrictMono (ProbabilityTheory.cdf (studentT r)) := by
  have : IsProbabilityMeasure (studentT r) := isProbabilityMeasure_studentT hr
  intro a b hlt
  have hpos_Ioc : 0 < studentT r (Ioc a b) := by
    have hsub : Icc a b ⊆ Ioc a b ∪ {a} := fun x hx => by
      rcases eq_or_lt_of_le hx.1 with rfl | hax
      · exact Or.inr rfl
      · exact Or.inl ⟨hax, hx.2⟩
    have heq_meas : studentT r (Ioc a b) = studentT r (Icc a b) := by
      refine le_antisymm (measure_mono Ioc_subset_Icc_self) ?_
      calc studentT r (Icc a b)
          ≤ studentT r (Ioc a b ∪ {a}) := measure_mono hsub
        _ ≤ studentT r (Ioc a b) + studentT r {a} := measure_union_le _ _
        _ = studentT r (Ioc a b) := by simp
    rw [heq_meas, studentT, withDensity_apply _ measurableSet_Icc]
    obtain ⟨x₀, _, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hlt.le)
      (continuous_studentTPDFReal hr).continuousOn
    set δ : ℝ := studentTPDFReal r x₀
    have hδ_pos : 0 < δ := studentTPDFReal_pos hr x₀
    calc
      (0 : ℝ≥0∞) < ENNReal.ofReal δ * volume (Icc a b) := by
        rw [Real.volume_Icc]
        exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hδ_pos).ne'
          (ENNReal.ofReal_pos.mpr (by linarith)).ne'
      _ = ∫⁻ _x in Icc a b, ENNReal.ofReal δ := by simp
      _ ≤ ∫⁻ x in Icc a b, studentTPDF r x := by
        refine setLIntegral_mono (measurable_studentTPDF r) fun x hx => ?_
        exact ENNReal.ofReal_le_ofReal (hmin hx)
  have hdisj : studentT r (Iic b) = studentT r (Iic a) + studentT r (Ioc a b) := by
    rw [← measure_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc, Iic_union_Ioc_eq_Iic hlt.le]
  rw [ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_eq_real, measureReal_def, measureReal_def,
    hdisj, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  have hp : 0 < (studentT r (Ioc a b)).toReal :=
    ENNReal.toReal_pos hpos_Ioc.ne' (measure_ne_top _ _)
  linarith

/-- PSE Theorem 5.20.
Symmetry of the Student `t` CDF: `cdf (studentT r) (-x) = 1 - cdf (studentT r) x` for `0 < r`. -/
theorem cdf_studentT_neg {r : ℝ} (hr : 0 < r) (x : ℝ) :
    ProbabilityTheory.cdf (studentT r) (-x) =
      1 - ProbabilityTheory.cdf (studentT r) x := by
  have : IsProbabilityMeasure (studentT r) := isProbabilityMeasure_studentT hr
  rw [ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_eq_real]
  have hsym := studentT_map_neg r
  have hpre : (fun y : ℝ => -y) ⁻¹' Iic (-x) = Ici x := by
    ext y; simp
  have hmap_Iic : studentT r (Iic (-x)) = studentT r (Ici x) := by
    conv_lhs => rw [← hsym]
    rw [Measure.map_apply measurable_neg measurableSet_Iic, hpre]
  have hIoi_eq : studentT r (Ici x) = studentT r (Ioi x) :=
    measure_congr Ioi_ae_eq_Ici.symm
  rw [measureReal_def, hmap_Iic, hIoi_eq, ← compl_Iic,
    prob_compl_eq_one_sub measurableSet_Iic,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one, measureReal_def]

/-- PSE Theorem 5.20.
Exact inversion of the Student `t` CDF at quantiles: for `0 < r` and `p ∈ (0, 1)`,
`cdf (studentT r) (quantile (cdf (studentT r)) p) = p`. -/
theorem cdf_quantile_studentT {r : ℝ} (hr : 0 < r) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ProbabilityTheory.cdf (studentT r)
        (StatLean.HypothesisTesting.quantile (⇑(ProbabilityTheory.cdf (studentT r))) p) = p := by
  have : IsProbabilityMeasure (studentT r) := isProbabilityMeasure_studentT hr
  set F : ℝ → ℝ := ⇑(ProbabilityTheory.cdf (studentT r))
  set q : ℝ := StatLean.HypothesisTesting.quantile F p
  have hmono : Monotone F := ProbabilityTheory.monotone_cdf (studentT r)
  have hrc : ∀ y : ℝ, ContinuousWithinAt F (Ici y) y :=
    fun y => (ProbabilityTheory.cdf (studentT r)).right_continuous y
  have hne : {y : ℝ | p ≤ F y}.Nonempty := by
    obtain ⟨M, hM⟩ := eventually_atTop.mp
      ((ProbabilityTheory.tendsto_cdf_atTop (studentT r)).eventually_const_lt hp1)
    exact ⟨M, (hM M le_rfl).le⟩
  have hbdd : BddBelow {y : ℝ | p ≤ F y} := by
    obtain ⟨M, hM⟩ := eventually_atBot.mp
      ((ProbabilityTheory.tendsto_cdf_atBot (studentT r)).eventually_lt_const hp0)
    refine ⟨M, fun y hy => ?_⟩
    by_contra hlt
    exact not_lt_of_ge hy (hM y (not_le.mp hlt).le)
  have hgalois : ∀ x : ℝ, q ≤ x ↔ p ≤ F x :=
    fun x => StatLean.HypothesisTesting.quantile_le_iff hmono hrc hne hbdd
  have hge : p ≤ F q := (hgalois q).mp le_rfl
  have hlt_left : ∀ y : ℝ, y < q → F y < p := by
    intro y hy
    by_contra h
    exact not_le_of_gt hy ((hgalois y).mpr (not_lt.mp h))
  have htend : Tendsto F (𝓝[<] q) (𝓝 (F q)) :=
    (continuous_cdf_studentT hr).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hle : F q ≤ p := by
    refine le_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (hlt_left y hy).le
  exact le_antisymm hle hge

/-- PSE Theorem 5.20.
Symmetry of Student `t` quantiles (`1 - p` form): for `0 < r` and `p ∈ (0, 1)`,
`quantile (cdf (studentT r)) (1 - p) = - quantile (cdf (studentT r)) p`. -/
theorem quantile_cdf_studentT_one_sub {r : ℝ} (hr : 0 < r) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) :
    StatLean.HypothesisTesting.quantile
        (⇑(ProbabilityTheory.cdf (studentT r))) (1 - p) =
      -StatLean.HypothesisTesting.quantile
        (⇑(ProbabilityTheory.cdf (studentT r))) p := by
  set F : ℝ → ℝ := ⇑(ProbabilityTheory.cdf (studentT r))
  have h1 : ProbabilityTheory.cdf (studentT r)
      (StatLean.HypothesisTesting.quantile F (1 - p)) = 1 - p :=
    cdf_quantile_studentT hr (by linarith) (by linarith)
  have h2 : ProbabilityTheory.cdf (studentT r)
      (-StatLean.HypothesisTesting.quantile F p) = 1 - p := by
    rw [cdf_studentT_neg hr, cdf_quantile_studentT hr hp0 hp1]
  exact (strictMono_cdf_studentT hr).injective (h1.trans h2.symm)

/-- PSE Theorem 5.20.
Symmetry of Student `t` quantiles (`p` form): for `0 < r` and `p ∈ (0, 1)`,
`quantile (cdf (studentT r)) p = - quantile (cdf (studentT r)) (1 - p)`. -/
theorem quantile_cdf_studentT_symm {r : ℝ} (hr : 0 < r) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) :
    StatLean.HypothesisTesting.quantile
        (⇑(ProbabilityTheory.cdf (studentT r))) p =
      -StatLean.HypothesisTesting.quantile
        (⇑(ProbabilityTheory.cdf (studentT r))) (1 - p) := by
  rw [quantile_cdf_studentT_one_sub hr hp0 hp1, neg_neg]

end Hansen_PSE.Common
