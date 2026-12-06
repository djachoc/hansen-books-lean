import Hansen_PSE.Ch03.GammaFNoncentralTailLaws
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

noncomputable section

open Set MeasureTheory ProbabilityTheory
open Hansen_PSE.Ch03

namespace Hansen_METRICS.Ch26

private theorem gumbel_density_le (x : ℝ) : gumbelPDFReal x ≤ Real.exp (-|x|) := by
  rw [gumbelPDFReal, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]
    linarith [Real.exp_pos (-x)]
  · let y := -x
    have hy : 0 ≤ y := by dsimp [y]; linarith
    have hpow : (1 + y / 2) ^ 2 ≤ (Real.exp (y / 2)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (y / 2)]) 2
    have heq : (Real.exp (y / 2)) ^ 2 = Real.exp y := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    have h : 2 * y ≤ Real.exp y := by nlinarith [sq_nonneg (y / 2 - 1)]
    rw [abs_of_neg (lt_of_not_ge hx)]
    change y + -Real.exp y ≤ -y
    linarith

private theorem integrable_abs_mul_exp_neg_abs :
    Integrable (fun x : ℝ => |x| * Real.exp (-|x|)) volume := by
  have hp : IntegrableOn (fun x : ℝ => |x| * Real.exp (-|x|)) (Ioi 0) := by
    have hi := integrableOn_rpow_mul_exp_neg_rpow
      (p := 1) (s := 1) (by norm_num) (by norm_num)
    refine hi.congr_fun (fun x hx => ?_) measurableSet_Ioi
    simp only [abs_of_pos (mem_Ioi.mp hx), Real.rpow_one]
  have hn : IntegrableOn (fun x : ℝ => |x| * Real.exp (-|x|)) (Iio 0) := by
    rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding]
    simpa only [Function.comp_def, neg_preimage, neg_Iio, neg_zero, abs_neg] using hp
  rw [← integrableOn_univ, ← @Iio_union_Ici _ _ (0 : ℝ), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  exact ⟨hn, hp⟩

/-- ECON Theorem 26.1. The standard Gumbel distribution has an integrable first moment. -/
theorem integrable_id_gumbel : Integrable (id : ℝ → ℝ) gumbel := by
  unfold gumbel
  rw [integrable_withDensity_iff_integrable_smul' measurable_gumbelPDF
    (.of_forall fun x => ENNReal.ofReal_lt_top)]
  refine integrable_abs_mul_exp_neg_abs.mono' (by fun_prop) (.of_forall fun x => ?_)
  rw [gumbelPDF, ENNReal.toReal_ofReal (gumbelPDFReal_nonneg x), id_eq, smul_eq_mul,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg (gumbelPDFReal_nonneg x)]
  exact (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left (gumbel_density_le x) (abs_nonneg x))

/-- ECON Theorem 26.1. A variable with a translated standard Gumbel distribution
is integrable and its mean is translated by the same amount. -/
theorem gumbelShift_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Measurable X) (c : ℝ)
    (hCDF : ∀ x, μ (X ⁻¹' Iic x) = ENNReal.ofReal (gumbelCDFReal (x - c))) :
    Integrable X μ ∧ (∫ ω, X ω ∂μ) = (∫ x : ℝ, x ∂gumbel) + c := by
  let : IsProbabilityMeasure gumbel := isProbabilityMeasure_gumbel
  have hm : Measurable (fun x : ℝ => x + c) := measurable_id.add_const c
  have hmap : μ.map X = gumbel.map (fun x : ℝ => x + c) := by
    apply Measure.ext_of_Iic
    intro x
    have hpre : (fun y : ℝ => y + c) ⁻¹' Iic x = Iic (x - c) := by
      ext y
      change y + c ≤ x ↔ y ≤ x - c
      exact le_sub_iff_add_le.symm
    rw [Measure.map_apply hX measurableSet_Iic, Measure.map_apply hm measurableSet_Iic,
      hpre, hCDF, ← ofReal_cdf, cdf_gumbel_eq]
  have hid : Integrable (fun x : ℝ => x) gumbel := integrable_id_gumbel
  have hi : Integrable (fun x : ℝ => x + c) gumbel := hid.add (integrable_const c)
  have hmapped : Integrable id (μ.map X) := by
    rw [hmap, integrable_map_measure measurable_id.aestronglyMeasurable hm.aemeasurable]
    exact hi
  refine ⟨(integrable_map_measure measurable_id.aestronglyMeasurable hX.aemeasurable).mp hmapped, ?_⟩
  calc
    _ = ∫ x : ℝ, id x ∂μ.map X :=
      (integral_map hX.aemeasurable measurable_id.aestronglyMeasurable).symm
    _ = ∫ x : ℝ, id x ∂gumbel.map (fun x : ℝ => x + c) := by rw [hmap]
    _ = ∫ x : ℝ, x + c ∂gumbel :=
      integral_map hm.aemeasurable measurable_id.aestronglyMeasurable
    _ = _ := by rw [integral_add hid (integrable_const c), integral_const,
      probReal_univ, one_smul]

end Hansen_METRICS.Ch26
