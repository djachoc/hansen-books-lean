import Hansen_PSE.Common.MultivariateGaussian
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Trace
import StatLean.AsymptoticStatistics.ForMathlib.PiWithDensity

/-!
Shared Piece: Univariate and Multivariate Gaussian Stein's Lemma.

Provides reusable Gaussian integration-by-parts (Stein's lemma) identities in `Hansen_PSE.Common`:
(1) `stein_gaussianReal_std_of_acl`: 1D standard-normal Stein identity + explicit `L¹` norm bound
  for locally absolutely continuous functions with `L¹` derivative.
(2) `trace_clm_eq_sum_apply`: Euclidean coordinate-sum formula for `LinearMap.trace`.
(3) `stein_stdGaussian_of_acl`, `stein_stdGaussian_lipschitz`, `stein_stdGaussian_contDiff`:
  `K`-dimensional standard-normal Stein identities on `EuclideanSpace ℝ (Fin K)`.
(4) `stein_multivariateGaussian`: general `multivariateGaussian θ V` (`V.PosDef`) Stein's lemma
  covering both globally Lipschitz maps and `C¹` maps with integrable norm and derivative.
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory Real Matrix
open scoped ENNReal NNReal Topology Nat RealInnerProductSpace MatrixOrder

namespace Hansen_PSE.Common

/-! ### Part A: 1D Standard Normal Stein Identity (Unified Locally-AC Core) -/

private lemma integral_Ioi_mul_stdNormalPDF {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun z : ℝ => z * gaussianPDFReal 0 1 z) (Ioi t) volume ∧
      ∫ z in Ioi t, z * gaussianPDFReal 0 1 z = gaussianPDFReal 0 1 t := by
  let F : ℝ → ℝ := fun z => -gaussianPDFReal 0 1 z
  let F' : ℝ → ℝ := fun z => z * gaussianPDFReal 0 1 z
  have hderiv : ∀ z ∈ Ici t, HasDerivAt F (F' z) z := by
    intro z _
    have hsq : HasDerivAt (fun y : ℝ => -y ^ 2 / 2) (-z) z := by
      have h1 := ((hasDerivAt_pow 2 z).neg).div_const 2
      exact h1.congr_deriv (by ring)
    have hpdf : HasDerivAt (gaussianPDFReal 0 1) (-z * gaussianPDFReal 0 1 z) z := by
      have h2 := hsq.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹
      have heq : (fun y : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2)) =
          gaussianPDFReal 0 1 := by
        ext y; simp [gaussianPDFReal_def]
      rw [heq] at h2
      exact h2.congr_deriv (by simp [gaussianPDFReal_def]; ring)
    exact hpdf.neg.congr_deriv (by dsimp only [F']; ring)
  have hnn : ∀ z ∈ Ioi t, 0 ≤ F' z := by
    intro z hz
    rw [mem_Ioi] at hz
    have hz0 : 0 ≤ z := le_trans ht hz.le
    exact mul_nonneg hz0 (gaussianPDFReal_nonneg 0 1 z)
  have htend : Tendsto F atTop (𝓝 0) := by
    have hsq : Tendsto (fun z : ℝ => z ^ 2) atTop atTop := by simp
    have hneg : Tendsto (fun z : ℝ => -z ^ 2 / 2) atTop atBot := by
      have h1 : Tendsto (fun z : ℝ => -(1 / 2 : ℝ) * z ^ 2) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by norm_num) hsq
      refine h1.congr fun z => by ring
    have hexp : Tendsto (fun z : ℝ => Real.exp (-z ^ 2 / 2)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hneg
    have hmul := (hexp.const_mul (Real.sqrt (2 * Real.pi))⁻¹).neg
    refine (hmul.congr fun z => ?_).trans (by simp)
    simp [F, gaussianPDFReal_def]
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hnn htend, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn htend]
  simp [F]

private lemma stein_Ioi_stdNormal {g : ℝ → ℝ} (hg0 : g 0 = 0)
    (hgAC : ∀ z : ℝ, 0 ≤ z → AbsolutelyContinuousOnInterval g 0 z)
    (hg'_int : IntegrableOn (fun t : ℝ => deriv g t * gaussianPDFReal 0 1 t) (Ioi 0) volume) :
    IntegrableOn (fun z : ℝ => z * g z * gaussianPDFReal 0 1 z) (Ioi 0) volume ∧
      (∫⁻ z in Ioi 0, ‖z * g z * gaussianPDFReal 0 1 z‖ₑ) ≤
        (∫⁻ t in Ioi 0, ‖deriv g t * gaussianPDFReal 0 1 t‖ₑ) ∧
      (∫ z in Ioi 0, z * g z * gaussianPDFReal 0 1 z) =
        (∫ t in Ioi 0, deriv g t * gaussianPDFReal 0 1 t) := by
  let pdf0 := gaussianPDFReal 0 1
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1}
  have hS_meas : MeasurableSet S :=
    ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt continuous_snd continuous_fst)).measurableSet
  let K : ℝ × ℝ → ℝ := S.indicator (fun p => p.1 * deriv g p.2 * pdf0 p.1)
  have hK_meas : Measurable K := by
    refine Measurable.indicator ?_ hS_meas
    exact (measurable_fst.mul ((measurable_deriv g).comp measurable_snd)).mul
      ((measurable_gaussianPDFReal 0 1).comp measurable_fst)
  have hslice_lint : ∀ t : ℝ,
      (∫⁻ z : ℝ, ‖K (z, t)‖ₑ) =
        (Ioi (0 : ℝ)).indicator (fun t => ‖deriv g t * pdf0 t‖ₑ) t := by
    intro t
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem ht]
      have ht0 : 0 < t := ht
      have hpt : (fun z : ℝ => ‖K (z, t)‖ₑ) =
          (Ioi t).indicator (fun z => ENNReal.ofReal |deriv g t| * ENNReal.ofReal (z * pdf0 z)) := by
        ext z
        by_cases hzt : z ∈ Ioi t
        · have hz0 : 0 < z := lt_trans ht0 hzt
          have hpS : (z, t) ∈ S := ⟨ht0, hzt⟩
          dsimp only [K]
          rw [indicator_of_mem hpS, indicator_of_mem hzt, Real.enorm_eq_ofReal_abs,
            abs_mul, abs_mul, abs_of_pos hz0, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 z),
            ← ENNReal.ofReal_mul (abs_nonneg _)]
          congr 1; ring
        · have hpS : (z, t) ∉ S := fun h => hzt h.2
          dsimp only [K]
          rw [indicator_of_notMem hpS, indicator_of_notMem hzt, enorm_zero]
      have hm_tail : Measurable (fun a : ℝ => ENNReal.ofReal (a * pdf0 a)) := by
        dsimp only [pdf0]; fun_prop
      rw [hpt, lintegral_indicator measurableSet_Ioi, lintegral_const_mul _ hm_tail]
      obtain ⟨hint_tail, hval_tail⟩ := integral_Ioi_mul_stdNormalPDF ht0.le
      have hnn_tail : ∀ᵐ z ∂volume.restrict (Ioi t), 0 ≤ z * pdf0 z := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
        exact mul_nonneg (lt_trans ht0 hz).le (gaussianPDFReal_nonneg 0 1 z)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_tail hnn_tail, hval_tail,
        ← ENNReal.ofReal_mul (abs_nonneg _), Real.enorm_eq_ofReal_abs, abs_mul,
        abs_of_nonneg (gaussianPDFReal_nonneg 0 1 t)]
    · rw [indicator_of_notMem ht]
      have hpt0 : (fun z : ℝ => ‖K (z, t)‖ₑ) = fun _ => 0 := by
        ext z
        have hpS : (z, t) ∉ S := fun h => ht h.1
        dsimp only [K]
        rw [indicator_of_notMem hpS, enorm_zero]
      rw [hpt0, lintegral_zero]
  have hprod_lint :
      (∫⁻ p, ‖K p‖ₑ ∂(volume.prod volume)) = ∫⁻ t in Ioi 0, ‖deriv g t * pdf0 t‖ₑ := by
    rw [lintegral_prod_symm _ hK_meas.enorm.aemeasurable]
    simp_rw [hslice_lint]
    exact lintegral_indicator measurableSet_Ioi _
  have hK_int : Integrable K (volume.prod volume) := by
    refine ⟨hK_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, hprod_lint]
    exact hg'_int.hasFiniteIntegral
  have hslice_t : ∀ z : ℝ,
      (∫ t : ℝ, K (z, t)) = (Ioi (0 : ℝ)).indicator (fun z => z * g z * pdf0 z) z := by
    intro z
    by_cases hz : z ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hz]
      have hz0 : 0 < z := hz
      have hpt : (fun t : ℝ => K (z, t)) =
          (Ioo 0 z).indicator (fun t => (z * pdf0 z) * deriv g t) := by
        ext t
        by_cases htz : t ∈ Ioo 0 z
        · have hpS : (z, t) ∈ S := ⟨htz.1, htz.2⟩
          dsimp only [K]
          rw [indicator_of_mem hpS, indicator_of_mem htz]
          ring
        · have hpS : (z, t) ∉ S := fun h => htz ⟨h.1, h.2⟩
          dsimp only [K]
          rw [indicator_of_notMem hpS, indicator_of_notMem htz]
      rw [hpt, integral_indicator measurableSet_Ioo, integral_const_mul,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hz0.le,
        (hgAC z hz0.le).integral_deriv_eq_sub, hg0, sub_zero]
      ring
    · rw [indicator_of_notMem hz]
      have hpt0 : (fun t : ℝ => K (z, t)) = fun _ => 0 := by
        ext t
        have hpS : (z, t) ∉ S := fun h => hz (lt_trans h.1 h.2)
        dsimp only [K]
        rw [indicator_of_notMem hpS]
      rw [hpt0, integral_zero]
  have hslice_z : ∀ t : ℝ,
      (∫ z : ℝ, K (z, t)) = (Ioi (0 : ℝ)).indicator (fun t => deriv g t * pdf0 t) t := by
    intro t
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem ht]
      have ht0 : 0 < t := ht
      have hpt : (fun z : ℝ => K (z, t)) =
          (Ioi t).indicator (fun z => deriv g t * (z * pdf0 z)) := by
        ext z
        by_cases hzt : z ∈ Ioi t
        · have hpS : (z, t) ∈ S := ⟨ht0, hzt⟩
          dsimp only [K]
          rw [indicator_of_mem hpS, indicator_of_mem hzt]
          ring
        · have hpS : (z, t) ∉ S := fun h => hzt h.2
          dsimp only [K]
          rw [indicator_of_notMem hpS, indicator_of_notMem hzt]
      rw [hpt, integral_indicator measurableSet_Ioi, integral_const_mul,
        (integral_Ioi_mul_stdNormalPDF ht0.le).2]
    · rw [indicator_of_notMem ht]
      have hpt0 : (fun z : ℝ => K (z, t)) = fun _ => 0 := by
        ext z
        have hpS : (z, t) ∉ S := fun h => ht h.1
        dsimp only [K]
        rw [indicator_of_notMem hpS]
      rw [hpt0, integral_zero]
  have hint_ind : Integrable ((Ioi (0 : ℝ)).indicator (fun z => z * g z * pdf0 z)) volume := by
    have h1 := hK_int.integral_prod_left
    simpa [hslice_t] using h1
  have hint_Ioi : IntegrableOn (fun z => z * g z * pdf0 z) (Ioi 0) volume :=
    (integrable_indicator_iff measurableSet_Ioi).mp hint_ind
  have hlint_le : (∫⁻ z in Ioi 0, ‖z * g z * gaussianPDFReal 0 1 z‖ₑ) ≤
      (∫⁻ t in Ioi 0, ‖deriv g t * gaussianPDFReal 0 1 t‖ₑ) := by
    rw [← hprod_lint, lintegral_prod _ hK_meas.enorm.aemeasurable,
      ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_mono fun z => ?_
    have heq : ((Ioi (0 : ℝ)).indicator (fun z => ‖z * g z * pdf0 z‖ₑ)) z = ‖∫ t, K (z, t)‖ₑ := by
      rw [hslice_t z]
      by_cases hz : z ∈ Ioi (0 : ℝ) <;> simp [hz]
    rw [heq]
    exact enorm_integral_le_lintegral_enorm _
  have hfub : (∫ z in Ioi 0, z * g z * pdf0 z) = (∫ t in Ioi 0, deriv g t * pdf0 t) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
    have h1 := integral_prod K hK_int
    have h2 := integral_prod_symm K hK_int
    simp_rw [hslice_t] at h1
    simp_rw [hslice_z] at h2
    exact h1.symm.trans h2
  exact ⟨hint_Ioi, hlint_le, hfub⟩

private lemma gaussianReal_Ioi_one_pos :
    0 < (gaussianReal 0 1) (Ioi (1 : ℝ)) := by
  have hv1 : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  rw [gaussianReal_of_var_ne_zero 0 hv1, withDensity_apply _ measurableSet_Ioi]
  have hsub : Icc (2 : ℝ) 3 ⊆ Ioi 1 := fun x hx => lt_of_lt_of_le (by norm_num) hx.1
  have hle1 : (∫⁻ x in Icc (2 : ℝ) 3, ENNReal.ofReal (gaussianPDFReal 0 1 3)) ≤
      ∫⁻ x in Icc (2 : ℝ) 3, gaussianPDF 0 1 x := by
    refine setLIntegral_mono' measurableSet_Icc fun x hx => ?_
    rw [gaussianPDF]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    nlinarith [hx.1, hx.2]
  have hle2 : (∫⁻ x in Icc (2 : ℝ) 3, gaussianPDF 0 1 x) ≤
      ∫⁻ x in Ioi (1 : ℝ), gaussianPDF 0 1 x :=
    lintegral_mono_set hsub
  have hval : (∫⁻ _ in Icc (2 : ℝ) 3, ENNReal.ofReal (gaussianPDFReal 0 1 3)) =
      ENNReal.ofReal (gaussianPDFReal 0 1 3) := by
    rw [setLIntegral_const, Real.volume_Icc]
    norm_num
  have hc_pos : 0 < ENNReal.ofReal (gaussianPDFReal 0 1 3) := by
    rw [ENNReal.ofReal_pos, gaussianPDFReal_def]
    positivity
  exact lt_of_lt_of_le hc_pos (hval ▸ le_trans hle1 hle2)

/-- PSE Theorem 15.4.
1D standard-normal Stein identity + explicit `L¹` norm bounds under local absolute continuity
and derivative integrability. -/
theorem stein_gaussianReal_std_of_acl {h : ℝ → ℝ} (hh_meas : Measurable h)
    (hAC_pos : ∀ z : ℝ, 0 ≤ z → AbsolutelyContinuousOnInterval h 0 z)
    (hAC_neg : ∀ z : ℝ, 0 ≤ z → AbsolutelyContinuousOnInterval (fun s => h (-s)) 0 z)
    (hderiv_int : Integrable (deriv h) (gaussianReal 0 1)) :
    let c₀ := (gaussianReal 0 1) (Ioi (1 : ℝ))
    let m₁ := ∫⁻ z : ℝ, ‖z‖ₑ ∂(gaussianReal 0 1)
    Integrable (fun z : ℝ => z * h z) (gaussianReal 0 1) ∧
      (∫⁻ z : ℝ, ‖z * h z‖ₑ ∂(gaussianReal 0 1)) ≤
        (m₁ * c₀⁻¹ + 1) *
          ((∫⁻ z : ℝ, ‖h z‖ₑ ∂(gaussianReal 0 1)) +
            (∫⁻ t : ℝ, ‖deriv h t‖ₑ ∂(gaussianReal 0 1))) ∧
      (∫ z : ℝ, z * h z ∂(gaussianReal 0 1)) =
        (∫ t : ℝ, deriv h t ∂(gaussianReal 0 1)) := by
  intro c₀ m₁
  let pdf0 := gaussianPDFReal 0 1
  have hv1 : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  have hgpdf_meas : Measurable (gaussianPDF 0 1) := measurable_gaussianPDF 0 1
  have hgpdf_lt : ∀ᵐ z ∂(volume : Measure ℝ), gaussianPDF 0 1 z < ⊤ :=
    ae_of_all _ fun _ => gaussianPDF_lt_top
  have hφ_even : ∀ z : ℝ, gaussianPDFReal 0 1 (-z) = gaussianPDFReal 0 1 z := fun z => by
    simp [gaussianPDFReal_def]
  have hh'_vol : Integrable (fun t : ℝ => deriv h t * pdf0 t) volume := by
    have h1 := hderiv_int
    rw [gaussianReal_of_var_ne_zero 0 hv1,
      integrable_withDensity_iff hgpdf_meas hgpdf_lt] at h1
    refine h1.congr (ae_of_all _ fun t => ?_)
    dsimp only
    rw [toReal_gaussianPDF]
  let g₁ : ℝ → ℝ := fun z => h z - h 0
  have hg₁0 : g₁ 0 = 0 := sub_self (h 0)
  have hg₁_deriv : deriv g₁ = deriv h := by
    ext t; exact deriv_sub_const (f := h) (h 0)
  have hg₁_AC : ∀ z : ℝ, 0 ≤ z → AbsolutelyContinuousOnInterval g₁ 0 z := fun z hz =>
    (hAC_pos z hz).sub
      ((LipschitzWith.const (h 0)).lipschitzOnWith.absolutelyContinuousOnInterval)
  have hpos_half := stein_Ioi_stdNormal hg₁0 hg₁_AC (by rw [hg₁_deriv]; exact hh'_vol.integrableOn)
  let g₂ : ℝ → ℝ := fun s => -(h (-s) - h 0)
  have hg₂0 : g₂ 0 = 0 := by simp [g₂]
  have hg₂_AC : ∀ z : ℝ, 0 ≤ z → AbsolutelyContinuousOnInterval g₂ 0 z := fun z hz => by
    have hsub := (hAC_neg z hz).sub
      ((LipschitzWith.const (h 0)).lipschitzOnWith.absolutelyContinuousOnInterval)
    exact ((LipschitzWith.id.neg).lipschitzOnWith).comp_absolutelyContinuousOnInterval
      (mapsTo_univ _ _) hsub
  have hg₂_deriv : ∀ t : ℝ, deriv g₂ t = deriv h (-t) := by
    intro t
    by_cases hd : DifferentiableAt ℝ h (-t)
    · have hd1 : HasDerivAt (fun s => h (-s) - h 0) (deriv h (-t) * (-1)) t :=
        (hd.hasDerivAt.comp t (hasDerivAt_neg t)).sub_const (h 0)
      have hd2 : HasDerivAt g₂ (-(deriv h (-t) * (-1))) t := hd1.neg
      rw [hd2.deriv]
      ring
    · have hnd : ¬ DifferentiableAt ℝ g₂ t := by
        intro hg2d
        apply hd
        have heq : h = fun u => -g₂ (-u) + h 0 := by
          ext u; simp [g₂]
        rw [heq]
        have hg2d' : DifferentiableAt ℝ g₂ (-(-t)) := by rwa [neg_neg]
        have hcomp : DifferentiableAt ℝ (fun u => g₂ (-u)) (-t) :=
          DifferentiableAt.comp (g := g₂) (f := fun u : ℝ => -u) (-t) hg2d' differentiableAt_id.neg
        exact hcomp.neg.add_const (h 0)
      rw [deriv_zero_of_not_differentiableAt hnd, deriv_zero_of_not_differentiableAt hd]
  have hmp_neg : MeasurePreserving (fun x : ℝ => -x) volume volume :=
    Measure.measurePreserving_neg volume
  have hpre_neg : (fun x : ℝ => -x) ⁻¹' Iio (0 : ℝ) = Ioi 0 := by
    ext x; simp
  have hpre_pos : (fun x : ℝ => -x) ⁻¹' Ioi (0 : ℝ) = Iio 0 := by
    ext x; simp
  have hg₂'_int : IntegrableOn (fun t : ℝ => deriv g₂ t * pdf0 t) (Ioi 0) volume := by
    have h1 : IntegrableOn (fun u : ℝ => deriv h u * pdf0 u) (Iio 0) volume := hh'_vol.integrableOn
    have h2 := (hmp_neg.integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr h1
    rw [hpre_neg] at h2
    refine h2.congr_fun (fun t _ => ?_) measurableSet_Ioi
    dsimp only [Function.comp_apply, pdf0]
    rw [hg₂_deriv t, hφ_even t]
  have hneg_half := stein_Ioi_stdNormal hg₂0 hg₂_AC hg₂'_int
  have hint_Iio : IntegrableOn (fun z : ℝ => z * g₁ z * pdf0 z) (Iio 0) volume := by
    have hc := (hmp_neg.integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr hneg_half.1
    rw [hpre_pos] at hc
    refine hc.congr_fun (fun u _ => ?_) measurableSet_Iio
    dsimp only [Function.comp_apply, g₂, g₁, pdf0]
    rw [neg_neg, hφ_even u]
    ring
  have hint_g1_vol : Integrable (fun z : ℝ => z * g₁ z * pdf0 z) volume := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
    exact ⟨(integrableOn_Iic_iff_integrableOn_Iio).mpr hint_Iio, hpos_half.1⟩
  have hint_g1_gauss : Integrable (fun z : ℝ => z * g₁ z) (gaussianReal 0 1) := by
    rw [gaussianReal_of_var_ne_zero 0 hv1, integrable_withDensity_iff hgpdf_meas hgpdf_lt]
    refine hint_g1_vol.congr (ae_of_all _ fun z => ?_)
    dsimp only
    rw [toReal_gaussianPDF]
  have hid_gauss : Integrable (fun z : ℝ => z) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have hint_zh : Integrable (fun z : ℝ => z * h z) (gaussianReal 0 1) := by
    have hrew : (fun z : ℝ => z * h z) = fun z => z * g₁ z + h 0 * z := by
      ext z; simp [g₁]; ring
    rw [hrew]
    exact hint_g1_gauss.fun_add (hid_gauss.const_mul (h 0))
  have hint_Iio_val : (∫ u in Iio 0, u * g₁ u * pdf0 u) = ∫ u in Iio 0, deriv h u * pdf0 u := by
    have hlhs : (∫ z in Ioi 0, z * g₂ z * pdf0 z) = ∫ u in Iio 0, u * g₁ u * pdf0 u := by
      rw [← hmp_neg.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding, hpre_pos]
      refine setIntegral_congr_fun measurableSet_Iio fun u _ => ?_
      dsimp only [g₂, g₁, pdf0]
      rw [neg_neg, hφ_even u]
      ring
    have hrhs : (∫ t in Ioi 0, deriv g₂ t * pdf0 t) = ∫ u in Iio 0, deriv h u * pdf0 u := by
      rw [← hmp_neg.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding, hpre_pos]
      refine setIntegral_congr_fun measurableSet_Iio fun u _ => ?_
      dsimp only [pdf0]
      rw [hg₂_deriv (-u), neg_neg, hφ_even u]
    exact hlhs.symm.trans (hneg_half.2.2.trans hrhs)
  have hg1_int_eq : (∫ z : ℝ, z * g₁ z ∂(gaussianReal 0 1)) =
      ∫ t : ℝ, deriv h t ∂(gaussianReal 0 1) := by
    rw [integral_gaussianReal_eq_integral_smul hv1, integral_gaussianReal_eq_integral_smul hv1]
    simp only [smul_eq_mul]
    have hcomm1 : (fun z : ℝ => gaussianPDFReal 0 1 z * (z * g₁ z)) =
        fun z => z * g₁ z * pdf0 z := by
      ext z; dsimp only [pdf0]; ring
    have hcomm2 : (fun t : ℝ => gaussianPDFReal 0 1 t * deriv h t) =
        fun t => deriv h t * pdf0 t := by
      ext t; dsimp only [pdf0]; ring
    rw [hcomm1, hcomm2, ← setIntegral_univ, ← setIntegral_univ (f := fun t => deriv h t * pdf0 t),
      ← Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint_g1_vol.integrableOn hint_g1_vol.integrableOn,
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hh'_vol.integrableOn hh'_vol.integrableOn,
      integral_Iic_eq_integral_Iio, integral_Iic_eq_integral_Iio,
      hint_Iio_val, hpos_half.2.2, hg₁_deriv]
  have hstein_eq : (∫ z : ℝ, z * h z ∂(gaussianReal 0 1)) =
      ∫ t : ℝ, deriv h t ∂(gaussianReal 0 1) := by
    have hrew : (fun z : ℝ => z * h z) = fun z => z * g₁ z + h 0 * z := by
      ext z; simp [g₁]; ring
    rw [hrew, integral_add hint_g1_gauss (hid_gauss.const_mul (h 0)),
      integral_const_mul, integral_id_gaussianReal, mul_zero, add_zero, hg1_int_eq]
  have hlint_eq_vol : ∀ f : ℝ → ℝ, Measurable f →
      (∫⁻ z, ‖f z‖ₑ ∂(gaussianReal 0 1)) = ∫⁻ z, ‖f z * pdf0 z‖ₑ := by
    intro f hf
    rw [gaussianReal_of_var_ne_zero 0 hv1,
      lintegral_withDensity_eq_lintegral_mul _ hgpdf_meas hf.enorm]
    refine lintegral_congr fun z => ?_
    dsimp only [Pi.mul_apply, gaussianPDF, pdf0]
    rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs, mul_comm,
      ← ENNReal.ofReal_mul (abs_nonneg _), abs_mul,
      abs_of_nonneg (gaussianPDFReal_nonneg 0 1 z)]
  have hlint_g1_le :
      (∫⁻ z : ℝ, ‖z * g₁ z‖ₑ ∂(gaussianReal 0 1)) ≤
        (∫⁻ t : ℝ, ‖deriv h t‖ₑ ∂(gaussianReal 0 1)) := by
    have hm_zg1 : Measurable (fun z : ℝ => z * g₁ z) := by
      dsimp only [g₁]; exact measurable_id.mul (hh_meas.sub measurable_const)
    rw [hlint_eq_vol _ hm_zg1, hlint_eq_vol _ (measurable_deriv h)]
    rw [← setLIntegral_univ, ← setLIntegral_univ (f := fun t => ‖deriv h t * pdf0 t‖ₑ),
      ← Iic_union_Ioi (a := (0 : ℝ)),
      lintegral_union measurableSet_Ioi (Iic_disjoint_Ioi le_rfl),
      lintegral_union measurableSet_Ioi (Iic_disjoint_Ioi le_rfl),
      setLIntegral_congr (Iio_ae_eq_Iic (a := (0 : ℝ))).symm,
      setLIntegral_congr (Iio_ae_eq_Iic (a := (0 : ℝ))).symm]
    refine add_le_add ?_ (by simpa [hg₁_deriv] using hpos_half.2.1)
    have hl_neg : (∫⁻ u in Iio 0, ‖u * g₁ u * pdf0 u‖ₑ) = ∫⁻ z in Ioi 0, ‖z * g₂ z * pdf0 z‖ₑ := by
      rw [← hmp_neg.setLIntegral_comp_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding, hpre_neg]
      refine setLIntegral_congr_fun measurableSet_Ioi fun z _ => ?_
      dsimp only [Function.comp_apply, g₂, g₁, pdf0]
      rw [hφ_even z]
      congr 1; ring
    have hr_neg : (∫⁻ u in Iio 0, ‖deriv h u * pdf0 u‖ₑ) = ∫⁻ t in Ioi 0, ‖deriv g₂ t * pdf0 t‖ₑ := by
      rw [← hmp_neg.setLIntegral_comp_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding, hpre_neg]
      refine setLIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      dsimp only [Function.comp_apply, pdf0]
      rw [hg₂_deriv t, hφ_even t]
    rw [hl_neg, hr_neg]
    exact hneg_half.2.1
  have hc0_pos : 0 < c₀ := gaussianReal_Ioi_one_pos
  have hc0_ne_top : c₀ ≠ ⊤ := measure_ne_top _ _
  have hh0_bound : ‖h 0‖ₑ ≤
      c₀⁻¹ * ((∫⁻ z, ‖h z‖ₑ ∂(gaussianReal 0 1)) +
        (∫⁻ t, ‖deriv h t‖ₑ ∂(gaussianReal 0 1))) := by
    have hmul_le : c₀ * ‖h 0‖ₑ ≤
        (∫⁻ z, ‖h z‖ₑ ∂(gaussianReal 0 1)) + (∫⁻ t, ‖deriv h t‖ₑ ∂(gaussianReal 0 1)) := by
      have hconst : c₀ * ‖h 0‖ₑ = ∫⁻ _ in Ioi (1 : ℝ), ‖h 0‖ₑ ∂(gaussianReal 0 1) := by
        rw [setLIntegral_const, mul_comm]
      rw [hconst]
      have hpt_Ioi1 : ∀ z ∈ Ioi (1 : ℝ), ‖h 0‖ₑ ≤ ‖h z‖ₑ + ‖z * g₁ z‖ₑ := by
        intro z hz
        rw [mem_Ioi] at hz
        simp only [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have htri : |h 0| ≤ |h z| + |g₁ z| := by
          have : h 0 = h z - g₁ z := by simp [g₁]
          rw [this]
          exact abs_sub _ _
        have h1z : |g₁ z| ≤ |z * g₁ z| := by
          rw [abs_mul, abs_of_pos (lt_trans zero_lt_one hz)]
          nlinarith [abs_nonneg (g₁ z)]
        linarith
      calc
        (∫⁻ _ in Ioi (1 : ℝ), ‖h 0‖ₑ ∂(gaussianReal 0 1))
          ≤ ∫⁻ z in Ioi (1 : ℝ), (‖h z‖ₑ + ‖z * g₁ z‖ₑ) ∂(gaussianReal 0 1) :=
            setLIntegral_mono' measurableSet_Ioi hpt_Ioi1
        _ ≤ ∫⁻ z, (‖h z‖ₑ + ‖z * g₁ z‖ₑ) ∂(gaussianReal 0 1) :=
            setLIntegral_le_lintegral _ _
        _ = (∫⁻ z, ‖h z‖ₑ ∂(gaussianReal 0 1)) + (∫⁻ z, ‖z * g₁ z‖ₑ ∂(gaussianReal 0 1)) :=
            lintegral_add_left hh_meas.enorm _
        _ ≤ (∫⁻ z, ‖h z‖ₑ ∂(gaussianReal 0 1)) + (∫⁻ t, ‖deriv h t‖ₑ ∂(gaussianReal 0 1)) :=
            add_le_add le_rfl hlint_g1_le
    calc
      ‖h 0‖ₑ = (c₀⁻¹ * c₀) * ‖h 0‖ₑ := by
        rw [ENNReal.inv_mul_cancel hc0_pos.ne' hc0_ne_top, one_mul]
      _ = c₀⁻¹ * (c₀ * ‖h 0‖ₑ) := mul_assoc _ _ _
      _ ≤ c₀⁻¹ * ((∫⁻ z, ‖h z‖ₑ ∂(gaussianReal 0 1)) +
          (∫⁻ t, ‖deriv h t‖ₑ ∂(gaussianReal 0 1))) :=
        mul_le_mul_of_nonneg_left hmul_le zero_le
  have hzh_bound :
      (∫⁻ z : ℝ, ‖z * h z‖ₑ ∂(gaussianReal 0 1)) ≤
        (m₁ * c₀⁻¹ + 1) *
          ((∫⁻ z : ℝ, ‖h z‖ₑ ∂(gaussianReal 0 1)) +
            (∫⁻ t : ℝ, ‖deriv h t‖ₑ ∂(gaussianReal 0 1))) := by
    set A := (∫⁻ z : ℝ, ‖h z‖ₑ ∂(gaussianReal 0 1)) +
      (∫⁻ t : ℝ, ‖deriv h t‖ₑ ∂(gaussianReal 0 1))
    have hpt : ∀ z : ℝ, ‖z * h z‖ₑ ≤ ‖h 0‖ₑ * ‖z‖ₑ + ‖z * g₁ z‖ₑ := by
      intro z
      have hz_eq : z * h z = h 0 * z + z * g₁ z := by simp [g₁]; ring
      rw [hz_eq]
      exact (enorm_add_le _ _).trans (by rw [enorm_mul])
    have hm1 : Measurable (fun z : ℝ => ‖h 0‖ₑ * ‖z‖ₑ) := by fun_prop
    have hm2 : Measurable (fun z : ℝ => ‖z‖ₑ) := by fun_prop
    calc
      (∫⁻ z : ℝ, ‖z * h z‖ₑ ∂(gaussianReal 0 1))
        ≤ ∫⁻ z : ℝ, (‖h 0‖ₑ * ‖z‖ₑ + ‖z * g₁ z‖ₑ) ∂(gaussianReal 0 1) := lintegral_mono hpt
      _ = ‖h 0‖ₑ * m₁ + ∫⁻ z : ℝ, ‖z * g₁ z‖ₑ ∂(gaussianReal 0 1) := by
          rw [lintegral_add_left hm1, lintegral_const_mul _ hm2]
      _ ≤ (c₀⁻¹ * A) * m₁ + A :=
          add_le_add (mul_le_mul_of_nonneg_right hh0_bound zero_le)
            (le_trans hlint_g1_le le_add_self)
      _ = (m₁ * c₀⁻¹ + 1) * A := by
          rw [add_mul, one_mul, mul_comm m₁ c₀⁻¹, mul_right_comm c₀⁻¹ A m₁]
  exact ⟨hint_zh, hzh_bound, hstein_eq⟩

/-! ### Part B: K-Dimensional Standard-Normal Stein's Lemma -/

/-- PSE Theorem 15.4.
Coordinate-sum formula for `LinearMap.trace` of a continuous linear map on `EuclideanSpace ℝ (Fin K)`. -/
theorem trace_clm_eq_sum_apply {K : ℕ}
    (L : EuclideanSpace ℝ (Fin K) →L[ℝ] EuclideanSpace ℝ (Fin K)) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin K)) L.toLinearMap =
      ∑ k : Fin K, (L (EuclideanSpace.single k 1)) k := by
  let b := (EuclideanSpace.basisFun (Fin K) ℝ).toBasis
  rw [LinearMap.trace_eq_matrix_trace ℝ b L.toLinearMap, Matrix.trace]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  change ((EuclideanSpace.basisFun (Fin K) ℝ).repr
    (L (EuclideanSpace.basisFun (Fin K) ℝ k))) k = _
  rw [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]

private lemma stdGaussian_absolutelyContinuous_volume (K : ℕ) :
    stdGaussian (EuclideanSpace ℝ (Fin K)) ≪ (volume : Measure (EuclideanSpace ℝ (Fin K))) := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hvols => ?_
  have hv1 : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  have hpres : MeasurePreserving (WithLp.toLp 2 : (Fin K → ℝ) → EuclideanSpace ℝ (Fin K))
      (volume : Measure (Fin K → ℝ)) (volume : Measure (EuclideanSpace ℝ (Fin K))) :=
    PiLp.volume_preserving_toLp (Fin K)
  have hpre_vol : (volume : Measure (Fin K → ℝ)) ((WithLp.toLp 2) ⁻¹' s) = 0 := by
    rw [← Measure.map_apply hpres.measurable hs, hpres.map_eq]
    exact hvols
  have hpi_wd : Measure.pi (fun _ : Fin K => gaussianReal 0 1) =
      (volume : Measure (Fin K → ℝ)).withDensity
        (fun x => ∏ i : Fin K, gaussianPDF 0 1 (x i)) := by
    have h1 : (fun _ : Fin K => gaussianReal 0 1) =
        fun _ : Fin K => (volume : Measure ℝ).withDensity (gaussianPDF 0 1) := by
      funext _; exact gaussianReal_of_var_ne_zero 0 hv1
    have : SigmaFinite ((volume : Measure ℝ).withDensity (gaussianPDF 0 1)) := by
      rw [← gaussianReal_of_var_ne_zero 0 hv1]; infer_instance
    rw [h1, ← MeasureTheory.pi_withDensity_prod (fun _ => measurable_gaussianPDF 0 1)]
    rfl
  rw [← map_pi_eq_stdGaussian (ι := Fin K), Measure.map_apply hpres.measurable hs, hpi_wd]
  exact withDensity_absolutelyContinuous _ _ hpre_vol

/-- PSE Theorem 15.4.
K-dimensional standard-normal Stein identity on `EuclideanSpace ℝ (Fin K)` under coordinate-line
absolute continuity, a.e. differentiability, and `L¹` integrability of `U` and its diagonal
partial derivatives. -/
theorem stein_stdGaussian_of_acl {K : ℕ}
    {U : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K)}
    (hU_cont : Continuous U)
    (hU_int : Integrable (fun z => ‖U z‖) (stdGaussian (EuclideanSpace ℝ (Fin K))))
    (hU_diff : ∀ᵐ z ∂(stdGaussian (EuclideanSpace ℝ (Fin K))), DifferentiableAt ℝ U z)
    (hU_fderiv_int : ∀ k : Fin K,
      Integrable (fun z => (fderiv ℝ U z (EuclideanSpace.single k 1)) k)
        (stdGaussian (EuclideanSpace ℝ (Fin K))))
    (hU_line_AC : ∀ (z₀ : EuclideanSpace ℝ (Fin K)) (k : Fin K) (r : ℝ), 0 ≤ r →
      AbsolutelyContinuousOnInterval (fun s => U (z₀ + s • EuclideanSpace.single k 1) k) 0 r ∧
        AbsolutelyContinuousOnInterval (fun s => U (z₀ + (-s) • EuclideanSpace.single k 1) k) 0 r) :
    let γ := stdGaussian (EuclideanSpace ℝ (Fin K))
    Integrable (fun z => ⟪U z, z⟫) γ ∧
      (∫ z, ⟪U z, z⟫ ∂γ) =
        ∫ z, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin K)) (fderiv ℝ U z).toLinearMap ∂γ := by
  intro γ
  have hcoord : ∀ k : Fin K,
      Integrable (fun z => U z k * z k) γ ∧
        (∫ z, U z k * z k ∂γ) =
          ∫ z, (fderiv ℝ U z (EuclideanSpace.single k 1)) k ∂γ := by
    intro k
    obtain ⟨n, rfl⟩ : ∃ n, K = n + 1 := ⟨K - 1, by have := k.isLt; omega⟩
    let E := EuclideanSpace ℝ (Fin (n + 1))
    let P : Measure (Fin (n + 1) → ℝ) := Measure.pi (fun _ => gaussianReal 0 1)
    let νr : Measure (Fin n → ℝ) := Measure.pi (fun _ => gaussianReal 0 1)
    let e : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) k
    let toLpE : (Fin (n + 1) → ℝ) ≃ᵐ E := MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)
    let Φ : ℝ × (Fin n → ℝ) ≃ᵐ E := e.symm.trans toLpE
    have hmp_e : MeasurePreserving e P ((gaussianReal 0 1).prod νr) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => gaussianReal 0 1) k
    have hmp_toLp : MeasurePreserving toLpE P γ :=
      ⟨toLpE.measurable, map_pi_eq_stdGaussian⟩
    have hmp_Φ : MeasurePreserving Φ ((gaussianReal 0 1).prod νr) γ :=
      (MeasurePreserving.symm e hmp_e).trans hmp_toLp
    let z₀ : (Fin n → ℝ) → E := fun b => WithLp.toLp 2 (Fin.insertNth k 0 b)
    have hΦ_eq : ∀ (t : ℝ) (b : Fin n → ℝ),
        Φ (t, b) = z₀ b + t • EuclideanSpace.single k (1 : ℝ) := by
      intro t b
      ext j
      change (Fin.insertNth (α := fun _ : Fin (n + 1) => ℝ) k t b) j =
        (Fin.insertNth (α := fun _ : Fin (n + 1) => ℝ) k 0 b) j +
          t * (EuclideanSpace.single k (1 : ℝ)) j
      refine k.succAboveCases ?_ (fun m => ?_) j
      · simp
      · simp [Fin.insertNth_apply_succAbove, Fin.succAbove_ne]
    have hΦ_coord : ∀ (t : ℝ) (b : Fin n → ℝ), (Φ (t, b)) k = t := by
      intro t b
      change (Fin.insertNth (α := fun _ : Fin (n + 1) => ℝ) k t b) k = t
      exact Fin.insertNth_apply_same (α := fun _ : Fin (n + 1) => ℝ) k t b
    have hdiff_prod : ∀ᵐ p ∂((gaussianReal 0 1).prod νr), DifferentiableAt ℝ U (Φ p) :=
      ae_of_ae_map hmp_Φ.measurable.aemeasurable (hmp_Φ.map_eq.symm ▸ hU_diff)
    have hswap_mp : MeasurePreserving Prod.swap
        (νr.prod (gaussianReal 0 1)) ((gaussianReal 0 1).prod νr) :=
      Measure.measurePreserving_swap
    have hdiff_swap : ∀ᵐ q ∂(νr.prod (gaussianReal 0 1)), DifferentiableAt ℝ U (Φ q.swap) :=
      hswap_mp.quasiMeasurePreserving.ae hdiff_prod
    have hdiff_ae_b : ∀ᵐ b ∂νr, ∀ᵐ t ∂(gaussianReal 0 1), DifferentiableAt ℝ U (Φ (t, b)) :=
      Measure.ae_ae_of_ae_prod hdiff_swap
    have hUk_int_γ : Integrable (fun z : E => U z k) γ := by
      refine hU_int.mono' ((PiLp.continuous_apply 2 _ k).comp hU_cont).aestronglyMeasurable ?_
      exact ae_of_all _ fun z => PiLp.norm_apply_le (U z) k
    have hUk_prod : Integrable (fun p : ℝ × (Fin n → ℝ) => U (Φ p) k)
        ((gaussianReal 0 1).prod νr) :=
      (hmp_Φ.integrable_comp_emb Φ.measurableEmbedding).mpr hUk_int_γ
    have hfk_prod : Integrable
        (fun p : ℝ × (Fin n → ℝ) => (fderiv ℝ U (Φ p) (EuclideanSpace.single k 1)) k)
        ((gaussianReal 0 1).prod νr) :=
      (hmp_Φ.integrable_comp_emb Φ.measurableEmbedding).mpr (hU_fderiv_int k)
    have hfk_ae_b : ∀ᵐ b ∂νr, Integrable
        (fun t : ℝ => (fderiv ℝ U (Φ (t, b)) (EuclideanSpace.single k 1)) k) (gaussianReal 0 1) :=
      hfk_prod.prod_left_ae
    let slice : (Fin n → ℝ) → ℝ → ℝ :=
      fun b t => U (z₀ b + t • EuclideanSpace.single k (1 : ℝ)) k
    have hslice_eq : ∀ (t : ℝ) (b : Fin n → ℝ), slice b t = U (Φ (t, b)) k := by
      intro t b
      dsimp only [slice]
      rw [← hΦ_eq t b]
    have hslice_meas : ∀ b : Fin n → ℝ, Measurable (slice b) := fun b => by
      dsimp only [slice]
      exact ((PiLp.continuous_apply 2 _ k).comp
        (hU_cont.comp (continuous_const.add (continuous_id.smul continuous_const)))).measurable
    have hslice_deriv_at : ∀ (t : ℝ) (b : Fin n → ℝ),
        DifferentiableAt ℝ U (Φ (t, b)) →
          deriv (slice b) t = (fderiv ℝ U (Φ (t, b)) (EuclideanSpace.single k 1)) k := by
      intro t b hd
      have hline : HasDerivAt (fun s : ℝ => z₀ b + s • EuclideanSpace.single k (1 : ℝ))
          (EuclideanSpace.single k (1 : ℝ)) t := by
        have h1 : HasDerivAt (fun s : ℝ => s • EuclideanSpace.single k (1 : ℝ))
            (EuclideanSpace.single k (1 : ℝ)) t := by
          simpa [one_smul] using (hasDerivAt_id t).smul_const (EuclideanSpace.single k (1 : ℝ))
        exact h1.const_add (z₀ b)
      have hU_at : HasFDerivAt U (fderiv ℝ U (z₀ b + t • EuclideanSpace.single k (1 : ℝ)))
          (z₀ b + t • EuclideanSpace.single k (1 : ℝ)) := by
        rw [← hΦ_eq t b]
        exact hd.hasFDerivAt
      have hcomp := hU_at.comp_hasDerivAt t hline
      let proj_k : E →L[ℝ] ℝ := EuclideanSpace.proj k
      have hproj := proj_k.hasFDerivAt.comp_hasDerivAt t hcomp
      change HasDerivAt (slice b) _ t at hproj
      rw [hproj.deriv, ← hΦ_eq t b]
      rfl
    set c₀ := (gaussianReal 0 1) (Ioi (1 : ℝ))
    set m₁ := ∫⁻ z : ℝ, ‖z‖ₑ ∂(gaussianReal 0 1)
    have h1d_ae : ∀ᵐ b ∂νr,
        (∫⁻ t : ℝ, ‖t * slice b t‖ₑ ∂(gaussianReal 0 1)) ≤
          (m₁ * c₀⁻¹ + 1) *
            ((∫⁻ t : ℝ, ‖U (Φ (t, b)) k‖ₑ ∂(gaussianReal 0 1)) +
              (∫⁻ t : ℝ, ‖(fderiv ℝ U (Φ (t, b)) (EuclideanSpace.single k 1)) k‖ₑ
                ∂(gaussianReal 0 1))) ∧
        (∫ t : ℝ, t * slice b t ∂(gaussianReal 0 1)) =
          ∫ t : ℝ, (fderiv ℝ U (Φ (t, b)) (EuclideanSpace.single k 1)) k ∂(gaussianReal 0 1) := by
      filter_upwards [hdiff_ae_b, hfk_ae_b] with b hdiff_t hfk_t
      have hderiv_ae : deriv (slice b) =ᵐ[gaussianReal 0 1]
          fun t => (fderiv ℝ U (Φ (t, b)) (EuclideanSpace.single k 1)) k := by
        filter_upwards [hdiff_t] with t ht
        exact hslice_deriv_at t b ht
      have hderiv_int_b : Integrable (deriv (slice b)) (gaussianReal 0 1) :=
        hfk_t.congr hderiv_ae.symm
      have hAC_b := fun r hr => hU_line_AC (z₀ b) k r hr
      obtain ⟨_, hbound_b, heq_b⟩ := stein_gaussianReal_std_of_acl (hslice_meas b)
        (fun r hr => (hAC_b r hr).1) (fun r hr => (hAC_b r hr).2) hderiv_int_b
      have hlint1 : (∫⁻ t : ℝ, ‖slice b t‖ₑ ∂(gaussianReal 0 1)) =
          ∫⁻ t : ℝ, ‖U (Φ (t, b)) k‖ₑ ∂(gaussianReal 0 1) :=
        lintegral_congr fun t => by rw [hslice_eq t b]
      have hlint2 : (∫⁻ t : ℝ, ‖deriv (slice b) t‖ₑ ∂(gaussianReal 0 1)) =
          ∫⁻ t : ℝ, ‖(fderiv ℝ U (Φ (t, b)) (EuclideanSpace.single k 1)) k‖ₑ
            ∂(gaussianReal 0 1) :=
        lintegral_congr_ae (hderiv_ae.mono fun t ht => by dsimp only; rw [ht])
      rw [hlint1, hlint2] at hbound_b
      exact ⟨hbound_b, heq_b.trans (integral_congr_ae hderiv_ae)⟩
    have hprod_meas : Measurable (fun p : ℝ × (Fin n → ℝ) => U (Φ p) k * (Φ p) k) :=
      (((PiLp.continuous_apply 2 _ k).comp hU_cont).measurable.comp Φ.measurable).mul
        ((PiLp.continuous_apply 2 _ k).measurable.comp Φ.measurable)
    have hprod_fin : HasFiniteIntegral (fun p : ℝ × (Fin n → ℝ) => U (Φ p) k * (Φ p) k)
        ((gaussianReal 0 1).prod νr) := by
      rw [HasFiniteIntegral, lintegral_prod_symm _ hprod_meas.enorm.aemeasurable]
      have hcongr_b : (fun b : Fin n → ℝ =>
          ∫⁻ t : ℝ, ‖U (Φ (t, b)) k * (Φ (t, b)) k‖ₑ ∂(gaussianReal 0 1)) =
          fun b => ∫⁻ t : ℝ, ‖t * slice b t‖ₑ ∂(gaussianReal 0 1) := by
        ext b
        refine lintegral_congr fun t => ?_
        rw [hΦ_coord t b, ← hslice_eq t b, mul_comm]
      rw [hcongr_b]
      have hle_ae : (fun b => ∫⁻ t : ℝ, ‖t * slice b t‖ₑ ∂(gaussianReal 0 1)) ≤ᵐ[νr]
          fun b => (m₁ * c₀⁻¹ + 1) *
            ((∫⁻ t : ℝ, ‖U (Φ (t, b)) k‖ₑ ∂(gaussianReal 0 1)) +
              (∫⁻ t : ℝ, ‖(fderiv ℝ U (Φ (t, b)) (EuclideanSpace.single k 1)) k‖ₑ
                ∂(gaussianReal 0 1))) :=
        h1d_ae.mono fun b hb => hb.1
      have hm1_lt : m₁ < ⊤ :=
        ((memLp_id_gaussianReal 1).integrable le_rfl).hasFiniteIntegral
      have hc0_inv_lt : c₀⁻¹ < ⊤ :=
        ENNReal.inv_lt_top.mpr gaussianReal_Ioi_one_pos
      have hC_lt : m₁ * c₀⁻¹ + 1 < ⊤ :=
        ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top hm1_lt hc0_inv_lt, ENNReal.one_lt_top⟩
      have hf1_meas : Measurable (fun p : ℝ × (Fin n → ℝ) => ‖U (Φ p) k‖ₑ) :=
        (((PiLp.continuous_apply 2 _ k).comp hU_cont).measurable.comp Φ.measurable).enorm
      have hf2_meas : Measurable (fun p : ℝ × (Fin n → ℝ) =>
          ‖(fderiv ℝ U (Φ p) (EuclideanSpace.single k 1)) k‖ₑ) := by
        have hm : Measurable (fun z : E => (fderiv ℝ U z (EuclideanSpace.single k 1)) k) := by
          simpa [clmToMatrix_apply] using measurable_clmToMatrix_fderiv_apply U k k
        exact (hm.comp Φ.measurable).enorm
      calc
        (∫⁻ b, (∫⁻ t, ‖t * slice b t‖ₑ ∂(gaussianReal 0 1)) ∂νr)
          ≤ ∫⁻ b, (m₁ * c₀⁻¹ + 1) *
              ((∫⁻ t, ‖U (Φ (t, b)) k‖ₑ ∂(gaussianReal 0 1)) +
                (∫⁻ t, ‖(fderiv ℝ U (Φ (t, b)) (EuclideanSpace.single k 1)) k‖ₑ
                  ∂(gaussianReal 0 1))) ∂νr := lintegral_mono_ae hle_ae
        _ = (m₁ * c₀⁻¹ + 1) *
              ((∫⁻ p, ‖U (Φ p) k‖ₑ ∂((gaussianReal 0 1).prod νr)) +
                (∫⁻ p, ‖(fderiv ℝ U (Φ p) (EuclideanSpace.single k 1)) k‖ₑ
                  ∂((gaussianReal 0 1).prod νr))) := by
            have hsum_meas : Measurable (fun b : Fin n → ℝ =>
                (∫⁻ t, ‖U (Φ (t, b)) k‖ₑ ∂(gaussianReal 0 1)) +
                  (∫⁻ t, ‖(fderiv ℝ U (Φ (t, b)) (EuclideanSpace.single k 1)) k‖ₑ
                    ∂(gaussianReal 0 1))) :=
              (hf1_meas.lintegral_prod_left).add (hf2_meas.lintegral_prod_left)
            rw [lintegral_const_mul _ hsum_meas,
              lintegral_add_left hf1_meas.lintegral_prod_left,
              lintegral_prod_symm _ hf1_meas.aemeasurable,
              lintegral_prod_symm _ hf2_meas.aemeasurable]
        _ < ⊤ := ENNReal.mul_lt_top hC_lt
            (ENNReal.add_lt_top.mpr ⟨hUk_prod.hasFiniteIntegral, hfk_prod.hasFiniteIntegral⟩)
    have hprod_int : Integrable (fun p : ℝ × (Fin n → ℝ) => U (Φ p) k * (Φ p) k)
        ((gaussianReal 0 1).prod νr) :=
      ⟨hprod_meas.aestronglyMeasurable, hprod_fin⟩
    have hint_γ : Integrable (fun z : E => U z k * z k) γ :=
      (hmp_Φ.integrable_comp_emb Φ.measurableEmbedding).mp hprod_int
    refine ⟨hint_γ, ?_⟩
    rw [← hmp_Φ.integral_comp' (fun z : E => U z k * z k),
      ← hmp_Φ.integral_comp' (fun z : E => (fderiv ℝ U z (EuclideanSpace.single k 1)) k),
      integral_prod_symm _ hprod_int, integral_prod_symm _ hfk_prod]
    refine integral_congr_ae ?_
    filter_upwards [h1d_ae] with b hb
    have hlhs : (fun t : ℝ => U (Φ (t, b)) k * (Φ (t, b)) k) = fun t => t * slice b t := by
      ext t
      rw [hΦ_coord t b, ← hslice_eq t b, mul_comm]
    rw [hlhs, hb.2]
  have hinner_eq : (fun z => ⟪U z, z⟫) = fun z => ∑ k : Fin K, U z k * z k := by
    ext z
    simp [PiLp.inner_apply, mul_comm]
  have htrace_eq : (fun z => LinearMap.trace ℝ (EuclideanSpace ℝ (Fin K)) (fderiv ℝ U z).toLinearMap) =
      fun z => ∑ k : Fin K, (fderiv ℝ U z (EuclideanSpace.single k 1)) k := by
    ext z
    exact trace_clm_eq_sum_apply (fderiv ℝ U z)
  refine ⟨?_, ?_⟩
  · rw [hinner_eq]
    exact integrable_finsetSum _ fun k _ => (hcoord k).1
  · rw [hinner_eq, htrace_eq,
      integral_finsetSum _ fun k _ => (hcoord k).1,
      integral_finsetSum _ fun k _ => hU_fderiv_int k]
    exact Finset.sum_congr rfl fun k _ => (hcoord k).2

/-- PSE Theorem 15.4.
K-dimensional standard-normal Stein's lemma, Case (a): globally `L`-Lipschitz `U`. -/
theorem stein_stdGaussian_lipschitz {K : ℕ} {L : ℝ≥0}
    {U : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K)} (hU : LipschitzWith L U) :
    let γ := stdGaussian (EuclideanSpace ℝ (Fin K))
    Integrable (fun z => ⟪U z, z⟫) γ ∧
      (∫ z, ⟪U z, z⟫ ∂γ) =
        ∫ z, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin K)) (fderiv ℝ U z).toLinearMap ∂γ := by
  have hU_cont : Continuous U := hU.continuous
  have hU_int : Integrable (fun z => ‖U z‖) (stdGaussian (EuclideanSpace ℝ (Fin K))) := by
    have hid : Integrable (fun z : EuclideanSpace ℝ (Fin K) => ‖z‖)
        (stdGaussian (EuclideanSpace ℝ (Fin K))) := IsGaussian.integrable_id.norm
    have hdom : Integrable (fun z : EuclideanSpace ℝ (Fin K) => ‖U 0‖ + (L : ℝ) * ‖z‖)
        (stdGaussian (EuclideanSpace ℝ (Fin K))) :=
      (integrable_const ‖U 0‖).fun_add (hid.const_mul (L : ℝ))
    refine hdom.mono' hU_cont.norm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    have hdist := hU.dist_le_mul z 0
    simp only [dist_zero_right] at hdist
    have htri : ‖U z‖ ≤ ‖U 0‖ + ‖U z - U 0‖ := by
      calc ‖U z‖ = ‖U 0 + (U z - U 0)‖ := by abel_nf
        _ ≤ ‖U 0‖ + ‖U z - U 0‖ := norm_add_le _ _
    rw [dist_eq_norm] at hdist
    linarith
  have hU_diff : ∀ᵐ z ∂(stdGaussian (EuclideanSpace ℝ (Fin K))), DifferentiableAt ℝ U z :=
    (stdGaussian_absolutelyContinuous_volume K).ae_le hU.ae_differentiableAt
  have hU_fderiv_int : ∀ k : Fin K,
      Integrable (fun z => (fderiv ℝ U z (EuclideanSpace.single k 1)) k)
        (stdGaussian (EuclideanSpace ℝ (Fin K))) := by
    intro k
    have hm : Measurable (fun z => (fderiv ℝ U z (EuclideanSpace.single k 1)) k) := by
      simpa [clmToMatrix_apply] using measurable_clmToMatrix_fderiv_apply U k k
    refine (integrable_const (L : ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    have h1 : ‖(fderiv ℝ U z (EuclideanSpace.single k 1)) k‖ ≤
        ‖fderiv ℝ U z (EuclideanSpace.single k 1)‖ :=
      PiLp.norm_apply_le _ k
    have h2 : ‖fderiv ℝ U z (EuclideanSpace.single k 1)‖ ≤
        ‖fderiv ℝ U z‖ * ‖(EuclideanSpace.single k (1 : ℝ))‖ :=
      (fderiv ℝ U z).le_opNorm _
    have h3 : ‖(EuclideanSpace.single k (1 : ℝ))‖ = 1 := by simp
    rw [h3, mul_one] at h2
    have h4 : ‖fderiv ℝ U z‖ ≤ (L : ℝ) := norm_fderiv_le_of_lipschitz ℝ hU
    linarith
  have hU_line_AC : ∀ (z₀ : EuclideanSpace ℝ (Fin K)) (k : Fin K) (r : ℝ), 0 ≤ r →
      AbsolutelyContinuousOnInterval (fun s => U (z₀ + s • EuclideanSpace.single k 1) k) 0 r ∧
        AbsolutelyContinuousOnInterval (fun s => U (z₀ + (-s) • EuclideanSpace.single k 1) k) 0 r := by
    intro z₀ k r _
    have hproj_lip : LipschitzWith 1 (fun v : EuclideanSpace ℝ (Fin K) => v k) :=
      (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin K) →L[ℝ] ℝ).lipschitzWith.weaken
        (by
          have h := ContinuousLinearMap.opNorm_le_bound
            (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin K) →L[ℝ] ℝ) zero_le_one
            (fun v => by simpa [one_mul] using PiLp.norm_apply_le v k)
          exact_mod_cast h)
    have hline_pos : LipschitzWith 1 (fun s : ℝ => z₀ + s • EuclideanSpace.single k (1 : ℝ)) := by
      refine LipschitzWith.of_dist_le_mul fun s₁ s₂ => ?_
      simp only [NNReal.coe_one, one_mul, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul,
        norm_smul, PiLp.norm_single, norm_one, mul_one, le_rfl]
    have hline_neg : LipschitzWith 1 (fun s : ℝ => z₀ + (-s) • EuclideanSpace.single k (1 : ℝ)) := by
      refine LipschitzWith.of_dist_le_mul fun s₁ s₂ => ?_
      simp only [NNReal.coe_one, one_mul, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul,
        norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
      rw [show -s₁ - -s₂ = -(s₁ - s₂) from by ring, abs_neg]
    exact ⟨((hproj_lip.comp (hU.comp hline_pos)).lipschitzOnWith).absolutelyContinuousOnInterval,
      ((hproj_lip.comp (hU.comp hline_neg)).lipschitzOnWith).absolutelyContinuousOnInterval⟩
  exact stein_stdGaussian_of_acl hU_cont hU_int hU_diff hU_fderiv_int hU_line_AC

/-- PSE Theorem 15.4.
K-dimensional standard-normal Stein's lemma, Case (b): `ContDiff ℝ 1 U` with `U` and `fderiv U`
integrable in norm. -/
theorem stein_stdGaussian_contDiff {K : ℕ}
    {U : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K)}
    (hU : ContDiff ℝ 1 U)
    (hU_int : Integrable (fun z => ‖U z‖) (stdGaussian (EuclideanSpace ℝ (Fin K))))
    (hfderiv_int : Integrable (fun z => ‖fderiv ℝ U z‖)
      (stdGaussian (EuclideanSpace ℝ (Fin K)))) :
    let γ := stdGaussian (EuclideanSpace ℝ (Fin K))
    Integrable (fun z => ⟪U z, z⟫) γ ∧
      (∫ z, ⟪U z, z⟫ ∂γ) =
        ∫ z, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin K)) (fderiv ℝ U z).toLinearMap ∂γ := by
  have hU_cont : Continuous U := hU.continuous
  have hU_diff_all : Differentiable ℝ U := hU.differentiable one_ne_zero
  have hU_diff : ∀ᵐ z ∂(stdGaussian (EuclideanSpace ℝ (Fin K))), DifferentiableAt ℝ U z :=
    ae_of_all _ fun z => hU_diff_all z
  have hU_fderiv_int : ∀ k : Fin K,
      Integrable (fun z => (fderiv ℝ U z (EuclideanSpace.single k 1)) k)
        (stdGaussian (EuclideanSpace ℝ (Fin K))) := by
    intro k
    have hm : Measurable (fun z => (fderiv ℝ U z (EuclideanSpace.single k 1)) k) := by
      simpa [clmToMatrix_apply] using measurable_clmToMatrix_fderiv_apply U k k
    refine hfderiv_int.mono' hm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    have h1 : ‖(fderiv ℝ U z (EuclideanSpace.single k 1)) k‖ ≤
        ‖fderiv ℝ U z (EuclideanSpace.single k 1)‖ :=
      PiLp.norm_apply_le _ k
    have h2 : ‖fderiv ℝ U z (EuclideanSpace.single k 1)‖ ≤
        ‖fderiv ℝ U z‖ * ‖(EuclideanSpace.single k (1 : ℝ))‖ :=
      (fderiv ℝ U z).le_opNorm _
    have h3 : ‖(EuclideanSpace.single k (1 : ℝ))‖ = 1 := by simp
    rw [h3, mul_one] at h2
    linarith
  have h1d_c1_ac : ∀ φ₁ : ℝ → ℝ, ContDiff ℝ 1 φ₁ → ∀ r : ℝ,
      AbsolutelyContinuousOnInterval φ₁ 0 r := by
    intro φ₁ hφ₁ r
    have hdiff1 : Differentiable ℝ φ₁ := hφ₁.differentiable one_ne_zero
    have hcont_d : Continuous (deriv φ₁) := hφ₁.continuous_deriv le_rfl
    obtain ⟨M, hM⟩ := isCompact_uIcc.exists_bound_of_continuousOn
      (hcont_d.continuousOn : ContinuousOn (deriv φ₁) (uIcc 0 r))
    set Mnn : ℝ≥0 := ⟨max M 0, le_max_right _ _⟩
    have hlip : LipschitzOnWith Mnn φ₁ (uIcc 0 r) :=
      (convex_uIcc 0 r).lipschitzOnWith_of_nnnorm_deriv_le (fun x _ => hdiff1 x) fun x hx => by
        rw [← NNReal.coe_le_coe, coe_nnnorm]
        exact (hM x hx).trans (le_max_left M 0)
    exact hlip.absolutelyContinuousOnInterval
  have hU_line_AC : ∀ (z₀ : EuclideanSpace ℝ (Fin K)) (k : Fin K) (r : ℝ), 0 ≤ r →
      AbsolutelyContinuousOnInterval (fun s => U (z₀ + s • EuclideanSpace.single k 1) k) 0 r ∧
        AbsolutelyContinuousOnInterval (fun s => U (z₀ + (-s) • EuclideanSpace.single k 1) k) 0 r := by
    intro z₀ k r _
    let proj_k : EuclideanSpace ℝ (Fin K) →L[ℝ] ℝ := EuclideanSpace.proj k
    have hc_pos : ContDiff ℝ 1 (fun s : ℝ => proj_k (U (z₀ + s • EuclideanSpace.single k 1))) :=
      proj_k.contDiff.comp (hU.comp (contDiff_const.add (contDiff_id.smul contDiff_const)))
    have hc_neg : ContDiff ℝ 1 (fun s : ℝ => proj_k (U (z₀ + (-s) • EuclideanSpace.single k 1))) :=
      proj_k.contDiff.comp (hU.comp (contDiff_const.add (contDiff_id.neg.smul contDiff_const)))
    exact ⟨h1d_c1_ac _ hc_pos r, h1d_c1_ac _ hc_neg r⟩
  exact stein_stdGaussian_of_acl hU_cont hU_int hU_diff hU_fderiv_int hU_line_AC

/-! ### Part C: General Positive-Definite Covariance `V` via Whitening -/

/-- PSE Theorem 15.4.
General `multivariateGaussian θ V` (`V.PosDef`) Stein's lemma in `K` dimensions, covering both
globally Lipschitz maps `(a)` and `C¹` maps with integrable norm and derivative `(b)`. -/
theorem stein_multivariateGaussian {K : ℕ}
    {V : Matrix (Fin K) (Fin K) ℝ} (hV : V.PosDef)
    (θ : EuclideanSpace ℝ (Fin K))
    {g : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K)}
    (hg : (∃ L : ℝ≥0, LipschitzWith L g) ∨
      (ContDiff ℝ 1 g ∧
        Integrable (fun x => ‖g x‖) (multivariateGaussian θ V) ∧
        Integrable (fun x => ‖fderiv ℝ g x‖) (multivariateGaussian θ V))) :
    let N := multivariateGaussian θ V
    let Vinv := Matrix.toEuclideanCLM (𝕜 := ℝ) V⁻¹
    Integrable (fun x => ⟪g x, Vinv (x - θ)⟫) N ∧
      (∫ x, ⟪g x, Vinv (x - θ)⟫ ∂N) =
        ∫ x, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin K)) (fderiv ℝ g x).toLinearMap ∂N := by
  classical
  intro N Vinv
  let γ := stdGaussian (EuclideanSpace ℝ (Fin K))
  set B : Matrix (Fin K) (Fin K) ℝ := CFC.sqrt V with hB_def
  have hV_nn : 0 ≤ V := hV.posSemidef.nonneg
  have hB_sa : IsSelfAdjoint B := (CFC.sqrt_nonneg V).isSelfAdjoint
  have hBB : B * B = V := CFC.sqrt_mul_sqrt_self V
  have hB_unit : IsUnit B :=
    CFC.isUnit_sqrt_iff_isStrictlyPositive.mpr hV.isStrictlyPositive
  have hBdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB_unit
  have hBl : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B hBdet
  have hBr : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B hBdet
  set A : Matrix (Fin K) (Fin K) ℝ := B⁻¹ with hA_def
  have hA_sa : IsSelfAdjoint A := by
    change star A = A
    rw [hA_def, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_nonsing_inv,
      ← Matrix.star_eq_conjTranspose, hB_sa]
  have hAA : A * A = V⁻¹ := by rw [hA_def, ← Matrix.mul_inv_rev, hBB]
  let LB : EuclideanSpace ℝ (Fin K) →L[ℝ] EuclideanSpace ℝ (Fin K) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) B
  let LA : EuclideanSpace ℝ (Fin K) →L[ℝ] EuclideanSpace ℝ (Fin K) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) A
  set_option backward.isDefEq.respectTransparency false in
  have hLA_sa : IsSelfAdjoint LA := hA_sa.map (Matrix.toEuclideanCLM (𝕜 := ℝ))
  have hLALB : LA.comp LB = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin K)) := by
    change LA * LB = 1
    dsimp only [LA, LB]
    rw [← map_mul, hA_def, hBl, map_one]
  have hLBLA : LB.comp LA = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin K)) := by
    change LB * LA = 1
    dsimp only [LA, LB]
    rw [← map_mul, hA_def, hBr, map_one]
  have hLALA : LA.comp LA = Vinv := by
    change LA * LA = Vinv
    dsimp only [LA, Vinv]
    rw [← map_mul, hAA]
  let eLin : EuclideanSpace ℝ (Fin K) ≃L[ℝ] EuclideanSpace ℝ (Fin K) :=
    ContinuousLinearEquiv.equivOfInverse LB LA
      (fun z => congrArg (fun f : EuclideanSpace ℝ (Fin K) →L[ℝ] EuclideanSpace ℝ (Fin K) => f z) hLALB)
      (fun x => congrArg (fun f : EuclideanSpace ℝ (Fin K) →L[ℝ] EuclideanSpace ℝ (Fin K) => f x) hLBLA)
  let ψ : EuclideanSpace ℝ (Fin K) ≃ᵐ EuclideanSpace ℝ (Fin K) :=
    eLin.toHomeomorph.toMeasurableEquiv.trans (MeasurableEquiv.addLeft θ)
  have hψ_apply : ∀ z : EuclideanSpace ℝ (Fin K), ψ z = θ + LB z := fun _ => rfl
  have hmp_ψ : MeasurePreserving ψ γ N := by
    refine ⟨ψ.measurable, ?_⟩
    rw [show N = multivariateGaussian θ V from rfl, multivariateGaussian, ← hB_def]
    rfl
  let U : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K) := fun z => LA (g (ψ z))
  have hinner_pt : ∀ z : EuclideanSpace ℝ (Fin K), ⟪U z, z⟫ = ⟪g (ψ z), Vinv (ψ z - θ)⟫ := by
    intro z
    dsimp only [U]
    have h1 := ContinuousLinearMap.adjoint_inner_left LA z (g (ψ z))
    rw [hLA_sa.adjoint_eq] at h1
    rw [h1, hψ_apply z, add_sub_cancel_left]
    have h2 : LA z = Vinv (LB z) := by
      calc LA z = LA ((LA.comp LB) z) := by rw [hLALB]; rfl
        _ = (LA.comp LA) (LB z) := rfl
        _ = Vinv (LB z) := by rw [hLALA]
    rw [h2]
  have htrace_pt : ∀ z : EuclideanSpace ℝ (Fin K), DifferentiableAt ℝ g (ψ z) →
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin K)) (fderiv ℝ U z).toLinearMap =
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin K)) (fderiv ℝ g (ψ z)).toLinearMap := by
    intro z hgd
    have hψ_fderiv : HasFDerivAt ψ LB z := by
      change HasFDerivAt (fun z => θ + LB z) LB z
      simpa using LB.hasFDerivAt.const_add θ
    have hU_fderiv : HasFDerivAt U (LA.comp ((fderiv ℝ g (ψ z)).comp LB)) z :=
      LA.hasFDerivAt.comp z (hgd.hasFDerivAt.comp z hψ_fderiv)
    rw [hU_fderiv.fderiv]
    change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin K))
      (LA.toLinearMap ∘ₗ ((fderiv ℝ g (ψ z)).toLinearMap ∘ₗ LB.toLinearMap)) = _
    rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc]
    have hBL : LB.toLinearMap ∘ₗ LA.toLinearMap = LinearMap.id :=
      congrArg ContinuousLinearMap.toLinearMap hLBLA
    rw [hBL, LinearMap.comp_id]
  have hstein_U :
      (Integrable (fun z => ⟪U z, z⟫) γ ∧
        (∫ z, ⟪U z, z⟫ ∂γ) =
          ∫ z, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin K)) (fderiv ℝ U z).toLinearMap ∂γ) ∧
      (∀ᵐ z ∂γ, DifferentiableAt ℝ g (ψ z)) := by
    rcases hg with ⟨L, hLip⟩ | ⟨hC1, hg_int, hfg_int⟩
    · have hU_lip : LipschitzWith (‖LA‖₊ * (L * ‖LB‖₊)) U := by
        have hψ_lip : LipschitzWith ‖LB‖₊ ψ := by
          refine LipschitzWith.of_dist_le_mul fun z₁ z₂ => ?_
          rw [hψ_apply, hψ_apply, dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← map_sub]
          exact LB.le_opNorm (z₁ - z₂)
        exact LA.lipschitzWith.comp (hLip.comp hψ_lip)
      have hU_diff_γ : ∀ᵐ z ∂γ, DifferentiableAt ℝ U z :=
        (stdGaussian_absolutelyContinuous_volume K).ae_le hU_lip.ae_differentiableAt
      have hg_diff_ψ : ∀ᵐ z ∂γ, DifferentiableAt ℝ g (ψ z) := by
        filter_upwards [hU_diff_γ] with z hzU
        have hg_eq : g = fun x : EuclideanSpace ℝ (Fin K) => LB (U (LA (x - θ))) := by
          funext x
          dsimp only [U]
          rw [hψ_apply]
          have h1 : LB (LA (x - θ)) = x - θ :=
            congrArg (fun f : EuclideanSpace ℝ (Fin K) →L[ℝ] EuclideanSpace ℝ (Fin K) => f (x - θ)) hLBLA
          have h2 : θ + (x - θ) = x := by abel
          rw [h1, h2]
          exact (congrArg (fun f : EuclideanSpace ℝ (Fin K) →L[ℝ] EuclideanSpace ℝ (Fin K) => f (g x)) hLBLA).symm
        have hψ_inv : LA (ψ z - θ) = z := by
          rw [hψ_apply z, add_sub_cancel_left]
          exact congrArg (fun f : EuclideanSpace ℝ (Fin K) →L[ℝ] EuclideanSpace ℝ (Fin K) => f z) hLALB
        rw [hg_eq]
        have hd_inner : DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin K) => LA (x - θ)) (ψ z) :=
          DifferentiableAt.comp (g := LA) (f := fun x => x - θ) (ψ z)
            LA.differentiableAt (differentiableAt_id.sub_const θ)
        have hd_U_at : DifferentiableAt ℝ U (LA (ψ z - θ)) := by rwa [hψ_inv]
        have hd_comp1 : DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin K) => U (LA (x - θ))) (ψ z) :=
          DifferentiableAt.comp (g := U) (f := fun x => LA (x - θ)) (ψ z) hd_U_at hd_inner
        exact DifferentiableAt.comp (g := LB) (f := fun x => U (LA (x - θ))) (ψ z)
          LB.differentiableAt hd_comp1
      exact ⟨stein_stdGaussian_lipschitz hU_lip, hg_diff_ψ⟩
    · have hU_c1 : ContDiff ℝ 1 U :=
        LA.contDiff.comp (hC1.comp (contDiff_const.add LB.contDiff))
      have hg_comp_int : Integrable (fun z : EuclideanSpace ℝ (Fin K) => ‖g (ψ z)‖) γ :=
        (hmp_ψ.integrable_comp_emb ψ.measurableEmbedding).mpr hg_int
      have hU_int : Integrable (fun z : EuclideanSpace ℝ (Fin K) => ‖U z‖) γ := by
        refine (hg_comp_int.const_mul ‖LA‖).mono' hU_c1.continuous.norm.aestronglyMeasurable
          (ae_of_all _ fun z => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        exact LA.le_opNorm (g (ψ z))
      have hfg_comp_int : Integrable (fun z : EuclideanSpace ℝ (Fin K) => ‖fderiv ℝ g (ψ z)‖) γ :=
        (hmp_ψ.integrable_comp_emb ψ.measurableEmbedding).mpr hfg_int
      have hgd_all : Differentiable ℝ g := hC1.differentiable one_ne_zero
      have hfU_int : Integrable (fun z : EuclideanSpace ℝ (Fin K) => ‖fderiv ℝ U z‖) γ := by
        have hcont_fU : Continuous (fun z : EuclideanSpace ℝ (Fin K) => ‖fderiv ℝ U z‖) :=
          (hU_c1.continuous_fderiv one_ne_zero).norm
        refine (hfg_comp_int.const_mul (‖LA‖ * ‖LB‖)).mono' hcont_fU.aestronglyMeasurable
          (ae_of_all _ fun z => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        have hψ_fd : HasFDerivAt ψ LB z := by
          change HasFDerivAt (fun z => θ + LB z) LB z
          simpa using LB.hasFDerivAt.const_add θ
        have hU_fd : HasFDerivAt U (LA.comp ((fderiv ℝ g (ψ z)).comp LB)) z :=
          LA.hasFDerivAt.comp z ((hgd_all (ψ z)).hasFDerivAt.comp z hψ_fd)
        rw [hU_fd.fderiv]
        calc
          ‖LA.comp ((fderiv ℝ g (ψ z)).comp LB)‖
            ≤ ‖LA‖ * ‖(fderiv ℝ g (ψ z)).comp LB‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ ‖LA‖ * (‖fderiv ℝ g (ψ z)‖ * ‖LB‖) :=
              mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
          _ = (‖LA‖ * ‖LB‖) * ‖fderiv ℝ g (ψ z)‖ := by ring
      exact ⟨stein_stdGaussian_contDiff hU_c1 hU_int hfU_int,
        ae_of_all _ fun z => hgd_all (ψ z)⟩
  have hint_N : Integrable (fun x : EuclideanSpace ℝ (Fin K) => ⟪g x, Vinv (x - θ)⟫) N := by
    rw [← hmp_ψ.integrable_comp_emb ψ.measurableEmbedding]
    refine hstein_U.1.1.congr (ae_of_all _ fun z => ?_)
    exact hinner_pt z
  refine ⟨hint_N, ?_⟩
  rw [← hmp_ψ.integral_comp' (fun x : EuclideanSpace ℝ (Fin K) => ⟪g x, Vinv (x - θ)⟫),
    ← hmp_ψ.integral_comp' (fun x : EuclideanSpace ℝ (Fin K) =>
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin K)) (fderiv ℝ g x).toLinearMap)]
  have hlhs : (fun z : EuclideanSpace ℝ (Fin K) => ⟪g (ψ z), Vinv (ψ z - θ)⟫) = fun z => ⟪U z, z⟫ := by
    ext z; exact (hinner_pt z).symm
  have hrhs_ae :
      (fun z : EuclideanSpace ℝ (Fin K) =>
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin K)) (fderiv ℝ U z).toLinearMap) =ᵐ[γ]
      fun z => LinearMap.trace ℝ (EuclideanSpace ℝ (Fin K)) (fderiv ℝ g (ψ z)).toLinearMap :=
    hstein_U.2.mono fun z hz => htrace_pt z hz
  rw [hlhs, hstein_U.1.2]
  exact integral_congr_ae hrhs_ae

end Hansen_PSE.Common
