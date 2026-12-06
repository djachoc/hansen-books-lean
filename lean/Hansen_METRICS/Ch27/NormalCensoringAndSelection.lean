import Hansen_PSE.Ch05.UnivariateNormalAndMills
import Hansen_PSE.Common.Stein
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Prod

/-! # ECON Chapter 27: Normal Censoring and Sample Selection -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open Hansen_PSE.Ch05
open scoped ENNReal NNReal ProbabilityTheory InnerProductSpace Topology Matrix

noncomputable section

namespace Hansen_METRICS.Ch27

private theorem condExp_independent_integral
    {Ω S U : Type*} [m₀ : MeasurableSpace Ω] [mS : MeasurableSpace S] [MeasurableSpace U]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → S} {u : Ω → U} {F : S × U → ℝ}
    (hX : Measurable X) (hu : Measurable u) (hInd : X ⟂ᵢ[μ] u) (hF : Measurable F)
    (hFint : Integrable (fun ω => F (X ω, u ω)) μ) :
    μ[(fun ω => F (X ω, u ω)) | mS.comap X] =ᵐ[μ]
      fun ω => ∫ v, F (X ω, v) ∂(μ.map u) := by
  let η := μ.map X
  let ν := μ.map u
  have : IsProbabilityMeasure η := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2
    inferInstance
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hu.aemeasurable).2
    inferInstance
  have hm : mS.comap X ≤ m₀ := hX.comap_le
  have hJoint : μ.map (fun ω => (X ω, u ω)) = η.prod ν :=
    hInd.map_prod_eq_prod_map_map hX.aemeasurable hu.aemeasurable
  have hProd : Integrable F (η.prod ν) := hJoint ▸
    (integrable_map_measure hF.aestronglyMeasurable (hX.prodMk hu).aemeasurable).2 hFint
  let G := fun x => ∫ v, F (x, v) ∂ν
  have hG : StronglyMeasurable G := hF.stronglyMeasurable.integral_prod_right'
  have hGInt : Integrable (G ∘ X) μ := hProd.integral_prod_left.comp_measurable hX
  change μ[(fun ω => F (X ω, u ω)) | mS.comap X] =ᵐ[μ] G ∘ X
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hFint (fun _ _ _ => hGInt.integrableOn)
    (fun s hs _ => ?_) ((hG.measurable.comp (comap_measurable X)).stronglyMeasurable.aestronglyMeasurable)
  obtain ⟨A, hA, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
  let H := (Prod.fst ⁻¹' A).indicator F
  have hA' : MeasurableSet (Prod.fst ⁻¹' A : Set (S × U)) := measurable_fst hA
  have hH : Measurable H := hF.indicator hA'
  have hHInt : Integrable H (η.prod ν) := hProd.indicator hA'
  have hSlice (x : S) : ∫ v, H (x, v) ∂ν = A.indicator G x := by
    by_cases hx : x ∈ A
    · have hPoint (v : U) : H (x, v) = F (x, v) :=
        indicator_of_mem (show (x, v) ∈ Prod.fst ⁻¹' A from hx) F
      simp only [hPoint, indicator_of_mem hx, G]
    · have hPoint (v : U) : H (x, v) = 0 :=
        indicator_of_notMem (show (x, v) ∉ Prod.fst ⁻¹' A from hx) F
      simp only [hPoint, indicator_of_notMem hx, integral_zero]
  calc
    (∫ ω in X ⁻¹' A, (G ∘ X) ω ∂μ) = ∫ x, A.indicator G x ∂η := by
      rw [integral_map hX.aemeasurable (hG.measurable.indicator hA).aestronglyMeasurable,
        ← integral_indicator (hX hA)]
      rfl
    _ = ∫ z, H z ∂(η.prod ν) := by
      rw [integral_prod H hHInt]
      exact integral_congr_ae (Eventually.of_forall fun x => (hSlice x).symm)
    _ = ∫ ω in X ⁻¹' A, F (X ω, u ω) ∂μ := by
      rw [← hJoint, integral_map (hX.prodMk hu).aemeasurable hH.aestronglyMeasurable,
        ← integral_indicator (hX hA)]
      rfl

private lemma standard_cdf_reflection (t : ℝ) : stdNormalCDF (-t) = 1 - stdNormalCDF t := by
  have h := (result_5_2_standard_normal_symmetry (-t)).2
  change stdNormalCDF (-t) = 1 - stdNormalCDF (-(-t)) at h
  rwa [neg_neg] at h

private lemma standard_pdf_reflection (t : ℝ) : stdNormalPDF (-t) = stdNormalPDF t :=
  (result_5_2_standard_normal_symmetry t).1

private lemma mills_shift_pos (t : ℝ) : 0 < t + invMills t := by
  have h := (theorem_5_7.2.2.2.2.2.2.1 t).2.2
  have hProd : 0 < invMills t * (t + invMills t) := by
    rw [neg_mul] at h
    linarith
  exact pos_of_mul_pos_right hProd (theorem_5_7.2.1 t).le

/-- ECON Result (27.3 censored and truncated conditional means).
The conditional mean of a normal response censored at zero. -/
def censoredNormalMean (v : ℝ≥0) (a : ℝ) : ℝ :=
  let σ := Real.sqrt (v : ℝ)
  a * stdNormalCDF (a / σ) + σ * stdNormalPDF (a / σ)

private theorem fixed_censoring (v : ℝ≥0) (hv : v ≠ 0) (a : ℝ) :
    let σ := Real.sqrt (v : ℝ)
    let ν := gaussianReal 0 v
    ν.real {u | a + u < 0} = stdNormalCDF (-a / σ) ∧
    ν.real {u | 0 < a + u} = stdNormalCDF (a / σ) ∧
    (∫ u, max (a + u) 0 ∂ν) = censoredNormalMean v a ∧
    censoredNormalMean v a = stdNormalCDF (a / σ) * (a + σ * invMills (a / σ)) := by
  dsimp only
  let σ := Real.sqrt (v : ℝ)
  let ν := gaussianReal 0 v
  have hL : HasLaw (fun u : ℝ => a + u) (gaussianReal a v) ν := by
    refine ⟨(measurable_const.add measurable_id).aemeasurable, ?_⟩
    dsimp [ν]
    rw [gaussianReal_map_const_add, zero_add]
  have h := theorem_5_8 hv (0 : ℝ) hL
  dsimp only at h
  rw [zero_sub] at h
  have hRef : stdNormalCDF (-a / σ) = 1 - stdNormalCDF (a / σ) := by
    rw [neg_div, standard_cdf_reflection]
  have hPdf : stdNormalPDF (-a / σ) = stdNormalPDF (a / σ) := by
    rw [neg_div, standard_pdf_reflection]
  refine ⟨h.1, ?_, ?_, ?_⟩
  · rw [h.2.1, hRef, sub_sub_cancel]
  · have hMax : (fun u : ℝ => max (a + u) 0) =
        {u | 0 < a + u}.indicator (fun u => a + u) := by
      funext u
      by_cases hu : u ∈ {t : ℝ | 0 < a + t}
      · rw [max_eq_left (le_of_lt (show 0 < a + u from hu)), indicator_of_mem hu]
      · rw [max_eq_right (le_of_not_gt (show ¬ 0 < a + u from hu)), indicator_of_notMem hu]
    have hMeas : MeasurableSet {u : ℝ | 0 < a + u} :=
      measurableSet_lt measurable_const (measurable_const.add measurable_id)
    rw [hMax]
    change (∫ u, {t : ℝ | 0 < a + t}.indicator (fun t => a + t) u ∂ν) = _
    rw [integral_indicator hMeas]
    unfold censoredNormalMean
    rw [h.2.2.2.1, hRef, sub_sub_cancel, hPdf]
  · let p := stdNormalCDF (a / σ)
    have hp : p ≠ 0 := (stdNormalCDF_pos _).ne'
    change a * p + σ * stdNormalPDF (a / σ) =
      p * (a + σ * (stdNormalPDF (a / σ) / p))
    field_simp [hp]

private lemma censoring_order (v : ℝ≥0) (hv : v ≠ 0) (a : ℝ) :
    a < censoredNormalMean v a ∧
    censoredNormalMean v a < a + Real.sqrt (v : ℝ) * invMills (a / Real.sqrt (v : ℝ)) := by
  let σ := Real.sqrt (v : ℝ)
  let t := a / σ
  have hvPos : 0 < (v : ℝ) :=
    lt_of_le_of_ne v.coe_nonneg (Ne.symm (NNReal.coe_ne_zero.mpr hv))
  have hσ : 0 < σ := Real.sqrt_pos.mpr hvPos
  have ha : σ * t = a := by
    dsimp [t]
    field_simp
  have hSharp : 0 < a + σ * invMills t := by
    rw [← ha]
    simpa only [mul_add] using mul_pos hσ (mills_shift_pos t)
  have hMean : censoredNormalMean v a = stdNormalCDF t * (a + σ * invMills t) :=
    (fixed_censoring v hv a).2.2.2
  constructor
  · have hMills : stdNormalPDF t = (1 - stdNormalCDF t) * invMills (-t) := by
      rw [theorem_5_7.1 t]
      field_simp [(sub_pos.mpr (stdNormalCDF_lt_one t)).ne']
    have hDelta : 0 < σ * (1 - stdNormalCDF t) * (-t + invMills (-t)) :=
      mul_pos (mul_pos hσ (sub_pos.mpr (stdNormalCDF_lt_one t))) (mills_shift_pos (-t))
    change a < a * stdNormalCDF t + σ * stdNormalPDF t
    rw [hMills, ← ha]
    nlinarith only [hDelta]
  · rw [hMean]
    exact mul_lt_of_lt_one_left hSharp (stdNormalCDF_lt_one t)

/-- ECON Result (27.3 censored and truncated conditional means).
Under independent Gaussian noise, the conditional probability of a censored
latent response and the conditional first moment have their normal formulas.
The latent, censored, and upper-truncated means are strictly ordered. -/
theorem result_27_3_censored_truncated_conditional_means
    {Ω S : Type*} [MeasurableSpace Ω] [mS : MeasurableSpace S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → S} {e : Ω → ℝ}
    (hX : Measurable X) (he : Measurable e) (hInd : X ⟂ᵢ[μ] e)
    (v : ℝ≥0) (hv : v ≠ 0) (hLaw : HasLaw e (gaussianReal 0 v) μ)
    (m : S → ℝ) (hm : Measurable m) (hM : Integrable (m ∘ X) μ) :
    let σ := Real.sqrt (v : ℝ)
    let a := m ∘ X
    let Ystar := fun ω => a ω + e ω
    (μ[{ω | Ystar ω < 0}.indicator (fun _ => (1 : ℝ)) | mS.comap X] =ᵐ[μ]
      fun ω => stdNormalCDF (-a ω / σ)) ∧
    (μ[{ω | 0 < Ystar ω}.indicator (fun _ => (1 : ℝ)) | mS.comap X] =ᵐ[μ]
      fun ω => stdNormalCDF (a ω / σ)) ∧
    (μ[(fun ω => max (Ystar ω) 0) | mS.comap X] =ᵐ[μ] fun ω => censoredNormalMean v (a ω)) ∧
    (μ[{ω | 0 < Ystar ω}.indicator Ystar | mS.comap X] =ᵐ[μ]
      fun ω => stdNormalCDF (a ω / σ) * (a ω + σ * invMills (a ω / σ))) ∧
    (∀ x, m x < censoredNormalMean v (m x) ∧
      censoredNormalMean v (m x) < m x + σ * invMills (m x / σ)) := by
  let latent : S × ℝ → ℝ := fun p => m p.1 + p.2
  have hl : Measurable latent := (hm.comp measurable_fst).add measurable_snd
  let below : S × ℝ → ℝ := {p | latent p < 0}.indicator (fun _ => 1)
  let above : S × ℝ → ℝ := {p | 0 < latent p}.indicator (fun _ => 1)
  let capped : S × ℝ → ℝ := fun p => max (latent p) 0
  have hbelow : MeasurableSet {p | latent p < 0} := measurableSet_lt hl measurable_const
  have habove : MeasurableSet {p | 0 < latent p} := measurableSet_lt measurable_const hl
  have hJ : Measurable (fun ω => (X ω, e ω)) := hX.prodMk he
  have hBelowInt : Integrable (fun ω => below (X ω, e ω)) μ :=
    (integrable_const (1 : ℝ)).indicator (hJ hbelow)
  have hAboveInt : Integrable (fun ω => above (X ω, e ω)) μ :=
    (integrable_const (1 : ℝ)).indicator (hJ habove)
  have heInt : Integrable e μ := by
    apply Integrable.comp_measurable (f := e) (g := id) _ he
    rw [hLaw.map_eq]
    exact IsGaussian.integrable_id
  have hLInt : Integrable (fun ω => latent (X ω, e ω)) μ := hM.add heInt
  have hCInt : Integrable (fun ω => capped (X ω, e ω)) μ := hLInt.norm.mono'
    ((hl.max measurable_const).comp hJ).aestronglyMeasurable (Eventually.of_forall fun ω => by
      dsimp [capped]
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self _) (abs_nonneg _))
  have hEq (ω : Ω) : max (latent (X ω, e ω)) 0 =
      {t | 0 < latent (X t, e t)}.indicator (fun t => latent (X t, e t)) ω := by
    by_cases hω : ω ∈ {t | 0 < latent (X t, e t)}
    · rw [max_eq_left (le_of_lt (show 0 < latent (X ω, e ω) from hω)), indicator_of_mem hω]
    · rw [max_eq_right (le_of_not_gt (show ¬ 0 < latent (X ω, e ω) from hω)),
        indicator_of_notMem hω]
  have hB := condExp_independent_integral hX he hInd (measurable_const.indicator hbelow) hBelowInt
  have hA := condExp_independent_integral hX he hInd (measurable_const.indicator habove) hAboveInt
  have hC := condExp_independent_integral hX he hInd (hl.max measurable_const) hCInt
  have hB' : (μ[(fun ω => below (X ω, e ω)) | mS.comap X] =ᵐ[μ]
      fun ω => stdNormalCDF (-m (X ω) / Real.sqrt (v : ℝ))) := hB.trans (Eventually.of_forall fun ω => by
    change (∫ t, below (X ω,t) ∂(μ.map e)) = _
    rw [hLaw.map_eq]
    let a := m (X ω)
    have hSlice : (fun t => below (X ω,t)) = {t | a + t < 0}.indicator (fun _ => 1) := by
      funext t
      rfl
    have hMeas : MeasurableSet {t : ℝ | a + t < 0} :=
      measurableSet_lt (measurable_const.add measurable_id) measurable_const
    rw [hSlice]
    change (∫ t, {s : ℝ | a + s < 0}.indicator (fun _ => (1 : ℝ)) t ∂(gaussianReal 0 v)) = _
    rw [integral_indicator hMeas, setIntegral_const, smul_eq_mul, mul_one]
    exact (fixed_censoring v hv a).1)
  have hA' : (μ[(fun ω => above (X ω, e ω)) | mS.comap X] =ᵐ[μ]
      fun ω => stdNormalCDF (m (X ω) / Real.sqrt (v : ℝ))) := hA.trans (Eventually.of_forall fun ω => by
    change (∫ t, above (X ω,t) ∂(μ.map e)) = _
    rw [hLaw.map_eq]
    let a := m (X ω)
    have hSlice : (fun t => above (X ω,t)) = {t | 0 < a + t}.indicator (fun _ => 1) := by
      funext t
      rfl
    have hMeas : MeasurableSet {t : ℝ | 0 < a + t} :=
      measurableSet_lt measurable_const (measurable_const.add measurable_id)
    rw [hSlice]
    change (∫ t, {s : ℝ | 0 < a + s}.indicator (fun _ => (1 : ℝ)) t ∂(gaussianReal 0 v)) = _
    rw [integral_indicator hMeas, setIntegral_const, smul_eq_mul, mul_one]
    exact (fixed_censoring v hv a).2.1)
  have hC' : (μ[(fun ω => capped (X ω, e ω)) | mS.comap X] =ᵐ[μ]
      fun ω => censoredNormalMean v (m (X ω))) := hC.trans (Eventually.of_forall fun ω => by
    change (∫ t, capped (X ω,t) ∂(μ.map e)) = _
    rw [hLaw.map_eq]
    exact (fixed_censoring v hv (m (X ω))).2.2.1)
  refine ⟨hB', hA', hC', ?_, fun x => censoring_order v hv (m x)⟩
  exact ((condExp_congr_ae (m := mS.comap X) (Eventually.of_forall hEq)).symm.trans hC').trans
    (Eventually.of_forall fun ω => (fixed_censoring v hv (m (X ω))).2.2.2)

/-- ECON Result (27.3 censored and truncated conditional means). Marginal effects: the
censored mean has derivative `Φ(a/σ) ∈ (0,1)` in the index `a`, and the truncated mean
`a + σ λ(a/σ)` has derivative `1 + λ'(a/σ) = 1 - λ(a/σ)(a/σ + λ(a/σ)) ∈ (0,1)`. -/
theorem result_27_3_censored_truncated_conditional_means_marginal
    (v : ℝ≥0) (hv : v ≠ 0) (a : ℝ) :
    let σ := Real.sqrt (v : ℝ)
    let z := a / σ
    HasDerivAt (censoredNormalMean v) (stdNormalCDF z) a ∧
      0 < stdNormalCDF z ∧ stdNormalCDF z < 1 ∧
      HasDerivAt (fun t => t + σ * invMills (t / σ)) (1 - invMills z * (z + invMills z)) a ∧
      0 < 1 - invMills z * (z + invMills z) ∧ 1 - invMills z * (z + invMills z) < 1 := by
  intro σ z
  have hv0 : 0 < (v : ℝ) :=
    lt_of_le_of_ne v.coe_nonneg (Ne.symm (NNReal.coe_ne_zero.mpr hv))
  have hσ : σ ≠ 0 := (Real.sqrt_pos.mpr hv0).ne'
  have hScale : HasDerivAt (fun t : ℝ => t / σ) (1 / σ) a :=
    (hasDerivAt_id a).div_const σ
  have hD := theorem_5_7.2.2.2.2.2.2.1 z
  refine ⟨?_, stdNormalCDF_pos z, stdNormalCDF_lt_one z, ?_, by linarith [hD.2.1],
    by linarith [hD.2.2]⟩
  · have hCDF := (hasDerivAt_stdNormalCDF (a / σ)).scomp a hScale
    have hPDF := (hasDerivAt_stdNormalPDF' (a / σ)).scomp a hScale
    have hCalc := ((hasDerivAt_id a).mul hCDF).add (hPDF.const_mul σ)
    refine hCalc.congr_deriv ?_
    change (1 * stdNormalCDF (a / σ) + a * ((1 / σ) * stdNormalPDF (a / σ))) +
      σ * ((1 / σ) * (-(a / σ) * stdNormalPDF (a / σ))) = stdNormalCDF (a / σ)
    field_simp [hσ]
    ring
  · have hM := (hD.1.scomp a hScale).const_mul σ
    have hCalc := (hasDerivAt_id a).add hM
    refine hCalc.congr_deriv ?_
    change 1 + σ * ((1 / σ) * (-invMills (a / σ) * (a / σ + invMills (a / σ)))) =
      1 - invMills (a / σ) * (a / σ + invMills (a / σ))
    field_simp [hσ]
    ring

private lemma standard_upper_tail {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {u : Ω → ℝ}
    (hu : HasLaw u (gaussianReal 0 1) μ) (b : ℝ) :
    μ.real {ω | -b < u ω} = stdNormalCDF b ∧
      (∫ ω in {ω | -b < u ω}, u ω ∂μ) = stdNormalPDF b := by
  have h := theorem_5_8 (by norm_num : (1 : ℝ≥0) ≠ 0) (-b) hu
  dsimp only at h
  simp only [NNReal.coe_one, Real.sqrt_one, sub_zero, div_one, zero_mul, zero_add, one_mul] at h
  exact ⟨h.2.1.trans (by rw [standard_cdf_reflection, sub_sub_cancel]),
    h.2.2.2.1.trans (standard_pdf_reflection b)⟩

private lemma normal_second_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u : Ω → ℝ} {a : ℝ} {v : ℝ≥0} (hU : HasLaw u (gaussianReal a v) μ) :
    MemLp u 2 μ := by
  have h := memLp_id_gaussianReal (μ := a) (v := v) (p := 2)
  rw [← hU.map_eq] at h
  exact (memLp_map_measure_iff measurable_id.aestronglyMeasurable hU.aemeasurable).mp h

private lemma standard_mean_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u : Ω → ℝ} (hU : HasLaw u (gaussianReal 0 1) μ) :
    (∫ ω, u ω ∂μ) = 0 := by
  calc
    _ = ∫ t : ℝ, t ∂(μ.map u) := (integral_map hU.aemeasurable
      (measurable_id.aestronglyMeasurable)).symm
    _ = _ := by rw [hU.map_eq, integral_id_gaussianReal]

private theorem selection_moment
    {Ω S : Type*} [MeasurableSpace Ω] [mS : MeasurableSpace S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {W : Ω → S} {e u : Ω → ℝ}
    (hW : Measurable W) (he : Measurable e) (hu : Measurable u)
    (hInd : W ⟂ᵢ[μ] (fun ω => (e ω, u ω))) (hU : HasLaw u (gaussianReal 0 1) μ)
    (m g : S → ℝ) (hm : Measurable m) (hg : Measurable g)
    (hEI : Integrable e μ) (hMI : Integrable (m ∘ W) μ) :
    μ[{ω | -g (W ω) < u ω}.indicator (fun ω => m (W ω) + e ω) | mS.comap W] =ᵐ[μ]
      fun ω => stdNormalCDF (g (W ω)) * m (W ω) + ∫ t in {t | -g (W ω) < u t}, e t ∂μ := by
  let cut : Set (S × (ℝ × ℝ)) := {p | -g p.1 < p.2.2}
  let val : S × (ℝ × ℝ) → ℝ := fun p => m p.1 + p.2.1
  let F := cut.indicator val
  have hCut : MeasurableSet cut :=
    measurableSet_lt (hg.comp measurable_fst).neg (measurable_snd.comp measurable_snd)
  have hVal : Measurable val := (hm.comp measurable_fst).add (measurable_fst.comp measurable_snd)
  have hJoint := hW.prodMk (he.prodMk hu)
  have hF : Measurable F := hVal.indicator hCut
  have hFI : Integrable (fun ω => F (W ω, (e ω, u ω))) μ :=
    (hMI.add hEI).indicator (hJoint hCut)
  refine (condExp_independent_integral hW (he.prodMk hu) hInd hF hFI).trans
    (Eventually.of_forall fun ω => ?_)
  let a := m (W ω)
  let b := g (W ω)
  let T := {τ | -b < u τ}
  have hT : MeasurableSet T := measurableSet_lt measurable_const hu
  have hMap (v : ℝ × ℝ) : F (W ω, v) =
      {s : ℝ × ℝ | -b < s.2}.indicator (fun s => a + s.1) v := by
    rfl
  have hmF : Measurable (fun v : ℝ × ℝ => F (W ω, v)) :=
    hF.comp (measurable_const.prodMk measurable_id)
  have hEq : (fun τ => F (W ω, (e τ, u τ))) =
      T.indicator (fun _ => a) + T.indicator e := by
    funext τ
    rw [hMap]
    by_cases ht : τ ∈ T
    · have hp : (e τ, u τ) ∈ {s : ℝ × ℝ | -b < s.2} := ht
      rw [Pi.add_apply, indicator_of_mem hp, indicator_of_mem ht, indicator_of_mem ht]
    · have hp : (e τ, u τ) ∉ {s : ℝ × ℝ | -b < s.2} := ht
      rw [Pi.add_apply, indicator_of_notMem hp, indicator_of_notMem ht, indicator_of_notMem ht, add_zero]
  change (∫ v, F (W ω, v) ∂(μ.map fun τ => (e τ, u τ))) =
    stdNormalCDF b * a + (∫ τ in T, e τ ∂μ)
  rw [integral_map (he.prodMk hu).aemeasurable hmF.aestronglyMeasurable, hEq]
  change (∫ τ, T.indicator (fun _ => a) τ + T.indicator e τ ∂μ) = _
  rw [integral_add ((integrable_const a).indicator hT) (hEI.indicator hT),
    integral_indicator hT, integral_indicator hT, setIntegral_const, smul_eq_mul,
    show μ.real T = stdNormalCDF b from (standard_upper_tail hU b).1]

private theorem selection_projection
    {Ω S : Type*} [MeasurableSpace Ω] [mS : MeasurableSpace S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {W : Ω → S} {e u : Ω → ℝ}
    (hW : Measurable W) (he : Measurable e) (hu : Measurable u)
    (hInd : W ⟂ᵢ[μ] (fun ω => (e ω, u ω))) (hU : HasLaw u (gaussianReal 0 1) μ)
    (m g : S → ℝ) (hm : Measurable m) (hg : Measurable g)
    (hEI : Integrable e μ) (hE0 : (∫ ω, e ω ∂μ) = 0)
    (hMI : Integrable (m ∘ W) μ)
    (ρ : ℝ) (hRes : (fun ω => e ω - ρ * u ω) ⟂ᵢ[μ] u) :
    μ[{ω | -g (W ω) < u ω}.indicator (fun ω => m (W ω) + e ω) | mS.comap W] =ᵐ[μ]
      fun ω => stdNormalCDF (g (W ω)) * (m (W ω) + ρ * invMills (g (W ω))) := by
  let r := fun ω => e ω - ρ * u ω
  have hr : Measurable r := he.sub (hu.const_mul ρ)
  have hUI : Integrable u μ := (normal_second_moment hU).integrable (by norm_num)
  have hrI : Integrable r μ := hEI.sub (hUI.const_mul ρ)
  have hr0 : (∫ ω, r ω ∂μ) = 0 := by
    unfold r
    rw [integral_sub hEI (hUI.const_mul ρ), integral_const_mul, hE0, standard_mean_zero hU,
      mul_zero, sub_zero]
  refine (selection_moment hW he hu hInd hU m g hm hg hEI hMI).trans
    (Eventually.of_forall fun ω => ?_)
  let a := m (W ω)
  let b := g (W ω)
  let T := {τ | -b < u τ}
  let V := T.indicator (fun τ => (1 : ℝ))
  have hT : MeasurableSet T := measurableSet_lt measurable_const hu
  have hV : Measurable V := measurable_const.indicator hT
  have hVI : r ⟂ᵢ[μ] V :=
    hRes.comp measurable_id (measurable_const.indicator (measurableSet_Ioi (a := -b)))
  have hRV : (∫ τ, r τ * V τ ∂μ) = 0 := by
    have hFactor := hVI.integral_mul_eq_mul_integral hr.aestronglyMeasurable hV.aestronglyMeasurable
    change (∫ τ, r τ * V τ ∂μ) = _ at hFactor
    rw [hFactor, hr0, zero_mul]
  have hResid : (fun τ => r τ * V τ) = T.indicator r := by
    funext τ
    by_cases ht : τ ∈ T
    · simp only [V, indicator_of_mem ht, mul_one]
    · simp only [V, indicator_of_notMem ht, mul_zero]
  have hRVI : Integrable (fun τ => r τ * V τ) μ := by
    rw [hResid]
    exact hrI.indicator hT
  have hSplit : T.indicator e = (fun τ => ρ * T.indicator u τ) + (fun τ => r τ * V τ) := by
    funext τ
    by_cases ht : τ ∈ T
    · simp only [Pi.add_apply, V, indicator_of_mem ht, r, mul_one]
      ring
    · simp only [Pi.add_apply, V, indicator_of_notMem ht, mul_zero, add_zero]
  have hFirst : (∫ τ in T, e τ ∂μ) = ρ * stdNormalPDF b := by
    rw [← integral_indicator hT, hSplit]
    change (∫ τ, ρ * T.indicator u τ + r τ * V τ ∂μ) = _
    rw [integral_add ((hUI.indicator hT).const_mul ρ) hRVI, integral_const_mul,
      integral_indicator hT, (standard_upper_tail hU b).2, hRV, add_zero]
  change stdNormalCDF b * a + (∫ τ in T, e τ ∂μ) =
    stdNormalCDF b * (a + ρ * invMills b)
  rw [hFirst, invMills]
  field_simp [(stdNormalCDF_pos b).ne']

/-- ECON Result (27.9 sample selection CEF under normal selection error).
For a normal selection disturbance, the selected conditional mean adds the
projection coefficient times the inverse Mills ratio. -/
theorem result_27_9_sample_selection_cef_normal
    {Ω S : Type*} [MeasurableSpace Ω] [mS : MeasurableSpace S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {W : Ω → S} {e u : Ω → ℝ}
    (hW : Measurable W) (he : Measurable e) (hu : Measurable u)
    (hInd : W ⟂ᵢ[μ] (fun ω => (e ω, u ω))) (hU : HasLaw u (gaussianReal 0 1) μ)
    (m g : S → ℝ) (hm : Measurable m) (hg : Measurable g)
    (hEI : MemLp e 2 μ) (hE0 : (∫ ω, e ω ∂μ) = 0) (hMI : Integrable (m ∘ W) μ)
    (hRes : (fun ω => e ω - (∫ τ, e τ * u τ ∂μ) * u ω) ⟂ᵢ[μ] u) :
    μ[{ω | -g (W ω) < u ω}.indicator (fun ω => m (W ω) + e ω) | mS.comap W] =ᵐ[μ]
      fun ω => stdNormalCDF (g (W ω)) *
        (m (W ω) + (∫ τ, e τ * u τ ∂μ) * invMills (g (W ω))) :=
  selection_projection hW he hu hInd hU m g hm hg (hEI.integrable (by norm_num)) hE0 hMI _ hRes

/-- ECON Result (27.10 selected sample CEF in Heckman model).
Joint Gaussianity makes the orthogonal selection residual independent of the
selection disturbance, including the singular residual-variance case. -/
theorem result_27_10_selected_sample_cef_heckman
    {Ω S : Type*} [MeasurableSpace Ω] [mS : MeasurableSpace S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {W : Ω → S} {e u : Ω → ℝ}
    (hW : Measurable W) (he : Measurable e) (hu : Measurable u)
    (hInd : W ⟂ᵢ[μ] (fun ω => (e ω, u ω)))
    (hGaussian : HasGaussianLaw (fun ω => (e ω, u ω)) μ)
    (hE0 : (∫ ω, e ω ∂μ) = 0) (hU0 : (∫ ω, u ω ∂μ) = 0)
    (hUVar : Var[u; μ] = 1) (σ₂₁ : ℝ) (hCov : cov[e, u; μ] = σ₂₁)
    (m g : S → ℝ) (hm : Measurable m) (hg : Measurable g) (hMI : Integrable (m ∘ W) μ) :
    μ[{ω | -g (W ω) < u ω}.indicator (fun ω => m (W ω) + e ω) | mS.comap W] =ᵐ[μ]
      fun ω => stdNormalCDF (g (W ω)) * (m (W ω) + σ₂₁ * invMills (g (W ω))) := by
  have hLaw : HasLaw u (gaussianReal 0 1) μ := by
    refine ⟨hu.aemeasurable, ?_⟩
    rw [hGaussian.snd.map_eq_gaussianReal, hU0, hUVar]
    norm_num
  let A : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ) - σ₂₁ • (ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hProj : HasGaussianLaw (fun ω => (e ω - σ₂₁ * u ω, u ω)) μ := hGaussian.map A
  have hEI := hGaussian.fst.memLp_two
  have hUI := hGaussian.snd.memLp_two
  have hProjCov : cov[(fun ω => e ω - σ₂₁ * u ω), u; μ] = 0 := by
    rw [covariance_fun_sub_left hEI (hUI.const_mul σ₂₁) hUI, covariance_const_mul_left,
      covariance_self, hCov, hUVar, mul_one, sub_self]
    exact hu.aemeasurable
  exact selection_projection hW he hu hInd hLaw m g hm hg (hEI.integrable (by norm_num))
    hE0 hMI σ₂₁ (hProj.indepFun_of_covariance_eq_zero hProjCov)

private lemma standard_cdf_strictMono : StrictMono stdNormalCDF := by
  apply strictMono_of_deriv_pos
  intro t
  rw [(hasDerivAt_stdNormalCDF t).deriv, stdNormalPDF, gaussianPDFReal_def]
  positivity

private lemma mills_continuous : Continuous invMills :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_invMills t).continuousAt

/-- ECON Result (27.11 control function representations of nonparametric selection CEF).
The inverse Mills ratio is a continuous strictly decreasing bijection onto the positive reals. -/
theorem inverseMills_range : range invMills = Ioi (0 : ℝ) := by
  apply subset_antisymm
  · rintro _ ⟨t, rfl⟩
    exact theorem_5_7.2.1 t
  · intro y hy
    have hy0 : 0 < y := hy
    let a := -y - 1
    have ha : a < 0 := by dsimp [a]; linarith
    have hya : y < invMills a := by
      have h := mills_shift_pos a
      dsimp [a] at h
      linarith
    have hSquare : Tendsto (fun x : ℝ => x ^ 2 / 2) atTop atTop := by
      refine tendsto_atTop.mpr (fun c => eventually_atTop.mpr ⟨max (2 * c) 1, ?_⟩)
      intro x hx
      have hx1 : 1 ≤ x := (le_max_right _ _).trans hx
      have hx2 : 2 * c ≤ x := (le_max_left _ _).trans hx
      have hSq : x ≤ x ^ 2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hx1) (by linarith : 0 ≤ x)]
      linarith
    have hDecay : Tendsto (fun t : ℝ => Real.sqrt (2 / Real.pi) * Real.exp (-t ^ 2 / 2))
        atTop (𝓝 (0 : ℝ)) := by
      simpa only [Function.comp_apply, neg_div, mul_zero] using
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp hSquare).const_mul (Real.sqrt (2 / Real.pi))
    obtain ⟨R, hR⟩ := eventually_atTop.mp ((tendsto_order.mp hDecay).2 y hy0)
    let b := max R 1
    have hb : 0 < b := zero_lt_one.trans_le (le_max_right _ _)
    have hby : invMills b < y :=
      (theorem_5_7.2.2.2.1 b hb).trans (hR b (le_max_left _ _))
    have hIn := intermediate_value_Icc' (ha.le.trans hb.le) mills_continuous.continuousOn
      (show y ∈ Icc (invMills b) (invMills a) from ⟨hby.le, hya.le⟩)
    obtain ⟨t, _, ht⟩ := hIn
    exact ⟨t, ht⟩

/-- ECON Result (27.11 control function representations of nonparametric selection CEF).
Selection modifies the regression mean by the conditional error mean. The
selection index, propensity, and inverse Mills ratio encode the same control. -/
theorem result_27_11_control_function_representations_nonparametric
    {Ω S : Type*} [MeasurableSpace Ω] [mS : MeasurableSpace S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {W : Ω → S} {e u : Ω → ℝ}
    (hW : Measurable W) (he : Measurable e) (hu : Measurable u)
    (hInd : W ⟂ᵢ[μ] (fun ω => (e ω, u ω))) (hU : HasLaw u (gaussianReal 0 1) μ)
    (m g : S → ℝ) (hm : Measurable m) (hg : Measurable g)
    (hEI : Integrable e μ) (hMI : Integrable (m ∘ W) μ) :
    let h₁ := fun b : ℝ => (∫ τ in {τ | -b < u τ}, e τ ∂μ) / stdNormalCDF b
    let h₂ := h₁ ∘ Function.invFun stdNormalCDF
    let h₃ := h₁ ∘ Function.invFun invMills
    (μ[{ω | -g (W ω) < u ω}.indicator (fun ω => m (W ω) + e ω) | mS.comap W] =ᵐ[μ]
      fun ω => stdNormalCDF (g (W ω)) * (m (W ω) + h₁ (g (W ω)))) ∧
    ∀ z, h₁ (g z) = h₂ (stdNormalCDF (g z)) ∧ h₁ (g z) = h₃ (invMills (g z)) := by
  dsimp only [Function.comp_apply]
  constructor
  · refine (selection_moment hW he hu hInd hU m g hm hg hEI hMI).trans
      (Eventually.of_forall fun ω => ?_)
    let a := m (W ω)
    let b := g (W ω)
    let q := ∫ τ in {τ | -b < u τ}, e τ ∂μ
    let p := stdNormalCDF b
    have hp : p ≠ 0 := (stdNormalCDF_pos b).ne'
    change p * a + q = p * (a + q / p)
    field_simp [hp]
  · intro z
    rw [Function.leftInverse_invFun standard_cdf_strictMono.injective,
      Function.leftInverse_invFun theorem_5_7.2.2.2.2.2.2.2.1.injective]
    exact ⟨rfl, rfl⟩

/-- ECON Result (27.9 sample selection CEF under normal selection error). Mean-independence
form from the remark: it suffices that `e` is integrable with linear conditional mean
`E[e | u] = ρ u`. Neither `e ∈ L²` nor independence of `e - ρ u` and `u` is needed. -/
theorem result_27_9_sample_selection_cef_normal_meanIndep
    {Ω S : Type*} [MeasurableSpace Ω] [mS : MeasurableSpace S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {W : Ω → S} {e u : Ω → ℝ}
    (hW : Measurable W) (he : Measurable e) (hu : Measurable u)
    (hInd : W ⟂ᵢ[μ] (fun ω => (e ω, u ω))) (hU : HasLaw u (gaussianReal 0 1) μ)
    (m g : S → ℝ) (hm : Measurable m) (hg : Measurable g)
    (hEI : Integrable e μ) (hMI : Integrable (m ∘ W) μ) (ρ : ℝ)
    (hLin : μ[e | MeasurableSpace.comap u inferInstance] =ᵐ[μ] fun ω => ρ * u ω) :
    μ[{ω | -g (W ω) < u ω}.indicator (fun ω => m (W ω) + e ω) | mS.comap W] =ᵐ[μ]
      fun ω => stdNormalCDF (g (W ω)) * (m (W ω) + ρ * invMills (g (W ω))) := by
  have hmu : MeasurableSpace.comap u inferInstance ≤ ‹MeasurableSpace Ω› := hu.comap_le
  have hTail (b : ℝ) : (∫ τ in {τ | -b < u τ}, e τ ∂μ) = ρ * stdNormalPDF b := by
    have hT : MeasurableSet[MeasurableSpace.comap u inferInstance] {τ | -b < u τ} :=
      ⟨Ioi (-b), measurableSet_Ioi, rfl⟩
    rw [← setIntegral_condExp hmu hEI hT,
      setIntegral_congr_ae (hmu _ hT) (hLin.mono fun ω h _ => h), integral_const_mul]
    congr 1
    have h := theorem_5_8 (by norm_num : (1 : ℝ≥0) ≠ 0) (-b) hU
    dsimp only at h
    simp only [NNReal.coe_one, Real.sqrt_one, sub_zero, div_one, zero_mul, zero_add,
      one_mul] at h
    exact h.2.2.2.1.trans (result_5_2_standard_normal_symmetry b).1
  have h11 := (result_27_11_control_function_representations_nonparametric hW he hu hInd hU
    m g hm hg hEI hMI).1
  refine h11.trans (Eventually.of_forall fun ω => ?_)
  dsimp only
  rw [hTail (g (W ω)), invMills]
  ring

/-- ECON Result (27.11 control function representations of nonparametric selection CEF).
Under the joint normality of Result (27.10), the control function is
`h₁(b) = σ₂₁ λ(b)`, so `h₃(v) = σ₂₁ v` is linear on `(0, ∞)`. -/
theorem result_27_11_control_function_representations_nonparametric_normal
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {e u : Ω → ℝ}
    (he : Measurable e) (hu : Measurable u)
    (hGaussian : HasGaussianLaw (fun ω => (e ω, u ω)) μ)
    (hE0 : (∫ ω, e ω ∂μ) = 0) (hU0 : (∫ ω, u ω ∂μ) = 0)
    (hUVar : Var[u; μ] = 1) (σ₂₁ : ℝ) (hCov : cov[e, u; μ] = σ₂₁) :
    let h₁ := fun b : ℝ => (∫ τ in {τ | -b < u τ}, e τ ∂μ) / stdNormalCDF b
    (∀ b, h₁ b = σ₂₁ * invMills b) ∧
      ∀ v : ℝ, 0 < v → (h₁ ∘ Function.invFun invMills) v = σ₂₁ * v := by
  intro h₁
  have hLaw : HasLaw u (gaussianReal 0 1) μ := by
    refine ⟨hu.aemeasurable, ?_⟩
    rw [hGaussian.snd.map_eq_gaussianReal, hU0, hUVar]
    norm_num
  have hEI : Integrable e μ := hGaussian.fst.memLp_two.integrable (by norm_num)
  have hb : ∀ b, h₁ b = σ₂₁ * invMills b := by
    intro b
    have h10 := result_27_10_selected_sample_cef_heckman (W := fun _ : Ω => ())
      measurable_const he hu (indepFun_const_left () _) hGaussian hE0 hU0 hUVar σ₂₁ hCov
      (fun _ => (0 : ℝ)) (fun _ => b) measurable_const measurable_const (integrable_const _)
    have h11 := (result_27_11_control_function_representations_nonparametric
      (W := fun _ : Ω => ()) measurable_const he hu (indepFun_const_left () _) hLaw
      (fun _ => (0 : ℝ)) (fun _ => b) measurable_const measurable_const hEI
      (integrable_const _)).1
    obtain ⟨ω, hω⟩ := (h10.symm.trans h11).exists
    dsimp only at hω
    have hc := mul_left_cancel₀ (stdNormalCDF_pos b).ne' hω
    change h₁ b = σ₂₁ * invMills b
    linarith
  refine ⟨hb, fun v hv => ?_⟩
  have hr : v ∈ range invMills := by
    rw [inverseMills_range]
    exact hv
  change h₁ (Function.invFun invMills v) = σ₂₁ * v
  rw [hb, Function.invFun_eq hr]

section Greene

open InnerProductSpace
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 150000

private lemma censoredNormalMean_hasDerivAt (v : ℝ≥0) (hv : v ≠ 0) (a : ℝ) :
    HasDerivAt (censoredNormalMean v) (stdNormalCDF (a / Real.sqrt (v : ℝ))) a := by
  let σ := Real.sqrt (v : ℝ)
  have hv0 : 0 < (v : ℝ) :=
    lt_of_le_of_ne v.coe_nonneg (Ne.symm (NNReal.coe_ne_zero.mpr hv))
  have hσ : σ ≠ 0 := (Real.sqrt_pos.mpr hv0).ne'
  have hScale : HasDerivAt (fun t : ℝ => t / σ) (1 / σ) a :=
    (hasDerivAt_id a).div_const σ
  have hCDF := (hasDerivAt_stdNormalCDF (a / σ)).scomp a hScale
  have hPDF := (hasDerivAt_stdNormalPDF' (a / σ)).scomp a hScale
  have hCalc := ((hasDerivAt_id a).mul hCDF).add (hPDF.const_mul σ)
  refine hCalc.congr_deriv ?_
  change (1 * stdNormalCDF (a / σ) + a * ((1 / σ) * stdNormalPDF (a / σ))) +
    σ * ((1 / σ) * (-(a / σ) * stdNormalPDF (a / σ))) = stdNormalCDF (a / σ)
  field_simp [hσ]
  ring

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem gaussian_stein_censored_coordinate
    {Sigma : Matrix (Fin d) (Fin d) ℝ} (hSigma : Sigma.PosDef)
    (v : ℝ≥0) (hv : v ≠ 0) (α : ℝ) (β : E) (j : Fin d) :
    let ν := multivariateGaussian (0 : E) Sigma
    let L := Matrix.toEuclideanCLM (𝕜 := ℝ) Sigma⁻¹
    let a := fun x : E => α + ⟪β, x⟫_ℝ
    (∫ x, censoredNormalMean v (a x) * L x j ∂ν) =
      β j * ∫ x, stdNormalCDF (a x / Real.sqrt (v : ℝ)) ∂ν := by
  let ν := multivariateGaussian (0 : E) Sigma
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) Sigma⁻¹
  let a := fun x : E => α + ⟪β, x⟫_ℝ
  let p := fun x : E => stdNormalCDF (a x / Real.sqrt (v : ℝ))
  let vj := EuclideanSpace.single j (1 : ℝ)
  let G := fun x => censoredNormalMean v (a x) • vj
  let R := rankOne ℝ vj β
  have hDeriv (x : E) : HasFDerivAt G (p x • R) x := by
    let b := innerSL ℝ β
    have ha : HasFDerivAt a b x := b.hasFDerivAt.const_add α
    have h := ((censoredNormalMean_hasDerivAt v hv (a x)).comp_hasFDerivAt x ha).smul_const vj
    have hEq : (p x • b).smulRight vj = p x • R := by
      ext1 y
      change (p x * b y) • vj = p x • (b y • vj)
      exact mul_smul _ _ _
    rw [← hEq]
    exact h
  have hNorm (x : E) : ‖p x • R‖ ≤ ‖β‖ := by
    have hBasis : ‖vj‖ = 1 := by simp [vj, EuclideanSpace.single]
    have hp0 : 0 ≤ p x := (stdNormalCDF_pos _).le
    have hp1 : p x ≤ 1 := (stdNormalCDF_lt_one _).le
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hp0, show ‖R‖ = ‖vj‖ * ‖β‖ from
      norm_rankOne (𝕜 := ℝ) _ _, hBasis, one_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hp1
  have hLip : LipschitzWith ‖β‖₊ G := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (G x) (G y) ≤ ‖β‖ * dist x y
    rw [dist_eq_norm, dist_eq_norm]
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun t _ => (hDeriv t).differentiableAt)
      (fun t _ => by rw [(hDeriv t).fderiv]; exact hNorm t)
      (convex_univ : Convex ℝ (univ : Set E)) (mem_univ y) (mem_univ x)
  have hStein := (Hansen_PSE.Common.stein_multivariateGaussian hSigma (0 : E)
    (g := G) (Or.inl ⟨‖β‖₊, hLip⟩)).2
  have hInner (x : E) : ⟪G x, L (x - 0)⟫_ℝ = censoredNormalMean v (a x) * L x j := by
    unfold G
    rw [sub_zero, real_inner_smul_left]
    simp [vj, EuclideanSpace.inner_single_left]
  have hTrace (x : E) :
      LinearMap.trace ℝ E (fderiv ℝ G x).toLinearMap = β j * p x := by
    rw [(hDeriv x).fderiv]
    change LinearMap.trace ℝ E (p x • R.toLinearMap) = _
    rw [map_smul, show LinearMap.trace ℝ E R.toLinearMap = ⟪β, vj⟫_ℝ from
      InnerProductSpace.trace_rankOne vj β]
    simp [vj, EuclideanSpace.inner_single_right, mul_comm]
  change (∫ x, ⟪G x, L (x - 0)⟫_ℝ ∂ν) =
    ∫ x, LinearMap.trace ℝ E (fderiv ℝ G x).toLinearMap ∂ν at hStein
  simp_rw [hInner, hTrace] at hStein
  rw [integral_const_mul] at hStein
  exact hStein

/-- ECON Result (27.4 Greene BLP attenuation under normal regressors).
The linear projection slope with Gaussian regressors equals the latent slope
multiplied by the probability that the response is above the censoring point. -/
theorem result_27_4_greene_blp_attenuation_normal
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → E} {e : Ω → ℝ} (hX : Measurable X) (he : Measurable e) (hInd : X ⟂ᵢ[μ] e)
    {Sigma : Matrix (Fin d) (Fin d) ℝ} (hSigma : Sigma.PosDef)
    (hXLaw : HasLaw X (multivariateGaussian (0 : E) Sigma) μ)
    (v : ℝ≥0) (hv : v ≠ 0) (hELaw : HasLaw e (gaussianReal 0 v) μ) (α : ℝ) (β : E) :
    let Y := fun ω => max (α + ⟪β, X ω⟫_ℝ + e ω) 0
    let π := μ.real {ω | Y ω = 0}
    let C : E := WithLp.toLp 2 (fun j => cov[(fun ω => X ω j), Y; μ])
    Matrix.toEuclideanCLM (𝕜 := ℝ) Sigma⁻¹ C = (1 - π) • β := by
  let ν := multivariateGaussian (0 : E) Sigma
  let a := fun x : E => α + ⟪β, x⟫_ℝ
  let Y := fun ω => max (a (X ω) + e ω) 0
  let M := fun x => censoredNormalMean v (a x)
  let p := fun x => stdNormalCDF (a x / Real.sqrt (v : ℝ))
  let π := μ.real {ω | Y ω = 0}
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) Sigma⁻¹
  let C : E := WithLp.toLp 2 (fun j => cov[(fun ω => X ω j), Y; μ])
  let T : Set Ω := {ω | 0 < a (X ω) + e ω}
  have ha : Continuous a := continuous_const.add (innerSL ℝ β).continuous
  have hp : Continuous p :=
    (continuous_iff_continuousAt.mpr fun t => (hasDerivAt_stdNormalCDF t).continuousAt).comp
      (ha.div_const _)
  have hM : Continuous M := (continuous_iff_continuousAt.mpr fun t =>
    (censoredNormalMean_hasDerivAt v hv t).continuousAt).comp ha
  have hX2 : MemLp X 2 μ := hXLaw.hasGaussianLaw.memLp_two
  have hA2 : MemLp (a ∘ X) 2 μ :=
    (memLp_const α).add ((innerSL ℝ β).comp_memLp' hX2)
  have hLatent2 : MemLp (fun ω => a (X ω) + e ω) 2 μ := hA2.add (normal_second_moment hELaw)
  have hLatent : Measurable (fun ω => a (X ω) + e ω) := (ha.measurable.comp hX).add he
  have hY : Measurable Y := hLatent.max measurable_const
  have hY2 : MemLp Y 2 μ := hLatent2.norm.mono' hY.aestronglyMeasurable
    (Eventually.of_forall fun ω => by
      change |max (a (X ω) + e ω) 0| ≤ |a (X ω) + e ω|
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self _) (abs_nonneg _))
  have hYInt : Integrable Y μ := hY2.integrable (by norm_num)
  have hCensor := result_27_3_censored_truncated_conditional_means hX he hInd v hv hELaw
    a ha.measurable (hA2.integrable (by norm_num))
  have hmX : (inferInstance : MeasurableSpace E).comap X ≤ mΩ := hX.comap_le
  have hCE : μ[Y | (inferInstance : MeasurableSpace E).comap X] =ᵐ[μ] M ∘ X := hCensor.2.2.1
  have hAbove : μ[T.indicator (fun _ => (1 : ℝ)) | (inferInstance : MeasurableSpace E).comap X] =ᵐ[μ]
    p ∘ X := hCensor.2.1
  have hT : MeasurableSet[mΩ] T := measurableSet_lt measurable_const hLatent
  have hZero : MeasurableSet[mΩ] {ω | Y ω = 0} := measurableSet_eq_fun hY measurable_const
  have hEvent : T = {ω | Y ω = 0}ᶜ := by
    ext ω
    change (0 < a (X ω) + e ω) ↔ max (a (X ω) + e ω) 0 ≠ 0
    constructor
    · intro h
      simp [max_eq_left h.le, h.ne']
    · intro h
      by_contra h'
      exact h (max_eq_right (le_of_not_gt h'))
  have hProb : (∫ x, p x ∂ν) = 1 - π := by
    calc
      _ = ∫ ω, (p ∘ X) ω ∂μ := (hXLaw.integral_comp hp.measurable.aestronglyMeasurable).symm
      _ = ∫ ω, μ[T.indicator (fun _ => (1 : ℝ)) | (inferInstance : MeasurableSpace E).comap X] ω ∂μ :=
        integral_congr_ae hAbove.symm
      _ = ∫ ω, T.indicator (fun _ => (1 : ℝ)) ω ∂μ := integral_condExp hmX
      _ = _ := by
        rw [integral_indicator hT, setIntegral_const, smul_eq_mul, mul_one,
          hEvent, measureReal_compl hZero, probReal_univ]
  have hXInt : Integrable X μ := hX2.integrable (by norm_num)
  have hX0 : (∫ ω, X ω ∂μ) = 0 := hXLaw.integral_eq.trans integral_id_multivariateGaussian
  have hYX : Integrable (fun ω => Y ω • X ω) μ := (hY2.norm.integrable_mul hX2.norm).mono'
    (hY.smul hX).aestronglyMeasurable (Eventually.of_forall fun ω => by rw [norm_smul, Pi.mul_apply])
  have hCov : C = ∫ ω, Y ω • X ω ∂μ := by
    apply PiLp.ext
    intro j
    let J : E →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d => ℝ) j
    have hMean : (∫ ω, X ω j ∂μ) = 0 := by
      change (∫ ω, J (X ω) ∂μ) = 0
      rw [J.integral_comp_comm hXInt, hX0, map_zero]
    change cov[(fun ω => X ω j), Y; μ] = J (∫ ω, Y ω • X ω ∂μ)
    rw [covariance_eq_sub (hX2.eval_piLp j) hY2, hMean, zero_mul, sub_zero,
      ← J.integral_comp_comm hYX]
    apply integral_congr_ae
    refine Eventually.of_forall fun ω => ?_
    change X ω j * Y ω = Y ω * X ω j
    exact mul_comm _ _
  change L C = (1 - π) • β
  rw [hCov]
  apply PiLp.ext
  intro j
  let J : E →L[ℝ] ℝ := (PiLp.proj 2 (fun _ : Fin d => ℝ) j).comp L
  let z := fun ω => J (X ω)
  have hz : StronglyMeasurable[(inferInstance : MeasurableSpace E).comap X] z :=
    (J.continuous.measurable.comp (comap_measurable X)).stronglyMeasurable
  have hz2 : MemLp z 2 μ := J.comp_memLp' hX2
  have hzY : Integrable (z * Y) μ := hz2.integrable_mul hY2
  have hPull := condExp_mul_of_stronglyMeasurable_left hz hzY hYInt
  have hWeight : (∫ ω, z ω * Y ω ∂μ) = ∫ ω, M (X ω) * z ω ∂μ := by
    calc
      _ = ∫ ω, μ[z * Y | (inferInstance : MeasurableSpace E).comap X] ω ∂μ := (integral_condExp hmX).symm
      _ = _ := integral_congr_ae (hPull.trans (hCE.mono fun ω hω => by
        change z ω * μ[Y | (inferInstance : MeasurableSpace E).comap X] ω = M (X ω) * z ω
        rw [hω]
        exact mul_comm _ _))
  change J (∫ ω, Y ω • X ω ∂μ) = (1 - π) * β j
  rw [← J.integral_comp_comm hYX]
  have hFirst : (∫ ω, J (Y ω • X ω) ∂μ) = ∫ ω, z ω * Y ω ∂μ := by
    apply integral_congr_ae
    refine Eventually.of_forall fun ω => ?_
    change J (Y ω • X ω) = J (X ω) * Y ω
    rw [map_smul, smul_eq_mul, mul_comm]
  have hLaw : (∫ ω, M (X ω) * z ω ∂μ) = ∫ x, M x * L x j ∂ν := by
    exact hXLaw.integral_comp
      (hM.measurable.mul J.continuous.measurable).aestronglyMeasurable
  rw [hFirst, hWeight, hLaw, gaussian_stein_censored_coordinate hSigma v hv α β j, hProb]
  exact mul_comm _ _

end Greene

end Hansen_METRICS.Ch27
