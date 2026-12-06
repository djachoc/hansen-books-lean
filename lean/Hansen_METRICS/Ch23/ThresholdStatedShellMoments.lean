import Hansen_METRICS.Ch23.ThresholdShellMoments
import Hansen_METRICS.Ch23.ThresholdLocalDrift
import Hansen_METRICS.Ch23.NLLSLocalScore

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Hansen_METRICS.Ch23

local notation "E[" k "]" => EuclideanSpace ℝ (Fin k)

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). The original local conditional moments give uniform population
moment bounds for every sufficiently small shell in Result 23.7. -/
theorem threshold_stated_shell_moments {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k₁ k₂ : ℕ}
    (x₁ : Ω → E[k₁]) (x₂ : Ω → E[k₂]) (q e : Ω → ℝ)
    (hx₁ : Measurable x₁) (hx₂ : Measurable x₂) (hq : Measurable q) (he : Measurable e)
    (h₁ : MemLp x₁ 4 P) (h₂ : MemLp x₂ 4 P) (he₄ : MemLp e 4 P)
    (σ : ℝ)
    (hmean : P[e | MeasurableSpace.comap (fun ω => (x₁ ω,x₂ ω,q ω)) inferInstance] =ᵐ[P] 0)
    (hvar : P[fun ω => (e ω)^2 | MeasurableSpace.comap (fun ω => (x₁ ω,x₂ ω,q ω)) inferInstance]
      =ᵐ[P] fun _ => σ)
    {γ : ℝ} {Γ : Set ℝ} (hγ : γ ∈ interior Γ)
    (hC : ∃ K : ℝ, ∀ᵐ ω ∂P, q ω ∈ Γ →
      P[fun ω => (‖x₁ ω‖+‖x₂ ω‖)^4 | MeasurableSpace.comap q inferInstance] ω ≤ K)
    {f D : ℝ → ℝ} (hfm : Measurable f) (hfc : ContinuousAt f γ)
    (hfp : 0 < f γ)
    (hDensity : P.map q = volume.withDensity (fun t => ENNReal.ofReal (f t)))
    (hDc : ContinuousAt D γ) (hDp : 0 < D γ) (c : E[k₂])
    (hD : P[fun ω => (inner ℝ c (x₂ ω))^2 | MeasurableSpace.comap q inferInstance]
      =ᵐ[P] fun ω => D (q ω)) :
    let signal := fun ω => (inner ℝ c (x₂ ω))^2
    let noise := fun ω => e ω * inner ℝ c (x₂ ω)
    let weight := fun ω => (‖x₁ ω‖+‖x₂ ω‖) * |inner ℝ c (x₂ ω)|
    MemLp signal 2 P ∧ MemLp noise 2 P ∧ MemLp weight 2 P ∧ Measurable noise ∧
    P[noise | MeasurableSpace.comap q inferInstance] =ᵐ[P] 0 ∧
    ∃ s > 0, ∃ L > 0, ∃ M ≥ 0, ∃ ρ > 0, ∀ r > 0, r < ρ →
      let Lbin := thresholdLocalBin q γ r (-1) 0
      let Rbin := thresholdLocalBin q γ r 0 1
      let Bin := thresholdLocalBin q γ r (-2) 2
      2*s*r ≤ (∫ ω in Lbin, signal ω ∂P) ∧ 2*s*r ≤ (∫ ω in Rbin, signal ω ∂P) ∧
      (∫ ω in Lbin, (signal ω)^2 ∂P) ≤ L*r ∧
      (∫ ω in Rbin, (signal ω)^2 ∂P) ≤ L*r ∧
      (∫ ω in Bin, (noise ω)^2 ∂P) ≤ M*r ∧
      (∫ ω in Bin, weight ω ∂P) ≤ L*r ∧
      (∫ ω in Bin, (weight ω)^2 ∂P) ≤ L*r := by
  let V (ω : Ω) := ‖x₁ ω‖+‖x₂ ω‖
  let d (ω : Ω) := inner ℝ c (x₂ ω)
  let S (ω : Ω) := (d ω)^2
  let z (ω : Ω) := e ω * d ω
  let w (ω : Ω) := V ω * |d ω|
  let H := MeasurableSpace.comap q inferInstance
  let Xr := fun ω => (x₁ ω,x₂ ω,q ω)
  let G := MeasurableSpace.comap Xr inferInstance
  let _ : MeasurableSpace Ω := mΩ
  have hH : H ≤ mΩ := hq.comap_le
  have hXr : Measurable Xr := hx₁.prodMk (hx₂.prodMk hq)
  have hXrG : Measurable[G] Xr := measurable_iff_comap_le.mpr le_rfl
  have hHG : H ≤ G := (measurable_snd.comp (measurable_snd.comp hXrG)).comap_le
  have hdG : Measurable[G] d := (innerSL ℝ c).continuous.measurable.comp
    (measurable_fst.comp (measurable_snd.comp hXrG))
  have hd : Measurable d := hdG.mono hXr.comap_le le_rfl
  have hV₄ : MemLp V 4 P := h₁.norm.add h₂.norm
  have hd₄ : MemLp d 4 P := (innerSL ℝ c).comp_memLp' h₂
  have hda₄ : MemLp (fun ω => |d ω|) 4 P := by simpa only [Real.norm_eq_abs] using hd₄.norm
  let _ := nlls_holder_four_four_two
  have hS₂ : MemLp S 2 P := by
    have hMul : MemLp (d*d) 2 P := hd₄.mul hd₄
    convert hMul using 1
    funext ω
    exact pow_two (d ω)
  have hw₂ : MemLp w 2 P := hV₄.mul hda₄
  have hz₂ : MemLp z 2 P := he₄.mul hd₄
  have hde₂ : MemLp (d * e) 2 P := hd₄.mul he₄
  have he₂ : MemLp e 2 P := he₄.mono_exponent (by norm_num)
  have hzM : Measurable z := he.mul hd
  have hwd : ∀ ω, |d ω| ≤ ‖c‖ * V ω := by
    intro ω
    refine (by simpa only [d, Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) c (x₂ ω) :
      |d ω| ≤ ‖c‖ * ‖x₂ ω‖).trans ?_
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) (norm_nonneg _)
  have hVint : Integrable (fun ω => (V ω)^4) P := by
    have hVabs (ω : Ω) : |V ω| = V ω := abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
    simpa only [Real.norm_eq_abs, hVabs] using hV₄.integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)
  obtain ⟨hme, hve⟩ := threshold_conditional_score_moments hHG hXr.comap_le hdG
    (he₂.integrable (by norm_num)) he₂.integrable_sq (hde₂.integrable (by norm_num))
    hde₂.integrable_sq hD hmean hvar
  have hZeq : z = d * e := by funext ω; exact mul_comm _ _
  have hZvar : P[fun ω => (z ω)^2 | H] =ᵐ[P] fun ω => σ * D (q ω) := by
    rw [hZeq]
    exact hve
  have hZmean : P[z | H] =ᵐ[P] 0 := by rw [hZeq]; exact hme
  obtain ⟨K, hK⟩ := hC
  let K₀ := max K 0
  have hK₀ : 0 ≤ K₀ := le_max_right _ _
  have hVK : ∀ᵐ ω ∂P, q ω ∈ Γ → P[fun y => (V y)^4 | H] ω ≤ K₀ := by
    filter_upwards [hK] with ω hω hΓ
    exact (hω hΓ).trans (le_max_left _ _)
  have hSdom (ω : Ω) : (S ω)^2 ≤ ‖c‖^4 * (V ω)^4 := by
    have h4 := pow_le_pow_left₀ (abs_nonneg _) (hwd ω) 4
    calc
      (S ω)^2 = |d ω|^4 := by rw [show (4 : ℕ) = 2*2 from rfl, pow_mul, sq_abs]
      _ ≤ (‖c‖ * V ω)^4 := h4
      _ = _ := by rw [mul_pow]
  have hwDom (ω : Ω) : (w ω)^2 ≤ ‖c‖^2 * (V ω)^4 := by
    have hV₀ : 0 ≤ V ω := add_nonneg (norm_nonneg _) (norm_nonneg _)
    have h1 := mul_le_mul_of_nonneg_left (hwd ω) hV₀
    have h2 := pow_le_pow_left₀ (mul_nonneg hV₀ (abs_nonneg (d ω))) h1 2
    calc
      (w ω)^2 ≤ (V ω * (‖c‖ * V ω))^2 := h2
      _ = _ := by ring
  have hDomCE {u : Ω → ℝ} {B : ℝ} (hB : 0 ≤ B) (hu : Integrable u P)
      (hdu : ∀ ω, u ω ≤ B * (V ω)^4) :
      ∀ᵐ ω ∂P, q ω ∈ Γ → P[u | H] ω ≤ B*K₀ := by
    have h := condExp_mono (m := H) hu (hVint.const_mul B) (ae_of_all _ hdu)
    have hBCE := condExp_smul B (fun y => (V y)^4) H (μ := P)
    filter_upwards [h, hBCE, hVK] with ω hω hce hl hΓ
    exact hω.trans (hce.le.trans (mul_le_mul_of_nonneg_left (hl hΓ) hB))
  have hSS := hDomCE (pow_nonneg (norm_nonneg c) 4) hS₂.integrable_sq hSdom
  have hWW := hDomCE (sq_nonneg ‖c‖) hw₂.integrable_sq hwDom
  have hW : ∀ᵐ ω ∂P, q ω ∈ Γ → P[w | H] ω ≤ 1+‖c‖^2*K₀ := by
    have hwI := hw₂.integrable (by norm_num)
    have h := condExp_mono (m := H) hwI ((integrable_const (1 : ℝ)).add hw₂.integrable_sq)
      (ae_of_all _ fun ω => by
        change w ω ≤ 1+(w ω)^2
        nlinarith only [sq_nonneg (w ω - 1/2)])
    have hAdd := condExp_add (μ := P) (integrable_const (1 : ℝ)) hw₂.integrable_sq H
    filter_upwards [h,hAdd,hWW] with ω hω ha hb hΓ
    have hx : P[w | H] ω ≤ 1 + P[fun y => (w y)^2 | H] ω := by
      exact hω.trans (by simpa only [Pi.add_apply, condExp_const hH] using ha.le)
    exact hx.trans (add_le_add_right (hb hΓ) 1)
  have hU : Γ ∈ 𝓝 γ := mem_interior_iff_mem_nhds.1 hγ
  let U := {t : ℝ | σ*D t < |σ*D γ|+1}
  have hU' : U ∈ 𝓝 γ := (continuousAt_const.mul hDc).eventually
    (Iio_mem_nhds ((le_abs_self (σ*D γ)).trans_lt (lt_add_one _)))
  have hZU : ∀ᵐ ω ∂P, q ω ∈ U → P[fun y => (z y)^2 | H] ω ≤ |σ*D γ|+1 := by
    filter_upwards [hZvar] with ω hω hu
    rw [hω]
    exact hu.le
  obtain ⟨r₁, hr₁, hL₁⟩ := threshold_local_conditional_mark_positive_drift hq
    (hS₂.integrable (by norm_num)) hfm hDensity hD (by norm_num : (-1 : ℝ) < 0) hfc hfp hDc hDp
  obtain ⟨r₂, hr₂, hL₂⟩ := threshold_local_conditional_mark_positive_drift hq
    (hS₂.integrable (by norm_num)) hfm hDensity hD (by norm_num : (0 : ℝ) < 1) hfc hfp hDc hDp
  obtain ⟨C₁, hC₁, r₃, hr₃, hU₁⟩ := threshold_local_conditional_mark_bound_nearby hq
    hS₂.integrable_sq hfm hDensity (by norm_num : (-1 : ℝ) ≤ 0) hfc hfp.le hU
    (mul_nonneg (pow_nonneg (norm_nonneg c) 4) hK₀) hSS
  obtain ⟨C₂, hC₂, r₄, hr₄, hU₂⟩ := threshold_local_conditional_mark_bound_nearby hq
    hS₂.integrable_sq hfm hDensity (by norm_num : (0 : ℝ) ≤ 1) hfc hfp.le hU
    (mul_nonneg (pow_nonneg (norm_nonneg c) 4) hK₀) hSS
  obtain ⟨C₃, hC₃, r₅, hr₅, hU₃⟩ := threshold_local_conditional_mark_bound_nearby hq
    hz₂.integrable_sq hfm hDensity (by norm_num : (-2 : ℝ) ≤ 2) hfc hfp.le hU'
    (by positivity : 0 ≤ |σ*D γ|+1) hZU
  obtain ⟨C₄, hC₄, r₆, hr₆, hU₄⟩ := threshold_local_conditional_mark_bound_nearby hq
    (hw₂.integrable (by norm_num)) hfm hDensity (by norm_num : (-2 : ℝ) ≤ 2) hfc hfp.le hU
    (by positivity : 0 ≤ 1+‖c‖^2*K₀) hW
  obtain ⟨C₅, hC₅, r₇, hr₇, hU₅⟩ := threshold_local_conditional_mark_bound_nearby hq
    hw₂.integrable_sq hfm hDensity (by norm_num : (-2 : ℝ) ≤ 2) hfc hfp.le hU
    (mul_nonneg (sq_nonneg ‖c‖) hK₀) hWW
  let L := C₁+C₂+C₄+C₅+1
  let ρ := min r₁ (min r₂ (min r₃ (min r₄ (min r₅ (min r₆ r₇)))))
  let s := f γ * D γ / 4
  have hρ : 0 < ρ := lt_min hr₁ (lt_min hr₂ (lt_min hr₃ (lt_min hr₄ (lt_min hr₅ (lt_min hr₆ hr₇)))))
  refine ⟨hS₂, hz₂, hw₂, hzM, hZmean, s, by positivity, L, by positivity, C₃, hC₃, ρ, hρ, ?_⟩
  intro r hr hsmall
  have ht₁ := (lt_min_iff.1 hsmall)
  have ht₂ := (lt_min_iff.1 ht₁.2)
  have ht₃ := (lt_min_iff.1 ht₂.2)
  have ht₄ := (lt_min_iff.1 ht₃.2)
  have ht₅ := (lt_min_iff.1 ht₄.2)
  have ht₆ := (lt_min_iff.1 ht₅.2)
  refine ⟨?_, ?_, (hU₁ r hr ht₃.1).trans ?_, (hU₂ r hr ht₄.1).trans ?_,
    hU₃ r hr ht₅.1, (hU₄ r hr ht₆.1).trans ?_, (hU₅ r hr ht₆.2).trans ?_⟩
  · convert hL₁ r hr ht₁.1 using 1
    dsimp only [s]
    ring
  · convert hL₂ r hr ht₂.1 using 1
    dsimp only [s]
    ring
  all_goals
    exact mul_le_mul_of_nonneg_right (by dsimp only [L]; linarith) hr.le

end Hansen_METRICS.Ch23
