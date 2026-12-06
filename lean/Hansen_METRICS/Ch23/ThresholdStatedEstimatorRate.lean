import Hansen_METRICS.Ch23.ThresholdStatedConsistency
import Hansen_METRICS.Ch23.ThresholdStatedShellMoments
import Hansen_METRICS.Ch23.ThresholdEstimatorRate
import Hansen_METRICS.Ch23.ThresholdRegularSampleGram
import Hansen_METRICS.Ch23.ThresholdStatedCompactScore

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Matrix
open scoped BigOperators ENNReal Matrix Matrix.Norms.Elementwise Topology

namespace Hansen_METRICS.Ch23

local notation "E[" k "]" => EuclideanSpace ℝ (Fin k)

private theorem threshold_population_coords_measurable {Ω : Type*} [MeasurableSpace Ω]
    {k₁ k₂ : ℕ} {x₁ : Ω → E[k₁]} {x₂ : Ω → E[k₂]} {q : Ω → ℝ}
    (hx₁ : Measurable x₁) (hx₂ : Measurable x₂) (hq : Measurable q) (t : ℝ)
    (j : Fin k₁ ⊕ Fin k₂) : Measurable (fun ω => thresholdPopulationFeature x₁ x₂ q t ω j) := by
  cases j with
  | inl i => exact ((EuclideanSpace.proj i).continuous.measurable).comp hx₁
  | inr i =>
    let v (ω : Ω) := (x₂ ω).ofLp i
    have hv : Measurable v := ((EuclideanSpace.proj i).continuous.measurable).comp hx₂
    convert hv.indicator (hq (measurableSet_Ici (a := t))) using 1
    funext ω
    by_cases ht : t ≤ q ω <;> simp [v, thresholdPopulationFeature, thresholdDesign, ht]

private theorem threshold_conditional_mean_map_zero {Ω Ξ Υ : Type*}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace Υ]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Ξ} [IsProbabilityMeasure μ]
    {X : Ξ → Ω} (hX : MeasurePreserving X μ P) {r : Ω → Υ} (hr : Measurable r)
    {z : Ω → ℝ} (hz : Integrable z P)
    (hZero : μ[z ∘ X | MeasurableSpace.comap (r ∘ X) inferInstance] =ᵐ[μ] 0) :
    P[z | MeasurableSpace.comap r inferInstance] =ᵐ[P] 0 := by
  let H := MeasurableSpace.comap r inferInstance
  let _ : MeasurableSpace Ω := mΩ
  have hH : H ≤ mΩ := hr.comap_le
  have hPull : μ[z ∘ X | MeasurableSpace.comap (r ∘ X) inferInstance] =ᵐ[μ] P[z | H] ∘ X := by
    rw [← MeasurableSpace.comap_comp]
    exact Hansen_METRICS.Ch14.condExp_comp_measurePreserving_history hX hH hz
  have hm : Measurable[H] (P[z | H]) := stronglyMeasurable_condExp.measurable
  have hCE : Measurable (P[z | H]) := hm.mono hH le_rfl
  have hPush {p : Ω → Prop} (hp : MeasurableSet {ω | p ω}) :
      (∀ᵐ ω ∂P, p ω) ↔ ∀ᵐ ξ ∂μ, p (X ξ) := by
    rw [← hX.map_eq]
    exact ae_map_iff hX.measurable.aemeasurable hp
  exact (hPush (measurableSet_eq_fun hCE measurable_const)).2 (hPull.symm.trans hZero)

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). The actual threshold estimator in Result 23.7 is bounded in
probability at the inverse effective-sample-size bandwidth. -/
theorem threshold_stated_profiled_cutoff_local_rate {Ξ : Type*}
    [_mΞ : MeasurableSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ] {k₁ k₂ : ℕ}
    (x₁ : ℕ → Ξ → E[k₁]) (x₂ : ℕ → Ξ → E[k₂]) (q e : ℕ → Ξ → ℝ)
    (hx₁ : ∀ i, Measurable (x₁ i)) (hx₂ : ∀ i, Measurable (x₂ i))
    (hq : ∀ i, Measurable (q i)) (he : ∀ i, Measurable (e i))
    (hind : iIndepFun (fun i ξ => (x₁ i ξ, x₂ i ξ, q i ξ, e i ξ)) μ)
    (hid : ∀ i, IdentDistrib (fun ξ => (x₁ i ξ, x₂ i ξ, q i ξ, e i ξ))
      (fun ξ => (x₁ 0 ξ, x₂ 0 ξ, q 0 ξ, e 0 ξ)) μ μ)
    (σ : ℝ)
    (hmean : μ[e 0 | MeasurableSpace.comap (fun ξ => (x₁ 0 ξ, x₂ 0 ξ, q 0 ξ)) inferInstance]
      =ᵐ[μ] 0)
    (hvar : μ[fun ξ => (e 0 ξ)^2 | MeasurableSpace.comap (fun ξ => (x₁ 0 ξ, x₂ 0 ξ, q 0 ξ)) inferInstance]
      =ᵐ[μ] fun _ => σ)
    (h₁ : MemLp (x₁ 0) 4 μ) (h₂ : MemLp (x₂ 0) 4 μ) (he₄ : MemLp (e 0) 4 μ)
    (γ₀ : ℝ) (Γ : Set ℝ) (hΓ : IsCompact Γ) (hγ : γ₀ ∈ interior Γ)
    (hC : ∃ K : ℝ, ∀ᵐ ξ ∂μ, q 0 ξ ∈ Γ →
      μ[fun ξ => (‖x₁ 0 ξ‖+‖x₂ 0 ξ‖)^4 | MeasurableSpace.comap (q 0) inferInstance] ξ ≤ K)
    (f D : ℝ → ℝ) (hfm : Measurable f) (hfc : ContinuousAt f γ₀) (hfp : 0 < f γ₀)
    (hDensity : μ.map (q 0) = volume.withDensity (fun t => ENNReal.ofReal (f t)))
    (hDc : ContinuousAt D γ₀) (hDp : 0 < D γ₀)
    (a : E[k₁]) (c : E[k₂]) (α : ℝ) (hα₀ : 0 < α) (hα : α < 1/2)
    (hD : μ[fun ξ => (inner ℝ c (x₂ 0 ξ))^2 | MeasurableSpace.comap (q 0) inferInstance]
      =ᵐ[μ] fun ξ => D (q 0 ξ))
    (hRank : ∀ γ ∈ Γ, ∀ b : E[k₁] × E[k₂], b ≠ 0 →
      0 < ∫ ξ, (thresholdFit b.1 b.2 (x₁ 0 ξ) (x₂ 0 ξ) (q 0 ξ) γ)^2 ∂μ)
    (hIdentified : ∀ γ ∈ Γ, γ ≠ γ₀ → ∀ b : E[k₁] × E[k₂],
      0 < ∫ ξ, (thresholdFit 0 c (x₁ 0 ξ) (x₂ 0 ξ) (q 0 ξ) γ₀ -
        thresholdFit b.1 b.2 (x₁ 0 ξ) (x₂ 0 ξ) (q 0 ξ) γ)^2 ∂μ)
    (y : ℕ → ℕ → Ξ → ℝ)
    (hy : ∀ n i ξ, y n i ξ = thresholdFit a ((n : ℝ) ^ (-α) • c)
      (x₁ i ξ) (x₂ i ξ) (q i ξ) γ₀ + e i ξ)
    (γhat : ℕ → Ξ → ℝ)
    (hFit : ∀ n, ∀ᵐ ξ ∂μ, γhat n ξ ∈ Γ ∧
      IsMinOn (profiledThresholdLoss n (fun j => x₁ j ξ) (fun j => x₂ j ξ)
        (fun j => q j ξ) (fun j => y n j ξ)) Γ (γhat n ξ)) :
    ∀ ε > 0, ∃ R > 0, ∀ᶠ n in atTop,
      μ.real {ξ | R*thresholdLocalBandwidth α n ≤ |γhat n ξ - γ₀|} < ε := by
  let Ω := E[k₁] × E[k₂] × ℝ × ℝ
  let X (i : ℕ) (ξ : Ξ) : Ω := (x₁ i ξ, x₂ i ξ, q i ξ, e i ξ)
  let P := μ.map (X 0)
  let r₁ (ω : Ω) := ω.1
  let r₂ (ω : Ω) := ω.2.1
  let τ (ω : Ω) := ω.2.2.1
  let η (ω : Ω) := ω.2.2.2
  let Rg (ω : Ω) := (r₁ ω, r₂ ω, τ ω)
  have hX (i : ℕ) : Measurable (X i) :=
    (hx₁ i).prodMk ((hx₂ i).prodMk ((hq i).prodMk (he i)))
  let : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff (hX 0).aemeasurable).2 inferInstance
  have hXP : MeasurePreserving (X 0) μ P := ⟨hX 0, rfl⟩
  have hLaw : HasLaw (X 0) P μ := ⟨(hX 0).aemeasurable, rfl⟩
  have hr₁ : Measurable r₁ := measurable_fst
  have hr₂ : Measurable r₂ := measurable_fst.comp measurable_snd
  have hτ : Measurable τ := measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hη : Measurable η := measurable_snd.comp (measurable_snd.comp measurable_snd)
  have hrg : Measurable Rg := hr₁.prodMk (hr₂.prodMk hτ)
  have hR₁ : MemLp r₁ 4 P := (memLp_map_measure_iff hr₁.aestronglyMeasurable (hX 0).aemeasurable).2 h₁
  have hR₂ : MemLp r₂ 4 P := (memLp_map_measure_iff hr₂.aestronglyMeasurable (hX 0).aemeasurable).2 h₂
  have hE : MemLp η 4 P := (memLp_map_measure_iff hη.aestronglyMeasurable (hX 0).aemeasurable).2 he₄
  have hDensityP : P.map τ = volume.withDensity (fun t => ENNReal.ofReal (f t)) := by
    change (μ.map (X 0)).map τ = _
    rw [Measure.map_map hτ (hX 0)]
    exact hDensity
  have hAtom (t : ℝ) : P {ω | τ ω = t} = 0 := by
    change P (τ ⁻¹' {t}) = 0
    have hNull : volume.restrict ({t} : Set ℝ) = 0 :=
      Measure.restrict_eq_zero.mpr (measure_singleton t)
    rw [← Measure.map_apply hτ (measurableSet_singleton _), hDensityP,
      withDensity_apply _ (measurableSet_singleton _), hNull, lintegral_zero_measure]
  have hRankP : ∀ t ∈ Γ, ∀ b : E[k₁] × E[k₂], b ≠ 0 →
      0 < ∫ ω, (thresholdFit b.1 b.2 (r₁ ω) (r₂ ω) (τ ω) t)^2 ∂P := by
    intro t ht b hb
    let Φ (ω : Ω) := thresholdPopulationFeature r₁ r₂ τ t ω
    let W (ω : Ω) := (Φ ω ⬝ᵥ thresholdCoefficients b)^2
    have hm : Measurable W := by
      unfold W dotProduct
      exact (Finset.measurable_sum _ (fun j _ =>
        (threshold_population_coords_measurable hr₁ hr₂ hτ t j).mul_const _)).pow_const _
    have heq (ω : Ω) : Φ ω ⬝ᵥ thresholdCoefficients b =
        thresholdFit b.1 b.2 (r₁ ω) (r₂ ω) (τ ω) t :=
      thresholdDesign_mulVec (fun _ => r₁ ω) (fun _ => r₂ ω) (fun _ => τ ω) t b (0 : Fin 1)
    have hW : W = fun ω => (thresholdFit b.1 b.2 (r₁ ω) (r₂ ω) (τ ω) t)^2 := by
      funext ω
      exact congrArg (fun z : ℝ => z^2) (heq ω)
    rw [← hW, ← hLaw.integral_comp hm.aestronglyMeasurable]
    rw [hW]
    exact hRank t ht b hb
  have hPos := (threshold_population_gram_from_hypotheses r₁ r₂ τ hr₁ hr₂ hτ hR₁ hR₂ hDensityP hRankP).2
  obtain ⟨C, hC₀, hGram⟩ :=
    threshold_sample_gram_regular X hind hid hLaw r₁ r₂ τ hr₁ hr₂ hτ hR₁ hR₂ hAtom hΓ hPos
  let mObs : MeasurableSpace Ω := inferInstance
  let G := MeasurableSpace.comap Rg inferInstance
  let _ : MeasurableSpace Ω := mObs
  have hG : G ≤ mObs := hrg.comap_le
  have hMeanP : P[η | G] =ᵐ[P] 0 := threshold_conditional_mean_map_zero hXP hrg
    (hE.integrable (by norm_num)) hmean
  have hOrth (t : ℝ) : Ch02.crossMoment P (thresholdPopulationFeature r₁ r₂ τ t) η = 0 := by
    funext j
    let v (ω : Ω) := thresholdPopulationFeature r₁ r₂ τ t ω j
    have hReg : Measurable[G] Rg := measurable_iff_comap_le.mpr le_rfl
    have h₁G : Measurable[G] (Prod.fst ∘ Rg) := measurable_fst.comp hReg
    have h₂G : Measurable[G] ((Prod.fst ∘ Prod.snd) ∘ Rg) :=
      (measurable_fst.comp measurable_snd).comp hReg
    have hτG : Measurable[G] ((Prod.snd ∘ Prod.snd) ∘ Rg) :=
      (measurable_snd.comp measurable_snd).comp hReg
    have hv : Measurable[G] v := @threshold_population_coords_measurable Ω G k₁ k₂ r₁ r₂ τ
      h₁G h₂G hτG t j
    have hV₂ := threshold_population_feature_memLp r₁ r₂ τ t hr₁ hr₂ hτ
      (hR₁.mono_exponent (by norm_num)) (hR₂.mono_exponent (by norm_num)) j
    have hInt : Integrable (v * η) P := hV₂.integrable_mul (hE.mono_exponent (by norm_num : 2 ≤ (4 : ℝ≥0∞)))
    have hp := condExp_mul_of_stronglyMeasurable_left hv.stronglyMeasurable hInt
      (hE.integrable (by norm_num))
    have hPmean : P[v * η | G] =ᵐ[P] 0 := by
      filter_upwards [hp,hMeanP] with ω hw h0
      simp only [hw, Pi.mul_apply, h0, Pi.zero_apply, mul_zero]
    change ∫ ω, (v*η) ω ∂P = 0
    rw [← integral_condExp hG, integral_congr_ae hPmean]
    simp
  obtain ⟨hS₂, hN₂, hW₂, _, hNz, hLocal⟩ := threshold_stated_shell_moments
    (x₁ 0) (x₂ 0) (q 0) (e 0) (hx₁ 0) (hx₂ 0) (hq 0) (he 0)
    h₁ h₂ he₄ σ hmean hvar hγ hC hfm hfc hfp hDensity hDc hDp c hD
  let d := fun n : ℕ => (n : ℝ)^(-α)
  let h := thresholdLocalBandwidth α
  let S (ω : Ω) := (inner ℝ c (r₂ ω))^2
  let z (ω : Ω) := η ω * inner ℝ c (r₂ ω)
  let w (ω : Ω) := (‖r₁ ω‖+‖r₂ ω‖) * |inner ℝ c (r₂ ω)|
  have hInner : Measurable (fun ω => inner ℝ c (r₂ ω)) := (innerSL ℝ c).continuous.measurable.comp hr₂
  have hSm : Measurable S := hInner.pow_const 2
  have hzm : Measurable z := hη.mul hInner
  have hwm : Measurable w := (hr₁.norm.add hr₂.norm).mul (continuous_abs.measurable.comp hInner)
  have hSP : MemLp S 2 P := (memLp_map_measure_iff hSm.aestronglyMeasurable (hX 0).aemeasurable).2 hS₂
  have hZP : MemLp z 2 P := (memLp_map_measure_iff hzm.aestronglyMeasurable (hX 0).aemeasurable).2 hN₂
  have hWP : MemLp w 2 P := (memLp_map_measure_iff hwm.aestronglyMeasurable (hX 0).aemeasurable).2 hW₂
  have hZmean : P[z | MeasurableSpace.comap τ inferInstance] =ᵐ[P] 0 :=
    threshold_conditional_mean_map_zero hXP hτ (hZP.integrable (by norm_num)) hNz
  have hγΓ := interior_subset hγ
  have hCons := threshold_stated_profiled_cutoff_consistency μ x₁ x₂ q e hx₁ hx₂ hq he
    hind hid hmean h₁ h₂ he₄ γ₀ Γ hΓ hγΓ hDensity a c α hα hRank hIdentified y hy γhat hFit
  have hd (n : ℕ) (hn : 0 < n) : 0 < d n ∧ d n ≤ 1 := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact ⟨Real.rpow_pos_of_pos (zero_lt_one.trans_le hn') _,
      Real.rpow_le_one_of_one_le_of_nonpos hn' (neg_nonpos.mpr hα₀.le)⟩
  have hScale (n : ℕ) (hn : 0 < n) : (n : ℝ)*(d n)^2*h n = 1 := by
    have hh := (threshold_local_effect_scale α hn).1
    calc
      _ = (d n)^2*((n : ℝ) * h n) := by ring
      _ = _ := hh
  refine threshold_profiled_cutoff_local_rate P μ X hX hind hid rfl r₁ r₂ τ η
    hr₁ hr₂ hτ hη hR₁ hR₂ hE hOrth hΓ hγΓ a c d h hd
    (fun n _ => thresholdLocalBandwidth_pos α n) hScale y hy γhat hCons hC₀
    hFit hGram hSP hZP hWP hzm hZmean ?_
  obtain ⟨s, hs, L, hL, M, hM, ρ, hρ, hB⟩ := hLocal
  refine ⟨s, hs, L, hL, M, hM, ρ, hρ, fun r hr hr₀ => ?_⟩
  have hPull (u v : ℝ) {g : Ω → ℝ} (hg : Measurable g) :
      (∫ ω in thresholdLocalBin τ γ₀ r u v, g ω ∂P) =
        ∫ ξ in thresholdLocalBin (q 0) γ₀ r u v, g (X 0 ξ) ∂μ := by
    let B := thresholdLocalBin τ γ₀ r u v
    let A := thresholdLocalBin (q 0) γ₀ r u v
    have hBm : MeasurableSet B := thresholdLocalBin_measurableSet hτ _ _ _ _
    have hAm : MeasurableSet A := thresholdLocalBin_measurableSet (hq 0) _ _ _ _
    have hEq : B.indicator g ∘ X 0 = A.indicator (g ∘ X 0) := by
      funext ξ
      by_cases h : ξ ∈ A
      · have hh : X 0 ξ ∈ B := h
        simp [Function.comp_apply, h, hh]
      · have hh : X 0 ξ ∉ B := h
        simp [Function.comp_apply, h, hh]
    change ∫ ω in B, g ω ∂P = ∫ ξ in A, g (X 0 ξ) ∂μ
    rw [← integral_indicator hBm, ← hLaw.integral_comp (hg.indicator hBm).aestronglyMeasurable,
      hEq, integral_indicator hAm]
    rfl
  change 2*s*r ≤ (∫ ω in thresholdLocalBin τ γ₀ r (-1) 0, S ω ∂P) ∧
    2*s*r ≤ (∫ ω in thresholdLocalBin τ γ₀ r 0 1, S ω ∂P) ∧
    (∫ ω in thresholdLocalBin τ γ₀ r (-1) 0, (S ω)^2 ∂P) ≤ L*r ∧
    (∫ ω in thresholdLocalBin τ γ₀ r 0 1, (S ω)^2 ∂P) ≤ L*r ∧
    (∫ ω in thresholdLocalBin τ γ₀ r (-2) 2, (z ω)^2 ∂P) ≤ M*r ∧
    (∫ ω in thresholdLocalBin τ γ₀ r (-2) 2, w ω ∂P) ≤ L*r ∧
    (∫ ω in thresholdLocalBin τ γ₀ r (-2) 2, (w ω)^2 ∂P) ≤ L*r
  rw [hPull (-1) 0 hSm, hPull 0 1 hSm, hPull (-1) 0 (hSm.pow_const 2), hPull 0 1 (hSm.pow_const 2),
    hPull (-2) 2 (hzm.pow_const 2), hPull (-2) 2 hwm, hPull (-2) 2 (hwm.pow_const 2)]
  exact hB r hr hr₀

end Hansen_METRICS.Ch23
