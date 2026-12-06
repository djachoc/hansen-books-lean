import Hansen_METRICS.Ch23.ThresholdConsistencyCriterion
import Hansen_METRICS.Ch23.ThresholdNoiseCrossMoment
import Hansen_METRICS.Ch23.ThresholdPopulationSeparation
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Matrix
open scoped Matrix Matrix.Norms.Elementwise Topology

namespace Hansen_METRICS.Ch23

local notation "E[" k "]" => EuclideanSpace ℝ (Fin k)

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). The actual profiled threshold minimizer is consistent under the
sampling, moment, rank, and identification hypotheses of Result 23.7. -/
theorem threshold_stated_profiled_cutoff_consistency {Ξ : Type*}
    [mΞ : MeasurableSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ] {k₁ k₂ : ℕ}
    (x₁ : ℕ → Ξ → E[k₁]) (x₂ : ℕ → Ξ → E[k₂]) (q e : ℕ → Ξ → ℝ)
    (hx₁ : ∀ i, Measurable (x₁ i)) (hx₂ : ∀ i, Measurable (x₂ i))
    (hq : ∀ i, Measurable (q i)) (he : ∀ i, Measurable (e i))
    (hind : iIndepFun (fun i ξ => (x₁ i ξ, x₂ i ξ, q i ξ, e i ξ)) μ)
    (hid : ∀ i, IdentDistrib (fun ξ => (x₁ i ξ, x₂ i ξ, q i ξ, e i ξ))
      (fun ξ => (x₁ 0 ξ, x₂ 0 ξ, q 0 ξ, e 0 ξ)) μ μ)
    (hmean : μ[e 0 | MeasurableSpace.comap (fun ξ => (x₁ 0 ξ, x₂ 0 ξ, q 0 ξ)) inferInstance]
      =ᵐ[μ] 0)
    (h₁ : MemLp (x₁ 0) 4 μ) (h₂ : MemLp (x₂ 0) 4 μ) (he₄ : MemLp (e 0) 4 μ)
    (γ₀ : ℝ) (Γ : Set ℝ) (hΓ : IsCompact Γ) (hγ : γ₀ ∈ Γ)
    {f : ℝ → ℝ} (hDensity : μ.map (q 0) = volume.withDensity (fun t => ENNReal.ofReal (f t)))
    (a : E[k₁]) (c : E[k₂]) (α : ℝ) (hα : α < 1/2)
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
    TendstoInMeasure μ γhat atTop (fun _ => γ₀) := by
  let Ω := E[k₁] × E[k₂] × ℝ × ℝ
  let X (i : ℕ) (ξ : Ξ) : Ω := (x₁ i ξ, x₂ i ξ, q i ξ, e i ξ)
  let P := μ.map (X 0)
  let r₁ (ω : Ω) := ω.1
  let r₂ (ω : Ω) := ω.2.1
  let τ (ω : Ω) := ω.2.2.1
  let η (ω : Ω) := ω.2.2.2
  have hX (i : ℕ) : Measurable (X i) :=
    (hx₁ i).prodMk ((hx₂ i).prodMk ((hq i).prodMk (he i)))
  let : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff (hX 0).aemeasurable).2 inferInstance
  have hLaw : HasLaw (X 0) P μ := ⟨(hX 0).aemeasurable, rfl⟩
  have hr₁ : Measurable r₁ := measurable_fst
  have hr₂ : Measurable r₂ := measurable_fst.comp measurable_snd
  have hτ : Measurable τ := measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hη : Measurable η := measurable_snd.comp (measurable_snd.comp measurable_snd)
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
  let Z (ω : Ω) := thresholdFit 0 c (r₁ ω) (r₂ ω) (τ ω) γ₀
  let d (ω : Ω) := inner ℝ c (r₂ ω)
  have hZe : Z = (τ ⁻¹' Ici γ₀).indicator d := by
    funext ω
    by_cases h : γ₀ ≤ τ ω <;> simp [Z, d, thresholdFit, h]
  have hZm : Measurable Z := by
    rw [hZe]
    exact ((innerSL ℝ c).continuous.measurable.comp hr₂).indicator (hτ measurableSet_Ici)
  have hZ₄ : MemLp Z 4 P := by
    rw [hZe]
    exact ((innerSL ℝ c).comp_memLp' hR₂).indicator (hτ measurableSet_Ici)
  have hR₁₂ : MemLp r₁ 2 P := hR₁.mono_exponent (by norm_num)
  have hR₂₂ : MemLp r₂ 2 P := hR₂.mono_exponent (by norm_num)
  have hZ₂ : MemLp Z 2 P := hZ₄.mono_exponent (by norm_num)
  have hE₂ : MemLp η 2 P := hE.mono_exponent (by norm_num)
  let Φ (t : ℝ) := thresholdPopulationFeature r₁ r₂ τ t
  let G (t : ℝ) := Ch02.gramMatrix P (Φ t)
  let u (t : ℝ) := Ch02.crossMoment P (Φ t) Z
  have hRankP : ∀ t ∈ Γ, ∀ b : E[k₁] × E[k₂], b ≠ 0 →
      0 < ∫ ω, (thresholdFit b.1 b.2 (r₁ ω) (r₂ ω) (τ ω) t)^2 ∂P := by
    intro t ht b hb
    let v (ω : Ω) := thresholdFit b.1 b.2 (r₁ ω) (r₂ ω) (τ ω) t
    have hv : Measurable v := by
      let j := fun ω : Ω => inner ℝ b.2 (r₂ ω)
      have hJ : Measurable j := (innerSL ℝ b.2).continuous.measurable.comp hr₂
      have hEq : v = fun ω => inner ℝ b.1 (r₁ ω) + (τ ⁻¹' Ici t).indicator j ω := by
        funext ω
        by_cases h : t ≤ τ ω <;> simp [v, j, thresholdFit, h]
      rw [hEq]
      exact ((innerSL ℝ b.1).continuous.measurable.comp hr₁).add (hJ.indicator (hτ measurableSet_Ici))
    have hEq := hLaw.integral_comp (f := fun ω => (v ω)^2) (hv.pow_const 2).aestronglyMeasurable
    rw [← hEq]
    exact hRank t ht b hb
  have hIdP : ∀ t ∈ Γ, t ≠ γ₀ → ∀ b : E[k₁] × E[k₂],
      0 < ∫ ω, (Z ω - thresholdFit b.1 b.2 (r₁ ω) (r₂ ω) (τ ω) t)^2 ∂P := by
    intro t ht hne b
    let j (ω : Ω) := inner ℝ b.2 (r₂ ω)
    let v (ω : Ω) := inner ℝ b.1 (r₁ ω) + (τ ⁻¹' Ici t).indicator j ω
    have hJ : Measurable j := (innerSL ℝ b.2).continuous.measurable.comp hr₂
    have hv : Measurable v :=
      ((innerSL ℝ b.1).continuous.measurable.comp hr₁).add (hJ.indicator (hτ measurableSet_Ici))
    have hEq : (fun ω => thresholdFit b.1 b.2 (r₁ ω) (r₂ ω) (τ ω) t) = v := by
      funext ω
      by_cases h : t ≤ τ ω <;> simp [v, j, thresholdFit, h]
    rw [show (∫ ω, (Z ω - thresholdFit b.1 b.2 (r₁ ω) (r₂ ω) (τ ω) t)^2 ∂P) =
        ∫ ω, (Z ω - v ω)^2 ∂P from
      integral_congr_ae (ae_of_all _ fun ω =>
        congrArg (fun s : ℝ => (Z ω - s)^2) (congrFun hEq ω))]
    rw [← hLaw.integral_comp (f := fun ω => (Z ω - v ω)^2) ((hZm.sub hv).pow_const 2).aestronglyMeasurable]
    have hvEval (ξ : Ξ) : v (X 0 ξ) = thresholdFit b.1 b.2 (x₁ 0 ξ) (x₂ 0 ξ) (q 0 ξ) t :=
      (congrFun hEq (X 0 ξ)).symm
    simp only [Function.comp_apply, hvEval]
    exact hIdentified t ht hne b
  obtain ⟨hG, hPos⟩ := threshold_population_gram_from_hypotheses r₁ r₂ τ hr₁ hr₂ hτ hR₁ hR₂ hDensityP hRankP
  have hu : Continuous u := threshold_population_crossMoment_continuous r₁ r₂ τ hZ₂ hτ hAtom
    (threshold_euclidean_coordinate_memLp hr₂ hR₂₂)
  have hL₀ : thresholdPopulationResidualLoss P r₁ r₂ τ Z γ₀ = 0 := by
    let β := thresholdCoefficients ((0 : E[k₁]), c)
    have hEval (ω : Ω) : Φ γ₀ ω ⬝ᵥ β = Z ω :=
      thresholdDesign_mulVec (fun _ => r₁ ω) (fun _ => r₂ ω) (fun _ => τ ω) γ₀
        ((0 : E[k₁]), c) (0 : Fin 1)
    have hAss : Ch02.Assumption2_1 P (Φ γ₀) Z :=
      ⟨hZ₂, threshold_population_feature_memLp r₁ r₂ τ γ₀ hr₁ hr₂ hτ hR₁₂ hR₂₂, hPos γ₀ hγ⟩
    have hβ : Ch02.blpSqError P (Φ γ₀) Z β = 0 := by
      simp [Ch02.blpSqError, hEval]
    have hMin := (Ch02.result_2_18_explicit_linear_projection hAss).1 β
    have hNonneg : 0 ≤ (β - Ch02.blpCoef P (Φ γ₀) Z) ⬝ᵥ
        (G γ₀ *ᵥ (β - Ch02.blpCoef P (Φ γ₀) Z)) := by
      simpa only [star_trivial] using
        (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hPos γ₀ hγ).posSemidef).2
          (β - Ch02.blpCoef P (Φ γ₀) Z)
    have hEq := (Ch02.result_2_20_linear_predictor_error_variance hAss).1
    change Ch02.blpSqError P (Φ γ₀) Z (Ch02.blpCoef P (Φ γ₀) Z) =
      thresholdPopulationResidualLoss P r₁ r₂ τ Z γ₀ at hEq
    have hErrNonneg : 0 ≤ Ch02.blpSqError P (Φ γ₀) Z (Ch02.blpCoef P (Φ γ₀) Z) := by
      unfold Ch02.blpSqError
      exact integral_nonneg fun _ => sq_nonneg _
    linarith only [hβ, hMin, hNonneg, hEq, hErrNonneg]
  have hSep (ε : ℝ) (hε : 0 < ε) : ∃ m > 0, ∀ t ∈ Γ, ε ≤ |t - γ₀| →
      m ≤ thresholdGramScoreGain (G γ₀) (u γ₀) - thresholdGramScoreGain (G t) (u t) := by
    obtain ⟨m, hm, hGap⟩ := threshold_population_residual_separation
      r₁ r₂ τ hZ₂ hr₁ hr₂ hτ hAtom hR₁₂ hR₂₂ hΓ hPos hIdP hε
    refine ⟨m, hm, fun t ht hd => ?_⟩
    have h := hGap t ht hd
    change (∫ ω, (Z ω)^2 ∂P) - thresholdGramScoreGain (G γ₀) (u γ₀) = 0 at hL₀
    change m ≤ (∫ ω, (Z ω)^2 ∂P) - thresholdGramScoreGain (G t) (u t) at h
    linarith only [hL₀, h]
  have hZero (t : ℝ) : Ch02.crossMoment P (Φ t) η = 0 := by
    funext j
    let Reg := fun ξ => (x₁ 0 ξ, x₂ 0 ξ, q 0 ξ)
    let H := MeasurableSpace.comap Reg inferInstance
    let _ : MeasurableSpace Ξ := mΞ
    have hReg : Measurable Reg := (hx₁ 0).prodMk ((hx₂ 0).prodMk (hq 0))
    have hR : Measurable[H] Reg := measurable_iff_comap_le.mpr le_rfl
    let V (ξ : Ξ) := Φ t (X 0 ξ) j
    have hVm : Measurable[H] V := by
      let g (b : E[k₁] × E[k₂] × ℝ) := thresholdPopulationFeature
        Prod.fst (Prod.fst ∘ Prod.snd) (Prod.snd ∘ Prod.snd) t b j
      have hg : Measurable g := by
        cases j with
        | inl i =>
          exact ((EuclideanSpace.proj i).continuous.measurable).comp measurable_fst
        | inr i =>
          let r (b : E[k₁] × E[k₂] × ℝ) := b.2.2
          let v (b : E[k₁] × E[k₂] × ℝ) := (b.2.1).ofLp i
          have hq' : Measurable r := measurable_snd.comp measurable_snd
          have hv : Measurable v := ((EuclideanSpace.proj i).continuous.measurable).comp
            (measurable_fst.comp measurable_snd)
          convert hv.indicator (hq' (measurableSet_Ici (a := t))) using 1
          funext b
          by_cases ht : t ≤ r b <;> simp [g, r, v, thresholdPopulationFeature, thresholdDesign, ht]
      exact hg.comp hR
    have hVp := threshold_population_feature_memLp r₁ r₂ τ t hr₁ hr₂ hτ hR₁₂ hR₂₂ j
    have hInt : Integrable (fun ω => Φ t ω j * η ω) P := hVp.integrable_mul hE₂
    have hInt0 : Integrable (V * e 0) μ := hLaw.integrable_comp hInt
    have hEint : Integrable (e 0) μ := he₄.integrable (by norm_num)
    have hPull := condExp_mul_of_stronglyMeasurable_left hVm.stronglyMeasurable hInt0 hEint
    have hMz : μ[V * e 0 | H] =ᵐ[μ] 0 := by
      filter_upwards [hPull, hmean] with ξ h1 h2
      have h2' : μ[e 0 | H] ξ = 0 := h2
      exact h1.trans (by simp only [Pi.mul_apply, h2', mul_zero, Pi.zero_apply])
    change (∫ ω, Φ t ω j * η ω ∂P) = 0
    rw [← hLaw.integral_comp hInt.aestronglyMeasurable]
    change (∫ ξ, (V * e 0) ξ ∂μ) = 0
    rw [← integral_condExp hReg.comap_le, integral_congr_ae hMz]
    simp
  obtain ⟨l, r, hI⟩ := bddBelow_bddAbove_iff_subset_Icc.1 ⟨hΓ.bddBelow, hΓ.bddAbove⟩
  have hlr : l ≤ r := (hI hγ).1.trans (hI hγ).2
  let δ (n : ℕ) := (n : ℝ)^(-α)
  let s (n : ℕ) := (n : ℝ)^α
  let w (n i : ℕ) (ξ : Ξ) := Z (X i ξ) + s n * e i ξ
  have hδ (n : ℕ) (hn : 0 < n) : δ n ≠ 0 :=
    (Real.rpow_pos_of_pos (by exact_mod_cast hn) _).ne'
  have hY (n : ℕ) (hn : 0 < n) (i : ℕ) (ξ : Ξ) :
      y n i ξ = inner ℝ a (x₁ i ξ) + δ n * w n i ξ := by
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hScale : δ n * s n = 1 := by
      unfold δ s
      rw [← Real.rpow_add hn', neg_add_cancel, Real.rpow_zero]
    rw [hy n i ξ]
    change thresholdFit a (δ n • c) (x₁ i ξ) (x₂ i ξ) (q i ξ) γ₀ + e i ξ = _
    simp only [thresholdFit, w, Z, X, r₁, r₂, τ, inner_zero_left, zero_add, real_inner_smul_left]
    by_cases ht : γ₀ ≤ q i ξ <;> simp only [ht, ite_true, ite_false] <;> linear_combination
      -(e i ξ) * hScale
  have hSG := threshold_sample_gram_uniform_wlln X hind hid hLaw r₁ r₂ τ hr₁ hr₂ hτ hR₁ hR₂ hAtom l r
  have hSZ := threshold_sample_crossMoment_uniform_wlln X hind hid hLaw r₁ r₂ τ Z hr₁ hr₂ hτ hZm
    hR₁ hR₂ hZ₄ hAtom l r
  have hSE := threshold_noise_crossMoment_uniform X hX hind hid rfl r₁ r₂ τ η hr₁ hr₂ hτ hη
    hR₁ hR₂ hE hZero hlr s (threshold_rpow_div_sqrt_tendsto hα)
  refine profiledThresholdLoss_consistency_of_uniform_moments x₁ x₂ q y w a δ hδ hY hΓ hγ G u
    hG.continuousOn hu.continuousOn hPos hSep ?_ ?_ γhat hFit
  · intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hSG ε hε)
      (Eventually.of_forall fun _ => measureReal_nonneg) (Eventually.of_forall fun n => ?_)
    refine measureReal_mono ?_ (measure_ne_top μ _)
    rintro ξ ⟨t, ht, heq⟩
    exact ⟨t, hI ht, heq⟩
  · intro ε hε
    let Q (n : ℕ) (ξ : Ξ) (t : ℝ) (z : ℕ → ℝ) :=
      thresholdNormalizedSampleCrossMoment (n := n) (fun j => x₁ j ξ) (fun j => x₂ j ξ) (fun j => q j ξ) z t
    let bad₁ (n : ℕ) := {ξ | ∃ t ∈ Icc l r, ε/2 ≤ ‖Q n ξ t (fun j => Z (X j ξ)) - u t‖}
    let bad₂ (n : ℕ) := {ξ | ∃ t ∈ Icc l r, ε/2 ≤ ‖s n • Q n ξ t (fun j => e j ξ)‖}
    have h1 : Tendsto (fun n => μ.real (bad₁ n)) atTop (𝓝 0) := hSZ (ε/2) (half_pos hε)
    have h2 : Tendsto (fun n => μ.real (bad₂ n)) atTop (𝓝 0) := hSE (ε/2) (half_pos hε)
    have hT : Tendsto (fun n => μ.real (bad₁ n) + μ.real (bad₂ n)) atTop (𝓝 0) := by
      simpa only [zero_add] using h1.add h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hT
      (Eventually.of_forall fun _ => measureReal_nonneg) (Eventually.of_forall fun n => ?_)
    have hsub : {ξ | ∃ t ∈ Γ, ε ≤ ‖Q n ξ t (fun j => w n j ξ) - u t‖} ⊆ bad₁ n ∪ bad₂ n := by
      rintro ξ ⟨t, ht, hξ⟩
      by_contra hbad
      have hB₁ : ‖Q n ξ t (fun j => Z (X j ξ)) - u t‖ < ε/2 :=
        lt_of_not_ge fun h => hbad (Or.inl ⟨t, hI ht, h⟩)
      have hB₂ : ‖s n • Q n ξ t (fun j => e j ξ)‖ < ε/2 :=
        lt_of_not_ge fun h => hbad (Or.inr ⟨t, hI ht, h⟩)
      have hEq : Q n ξ t (fun j => w n j ξ) - u t =
          (Q n ξ t (fun j => Z (X j ξ)) - u t) + s n • Q n ξ t (fun j => e j ξ) := by
        simp only [Q, w, thresholdNormalizedSampleCrossMoment_linear]
        abel
      rw [hEq] at hξ
      linarith only [hξ, hB₁, hB₂, norm_add_le
        (Q n ξ t (fun j => Z (X j ξ)) - u t) (s n • Q n ξ t (fun j => e j ξ))]
    exact (measureReal_mono hsub (measure_ne_top μ _)).trans (measureReal_union_le (bad₁ n) (bad₂ n))

end Hansen_METRICS.Ch23
