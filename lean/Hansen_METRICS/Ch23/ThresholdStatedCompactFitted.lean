import Hansen_METRICS.Ch23.ThresholdCompactFittedLimit
import Hansen_METRICS.Ch23.ThresholdCompactProfileRemainder
import Hansen_METRICS.Ch23.ThresholdRegularSampleGram
import Hansen_METRICS.Ch23.ThresholdStatedShellMoments
import Hansen_METRICS.Ch23.ThresholdStatedCompactDrift
import Hansen_METRICS.Ch23.ThresholdStatedCompactScore

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Matrix AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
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

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). For the sample of Result 23.7, the actual normalized compact fitted
profile has the same weak limit as the Brownian score-plus-drift oracle. -/
theorem threshold_stated_fitted_compact_limit {Ξ : Type*}
    [MeasurableSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ] {k₁ k₂ : ℕ}
    (x₁ : ℕ → Ξ → E[k₁]) (x₂ : ℕ → Ξ → E[k₂]) (q e : ℕ → Ξ → ℝ)
    (hx₁ : ∀ i, Measurable (x₁ i)) (hx₂ : ∀ i, Measurable (x₂ i))
    (hq : ∀ i, Measurable (q i)) (he : ∀ i, Measurable (e i))
    (hind : iIndepFun (fun i ξ => (x₁ i ξ, x₂ i ξ, q i ξ, e i ξ)) μ)
    (hid : ∀ i, IdentDistrib (fun ξ => (x₁ i ξ, x₂ i ξ, q i ξ, e i ξ))
      (fun ξ => (x₁ 0 ξ, x₂ 0 ξ, q 0 ξ, e 0 ξ)) μ μ)
    (σ : ℝ) (hσ : 0 < σ)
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
    (y : ℕ → ℕ → Ξ → ℝ)
    (hy : ∀ n i ξ, y n i ξ = thresholdFit a ((n : ℝ) ^ (-α) • c)
      (x₁ i ξ) (x₂ i ξ) (q i ξ) γ₀ + e i ξ)
    (R : ℕ) {νI : Measure (LinfT (Icc (-(R:ℝ)) (R:ℝ)))} [IsProbabilityMeasure νI]
    (Y : ℕ → Ξ → LinfT (Icc (-(R:ℝ)) (R:ℝ)))
    (hY : WeakConvergesOuter (fun _ => μ) Y νI) :
    let X (i : ℕ) (ξ : Ξ) := (x₁ i ξ, x₂ i ξ, q i ξ, e i ξ)
    let P := μ.map (X 0)
    let q' (ω : E[k₁] × E[k₂] × ℝ × ℝ) := ω.2.2.1
    let z' (ω : E[k₁] × E[k₂] × ℝ × ℝ) := inner ℝ c ω.2.1 * ω.2.2.2
    let T := Icc (-(R : ℝ)) (R : ℝ)
    let t₀ : T := ⟨0, ⟨neg_nonpos.mpr (Nat.cast_nonneg _), Nat.cast_nonneg _⟩⟩
    (∀ n ξ (t : T), Y n ξ t = empiricalProcess P n (fun i : Fin n => X i.val ξ)
      (thresholdLocalScore q' z' γ₀ (thresholdLocalBandwidth α n) (-(R : ℝ)) t.val)) →
    WeakConvergesOuter (fun _ => μ) (fun n ξ => thresholdCompactProfileImprovement n ξ
      x₁ x₂ q y γ₀ (thresholdLocalBandwidth α n) R / σ)
      ((νI.map (fun f : LinfT T => (-σ⁻¹) • f)).map
        (thresholdCompactSup t₀ (fun t => (f γ₀ * D γ₀ / σ) * |t.val|))) := by
  dsimp only
  intro hRead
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
  let h := thresholdLocalBandwidth α
  let δ := fun n : ℕ => (n : ℝ)^(-α)
  let T := Icc (-(R : ℝ)) (R : ℝ)
  have hI : (0 : ℝ) ∈ T := ⟨neg_nonpos.mpr (Nat.cast_nonneg _), Nat.cast_nonneg _⟩
  have hh (n : ℕ) : 0 < h n := thresholdLocalBandwidth_pos α n
  obtain ⟨h0,hnh⟩ := thresholdLocalBandwidth_limits hα₀ hα
  have hδ (n : ℕ) (hn : 0 < n) : 0 < δ n := by
    exact Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  have hScale (n : ℕ) (hn : 0 < n) : (n : ℝ)*(δ n)^2*h n = 1 := by
    have hr := (threshold_local_effect_scale α hn).1
    calc
      _ = (δ n)^2*((n : ℝ)*h n) := by ring
      _ = _ := hr
  have hScale₂ (n : ℕ) (hn : 0 < n) : δ n * Real.sqrt ((n : ℝ)*h n) = 1 :=
    (threshold_local_effect_scale α hn).2
  let z (ω : Ω) := inner ℝ c (r₂ ω) * η ω
  let z₁ (ω : Ω) := η ω * inner ℝ c (r₂ ω)
  let w (ω : Ω) := (‖r₁ ω‖+‖r₂ ω‖) * |inner ℝ c (r₂ ω)|
  have hInner : Measurable (fun ω => inner ℝ c (r₂ ω)) := (innerSL ℝ c).continuous.measurable.comp hr₂
  have hzm : Measurable z₁ := hη.mul hInner
  have hwm : Measurable w := (hr₁.norm.add hr₂.norm).mul (continuous_abs.measurable.comp hInner)
  have hZP : MemLp z₁ 2 P := (memLp_map_measure_iff hzm.aestronglyMeasurable (hX 0).aemeasurable).2 hN₂
  have hWP : MemLp w 2 P := (memLp_map_measure_iff hwm.aestronglyMeasurable (hX 0).aemeasurable).2 hW₂
  have hZmean : P[z₁ | MeasurableSpace.comap τ inferInstance] =ᵐ[P] 0 :=
    threshold_conditional_mean_map_zero hXP hτ (hZP.integrable (by norm_num)) hNz
  have hzEq : z = z₁ := by funext ω; exact mul_comm _ _
  have hz : Integrable z P := by rw [hzEq]; exact hZP.integrable (by norm_num)
  have hz₀ : P[z | MeasurableSpace.comap τ inferInstance] =ᵐ[P] 0 := by rwa [hzEq]
  obtain ⟨s, hs, L, hL, M, hM, ρ, hρ, hB⟩ := hLocal
  have hIntegral (v lo hi : ℝ) {g : Ω → ℝ} (hg : Measurable g) :
      (∫ ω in thresholdLocalBin τ γ₀ v lo hi, g ω ∂P) =
        ∫ ξ in thresholdLocalBin (q 0) γ₀ v lo hi, g (X 0 ξ) ∂μ := by
    let B := thresholdLocalBin τ γ₀ v lo hi
    let A := thresholdLocalBin (q 0) γ₀ v lo hi
    have hBm : MeasurableSet B := thresholdLocalBin_measurableSet hτ _ _ _ _
    have hAm : MeasurableSet A := thresholdLocalBin_measurableSet (hq 0) _ _ _ _
    have hEq : B.indicator g ∘ X 0 = A.indicator (g ∘ X 0) := by
      funext ξ
      by_cases hz : ξ ∈ A
      · have hh : X 0 ξ ∈ B := hz
        simp [Function.comp_apply,hz,hh]
      · have hh : X 0 ξ ∉ B := hz
        simp [Function.comp_apply,hz,hh]
    change ∫ ω in B, g ω ∂P = ∫ ξ in A, g (X 0 ξ) ∂μ
    rw [← integral_indicator hBm, ← hLaw.integral_comp (hg.indicator hBm).aestronglyMeasurable,
      hEq,integral_indicator hAm]
    rfl
  let C' := L*((R : ℝ)+1)
  have hC' : 0 < C' := mul_pos hL (by positivity)
  let B (n : ℕ) := thresholdLocalBin τ γ₀ (h n) (-(R : ℝ)) (R : ℝ)
  have hWeight : ∀ᶠ n in atTop, (∫ ω in B n, w ω ∂P) ≤ C'*h n ∧
      (∫ ω in B n, (w ω)^2 ∂P) ≤ C'*h n := by
    have hT : Tendsto (fun n => ((R : ℝ)+1)*h n) atTop (𝓝 0) := by
      simpa only [mul_zero] using h0.const_mul ((R : ℝ)+1)
    filter_upwards [hT.eventually (Iio_mem_nhds hρ)] with n hn
    let u := ((R : ℝ)+1)*h n
    have hu : 0 < u := mul_pos (by positivity) (hh n)
    let A := thresholdLocalBin τ γ₀ u (-2) 2
    have hSub : B n ⊆ A := by
      intro ω hω
      have hb := thresholdLocalBin_bound (hh n) hω
      have hR : 0 ≤ (R : ℝ) := Nat.cast_nonneg _
      rw [abs_neg, abs_of_nonneg hR, max_self] at hb
      change (-2 : ℝ) ≤ (τ ω-γ₀)/u ∧ (τ ω-γ₀)/u < 2
      refine ⟨(le_div_iff₀ hu).2 ?_,(div_lt_iff₀ hu).2 ?_⟩
      · have hb' := (abs_le.1 hb).1
        dsimp only [u]
        nlinarith only [hb',hh n, mul_nonneg hR (hh n).le]
      · have hb' := (abs_le.1 hb).2
        dsimp only [u]
        nlinarith only [hb',hh n, mul_nonneg hR (hh n).le]
    obtain ⟨_,_,_,_,_,hW,hW'⟩ := hB u hu hn
    have hW₁ : (∫ ω in A, w ω ∂P) ≤ L*u := by
      rw [hIntegral u (-2) 2 hwm]
      exact hW
    have hW₂' : (∫ ω in A, (w ω)^2 ∂P) ≤ L*u := by
      rw [hIntegral u (-2) 2 (hwm.pow_const _)]
      exact hW'
    have hWnon : ∀ ω, 0 ≤ w ω := fun _ => by dsimp [w]; positivity
    have hBound₁ := setIntegral_mono_set (hWP.integrable (by norm_num)).integrableOn
      (ae_of_all _ hWnon) (ae_of_all _ hSub)
    have hBound₂ := setIntegral_mono_set hWP.integrable_sq.integrableOn
      (ae_of_all _ fun ω => sq_nonneg (w ω)) (ae_of_all _ hSub)
    exact ⟨hBound₁.trans (hW₁.trans_eq (by dsimp [C',u]; ring)),
      hBound₂.trans (hW₂'.trans_eq (by dsimp [C',u]; ring))⟩
  have hγΓ := interior_subset hγ
  have hRemainder := threshold_compact_profile_remainder_vanish X hX hind hid rfl r₁ r₂ τ η
    hr₁ hr₂ hτ hη hR₁ hR₂ hE hAtom γ₀ c (hPos γ₀ hγΓ) hOrth hI h δ hh h0 hnh hδ hScale hC' hWP hWeight
  let DD (n : ℕ) (ξ : Ξ) (u : ℝ) := thresholdDesign (n := n)
    (fun i => x₁ i ξ) (fun i => x₂ i ξ) (fun i => q i ξ) u
  have hPD : Tendsto (fun n => μ.real {ξ | ∃ t : T,
      ¬((DD n ξ (γ₀+h n*t.val))ᵀ * DD n ξ (γ₀+h n*t.val)).PosDef}) atTop (𝓝 0) := by
    obtain ⟨b,hb,hB⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hγ)
    have htlim : Tendsto (fun n => (R : ℝ)*h n) atTop (𝓝 0) := by
      simpa only [mul_zero] using h0.const_mul (R : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hGram
      (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    filter_upwards [htlim.eventually (Iio_mem_nhds hb)] with n hn
    refine measureReal_mono ?_ (measure_ne_top μ _)
    rintro ξ ⟨t,ht⟩
    refine ⟨γ₀+h n*t.val, ?_, fun hg => ht hg.1⟩
    apply hB
    rw [Metric.mem_ball,Real.dist_eq,add_sub_cancel_left,abs_mul,abs_of_pos (hh n),mul_comm]
    exact (mul_le_mul_of_nonneg_right (abs_le.mpr t.prop) (hh n).le).trans_lt hn
  have hDrift' := threshold_stated_compact_signal_drift μ x₁ x₂ q e hx₁ hx₂ hq he hind hid h₁ h₂ c
    hγ hC hfm hfc hfp.le hDensity hDc hD (-(R : ℝ)) (R : ℝ) h hh h0 hnh
  have hDrift (ε : ℝ) (hε : 0 < ε) : Tendsto (fun n : ℕ => μ.real {ξ | ∃ t : T, ε ≤
      |((n : ℝ)*h n)⁻¹ * ∑ i : Fin n,
        (thresholdLocalBin τ γ₀ (h n) (-(R : ℝ)) t.val).indicator
          (fun ω => (inner ℝ c (r₂ ω))^2) (X i.val ξ) - (t.val+(R : ℝ))*(f γ₀*D γ₀)|})
      atTop (𝓝 0) := by
    refine (hDrift' ε hε).congr fun n => ?_
    apply congrArg μ.real
    ext ξ
    have heq (t : ℝ) : (∑ i : Fin n,
        (thresholdLocalBin τ γ₀ (h n) (-(R : ℝ)) t).indicator (fun ω => (inner ℝ c (r₂ ω))^2)
          (X i.val ξ)) =
        ∑ i : Fin n, (thresholdLocalBin (fun i : Fin n => q i.val ξ) γ₀ (h n) (-(R : ℝ)) t).indicator
          (fun i => (inner ℝ c (x₂ i.val ξ))^2) i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : X i.val ξ ∈ thresholdLocalBin τ γ₀ (h n) (-(R : ℝ)) t
      · have hi' : i ∈ thresholdLocalBin (fun i : Fin n => q i.val ξ) γ₀ (h n) (-(R : ℝ)) t := hi
        simp [hi,hi',X,r₂]
      · have hi' : i ∉ thresholdLocalBin (fun i : Fin n => q i.val ξ) γ₀ (h n) (-(R : ℝ)) t := hi
        simp [hi,hi']
    simp only [mem_ofPred_eq, Subtype.exists, exists_prop, heq, sub_neg_eq_add, mul_assoc, T]
  exact threshold_compact_fitted_improvement_weakLimit X r₁ r₂ τ η hτ a c γ₀ R
    hσ (mul_nonneg hfp.le hDp.le) h δ hh hScale₂ y hy Y hY hz hz₀ hRead hPD hDrift hRemainder

end Hansen_METRICS.Ch23
