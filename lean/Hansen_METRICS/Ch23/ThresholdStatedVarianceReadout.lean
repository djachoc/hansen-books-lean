import Hansen_METRICS.Ch23.ThresholdTrueCutoffVariance
import Hansen_METRICS.Ch23.ThresholdPopulationRank
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Matrix
open scoped BigOperators ENNReal Matrix Topology

namespace Hansen_METRICS.Ch23

local notation "E[" k "]" => EuclideanSpace ℝ (Fin k)

private theorem threshold_variance_feature_measurable {Ω : Type*} [MeasurableSpace Ω]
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

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic).
At the true cutoff, the fitted residual variance converges to the constant
conditional error variance under the original threshold-regression assumptions. -/
theorem threshold_stated_trueCutoff_loss_consistent {Ξ : Type*} [mΞ : MeasurableSpace Ξ]
    (μ : Measure Ξ) [IsProbabilityMeasure μ] {k₁ k₂ : ℕ}
    (x₁ : ℕ → Ξ → E[k₁]) (x₂ : ℕ → Ξ → E[k₂]) (q e : ℕ → Ξ → ℝ)
    (hx₁ : ∀ i, Measurable (x₁ i)) (hx₂ : ∀ i, Measurable (x₂ i))
    (hq : ∀ i, Measurable (q i)) (he : ∀ i, Measurable (e i))
    (hind : iIndepFun (fun i ξ => (x₁ i ξ, x₂ i ξ, q i ξ, e i ξ)) μ)
    (hid : ∀ i, IdentDistrib (fun ξ => (x₁ i ξ, x₂ i ξ, q i ξ, e i ξ))
      (fun ξ => (x₁ 0 ξ, x₂ 0 ξ, q 0 ξ, e 0 ξ)) μ μ)
    (h₁ : MemLp (x₁ 0) 4 μ) (h₂ : MemLp (x₂ 0) 4 μ) (he₄ : MemLp (e 0) 4 μ)
    (hmean : μ[e 0 | MeasurableSpace.comap (fun ξ => (x₁ 0 ξ, x₂ 0 ξ, q 0 ξ)) inferInstance]
      =ᵐ[μ] 0)
    (σ : ℝ)
    (hvar : μ[fun ξ => (e 0 ξ)^2 |
        MeasurableSpace.comap (fun ξ => (x₁ 0 ξ, x₂ 0 ξ, q 0 ξ)) inferInstance]
      =ᵐ[μ] fun _ => σ)
    (γ₀ : ℝ) (Γ : Set ℝ) (hγ : γ₀ ∈ Γ) (f : ℝ → ℝ)
    (hDensity : μ.map (q 0) = volume.withDensity (fun t => ENNReal.ofReal (f t)))
    (hRank : ∀ γ ∈ Γ, ∀ b : E[k₁] × E[k₂], b ≠ 0 →
      0 < ∫ ξ, (thresholdFit b.1 b.2 (x₁ 0 ξ) (x₂ 0 ξ) (q 0 ξ) γ)^2 ∂μ)
    (a : E[k₁]) (c : ℕ → E[k₂]) (y : ℕ → ℕ → Ξ → ℝ)
    (hy : ∀ n i ξ, y n i ξ = thresholdFit a (c n) (x₁ i ξ) (x₂ i ξ) (q i ξ) γ₀ + e i ξ) :
    TendstoInMeasure μ (fun n ξ => profiledThresholdLoss n
      (fun i => x₁ i ξ) (fun i => x₂ i ξ) (fun i => q i ξ) (fun i => y n i ξ) γ₀)
      atTop (fun _ => σ) := by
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
  have hRankP : ∀ t ∈ Γ, ∀ b : E[k₁] × E[k₂], b ≠ 0 →
      0 < ∫ ω, (thresholdFit b.1 b.2 (r₁ ω) (r₂ ω) (τ ω) t)^2 ∂P := by
    intro t ht b hb
    let Φ (ω : Ω) := thresholdPopulationFeature r₁ r₂ τ t ω
    let W (ω : Ω) := (Φ ω ⬝ᵥ thresholdCoefficients b)^2
    have hm : Measurable W := by
      unfold W dotProduct
      exact (Finset.measurable_sum _ (fun j _ =>
        (threshold_variance_feature_measurable hr₁ hr₂ hτ t j).mul_const _)).pow_const _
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
  let Rg (ξ : Ξ) := (x₁ 0 ξ, x₂ 0 ξ, q 0 ξ)
  let G := MeasurableSpace.comap Rg inferInstance
  let _ : MeasurableSpace Ξ := mΞ
  have hReg : Measurable[G] Rg := measurable_iff_comap_le.mpr le_rfl
  have hG : G ≤ mΞ := ((hx₁ 0).prodMk ((hx₂ 0).prodMk (hq 0))).comap_le
  have hOrth (t : ℝ) : Ch02.crossMoment P (thresholdPopulationFeature r₁ r₂ τ t) η = 0 := by
    funext j
    let W (ω : Ω) := (thresholdPopulationFeature r₁ r₂ τ t ω j) * η ω
    have hW : Measurable W := (threshold_variance_feature_measurable hr₁ hr₂ hτ t j).mul hη
    change ∫ ω, W ω ∂P = 0
    rw [← hLaw.integral_comp hW.aestronglyMeasurable]
    let v (ξ : Ξ) := thresholdPopulationFeature (x₁ 0) (x₂ 0) (q 0) t ξ j
    have hv : Measurable[G] v := @threshold_variance_feature_measurable Ξ G k₁ k₂
      (x₁ 0) (x₂ 0) (q 0) (measurable_fst.comp hReg) (measurable_fst.comp (measurable_snd.comp hReg))
      (measurable_snd.comp (measurable_snd.comp hReg)) t j
    have hV₂ := threshold_population_feature_memLp (x₁ 0) (x₂ 0) (q 0) t (hx₁ 0) (hx₂ 0) (hq 0)
      (h₁.mono_exponent (by norm_num)) (h₂.mono_exponent (by norm_num)) j
    have hInt : Integrable (v * e 0) μ := hV₂.integrable_mul
      (he₄.mono_exponent (by norm_num : 2 ≤ (4 : ℝ≥0∞)))
    have hp := condExp_mul_of_stronglyMeasurable_left hv.stronglyMeasurable hInt
      (he₄.integrable (by norm_num))
    have hPmean : μ[v * e 0 | G] =ᵐ[μ] 0 := by
      filter_upwards [hp,hmean] with ξ hw h0
      change μ[e 0 | G] ξ = 0 at h0
      simp only [hw, Pi.mul_apply, h0, mul_zero, Pi.zero_apply]
    change ∫ ξ, (v * e 0) ξ ∂μ = 0
    rw [← integral_condExp hG, integral_congr_ae hPmean]
    simp
  have hVarP : ∫ ω, (η ω)^2 ∂P = σ := by
    rw [← hLaw.integral_comp (hη.pow_const 2).aestronglyMeasurable]
    change ∫ ξ, (e 0 ξ)^2 ∂μ = σ
    rw [← integral_condExp hG, integral_congr_ae hvar]
    simp
  exact threshold_trueCutoff_loss_consistent X hX hind hid rfl r₁ r₂ τ η
    hr₁ hr₂ hτ hη hR₁ hR₂ hE hAtom γ₀ (hPos γ₀ hγ) hOrth hVarP a c y hy

end Hansen_METRICS.Ch23
