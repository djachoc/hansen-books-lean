import StatLean.AsymptoticStatistics.ForMathlib.WeakConvergence.OuterMapping
import Hansen_METRICS.Ch23.ThresholdCompactProfile
import Hansen_METRICS.Ch23.ThresholdFStatisticTransfer
import Hansen_METRICS.Ch23.ThresholdBrownianCompactLaw

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set AsymptoticStatistics TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Hansen_METRICS.Ch23

local notation "E[" k "]" => EuclideanSpace ℝ (Fin k)

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). The normalized compact fitted-limit laws and cutoff localization,
together with consistency of the true-cutoff residual variance, yield
the F statistic's all-time Brownian maximum law. -/
theorem threshold_fitted_F_weakLimit_of_compact_laws {Ξ Ω : Type*}
    [MeasurableSpace Ξ] [MeasurableSpace Ω] {μ : Measure Ξ} [IsProbabilityMeasure μ]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {k₁ k₂ : ℕ}
    (x₁ : ℕ → Ξ → E[k₁]) (x₂ : ℕ → Ξ → E[k₂]) (q : ℕ → Ξ → ℝ)
    (y : ℕ → ℕ → Ξ → ℝ)
    (hx₁ : ∀ i, Measurable (x₁ i)) (hx₂ : ∀ i, Measurable (x₂ i))
    (hq : ∀ i, Measurable (q i)) (hy : ∀ n i, Measurable (y n i))
    (γ₀ : ℝ) (γhat : ℕ → Ξ → ℝ) (hγhat : ∀ n, Measurable (γhat n))
    {Γ : Set ℝ} (hγ : γ₀ ∈ interior Γ) (h : ℕ → ℝ) (hh : ∀ n, 0 < h n)
    (h0 : Tendsto h atTop (𝓝 0))
    (hFit : ∀ n, ∀ᵐ ξ ∂μ, IsMinOn (profiledThresholdLoss n (fun i => x₁ i ξ) (fun i => x₂ i ξ)
      (fun i => q i ξ) (fun i => y n i ξ)) Γ (γhat n ξ))
    (hRate : ∀ ε > 0, ∃ M > 0, ∀ᶠ n in atTop, μ.real {ξ | M*h n ≤ |γhat n ξ-γ₀|} < ε)
    {σ : ℝ} (hσ : 0 < σ) {c : ℝ≥0} (hc : 0 < c)
    {W₁ W₂ : ℝ≥0 → Ω → ℝ} (hW₁ : IsBrownianReal W₁ ν) (hW₂ : IsBrownianReal W₂ ν)
    (hWind : IndepFun (fun ω t => W₁ t ω) (fun ω t => W₂ t ω) ν)
    (hC : ∀ R : ℕ, WeakConvergesOuter (fun _ => μ)
      (fun n ξ => thresholdCompactProfileImprovement n ξ x₁ x₂ q y γ₀ (h n) R / σ)
      (ν.map (thresholdBrownianCompactMax W₁ W₂ (c*(R : ℝ≥0))))) :
    let Q₀ (n : ℕ) (ξ : Ξ) := profiledThresholdLoss n (fun i => x₁ i ξ)
      (fun i => x₂ i ξ) (fun i => q i ξ) (fun i => y n i ξ) γ₀
    let Qhat (n : ℕ) (ξ : Ξ) := profiledThresholdLoss n (fun i => x₁ i ξ)
      (fun i => x₂ i ξ) (fun i => q i ξ) (fun i => y n i ξ) (γhat n ξ)
    TendstoInMeasure μ Q₀ atTop (fun _ => σ) →
    WeakConverges (fun n => μ.map (fun ξ => (n : ℝ)*(Q₀ n ξ - Qhat n ξ) / Qhat n ξ))
      thresholdMaxExponentialLaw := by
  dsimp only
  intro hTrue
  let Q₀ (n : ℕ) (ξ : Ξ) := profiledThresholdLoss n (fun i => x₁ i ξ)
    (fun i => x₂ i ξ) (fun i => q i ξ) (fun i => y n i ξ) γ₀
  let Qhat (n : ℕ) (ξ : Ξ) := profiledThresholdLoss n (fun i => x₁ i ξ)
    (fun i => x₂ i ξ) (fun i => q i ξ) (fun i => y n i ξ) (γhat n ξ)
  let H (R : ℕ) := c*(R : ℝ≥0)
  let νR (R : ℕ) := ν.map (thresholdBrownianCompactMax W₁ W₂ (H R))
  let f (x : ℝ) := σ*x
  have hf : Continuous f := continuous_const.mul continuous_id
  have hMono : Monotone H := by
    intro i j hij
    dsimp only [H]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hij) (by positivity)
  have hTop : Tendsto H atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ≥0)).eventually_ge_atTop (b/c)] with n hn
    exact (div_le_iff₀ hc).1 hn |>.trans_eq (mul_comm _ _)
  have hLaw : WeakConverges νR thresholdMaxExponentialLaw :=
    threshold_brownian_compact_max_weakLimit hW₁ hW₂ hWind H hMono hTop
  let νR' (R : ℕ) := (νR R).map f
  let ν' := thresholdMaxExponentialLaw.map f
  have hL : WeakConverges νR' ν' := hLaw.map hf hf.measurable
  have hCR (R : ℕ) : WeakConvergesOuter (fun _ => μ)
      (fun n ξ => thresholdCompactProfileImprovement n ξ x₁ x₂ q y γ₀ (h n) R) (νR' R) := by
    have hm : AEMeasurable (thresholdBrownianCompactMax W₁ W₂ (H R)) ν := by
      unfold thresholdBrownianCompactMax
      apply AEMeasurable.ennreal_toReal
      refine AEMeasurable.iSup fun j => ?_
      let s := min (H R) (denseSeq ℝ≥0 j)
      change AEMeasurable (fun ω => ENNReal.ofReal (max
        (2 * W₁ s ω - (s : ℝ)) (2 * W₂ s ω - (s : ℝ)))) ν
      exact ((((hW₁.aemeasurable s).const_mul 2).sub_const _).max
        (((hW₂.aemeasurable s).const_mul 2).sub_const _)).ennreal_ofReal
    let : IsProbabilityMeasure (νR R) := (Measure.isProbabilityMeasure_map_iff hm).2 inferInstance
    have hScaled := WeakConvergesOuter.continuous_comp (hC R) hf
    have heq :
        (fun n : ℕ => f ∘ fun ξ => thresholdCompactProfileImprovement n ξ x₁ x₂ q y γ₀ (h n) R / σ) =
        (fun n ξ => thresholdCompactProfileImprovement n ξ x₁ x₂ q y γ₀ (h n) R) := by
      funext n ξ
      dsimp only [f,Function.comp_apply]
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ hσ.ne']
    rwa [heq] at hScaled
  have hNum := threshold_profileImprovement_weakLimit_of_compact x₁ x₂ q y hx₁ hx₂ hq hy
    γ₀ γhat hγhat hγ h hh h0 hFit hRate νR' hCR hL
  have hQ₀ (n : ℕ) : Measurable (Q₀ n) :=
    measurable_profiledThresholdLoss n x₁ x₂ q (y n) (fun _ => γ₀) hx₁ hx₂ hq (hy n) measurable_const
  have hQhat (n : ℕ) : Measurable (Qhat n) :=
    measurable_profiledThresholdLoss n x₁ x₂ q (y n) (γhat n) hx₁ hx₂ hq (hy n) (hγhat n)
  let : IsProbabilityMeasure ν' := (Measure.isProbabilityMeasure_map_iff hf.measurable.aemeasurable).2 inferInstance
  have hF := (threshold_fitted_F_of_numerator_limit Q₀ Qhat hQ₀ hQhat hσ hTrue hNum).2
  have hInv : ν'.map (fun t => t/σ) = thresholdMaxExponentialLaw := by
    unfold ν'
    have hm : Measurable (fun t : ℝ => t/σ) := (continuous_id.div_const σ).measurable
    rw [Measure.map_map hm hf.measurable]
    have heq : ((fun t : ℝ => t/σ) ∘ f) = id := by
      funext t
      exact mul_div_cancel_left₀ t hσ.ne'
    rw [heq, Measure.map_id]
  rwa [hInv] at hF

end Hansen_METRICS.Ch23
