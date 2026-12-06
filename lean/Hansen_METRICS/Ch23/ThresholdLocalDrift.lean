import Hansen_METRICS.Ch23.ThresholdLocalMoments
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace Hansen_METRICS.Ch23

/-- A predictable scalar regressor times a conditionally homoskedastic
error has the prescribed conditional first two moments on the smaller
threshold sigma-algebra. -/
theorem threshold_conditional_score_moments {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G H : MeasurableSpace Ω}
    (hHG : H ≤ G) (hG : G ≤ mΩ) {d e : Ω → ℝ} (hd : Measurable[G] d)
    (he : Integrable e P) (he2 : Integrable (fun ω => (e ω)^2) P)
    (hde : Integrable (d * e) P) (hde2 : Integrable (fun ω => (d ω * e ω)^2) P)
    {σ : ℝ} {D : Ω → ℝ} (hD : P[fun ω => (d ω)^2 | H] =ᵐ[P] D)
    (hme : P[e | G] =ᵐ[P] 0) (hve : P[fun ω => (e ω)^2 | G] =ᵐ[P] fun _ => σ) :
    P[d * e | H] =ᵐ[P] 0 ∧
      P[fun ω => (d ω * e ω)^2 | H] =ᵐ[P] fun ω => σ * D ω := by
  have hd2 : Measurable[G] (fun ω => (d ω)^2) := hd.pow_const 2
  have hmul0 := condExp_mul_of_stronglyMeasurable_left hd.stronglyMeasurable hde he
  have hmul0' : P[d * e | G] =ᵐ[P] 0 := by
    filter_upwards [hmul0, hme] with ω hw hω
    simp only [hw, Pi.mul_apply, hω, Pi.zero_apply, mul_zero]
  have hmul2 : P[fun ω => (d ω * e ω)^2 | G] =ᵐ[P] σ • (fun ω => (d ω)^2) := by
    have hEq : (fun ω => (d ω * e ω) ^ 2) =
        ((fun ω => (d ω)^2) * (fun ω => (e ω)^2)) := by
      funext ω
      exact mul_pow _ _ _
    rw [hEq] at hde2
    have h := condExp_mul_of_stronglyMeasurable_left hd2.stronglyMeasurable hde2 he2
    rw [hEq]
    filter_upwards [h, hve] with ω hw hv
    simp only [hw, hv, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, mul_comm (d ω ^ 2)]
  constructor
  · apply (condExp_condExp_of_le hHG hG).symm.trans
    exact (condExp_congr_ae hmul0').trans (ae_of_all _ fun ω => by rw [condExp_zero])
  · refine (condExp_condExp_of_le hHG hG).symm.trans ?_
    refine (condExp_congr_ae hmul2).trans ?_
    refine (condExp_smul σ (fun ω => (d ω)^2) H).trans ?_
    filter_upwards [hD] with ω hw
    simp only [Pi.smul_apply, hw, smul_eq_mul]

/-- The empirical mean of the marked bin, normalized by its bandwidth,
has the same limit as its population mean. -/
theorem threshold_local_conditional_mark_wlln {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Ξ} [IsProbabilityMeasure μ]
    (X : ℕ → Ξ → Ω) (hX : Measurable (X 0))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hLaw : μ.map (X 0) = P)
    {q z : Ω → ℝ} (hq : Measurable q) (hz : Measurable z) (hz₂ : MemLp z 2 P)
    {f D : ℝ → ℝ} (hf : Measurable f)
    (hDensity : P.map q = volume.withDensity (fun t => ENNReal.ofReal (f t)))
    (hD : P[z | MeasurableSpace.comap q inferInstance] =ᵐ[P] fun ω => D (q ω))
    {γ u v : ℝ} (huv : u ≤ v) (hfc : ContinuousAt f γ) (hfγ : 0 ≤ f γ)
    (hDc : ContinuousAt D γ)
    {U : Set ℝ} (hU : U ∈ 𝓝 γ) {C : ℝ} (hC : 0 ≤ C)
    (hLoc : ∀ᵐ ω ∂P, q ω ∈ U →
      P[fun ω => (z ω)^2 | MeasurableSpace.comap q inferInstance] ω ≤ C)
    {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (h0 : Tendsto h atTop (𝓝 0))
    (hnT : Tendsto (fun n : ℕ => (n : ℝ) * h n) atTop atTop) :
    TendstoInMeasure μ
      (Ch19.normalizedKernelSum X h (fun n => (thresholdLocalBin q γ (h n) u v).indicator z))
      atTop (fun _ => (v-u) * f γ * D γ) := by
  let A (n : ℕ) := thresholdLocalBin q γ (h n) u v
  let V (n : ℕ) := (A n).indicator z
  have hAm (n : ℕ) : MeasurableSet (A n) := thresholdLocalBin_measurableSet hq _ _ _ _
  have hVm (n : ℕ) : Measurable (V n) := hz.indicator (hAm n)
  have hV2 (n : ℕ) : MemLp (V n) 2 P := hz₂.indicator (hAm n)
  have hX₀ : HasLaw (X 0) P μ := ⟨hX.aemeasurable, hLaw⟩
  have hMean : Tendsto (fun n => (h n)⁻¹ * ∫ ω, V n (X 0 ω) ∂μ) atTop
      (𝓝 ((v-u) * f γ * D γ)) := by
    have hPop := threshold_local_conditional_mark_limit hq (hz₂.integrable (by norm_num)) hf
      hDensity hD huv hfc hfγ hDc hh h0
    refine hPop.congr fun n => ?_
    have hi : (∫ ω, V n (X 0 ω) ∂μ) = ∫ ω, V n ω ∂P :=
      hX₀.integral_comp (hVm n).aestronglyMeasurable
    rw [hi]
    exact congrArg ((h n)⁻¹ * ·) (integral_indicator (hAm n)).symm
  obtain ⟨K, _, hK⟩ := threshold_local_conditional_mark_bound hq hz₂.integrable_sq hf
    hDensity huv hfc hfγ hU hC hLoc hh h0
  have hSecond : ∃ K : ℝ, ∀ᶠ n in atTop, (∫ ω, V n (X 0 ω) ^ 2 ∂μ) ≤ K * h n := by
    refine ⟨K, ?_⟩
    filter_upwards [hK] with n hn
    have heq : (fun ω => V n ω ^ 2) = (A n).indicator (fun ω => (z ω)^2) := by
      funext ω
      by_cases hω : ω ∈ A n <;> simp [V, hω]
    have hi := hX₀.integral_comp ((hVm n).pow_const 2).aestronglyMeasurable
    change (∫ ω, V n (X 0 ω) ^ 2 ∂μ) = (∫ ω, V n ω ^ 2 ∂P) at hi
    rw [hi, heq, integral_indicator (hAm n)]
    exact hn
  exact Ch19.normalizedKernelSum_tendsto hind hid hh hnT hVm
    (fun n => hX₀.memLp_comp (hV2 n)) hMean hSecond

end Hansen_METRICS.Ch23
