import Hansen_METRICS.Ch23.ThresholdLocalMoments

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Hansen_METRICS.Ch23

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). The local conditional mark bound holds at every positive width in a
deterministic neighborhood, so it can be used simultaneously on dyadic
threshold bands. -/
theorem threshold_local_conditional_mark_bound_nearby {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {q z : Ω → ℝ} (hq : Measurable q)
    (hz : Integrable z P) {f : ℝ → ℝ} (hf : Measurable f)
    (hDensity : P.map q = volume.withDensity (fun t => ENNReal.ofReal (f t)))
    {γ u v : ℝ} (huv : u ≤ v) (hfc : ContinuousAt f γ) (hfγ : 0 ≤ f γ)
    {U : Set ℝ} (hU : U ∈ 𝓝 γ) {C : ℝ} (hC : 0 ≤ C)
    (hLoc : ∀ᵐ ω ∂P, q ω ∈ U → P[z | MeasurableSpace.comap q inferInstance] ω ≤ C) :
    ∃ K ≥ 0, ∃ ρ > 0, ∀ r > 0, r < ρ →
      (∫ ω in thresholdLocalBin q γ r u v, z ω ∂P) ≤ K * r := by
  by_contra hFail
  push Not at hFail
  have hε (n : ℕ) : 0 < ((n : ℝ)+1)⁻¹ := by positivity
  choose H hH₀ hHlt hHbad using fun n : ℕ =>
    hFail ((n : ℝ)+1) (by positivity) ((n : ℝ)+1)⁻¹ (hε n)
  have hTop : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ)+1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hTop
  have hHd : Tendsto H atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv
      (Eventually.of_forall fun n => (hH₀ n).le) (Eventually.of_forall fun n => (hHlt n).le)
  obtain ⟨K, _, hTail⟩ := threshold_local_conditional_mark_bound hq hz hf hDensity
    huv hfc hfγ hU hC hLoc hH₀ hHd
  have hGe : ∀ᶠ n : ℕ in atTop, K ≤ (n : ℝ)+1 :=
    (tendsto_atTop.1 hTop K)
  obtain ⟨n, hBn, hK⟩ := (hTail.and hGe).exists
  exact (not_lt_of_ge (hBn.trans (mul_le_mul_of_nonneg_right hK (hH₀ n).le))) (hHbad n)

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). The population drift of a marked local bin has a uniform positive
linear lower bound for every sufficiently small positive width. -/
theorem threshold_local_conditional_mark_positive_drift {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {q z : Ω → ℝ} (hq : Measurable q)
    (hz : Integrable z P) {f D : ℝ → ℝ} (hf : Measurable f)
    (hDensity : P.map q = volume.withDensity (fun t => ENNReal.ofReal (f t)))
    (hD : P[z | MeasurableSpace.comap q inferInstance] =ᵐ[P] fun ω => D (q ω))
    {γ u v : ℝ} (huv : u < v) (hfc : ContinuousAt f γ) (hfγ : 0 < f γ)
    (hDc : ContinuousAt D γ) (hDγ : 0 < D γ) :
    ∃ ρ > 0, ∀ r > 0, r < ρ →
      ((v-u) * f γ * D γ / 2) * r ≤ ∫ ω in thresholdLocalBin q γ r u v, z ω ∂P := by
  by_contra hFail
  push Not at hFail
  have hε (n : ℕ) : 0 < ((n : ℝ)+1)⁻¹ := by positivity
  choose H hH₀ hHlt hHbad using fun n : ℕ => hFail ((n : ℝ)+1)⁻¹ (hε n)
  have hTop : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ)+1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hTop
  have hHd : Tendsto H atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv
      (Eventually.of_forall fun n => (hH₀ n).le) (Eventually.of_forall fun n => (hHlt n).le)
  have hlim := threshold_local_conditional_mark_limit hq hz hf hDensity hD huv.le hfc hfγ.le
    hDc hH₀ hHd
  have hPos : 0 < (v-u) * f γ * D γ := by positivity
  have hGood := hlim.eventually (Ioi_mem_nhds (half_lt_self hPos))
  obtain ⟨n, hn⟩ := hGood.exists
  have hLower := mul_lt_mul_of_pos_left hn (hH₀ n)
  change H n * ((v-u) * f γ * D γ / 2) < H n *
    ((H n)⁻¹ * ∫ ω in thresholdLocalBin q γ (H n) u v, z ω ∂P) at hLower
  rw [← mul_assoc, mul_inv_cancel₀ (hH₀ n).ne', one_mul] at hLower
  linarith only [hLower, hHbad n]

end Hansen_METRICS.Ch23
