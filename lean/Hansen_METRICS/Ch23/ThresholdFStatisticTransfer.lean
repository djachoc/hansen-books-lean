import StatLean.AsymptoticStatistics.ForMathlib.InProbability
import StatLean.AsymptoticStatistics.ForMathlib.Slutsky

noncomputable section

open Filter MeasureTheory Set AsymptoticStatistics
open scoped Topology

namespace Hansen_METRICS.Ch23

private theorem threshold_tendstoInMeasure_comp_const {Ξ : Type*} [MeasurableSpace Ξ]
    {μ : Measure Ξ} [IsProbabilityMeasure μ] {X : ℕ → Ξ → ℝ} {x : ℝ}
    (hX : TendstoInMeasure μ X atTop (fun _ => x))
    {f : ℝ → ℝ} (hf : ContinuousAt f x) :
    TendstoInMeasure μ (fun n ξ => f (X n ξ)) atTop (fun _ => f x) := by
  rw [tendstoInMeasure_iff_measureReal_dist] at hX ⊢
  intro ε hε
  obtain ⟨δ, hδ, hMod⟩ := (Metric.continuousAt_iff.1 hf) ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hX δ hδ)
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  refine Eventually.of_forall fun n => measureReal_mono ?_ (measure_ne_top μ _)
  intro ξ hξ
  exact le_of_not_gt (fun h => not_lt_of_ge hξ (hMod h))

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). The fitted threshold loss has the same probability limit as the
true-cutoff loss when the sample-size-scaled improvement is tight. The
ratio statistic then has the weak limit of the improvement divided by
the positive limiting residual variance. -/
theorem threshold_fitted_F_of_numerator_limit {Ξ : Type*} [MeasurableSpace Ξ]
    {μ : Measure Ξ} [IsProbabilityMeasure μ] {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (Q₀ Qhat : ℕ → Ξ → ℝ) (hQ₀ : ∀ n, Measurable (Q₀ n)) (hQhat : ∀ n, Measurable (Qhat n))
    {σ : ℝ} (hσ : 0 < σ)
    (hTrue : TendstoInMeasure μ Q₀ atTop (fun _ => σ))
    (hNum : WeakConverges (fun n => μ.map (fun ξ => (n : ℝ)*(Q₀ n ξ - Qhat n ξ))) ν) :
    TendstoInMeasure μ Qhat atTop (fun _ => σ) ∧
      WeakConverges (fun n => μ.map (fun ξ => (n : ℝ)*(Q₀ n ξ - Qhat n ξ) / Qhat n ξ))
        (ν.map (fun t => t/σ)) := by
  let N (n : ℕ) (ξ : Ξ) := (n : ℝ)*(Q₀ n ξ - Qhat n ξ)
  have hNm (n : ℕ) : Measurable (N n) := ((hQ₀ n).sub (hQhat n)).const_mul _
  have hBound : IsBoundedInProb (fun _ => μ) N := isBoundedInProb_of_weakConverges hNm hNum
  have hGone : TendstoInProbZero (fun _ => μ) (fun n ξ => Q₀ n ξ - Qhat n ξ) :=
    tendstoInProbZero_of_isBoundedInProb_smul (sqn := fun n : ℕ => (n : ℝ))
      tendsto_natCast_atTop_atTop hBound
  have hFit : TendstoInMeasure μ Qhat atTop (fun _ => σ) := by
    rw [tendstoInMeasure_iff_measureReal_dist] at hTrue ⊢
    intro ε hε
    have h₁ := hTrue (ε/2) (half_pos hε)
    have h₂ := hGone (ε/2) (half_pos hε)
    have hSum : Tendsto (fun n => μ.real {ξ | ε/2 ≤ dist (Q₀ n ξ) σ} +
        μ.real {ξ | ε/2 ≤ ‖Q₀ n ξ - Qhat n ξ‖}) atTop (𝓝 0) := by
      simpa only [zero_add] using h₁.add h₂
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hSum
      (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    refine Eventually.of_forall fun n => ?_
    have hSub : {ξ | ε ≤ dist (Qhat n ξ) σ} ⊆
        {ξ | ε/2 ≤ dist (Q₀ n ξ) σ} ∪ {ξ | ε/2 ≤ ‖Q₀ n ξ - Qhat n ξ‖} := by
      intro ξ hξ
      by_contra hBad
      have hD₀ : dist (Q₀ n ξ) σ < ε/2 := lt_of_not_ge fun h => hBad (Or.inl h)
      have hDH : dist (Qhat n ξ) (Q₀ n ξ) < ε/2 := by
        rw [dist_comm, dist_eq_norm]
        exact lt_of_not_ge fun h => hBad (Or.inr h)
      change ε ≤ dist (Qhat n ξ) σ at hξ
      linarith only [hD₀, hDH, hξ, dist_triangle (Qhat n ξ) (Q₀ n ξ) σ]
    exact (measureReal_mono hSub).trans (measureReal_union_le _ _)
  refine ⟨hFit, ?_⟩
  have hInv := threshold_tendstoInMeasure_comp_const hFit (continuousAt_inv₀ hσ.ne')
  have hInvZero : TendstoInProbZero (fun _ => μ) (fun n ξ => (Qhat n ξ)⁻¹ - σ⁻¹) := by
    rw [tendstoInMeasure_iff_measureReal_norm] at hInv
    exact hInv
  have hDist := tendstoInProbZero_of_isBoundedInProb_mul hBound hInvZero
  let f := fun x : ℝ => x/σ
  have hf : Continuous f := continuous_id.div_const _
  have hNumN : WeakConverges (fun n => μ.map (N n)) ν := hNum
  have hMap := hNumN.map hf hf.measurable
  have hmEq (n : ℕ) : (μ.map (N n)).map f = μ.map (fun ξ => N n ξ/σ) :=
    Measure.map_map hf.measurable (hNm n)
  simp_rw [hmEq] at hMap
  let : IsProbabilityMeasure (ν.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.measurable.aemeasurable).2 inferInstance
  refine WeakConverges.slutsky_of_tendstoInMeasure_dist (P := fun _ => μ)
    (X := fun n ξ => N n ξ/σ) (Y := fun n ξ => N n ξ/Qhat n ξ)
    (fun n => ((hNm n).div_const _).aemeasurable)
    (fun n => ((hNm n).div (hQhat n)).aemeasurable) hMap ?_
  intro ε hε
  have heq (n : ℕ) (ξ : Ξ) :
      dist (N n ξ/σ) (N n ξ/Qhat n ξ) = ‖N n ξ • ((Qhat n ξ)⁻¹ - σ⁻¹)‖ := by
    rw [Real.dist_eq, abs_sub_comm, Real.norm_eq_abs, smul_eq_mul,
      div_eq_mul_inv, div_eq_mul_inv, ← mul_sub]
  simpa only [heq] using hDist ε hε

end Hansen_METRICS.Ch23
