import Hansen_METRICS.Ch23.ThresholdStatedCompactScore
import Hansen_METRICS.Ch23.ThresholdCompactOracleLimit

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped ENNReal NNReal Topology

namespace Hansen_METRICS.Ch23

local notation "E[" k "]" => EuclideanSpace ℝ (Fin k)

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic).
The original local threshold scores converge to a Brownian carrier whose
normalized compact supremum has the exact two-sided maximum law. -/
theorem threshold_stated_compact_oracle_carrier {Ξ Ω : Type*}
    [MeasurableSpace Ξ] [MeasurableSpace Ω] {μ : Measure Ξ} [IsProbabilityMeasure μ]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {k₁ k₂ : ℕ}
    (x₁ : ℕ → Ξ → E[k₁]) (x₂ : ℕ → Ξ → E[k₂]) (q e : ℕ → Ξ → ℝ)
    (hx₁ : ∀ i, Measurable (x₁ i)) (hx₂ : ∀ i, Measurable (x₂ i))
    (hq : ∀ i, Measurable (q i)) (he : ∀ i, Measurable (e i))
    (hind : iIndepFun (fun i ξ => (x₁ i ξ, x₂ i ξ, q i ξ, e i ξ)) μ)
    (hid : ∀ i, IdentDistrib (fun ξ => (x₁ i ξ, x₂ i ξ, q i ξ, e i ξ))
      (fun ξ => (x₁ 0 ξ, x₂ 0 ξ, q 0 ξ, e 0 ξ)) μ μ)
    (σ : ℝ) (hσ : 0 < σ)
    (hmean : μ[e 0 | MeasurableSpace.comap (fun ξ => (x₁ 0 ξ, x₂ 0 ξ, q 0 ξ)) inferInstance]
      =ᵐ[μ] 0)
    (hvar : μ[fun ξ => (e 0 ξ)^2 | MeasurableSpace.comap
      (fun ξ => (x₁ 0 ξ, x₂ 0 ξ, q 0 ξ)) inferInstance] =ᵐ[μ] fun _ => σ)
    (he₄ : MemLp (e 0) 4 μ)
    (hMark : Integrable (fun ξ => ((‖x₁ 0 ξ‖ + ‖x₂ 0 ξ‖)*e 0 ξ)^4) μ)
    {γ : ℝ} {Γ : Set ℝ} (hΓ : IsCompact Γ) (hγ : γ ∈ interior Γ)
    (hLoc : ∃ K : ℝ, ∀ᵐ ξ ∂μ, q 0 ξ ∈ Γ →
      μ[fun ξ => ((‖x₁ 0 ξ‖ + ‖x₂ 0 ξ‖)*e 0 ξ)^4 | MeasurableSpace.comap (q 0) inferInstance] ξ ≤ K)
    (f D : ℝ → ℝ) (hfm : Measurable f) (hfc : ContinuousAt f γ) (hfPos : 0 < f γ)
    (hDensity : μ.map (q 0) = volume.withDensity (fun t => ENNReal.ofReal (f t)))
    (hDc : ContinuousAt D γ) (hDPos : 0 < D γ)
    (c : E[k₂]) (hD : μ[fun ξ => (inner ℝ c (x₂ 0 ξ))^2 | MeasurableSpace.comap (q 0) inferInstance]
        =ᵐ[μ] fun ξ => D (q 0 ξ))
    {α : ℝ} (hα : 0 < α) (hα₂ : α < 1/2)
    {W₁ W₂ : ℝ≥0 → Ω → ℝ} (hW₁ : IsBrownianReal W₁ ν) (hW₂ : IsBrownianReal W₂ ν)
    (hWind : IndepFun (fun ω t => W₁ t ω) (fun ω t => W₂ t ω) ν) (R : ℝ≥0) :
    let I := Icc (-(R : ℝ)) (R : ℝ)
    let zero : I := ⟨0, neg_nonpos.mpr R.coe_nonneg, R.coe_nonneg⟩
    let rate := Real.toNNReal (f γ * D γ / σ)
    let drift (s : I) := (rate : ℝ) * |s.val|
    let X (i : ℕ) (ξ : Ξ) := (x₁ i ξ, x₂ i ξ, q i ξ, e i ξ)
    let Q := μ.map (X 0)
    let q' (x : E[k₁] × E[k₂] × ℝ × ℝ) := x.2.2.1
    let z' (x : E[k₁] × E[k₂] × ℝ × ℝ) := inner ℝ c x.2.1 * x.2.2.2
    ∃ (Y : ℕ → Ξ → LinfT I) (νI : Measure (LinfT I)), IsProbabilityMeasure νI ∧
      (∀ n ξ t, Y n ξ t = empiricalProcess Q n (fun i : Fin n => X i.val ξ)
        (thresholdLocalScore q' z' γ (thresholdLocalBandwidth α n) (-(R : ℝ)) t.val)) ∧
      WeakConvergesOuter (fun _ => μ) Y νI ∧
      (νI.map (fun p => (-σ⁻¹) • p)).map (thresholdCompactSup zero drift) =
        ν.map (thresholdBrownianCompactMax W₁ W₂ (rate * R)) := by
  intro I zero rate drift X Q q' z'
  have hRate : 0 < f γ * D γ / σ := div_pos (mul_pos hfPos hDPos) hσ
  have hRateR : (rate : ℝ) = f γ * D γ / σ := Real.coe_toNNReal _ hRate.le
  have hrate : rate ≠ 0 := by intro h; simp [h] at hRateR; linarith
  obtain ⟨W, hW, hRead⟩ := threshold_brownian_compact_readout hW₁ hW₂ hWind R rate hrate
  have hR : -(R : ℝ) ≤ (R : ℝ) := (neg_nonpos.mpr R.coe_nonneg).trans R.coe_nonneg
  obtain ⟨Y, G, hY, hG, hScore, hWeak⟩ := threshold_stated_compact_brownian_score_limit
    x₁ x₂ q e hx₁ hx₂ hq he hind hid σ hσ hmean hvar he₄ hMark hΓ hγ hLoc
    f D hfm hfc hfPos hDensity hDc hDPos c hD hα hα₂ hW hR
  have hScale : Real.sqrt (f γ * (σ * D γ)) = σ * Real.sqrt (rate : ℝ) := by
    have hProd : f γ * (σ * D γ) = σ^2 * (rate : ℝ) := by
      rw [hRateR]
      field_simp
    rw [hProd, Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ.le]
  have hScore' : ∀ᵐ ω ∂ν, ∀ t : I, G ω t =
      (σ * Real.sqrt (rate : ℝ)) * W (Real.toNNReal (t.val+R)) ω := by
    simpa only [hScale, sub_neg_eq_add] using hScore
  refine ⟨Y, ν.map G, (Measure.isProbabilityMeasure_map_iff hG).2 inferInstance, hY, hWeak, ?_⟩
  exact threshold_compact_oracle_improvement_law R rate hrate σ hσ hW₁ hW₂ hRead G hG hScore'

end Hansen_METRICS.Ch23
