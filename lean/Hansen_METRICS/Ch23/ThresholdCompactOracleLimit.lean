import Hansen_METRICS.Ch23.ThresholdCompactSupremum
import Hansen_METRICS.Ch23.ThresholdBrownianConcatenation
import Hansen_METRICS.Ch23.ThresholdBrownianCompactLaw

noncomputable section

open MeasureTheory ProbabilityTheory Set AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped NNReal Topology ENNReal

namespace Hansen_METRICS.Ch23

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic).
The normalized score carrier and compact supremum give the law of the
two-sided Brownian compact maximum at the rescaled horizon. -/
theorem threshold_compact_oracle_improvement_law {Ω : Type*}
    [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    (R c : ℝ≥0) (hc : c ≠ 0) (σ : ℝ) (hσ : 0 < σ)
    {W₁ W₂ W : ℝ≥0 → Ω → ℝ}
    (h₁ : IsBrownianReal W₁ ν) (h₂ : IsBrownianReal W₂ ν)
    (hRead : ∀ᵐ ω ∂ν, ∀ s : ℝ, -(R : ℝ) ≤ s → s ≤ (R : ℝ) →
      -2 * Real.sqrt (c : ℝ) * (W (Real.toNNReal (s+R)) ω - W R ω) - (c : ℝ) * |s| =
        2 * (if s ≤ 0 then W₁ ((c : ℝ) * |s|).toNNReal ω
             else W₂ ((c : ℝ) * |s|).toNNReal ω) - (c : ℝ) * |s|)
    (G : Ω → LinfT (Icc (-(R : ℝ)) (R : ℝ))) (hG : AEMeasurable G ν)
    (hScore : ∀ᵐ ω ∂ν, ∀ s : Icc (-(R : ℝ)) (R : ℝ), G ω s =
      (σ * Real.sqrt (c : ℝ)) * W (Real.toNNReal (s.val+R)) ω) :
    let I := Icc (-(R : ℝ)) (R : ℝ)
    let zero : I := ⟨0, neg_nonpos.mpr R.coe_nonneg, R.coe_nonneg⟩
    let drift (s : I) := (c : ℝ) * |s.val|
    ((ν.map G).map (fun p => (-σ⁻¹) • p)).map (thresholdCompactSup zero drift) =
        ν.map (thresholdBrownianCompactMax W₁ W₂ (c*R)) := by
  intro I zero drift
  let Φ (z : LinfT I) := thresholdCompactSup zero drift ((-σ⁻¹) • z)
  have hLower : BddBelow (range drift) := ⟨0, by rintro _ ⟨s,rfl⟩; dsimp [drift]; positivity⟩
  have hΦ : Continuous Φ := (thresholdCompactSup_lipschitz zero drift hLower).continuous.comp
    (continuous_id.const_smul (-σ⁻¹ : ℝ))
  have hLaw : (ν.map G).map Φ = ν.map (thresholdBrownianCompactMax W₁ W₂ (c*R)) := by
    rw [AEMeasurable.map_map_of_aemeasurable hΦ.measurable.aemeasurable hG]
    apply Measure.map_congr
    filter_upwards [hRead, hScore, h₁.cont, h₂.cont, h₁.eval_zero_ae_eq_zero, h₂.eval_zero_ae_eq_zero]
      with ω hR hS hC₁ hC₂ hZ₁ hZ₂
    change thresholdCompactSup zero drift ((-σ⁻¹) • G ω) = _
    rw [← threshold_brownian_compact_readout_eq_max hC₁ hC₂ hZ₁ hZ₂ R c hc]
    unfold thresholdCompactSup
    congr 1
    apply congrArg range
    funext s
    rw [← hR s.val s.property.1 s.property.2]
    have hz : G ω zero = (σ * Real.sqrt (c : ℝ)) * W R ω := by
      simpa [zero] using hS zero
    change 2 * ((-σ⁻¹) * G ω s - (-σ⁻¹) * G ω zero) - (c : ℝ) * |s.val| = _
    rw [hS s, hz]
    field_simp [hσ.ne']
    ring
  have hS : Measurable (fun p : LinfT I => (-σ⁻¹ : ℝ) • p) :=
    (continuous_id.const_smul (-σ⁻¹ : ℝ)).measurable
  rw [Measure.map_map (thresholdCompactSup_lipschitz zero drift hLower).continuous.measurable hS]
  exact hLaw

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic).
The normalized compact oracle improvement has the compact two-sided Brownian maximum
law whenever the local score paths have their Brownian limit. -/
theorem threshold_compact_oracle_improvement_weakLimit {Ξ Ω : Type*}
    [MeasurableSpace Ξ] [MeasurableSpace Ω] {μ : Measure Ξ} {ν : Measure Ω}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (R c : ℝ≥0) (hc : c ≠ 0) (σ : ℝ) (hσ : 0 < σ)
    {W₁ W₂ W : ℝ≥0 → Ω → ℝ}
    (h₁ : IsBrownianReal W₁ ν) (h₂ : IsBrownianReal W₂ ν)
    (hRead : ∀ᵐ ω ∂ν, ∀ s : ℝ, -(R : ℝ) ≤ s → s ≤ (R : ℝ) →
      -2 * Real.sqrt (c : ℝ) * (W (Real.toNNReal (s+R)) ω - W R ω) - (c : ℝ) * |s| =
        2 * (if s ≤ 0 then W₁ ((c : ℝ) * |s|).toNNReal ω
             else W₂ ((c : ℝ) * |s|).toNNReal ω) - (c : ℝ) * |s|)
    (Y : ℕ → Ξ → LinfT (Icc (-(R : ℝ)) (R : ℝ)))
    (G : Ω → LinfT (Icc (-(R : ℝ)) (R : ℝ))) (hG : AEMeasurable G ν)
    (hScore : ∀ᵐ ω ∂ν, ∀ s : Icc (-(R : ℝ)) (R : ℝ), G ω s =
      (σ * Real.sqrt (c : ℝ)) * W (Real.toNNReal (s.val+R)) ω)
    (hWeak : WeakConvergesOuter (fun _ => μ) Y (ν.map G)) :
    let I := Icc (-(R : ℝ)) (R : ℝ)
    let zero : I := ⟨0, neg_nonpos.mpr R.coe_nonneg, R.coe_nonneg⟩
    let drift (s : I) := (c : ℝ) * |s.val|
    WeakConvergesOuter (fun _ => μ)
      (fun n ξ => thresholdCompactSup zero drift ((-σ⁻¹) • Y n ξ))
      (ν.map (thresholdBrownianCompactMax W₁ W₂ (c*R))) := by
  intro I zero drift
  let : IsProbabilityMeasure (ν.map G) := (Measure.isProbabilityMeasure_map_iff hG).2 inferInstance
  have hLower : BddBelow (range drift) := ⟨0, by rintro _ ⟨s,rfl⟩; dsimp [drift]; positivity⟩
  let M (p : LinfT I) := (-σ⁻¹) • p
  have hM : Continuous M := continuous_id.const_smul (-σ⁻¹ : ℝ)
  have hMapped := WeakConvergesOuter.continuous_comp (g := M) hWeak hM
  let : IsProbabilityMeasure ((ν.map G).map M) :=
    (Measure.isProbabilityMeasure_map_iff hM.measurable.aemeasurable).2 inferInstance
  have hSup := thresholdCompactSup_weakLimit hMapped zero drift hLower
  have hLaw := threshold_compact_oracle_improvement_law R c hc σ hσ h₁ h₂ hRead G hG hScore
  exact hLaw ▸ hSup

end Hansen_METRICS.Ch23
