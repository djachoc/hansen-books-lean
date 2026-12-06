import Hansen_METRICS.Ch23.ThresholdStatedCompactOracleCarrier
import Hansen_METRICS.Ch23.ThresholdStatedCompactFitted
import Hansen_METRICS.Ch23.ThresholdStatedEstimatorRate
import Hansen_METRICS.Ch23.ThresholdStatedVarianceReadout
import Hansen_METRICS.Ch23.ThresholdFittedCompactTransfer
import Hansen_METRICS.Ch23.NonlinearLeastSquares
import Hansen_METRICS.Ch23.ThresholdBrownianPassage
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped ENNReal NNReal Topology

namespace Hansen_METRICS.Ch23

local notation "E[" k "]" => EuclideanSpace ℝ (Fin k)

abbrev statedProfiledThresholdLoss {Ξ : Type*} {k₁ k₂ : ℕ} (n : ℕ) (ξ : Ξ)
    (x₁ : ℕ → Ξ → E[k₁]) (x₂ : ℕ → Ξ → E[k₂]) (q : ℕ → Ξ → ℝ)
    (y : ℕ → ℕ → Ξ → ℝ) (γ : ℝ) : ℝ :=
  profiledThresholdLoss n (fun i => x₁ i ξ) (fun i => x₂ i ξ) (fun i => q i ξ) (fun i => y n i ξ) γ

def driftStaysBelow {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (t : ℝ) : Set Ω :=
  {ω | ∀ s : ℝ≥0, 2 * W s ω - (s : ℝ) ≤ t}

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). The limit law
and critical value for the profiled threshold-regression F statistic under local-to-zero
threshold effects and conditional homoskedasticity. -/
theorem result_23_7_asymptotic_distribution_threshold_f
    {Ξ Ω : Type} [MeasurableSpace Ξ] [MeasurableSpace Ω] {k₁ k₂ : ℕ}
    (μ : Measure Ξ) [IsProbabilityMeasure μ] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (x₁ : ℕ → Ξ → E[k₁]) (x₂ : ℕ → Ξ → E[k₂]) (q e : ℕ → Ξ → ℝ)
    (hMeas₁ : ∀ i, Measurable (x₁ i)) (hMeas₂ : ∀ i, Measurable (x₂ i))
    (hMeasq : ∀ i, Measurable (q i)) (hMease : ∀ i, Measurable (e i))
    (hind : iIndepFun (fun i ξ => (x₁ i ξ, x₂ i ξ, q i ξ, e i ξ)) μ)
    (hid : ∀ i, IdentDistrib (fun ξ => (x₁ i ξ, x₂ i ξ, q i ξ, e i ξ))
      (fun ξ => (x₁ 0 ξ, x₂ 0 ξ, q 0 ξ, e 0 ξ)) μ μ)
    (σ₂ : ℝ) (hσ₂ : 0 < σ₂)
    (hmean : ∀ i, μ[e i | MeasurableSpace.comap (fun ξ => (x₁ i ξ, x₂ i ξ, q i ξ)) inferInstance]
      =ᵐ[μ] 0)
    (hvariance : ∀ i, μ[fun ξ => e i ξ ^ 2 |
       MeasurableSpace.comap (fun ξ => (x₁ i ξ, x₂ i ξ, q i ξ)) inferInstance]
        =ᵐ[μ] fun _ => σ₂)
    (hMoment₁ : MemLp (x₁ 0) 4 μ) (hMoment₂ : MemLp (x₂ 0) 4 μ)
    (_hMomentQ : MemLp (q 0) 4 μ) (hMomentE : MemLp (e 0) 4 μ)
    (γ₀ : ℝ) (Γ : Set ℝ) (hΓ : IsCompact Γ) (hγ₀ : γ₀ ∈ interior Γ)
    (hMarkMoment : Integrable (fun ξ => ((‖x₁ 0 ξ‖ + ‖x₂ 0 ξ‖) * e 0 ξ) ^ 4) μ)
    (hConditionalMoment : ∃ K : ℝ, ∀ᵐ ξ ∂μ, q 0 ξ ∈ Γ →
      μ[fun ξ => (‖x₁ 0 ξ‖ + ‖x₂ 0 ξ‖) ^ 4 |
        MeasurableSpace.comap (q 0) inferInstance] ξ ≤ K ∧
      μ[fun ξ => ((‖x₁ 0 ξ‖ + ‖x₂ 0 ξ‖) * e 0 ξ) ^ 4 |
        MeasurableSpace.comap (q 0) inferInstance] ξ ≤ K)
    (f D : ℝ → ℝ) (hfm : Measurable f) (hf₀ : ContinuousAt f γ₀) (hfp : 0 < f γ₀)
    (_hfBound : ∃ K : ℝ, ∀ γ ∈ Γ, f γ ≤ K)
    (hDensity : μ.map (q 0) = volume.withDensity (fun t => ENNReal.ofReal (f t)))
    (hd₀ : ContinuousAt D γ₀) (hdp : 0 < D γ₀)
    (a : E[k₁]) (c : E[k₂]) (_hc : c ≠ 0) (α : ℝ) (hα₀ : 0 < α) (hα₁ : α < 1 / 2)
    (hD : μ[fun ξ => (inner ℝ c (x₂ 0 ξ)) ^ 2 | MeasurableSpace.comap (q 0) inferInstance]
      =ᵐ[μ] fun ξ => D (q 0 ξ))
    (hRank : ∀ γ ∈ Γ, ∀ b : E[k₁] × E[k₂], b ≠ 0 →
      0 < ∫ ξ, (thresholdFit b.1 b.2 (x₁ 0 ξ) (x₂ 0 ξ) (q 0 ξ) γ) ^ 2 ∂μ)
    (hIdentified : ∀ γ ∈ Γ, γ ≠ γ₀ → ∀ b : E[k₁] × E[k₂],
      0 < ∫ ξ, (thresholdFit 0 c (x₁ 0 ξ) (x₂ 0 ξ) (q 0 ξ) γ₀ -
        thresholdFit b.1 b.2 (x₁ 0 ξ) (x₂ 0 ξ) (q 0 ξ) γ) ^ 2 ∂μ)
    (y : ℕ → ℕ → Ξ → ℝ)
    (hy : ∀ (n i : ℕ) ξ, y n i ξ =
      thresholdFit a ((n : ℝ) ^ (-α) • c) (x₁ i ξ) (x₂ i ξ) (q i ξ) γ₀ + e i ξ)
    (γhat : ℕ → Ξ → ℝ) (hγMeas : ∀ n, Measurable (γhat n))
    (hγFit : ∀ n, ∀ᵐ ξ ∂μ,
      γhat n ξ ∈ Γ ∧ IsMinOn (statedProfiledThresholdLoss n ξ x₁ x₂ q y) Γ (γhat n ξ))
    (W₁ W₂ : ℝ≥0 → Ω → ℝ) (hW₁ : IsBrownianReal W₁ ν) (hW₂ : IsBrownianReal W₂ ν)
    (hWind : IndepFun (fun ω t => W₁ t ω) (fun ω t => W₂ t ω) ν) :
    (∀ p : ℝ, 0 < p → p < 1 →
      let crit := -2 * Real.log (1 - Real.sqrt (1 - p))
      0 < crit ∧ (1 - Real.exp (-crit / 2)) ^ 2 = 1 - p ∧
        ∀ x : ℝ, 0 ≤ x → (1 - Real.exp (-x / 2)) ^ 2 = 1 - p → x = crit) ∧
    (∀ x : ℝ, 0 ≤ x →
      ν.real (driftStaysBelow W₁ x) = 1 - Real.exp (-x / 2) ∧
        ν.real (driftStaysBelow W₁ x ∩ driftStaysBelow W₂ x) = (1 - Real.exp (-x / 2)) ^ 2) ∧
    ∃ L : Measure ℝ, IsProbabilityMeasure L ∧
      (∀ x : ℝ, L.real (Iic x) = if x < 0 then 0 else (1 - Real.exp (-x / 2)) ^ 2) ∧
      WeakConverges (fun n => μ.map (fun ξ => (n : ℝ) *
        (statedProfiledThresholdLoss n ξ x₁ x₂ q y γ₀ -
          statedProfiledThresholdLoss n ξ x₁ x₂ q y (γhat n ξ)) /
        statedProfiledThresholdLoss n ξ x₁ x₂ q y (γhat n ξ))) L := by
  refine ⟨fun _ hp hp' => thresholdF_criticalValue hp hp', ?_, thresholdMaxExponentialLaw,
    inferInstance, thresholdMaxExponentialLaw_cdf, ?_⟩
  · intro x hx
    exact thresholdBrownian_maximum_probabilities hW₁ hW₂ hWind x hx
  · obtain ⟨K, hK⟩ := hConditionalMoment
    have hC : ∃ K : ℝ, ∀ᵐ ξ ∂μ, q 0 ξ ∈ Γ →
        μ[fun ξ => (‖x₁ 0 ξ‖+‖x₂ 0 ξ‖)^4 | MeasurableSpace.comap (q 0) inferInstance] ξ ≤ K := by
      refine ⟨K, ?_⟩
      filter_upwards [hK] with ξ hξ hq
      exact (hξ hq).1
    have hLoc : ∃ K : ℝ, ∀ᵐ ξ ∂μ, q 0 ξ ∈ Γ →
        μ[fun ξ => ((‖x₁ 0 ξ‖+‖x₂ 0 ξ‖)*e 0 ξ)^4 | MeasurableSpace.comap (q 0) inferInstance] ξ ≤ K := by
      refine ⟨K, ?_⟩
      filter_upwards [hK] with ξ hξ hq
      exact (hξ hq).2
    let h := thresholdLocalBandwidth α
    have hh (n : ℕ) : 0 < h n := thresholdLocalBandwidth_pos α n
    have h0 : Tendsto h atTop (𝓝 0) := (thresholdLocalBandwidth_limits hα₀ hα₁).1
    have hyMeas (n i : ℕ) : Measurable (y n i) := by
      have hOne : Measurable (fun ξ => inner ℝ a (x₁ i ξ)) :=
        (innerSL ℝ a).continuous.measurable.comp (hMeas₁ i)
      have hTwo : Measurable (fun ξ => inner ℝ ((n : ℝ) ^ (-α) • c) (x₂ i ξ)) :=
        (innerSL ℝ ((n : ℝ) ^ (-α) • c)).continuous.measurable.comp (hMeas₂ i)
      have hThresh : Measurable (fun ξ => if γ₀ ≤ q i ξ then
          inner ℝ ((n : ℝ) ^ (-α) • c) (x₂ i ξ) else 0) :=
        hTwo.piecewise (measurableSet_le measurable_const (hMeasq i)) measurable_const
      rw [show y n i = fun ξ => inner ℝ a (x₁ i ξ) +
          (if γ₀ ≤ q i ξ then inner ℝ ((n : ℝ) ^ (-α) • c) (x₂ i ξ) else 0) + e i ξ from by
        funext ξ
        exact hy n i ξ]
      exact (hOne.add hThresh).add (hMease i)
    have hRate := threshold_stated_profiled_cutoff_local_rate μ x₁ x₂ q e
      hMeas₁ hMeas₂ hMeasq hMease hind hid σ₂ (hmean 0) (hvariance 0) hMoment₁ hMoment₂ hMomentE
      γ₀ Γ hΓ hγ₀ hC f D hfm hf₀ hfp hDensity hd₀ hdp a c α hα₀ hα₁ hD hRank hIdentified y hy γhat hγFit
    have hTrue := threshold_stated_trueCutoff_loss_consistent μ x₁ x₂ q e
      hMeas₁ hMeas₂ hMeasq hMease hind hid hMoment₁ hMoment₂ hMomentE (hmean 0) σ₂ (hvariance 0)
      γ₀ Γ (interior_subset hγ₀) f hDensity hRank a (fun n => (n : ℝ) ^ (-α) • c) y hy
    let rate := Real.toNNReal (f γ₀ * D γ₀ / σ₂)
    have hRateR : (rate : ℝ) = f γ₀ * D γ₀ / σ₂ := Real.coe_toNNReal _ (by positivity)
    have hRatePos : 0 < rate := by
      exact_mod_cast (show (0 : ℝ) < (rate : ℝ) by rw [hRateR]; exact div_pos (mul_pos hfp hdp) hσ₂)
    have hCpt (R : ℕ) : WeakConvergesOuter (fun _ => μ)
        (fun n ξ => thresholdCompactProfileImprovement n ξ x₁ x₂ q y γ₀ (h n) R / σ₂)
        (ν.map (thresholdBrownianCompactMax W₁ W₂ (rate*(R : ℝ≥0)))) := by
      obtain ⟨Y, νI, hνI, hRead, hY, hLaw⟩ := threshold_stated_compact_oracle_carrier x₁ x₂ q e
        hMeas₁ hMeas₂ hMeasq hMease hind hid σ₂ hσ₂ (hmean 0) (hvariance 0) hMomentE hMarkMoment
        hΓ hγ₀ hLoc f D hfm hf₀ hfp hDensity hd₀ hdp c hD hα₀ hα₁ hW₁ hW₂ hWind (R : ℝ≥0)
      have hCmp := @threshold_stated_fitted_compact_limit Ξ _ μ _ k₁ k₂ x₁ x₂ q e
        hMeas₁ hMeas₂ hMeasq hMease hind hid σ₂ hσ₂ (hmean 0) (hvariance 0)
        hMoment₁ hMoment₂ hMomentE γ₀ Γ hΓ hγ₀ hC f D hfm hf₀ hfp hDensity hd₀ hdp
        a c α hα₀ hα₁ hD hRank y hy R νI hνI Y hY hRead
      rw [Real.coe_toNNReal _ (div_nonneg (mul_nonneg hfp.le hdp.le) hσ₂.le)] at hLaw
      let T := Icc (-(R : ℝ)) (R : ℝ)
      let zero : T := ⟨0, ⟨neg_nonpos.mpr (Nat.cast_nonneg _), Nat.cast_nonneg _⟩⟩
      let M := (νI.map (fun p : LinfT T => (-σ₂⁻¹) • p)).map
        (thresholdCompactSup zero (fun t => (f γ₀ * D γ₀ / σ₂) * |t.val|))
      have hMap : M = ν.map (thresholdBrownianCompactMax W₁ W₂ (rate*(R : ℝ≥0))) := hLaw
      exact hMap ▸ (show WeakConvergesOuter (fun _ => μ) _ M from hCmp)
    exact threshold_fitted_F_weakLimit_of_compact_laws x₁ x₂ q y hMeas₁ hMeas₂ hMeasq hyMeas
      γ₀ γhat hγMeas hγ₀ h hh h0 (fun n => (hγFit n).mono (fun _ hξ => hξ.2)) hRate
      hσ₂ hRatePos hW₁ hW₂ hWind hCpt hTrue

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). The same statement
as `result_23_7_asymptotic_distribution_threshold_f` without the three hypotheses that the
proof never uses: a fourth moment of the threshold variable `Q`, a bound on the density of
`Q` over `Γ`, and `c ≠ 0` (implied by `D γ₀ > 0`). Threshold variables without moments,
such as a Cauchy `Q`, are covered. -/
theorem result_23_7_asymptotic_distribution_threshold_f_core
    {Ξ Ω : Type} [MeasurableSpace Ξ] [MeasurableSpace Ω] {k₁ k₂ : ℕ}
    (μ : Measure Ξ) [IsProbabilityMeasure μ] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (x₁ : ℕ → Ξ → E[k₁]) (x₂ : ℕ → Ξ → E[k₂]) (q e : ℕ → Ξ → ℝ)
    (hMeas₁ : ∀ i, Measurable (x₁ i)) (hMeas₂ : ∀ i, Measurable (x₂ i))
    (hMeasq : ∀ i, Measurable (q i)) (hMease : ∀ i, Measurable (e i))
    (hind : iIndepFun (fun i ξ => (x₁ i ξ, x₂ i ξ, q i ξ, e i ξ)) μ)
    (hid : ∀ i, IdentDistrib (fun ξ => (x₁ i ξ, x₂ i ξ, q i ξ, e i ξ))
      (fun ξ => (x₁ 0 ξ, x₂ 0 ξ, q 0 ξ, e 0 ξ)) μ μ)
    (σ₂ : ℝ) (hσ₂ : 0 < σ₂)
    (hmean : ∀ i, μ[e i | MeasurableSpace.comap (fun ξ => (x₁ i ξ, x₂ i ξ, q i ξ)) inferInstance]
      =ᵐ[μ] 0)
    (hvariance : ∀ i, μ[fun ξ => e i ξ ^ 2 |
       MeasurableSpace.comap (fun ξ => (x₁ i ξ, x₂ i ξ, q i ξ)) inferInstance]
        =ᵐ[μ] fun _ => σ₂)
    (hMoment₁ : MemLp (x₁ 0) 4 μ) (hMoment₂ : MemLp (x₂ 0) 4 μ) (hMomentE : MemLp (e 0) 4 μ)
    (γ₀ : ℝ) (Γ : Set ℝ) (hΓ : IsCompact Γ) (hγ₀ : γ₀ ∈ interior Γ)
    (hMarkMoment : Integrable (fun ξ => ((‖x₁ 0 ξ‖ + ‖x₂ 0 ξ‖) * e 0 ξ) ^ 4) μ)
    (hConditionalMoment : ∃ K : ℝ, ∀ᵐ ξ ∂μ, q 0 ξ ∈ Γ →
      μ[fun ξ => (‖x₁ 0 ξ‖ + ‖x₂ 0 ξ‖) ^ 4 |
        MeasurableSpace.comap (q 0) inferInstance] ξ ≤ K ∧
      μ[fun ξ => ((‖x₁ 0 ξ‖ + ‖x₂ 0 ξ‖) * e 0 ξ) ^ 4 |
        MeasurableSpace.comap (q 0) inferInstance] ξ ≤ K)
    (f D : ℝ → ℝ) (hfm : Measurable f) (hf₀ : ContinuousAt f γ₀) (hfp : 0 < f γ₀)
    (hDensity : μ.map (q 0) = volume.withDensity (fun t => ENNReal.ofReal (f t)))
    (hd₀ : ContinuousAt D γ₀) (hdp : 0 < D γ₀)
    (a : E[k₁]) (c : E[k₂]) (α : ℝ) (hα₀ : 0 < α) (hα₁ : α < 1 / 2)
    (hD : μ[fun ξ => (inner ℝ c (x₂ 0 ξ)) ^ 2 | MeasurableSpace.comap (q 0) inferInstance]
      =ᵐ[μ] fun ξ => D (q 0 ξ))
    (hRank : ∀ γ ∈ Γ, ∀ b : E[k₁] × E[k₂], b ≠ 0 →
      0 < ∫ ξ, (thresholdFit b.1 b.2 (x₁ 0 ξ) (x₂ 0 ξ) (q 0 ξ) γ) ^ 2 ∂μ)
    (hIdentified : ∀ γ ∈ Γ, γ ≠ γ₀ → ∀ b : E[k₁] × E[k₂],
      0 < ∫ ξ, (thresholdFit 0 c (x₁ 0 ξ) (x₂ 0 ξ) (q 0 ξ) γ₀ -
        thresholdFit b.1 b.2 (x₁ 0 ξ) (x₂ 0 ξ) (q 0 ξ) γ) ^ 2 ∂μ)
    (y : ℕ → ℕ → Ξ → ℝ)
    (hy : ∀ (n i : ℕ) ξ, y n i ξ =
      thresholdFit a ((n : ℝ) ^ (-α) • c) (x₁ i ξ) (x₂ i ξ) (q i ξ) γ₀ + e i ξ)
    (γhat : ℕ → Ξ → ℝ) (hγMeas : ∀ n, Measurable (γhat n))
    (hγFit : ∀ n, ∀ᵐ ξ ∂μ,
      γhat n ξ ∈ Γ ∧ IsMinOn (profiledThresholdLoss n (fun i => x₁ i ξ) (fun i => x₂ i ξ)
        (fun i => q i ξ) (fun i => y n i ξ)) Γ (γhat n ξ))
    (W₁ W₂ : ℝ≥0 → Ω → ℝ) (hW₁ : IsBrownianReal W₁ ν) (hW₂ : IsBrownianReal W₂ ν)
    (hWind : IndepFun (fun ω t => W₁ t ω) (fun ω t => W₂ t ω) ν) :
    (∀ p : ℝ, 0 < p → p < 1 →
      let crit := -2 * Real.log (1 - Real.sqrt (1 - p))
      0 < crit ∧ (1 - Real.exp (-crit / 2)) ^ 2 = 1 - p ∧
        ∀ x : ℝ, 0 ≤ x → (1 - Real.exp (-x / 2)) ^ 2 = 1 - p → x = crit) ∧
    (∀ x : ℝ, 0 ≤ x →
      ν.real (thresholdDriftStaysBelow W₁ x) = 1 - Real.exp (-x / 2) ∧
        ν.real (thresholdDriftStaysBelow W₁ x ∩ thresholdDriftStaysBelow W₂ x) =
          (1 - Real.exp (-x / 2)) ^ 2) ∧
    ∃ L : Measure ℝ, IsProbabilityMeasure L ∧
      (∀ x : ℝ, L.real (Iic x) = if x < 0 then 0 else (1 - Real.exp (-x / 2)) ^ 2) ∧
      WeakConverges (fun n => μ.map (fun ξ => (n : ℝ) *
        (profiledThresholdLoss n (fun i => x₁ i ξ) (fun i => x₂ i ξ) (fun i => q i ξ)
            (fun i => y n i ξ) γ₀ -
          profiledThresholdLoss n (fun i => x₁ i ξ) (fun i => x₂ i ξ) (fun i => q i ξ)
            (fun i => y n i ξ) (γhat n ξ)) /
        profiledThresholdLoss n (fun i => x₁ i ξ) (fun i => x₂ i ξ) (fun i => q i ξ)
            (fun i => y n i ξ) (γhat n ξ))) L := by
  refine ⟨fun _ hp hp' => thresholdF_criticalValue hp hp', ?_, thresholdMaxExponentialLaw,
    inferInstance, thresholdMaxExponentialLaw_cdf, ?_⟩
  · intro x hx
    exact thresholdBrownian_maximum_probabilities hW₁ hW₂ hWind x hx
  · obtain ⟨K, hK⟩ := hConditionalMoment
    have hC : ∃ K : ℝ, ∀ᵐ ξ ∂μ, q 0 ξ ∈ Γ →
        μ[fun ξ => (‖x₁ 0 ξ‖+‖x₂ 0 ξ‖)^4 | MeasurableSpace.comap (q 0) inferInstance] ξ ≤ K := by
      refine ⟨K, ?_⟩
      filter_upwards [hK] with ξ hξ hq
      exact (hξ hq).1
    have hLoc : ∃ K : ℝ, ∀ᵐ ξ ∂μ, q 0 ξ ∈ Γ →
        μ[fun ξ => ((‖x₁ 0 ξ‖+‖x₂ 0 ξ‖)*e 0 ξ)^4 | MeasurableSpace.comap (q 0) inferInstance] ξ ≤ K := by
      refine ⟨K, ?_⟩
      filter_upwards [hK] with ξ hξ hq
      exact (hξ hq).2
    let h := thresholdLocalBandwidth α
    have hh (n : ℕ) : 0 < h n := thresholdLocalBandwidth_pos α n
    have h0 : Tendsto h atTop (𝓝 0) := (thresholdLocalBandwidth_limits hα₀ hα₁).1
    have hyMeas (n i : ℕ) : Measurable (y n i) := by
      have hOne : Measurable (fun ξ => inner ℝ a (x₁ i ξ)) :=
        (innerSL ℝ a).continuous.measurable.comp (hMeas₁ i)
      have hTwo : Measurable (fun ξ => inner ℝ ((n : ℝ) ^ (-α) • c) (x₂ i ξ)) :=
        (innerSL ℝ ((n : ℝ) ^ (-α) • c)).continuous.measurable.comp (hMeas₂ i)
      have hThresh : Measurable (fun ξ => if γ₀ ≤ q i ξ then
          inner ℝ ((n : ℝ) ^ (-α) • c) (x₂ i ξ) else 0) :=
        hTwo.piecewise (measurableSet_le measurable_const (hMeasq i)) measurable_const
      rw [show y n i = fun ξ => inner ℝ a (x₁ i ξ) +
          (if γ₀ ≤ q i ξ then inner ℝ ((n : ℝ) ^ (-α) • c) (x₂ i ξ) else 0) + e i ξ from by
        funext ξ
        exact hy n i ξ]
      exact (hOne.add hThresh).add (hMease i)
    have hRate := threshold_stated_profiled_cutoff_local_rate μ x₁ x₂ q e
      hMeas₁ hMeas₂ hMeasq hMease hind hid σ₂ (hmean 0) (hvariance 0) hMoment₁ hMoment₂ hMomentE
      γ₀ Γ hΓ hγ₀ hC f D hfm hf₀ hfp hDensity hd₀ hdp a c α hα₀ hα₁ hD hRank hIdentified y hy γhat hγFit
    have hTrue := threshold_stated_trueCutoff_loss_consistent μ x₁ x₂ q e
      hMeas₁ hMeas₂ hMeasq hMease hind hid hMoment₁ hMoment₂ hMomentE (hmean 0) σ₂ (hvariance 0)
      γ₀ Γ (interior_subset hγ₀) f hDensity hRank a (fun n => (n : ℝ) ^ (-α) • c) y hy
    let rate := Real.toNNReal (f γ₀ * D γ₀ / σ₂)
    have hRateR : (rate : ℝ) = f γ₀ * D γ₀ / σ₂ := Real.coe_toNNReal _ (by positivity)
    have hRatePos : 0 < rate := by
      exact_mod_cast (show (0 : ℝ) < (rate : ℝ) by rw [hRateR]; exact div_pos (mul_pos hfp hdp) hσ₂)
    have hCpt (R : ℕ) : WeakConvergesOuter (fun _ => μ)
        (fun n ξ => thresholdCompactProfileImprovement n ξ x₁ x₂ q y γ₀ (h n) R / σ₂)
        (ν.map (thresholdBrownianCompactMax W₁ W₂ (rate*(R : ℝ≥0)))) := by
      obtain ⟨Y, νI, hνI, hRead, hY, hLaw⟩ := threshold_stated_compact_oracle_carrier x₁ x₂ q e
        hMeas₁ hMeas₂ hMeasq hMease hind hid σ₂ hσ₂ (hmean 0) (hvariance 0) hMomentE hMarkMoment
        hΓ hγ₀ hLoc f D hfm hf₀ hfp hDensity hd₀ hdp c hD hα₀ hα₁ hW₁ hW₂ hWind (R : ℝ≥0)
      have hCmp := @threshold_stated_fitted_compact_limit Ξ _ μ _ k₁ k₂ x₁ x₂ q e
        hMeas₁ hMeas₂ hMeasq hMease hind hid σ₂ hσ₂ (hmean 0) (hvariance 0)
        hMoment₁ hMoment₂ hMomentE γ₀ Γ hΓ hγ₀ hC f D hfm hf₀ hfp hDensity hd₀ hdp
        a c α hα₀ hα₁ hD hRank y hy R νI hνI Y hY hRead
      rw [Real.coe_toNNReal _ (div_nonneg (mul_nonneg hfp.le hdp.le) hσ₂.le)] at hLaw
      let T := Icc (-(R : ℝ)) (R : ℝ)
      let zero : T := ⟨0, ⟨neg_nonpos.mpr (Nat.cast_nonneg _), Nat.cast_nonneg _⟩⟩
      let M := (νI.map (fun p : LinfT T => (-σ₂⁻¹) • p)).map
        (thresholdCompactSup zero (fun t => (f γ₀ * D γ₀ / σ₂) * |t.val|))
      have hMap : M = ν.map (thresholdBrownianCompactMax W₁ W₂ (rate*(R : ℝ≥0))) := hLaw
      exact hMap ▸ (show WeakConvergesOuter (fun _ => μ) _ M from hCmp)
    exact threshold_fitted_F_weakLimit_of_compact_laws x₁ x₂ q y hMeas₁ hMeas₂ hMeasq hyMeas
      γ₀ γhat hγMeas hγ₀ h hh h0 (fun n => (hγFit n).mono (fun _ hξ => hξ.2)) hRate
      hσ₂ hRatePos hW₁ hW₂ hWind hCpt hTrue

end Hansen_METRICS.Ch23
