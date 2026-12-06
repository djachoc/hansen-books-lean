import Hansen_METRICS.Ch29.ForestGaussianClosure
import Hansen_METRICS.Ch29.ForestRateClosure

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Hansen_METRICS.Ch29

variable {E Ξ : Type*} [MeasurableSpace E] [MeasurableSpace Ξ]

/-- Gaussian limit of the exact symmetric subsample average from the polynomial
size, bias, and incrementality estimates furnished by the honest-tree argument. -/
theorem forest_symmetric_subsample_gaussian_of_polynomial_bounds
    (Q : Measure E) [IsProbabilityMeasure Q] (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (Z : ℕ → Ξ → E) (hZ : ∀ i, Measurable (Z i))
    (hInd : iIndepFun Z μ) (hIdent : ∀ i, IdentDistrib (Z i) (Z 0) μ μ)
    (hLaw : μ.map (Z 0) = Q) (s : ℕ → ℕ) (τ : ∀ n, (Fin (s n) → E) → ℝ) (target : ℝ)
    (hs : ∀ n, s n ≤ n) (β c C : ℝ) (hβ : β < 1) (hc : 0 < c) (hC : 0 < C)
    (hSize : ∀ᶠ n : ℕ in atTop, c * (n : ℝ)^β ≤ s n ∧ (s n : ℝ) ≤ C * (n : ℝ)^β)
    (hτ : ∀ n, Measurable (τ n))
    (hτ₂ : ∀ n, MemLp (τ n) 2 (Measure.pi (fun _ : Fin (s n) => Q)))
    (hSymm : ∀ n data (p : Equiv.Perm (Fin (s n))), τ n (data ∘ p) = τ n data)
    (K₂ Kp δ : ℝ) (hδ : 0 < δ)
    (hSecond : ∀ᶠ n in atTop, (∫ x, (τ n x)^2 ∂Measure.pi (fun _ : Fin (s n) => Q)) ≤ K₂)
    (hMoment : ∀ᶠ n in atTop,
      Integrable (fun x => |τ n x| ^ (2 + δ)) (Measure.pi (fun _ : Fin (s n) => Q)) ∧
      (∫ x, |τ n x| ^ (2 + δ) ∂Measure.pi (fun _ : Fin (s n) => Q)) ≤ Kp)
    (a K : ℝ) (ha : 0 < a) (hK : 0 ≤ K) (hGap : 1 - β < 2 * β * a)
    (hBias : ∀ᶠ n in atTop,
      |(∫ data, τ n data ∂Measure.pi (fun _ : Fin (s n) => Q)) - target| ≤
        K * (s n : ℝ)^(-a))
    (hIncremental : ∀ ε : ℝ, 0 < ε → ∃ κ > (0 : ℝ), ∀ᶠ n in atTop,
      κ * (s n : ℝ)^(-ε) ≤ (s n : ℝ) *
        forestScoreSecondMoment Q (forestFirstKernelScore Q (τ n))) :
    let V := forestFirstOrderVariance Q (fun n => forestFirstKernelScore Q (τ n)) s
    (∀ᶠ n in atTop, 0 < V n) ∧ Tendsto V atTop (𝓝 0) ∧
      TendstoInDistribution
        (fun n ω => (forestSubsampleAverage (τ n) (fun i : Fin n => Z i.val ω) - target) /
          Real.sqrt (V n)) atTop (id : ℝ → ℝ) (fun _ => μ) (gaussianReal 0 1) := by
  let v (n : ℕ) := forestScoreSecondMoment Q (forestFirstKernelScore Q (τ n))
  have hnPos : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop 0
  have hsPos : ∀ᶠ n in atTop, 0 < s n := by
    filter_upwards [hSize, hnPos] with n hn hnp
    have hnp' : 0 < (n : ℝ) := by exact_mod_cast hnp
    exact_mod_cast ((mul_pos hc (Real.rpow_pos_of_pos hnp' β)).trans_le hn.1)
  obtain ⟨ε, hε, hGap', hCutGap⟩ := forest_exists_truncation_slack hβ hδ hGap
  obtain ⟨κ, hκ, hκBound⟩ := hIncremental ε hε
  obtain ⟨κ', hκ', hVar⟩ := forest_score_lower_bound_rpow s v hβ.le hε hC hκ hsPos
    (hSize.mono (fun _ hn => hn.2)) hκBound
  have hv : ∀ᶠ n in atTop, 0 < v n := by
    filter_upwards [hnPos, hVar] with n hn hv
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    exact (mul_pos hκ' (Real.rpow_pos_of_pos hn' _)).trans_le hv
  obtain ⟨γ, hγ, hInv, hSmall, hLarge⟩ := forest_truncation_rpow_rates s v hδ hc hκ' hε hCutGap
    (hSize.mono (fun _ hn => hn.1)) hVar
  have hFraction : Tendsto (fun n => (s n : ℝ) / n) atTop (𝓝 0) :=
    forest_tendsto_ratio_of_rpow_bounds (fun n => (s n : ℝ)) (fun n => (n : ℝ))
      (a := β) (b := 1) hC.le zero_lt_one hβ
      (hSize.mono (fun _ hn => by simpa using hn.2))
      (Eventually.of_forall fun _ => by simp)
  have hBias' := forest_normalized_bias_rpow_rate s v
    (fun n => (∫ data, τ n data ∂Measure.pi (fun _ : Fin (s n) => Q)) - target)
    ha hc hκ' hK hGap' (hSize.mono (fun _ hn => hn.1)) hVar hBias
  exact forest_symmetric_subsample_gaussian_of_rates Q μ Z hZ hInd hIdent hLaw s τ target hs
    hsPos hFraction hτ hτ₂ hSymm K₂ Kp δ hδ hSecond hMoment (fun n => (n : ℝ)^γ)
    (hnPos.mono fun n hn => Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) γ)
    hv hInv hSmall hLarge hBias'

end Hansen_METRICS.Ch29
