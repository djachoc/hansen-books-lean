import Hansen_METRICS.Ch29.ForestPolynomialClosure
import Hansen_METRICS.Ch29.ForestSeedMoment

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Hansen_METRICS.Ch29

variable {E Ξ Seed : Type*} [MeasurableSpace E] [MeasurableSpace Ξ] [MeasurableSpace Seed]

/-- Gaussian limit for a forest averaged over injections and the random seed.
Polynomial bias and incrementality bounds and a joint data-and-seed moment
are sufficient, with symmetry stated at the level of the seed prediction law. -/
theorem forest_seed_subsample_gaussian_of_polynomial_bounds
    (Q : Measure E) [IsProbabilityMeasure Q] (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (ν : Measure Seed) [IsProbabilityMeasure ν]
    (Z : ℕ → Ξ → E) (hZ : ∀ i, Measurable (Z i))
    (hInd : iIndepFun Z μ) (hIdent : ∀ i, IdentDistrib (Z i) (Z 0) μ μ)
    (hLaw : μ.map (Z 0) = Q) (s : ℕ → ℕ)
    (k : ∀ n, ((Fin (s n) → E) × Seed) → ℝ) (target : ℝ)
    (hs : ∀ n, s n ≤ n) (β c C : ℝ) (hβ : β < 1) (hc : 0 < c) (hC : 0 < C)
    (hSize : ∀ᶠ n : ℕ in atTop, c * (n : ℝ)^β ≤ s n ∧ (s n : ℝ) ≤ C * (n : ℝ)^β)
    (hk : ∀ n, Measurable (k n))
    (hSymm : ∀ n data (p : Equiv.Perm (Fin (s n))),
      ν.map (fun u => k n (data ∘ p, u)) = ν.map (fun u => k n (data,u)))
    (Kp δ : ℝ) (hδ : 0 < δ)
    (hMoment : ∀ n, Integrable (fun x => |k n x|^(2+δ))
        ((Measure.pi (fun _ : Fin (s n) => Q)).prod ν) ∧
      (∫ x, |k n x|^(2+δ) ∂((Measure.pi (fun _ : Fin (s n) => Q)).prod ν)) ≤ Kp)
    (a K : ℝ) (ha : 0 < a) (hK : 0 ≤ K) (hGap : 1 - β < 2 * β * a) :
    let τ (n : ℕ) (data : Fin (s n) → E) := ∫ u, k n (data,u) ∂ν
    (∀ᶠ n in atTop,
      |(∫ data, τ n data ∂Measure.pi (fun _ : Fin (s n) => Q)) - target| ≤
        K * (s n : ℝ)^(-a)) →
    (∀ ε : ℝ, 0 < ε → ∃ κ > (0 : ℝ), ∀ᶠ n in atTop,
      κ * (s n : ℝ)^(-ε) ≤ (s n : ℝ) *
        forestScoreSecondMoment Q (forestFirstKernelScore Q (τ n))) →
    let V := forestFirstOrderVariance Q (fun n => forestFirstKernelScore Q (τ n)) s
    (∀ᶠ n in atTop, 0 < V n) ∧ Tendsto V atTop (𝓝 0) ∧
      TendstoInDistribution
        (fun n ω => ((Fintype.card (Fin (s n) ↪ Fin n) : ℝ)⁻¹ *
            (∑ e : Fin (s n) ↪ Fin n, ∫ u, k n ((fun i => Z (e i).val ω),u) ∂ν) - target) /
          Real.sqrt (V n)) atTop (id : ℝ → ℝ) (fun _ => μ) (gaussianReal 0 1) := by
  intro τ hBias hInc
  have hMom (n : ℕ) := forest_seed_average_projection_moments
    (Measure.pi (fun _ : Fin (s n) => Q)) ν hδ (hk n) (hMoment n).1 (hMoment n).2
  have hτ (n : ℕ) : Measurable (τ n) := (hMom n).1
  have hτ₂ (n : ℕ) : MemLp (τ n) 2 (Measure.pi (fun _ : Fin (s n) => Q)) := (hMom n).2.1
  have hSeedSymm (n : ℕ) (data : Fin (s n) → E) (p : Equiv.Perm (Fin (s n))) :
      τ n (data ∘ p) = τ n data :=
    forest_seed_average_symmetric ν (k n) (hk n) (hSymm n) data p
  exact forest_symmetric_subsample_gaussian_of_polynomial_bounds Q μ Z hZ hInd hIdent hLaw
    s τ target hs β c C hβ hc hC hSize hτ hτ₂ hSeedSymm (1+Kp) Kp δ hδ
    (Eventually.of_forall fun n => (hMom n).2.2.1)
    (Eventually.of_forall fun n => (hMom n).2.2.2)
    a K ha hK hGap hBias hInc

end Hansen_METRICS.Ch29
