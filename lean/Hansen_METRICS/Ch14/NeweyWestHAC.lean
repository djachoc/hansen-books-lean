import Hansen_METRICS.Ch14.ProjectionIdentification
import Hansen_METRICS.Ch14.Mixing
import Hansen_METRICS.Ch07.ConsistencyAndCLT
import Hansen_METRICS.Ch14.NeweyWestLimits

/-!
ECON Theorem 14.34 (Newey-West HAC consistency).

The proof avoids ergodicity. Strong mixing with the moment bound `r > 8` gives,
through Davydov's inequality, a uniform order-`1/n` variance for every sample lag
product of the autoregression scores (`NeweyWestScores`). With the exact pair
counts, Tannery's theorem gives the Bartlett bias limit (`NeweyWestBartlett`). The
bandwidth condition `M³/n = O(1)` makes the accumulated variance `(2M+1)²/n`
vanish. The fitted scores are replaced by population scores at the rate
`(2M+1)(β̂ - β) →p 0` (`NeweyWestOLS`, `NeweyWestLimits`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal Matrix Matrix.Norms.Frobenius
noncomputable section
namespace Hansen_METRICS.Ch14

open NeweyWestAux in
/-- ECON Theorem 14.34.
The Bartlett Newey-West estimator with growing bandwidth consistently
estimates the long-run covariance of the autoregressive projection scores. -/
theorem theorem_14_34 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℤ → Ω → ℝ}
    (hY : ∀ t, Measurable (Y t)) (hS : StrictlyStationary P Y)
    (hInnov : PositiveLinearInnovations P Y) (p : ℕ)
    (r : ℝ) (hr : 8 < r) (hMoment : MemLp (Y 0) (ENNReal.ofReal r) P)
    (hMix : Summable (fun l : ℕ => (alphaMix P Y (l + 1)) ^ (1 / 2 - 4 / r)))
    (M : ℕ → ℕ) (hM : Tendsto M atTop atTop)
    (hRate : ∃ C : ℝ, ∀ᶠ n in atTop, ((M n : ℝ) ^ 3) / (n : ℝ) ≤ C) :
    let X := fun t ω => WithLp.toLp 2 (lagRegressor Y p t ω)
    let x := fun (i : ℕ) => X (i : ℤ)
    let y := fun (i : ℕ) => Y (i : ℤ)
    let b := Ch07.projCoef P (Y 0) (X 0)
    let u := fun t ω => (Y t ω - dotProduct (X t ω).ofLp b.ofLp) • X t ω
    let uHat := fun n i ω => Ch07.olsResidual y x n i ω • x i ω
    let Γ := fun l : ℤ => Matrix.of fun a b => ∫ ω, u (-l) ω a * u 0 ω b ∂P
    let Γhat := fun (n : ℕ) (ω : Ω) (l : ℤ) => Matrix.of fun a b =>
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        if 0 ≤ (i : ℤ) - l ∧ (i : ℤ) - l < n
        then uHat n ((i : ℤ) - l).toNat ω a * uHat n i ω b else 0
    let Ωhat := fun n ω => ∑ j ∈ Finset.range (2 * M n + 1),
      let l : ℤ := (j : ℤ) - (M n : ℤ)
      (1 - (l.natAbs : ℝ) / ((M n : ℝ) + 1)) • Γhat n ω l
    Summable (fun l : ℤ => ‖Γ l‖) ∧
      TendstoInMeasure P Ωhat atTop (fun _ => ∑' l : ℤ, Γ l) := by
  intro X x y b u uHat Γ Γhat Ωhat
  have hΓ : ∀ l a c, Γ l a c = lagCovG P Y p a c l := by
    intro l a c
    simp only [Γ, Matrix.of_apply, lagCovG]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [u, X]
    rw [score_eq_gU, score_eq_gU]
    rfl
  have hsumG := summable_abs_lagCovG hY hS hr hMoment p hMix hInnov
  have hΓsum : Summable Γ := by
    refine Pi.summable.mpr fun a => Pi.summable.mpr fun c => ?_
    simp only [hΓ]
    exact (hsumG a c).of_abs
  refine ⟨?_, ?_⟩
  · refine Summable.of_nonneg_of_le (fun l => norm_nonneg _)
      (fun l => frobenius_le_sum_abs (Γ l)) ?_
    simp only [hΓ]
    exact summable_sum fun a _ => summable_sum fun c _ => hsumG a c
  · rw [Ch07.tendstoInMeasure_matrix_iff_entry]
    intro a c
    have ht : (∑' l, Γ l) a c = ∑' l, Γ l a c :=
      ((Pi.hasSum.mp ((Pi.hasSum.mp hΓsum.hasSum) a)) c).tsum_eq.symm
    rw [ht]
    simp only [hΓ]
    have h := tendstoInMeasure_add
      (tendstoInMeasure_tilde_entry hY hS hr hMoment p hMix hInnov hM hRate a c)
      (tendstoInMeasure_hat_sub_tilde hY hS hr hMoment p hMix hInnov hM hRate a c)
    refine h.congr (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => by simp)
    rw [add_sub_cancel]
    simp only [Ωhat, Γhat, uHat, x, y, X, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, olsResidual_smul_eq_gU]

end Hansen_METRICS.Ch14
