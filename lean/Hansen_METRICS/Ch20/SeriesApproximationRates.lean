import Hansen_METRICS.Ch20.SeriesJacksonRates
import Hansen_METRICS.Ch20.SeriesSplineRates

noncomputable section

open Filter Set
open scoped Topology Polynomial

namespace Hansen_METRICS.Ch20

/-- ECON Theorem 20.1. Polynomial and uniform-knot spline sieves have
little-o approximation error at the differentiability order. Piecewise
linear interpolation also satisfies the explicit curvature bound. -/
theorem theorem_20_1 {a b : ℝ} (hab : a < b) (m : ℝ → ℝ) :
    (∀ α : ℕ, ContDiffOn ℝ α m (Icc a b) → ∀ ε > (0 : ℝ),
      ∀ᶠ K : ℕ in atTop, ∃ p : ℝ[X], p.degree < K ∧ ∀ x ∈ Icc a b,
        (K : ℝ)^α * |m x - p.eval x| ≤ ε) ∧
    (∀ α s : ℕ, α ≤ s → ContDiffOn ℝ α m (Icc a b) → ∀ ε > (0 : ℝ),
      ∀ᶠ N : ℕ in atTop, ∃ g : ℝ → ℝ, SeriesSplineOn (seriesUniformKnots a b N) s g ∧
        ∀ x ∈ Icc a b, ((N + s : ℕ) : ℝ)^α * |m x - g x| ≤ ε) ∧
    (ContDiffOn ℝ 2 m (Icc a b) → ∀ M : ℝ,
      (∀ x ∈ Ioo a b, |deriv (deriv m) x| ≤ M) → ∀ N : ℕ, 0 < N →
      ∃ g : ℝ → ℝ, SeriesSplineOn (seriesUniformKnots a b N) 1 g ∧
        ∀ x ∈ Icc a b, |m x - g x| ≤ (b-a)^2 * M / (8 * (N : ℝ)^2)) := by
  exact ⟨fun α hm ε hε => series_polynomial_littleO hab m α hm ε hε,
    fun α s hs hm ε hε => series_spline_littleO hab m α s hs hm ε hε,
    fun hm M hM N hN => linear_spline_uniform_error hab hN hm hM⟩

end Hansen_METRICS.Ch20
