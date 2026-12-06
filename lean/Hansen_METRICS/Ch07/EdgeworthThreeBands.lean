import Hansen_METRICS.Ch07.EdgeworthGaussianEnvelope
import Hansen_METRICS.Ch07.EdgeworthFourierTailBounds

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace Hansen_METRICS.Ch07

/-- ECON Theorem 7.15. A shared low-frequency error tending to zero, an intermediate
polynomial Gaussian error, and a Gaussian-smoothed Cramér error combine
to give an integrated remainder of order (o(n^{-1})). -/
theorem edgeworth_three_band_integrated_rate
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {a b ρ : ℝ} (ha : 0 < a) (hb : 0 < b) (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    (p s k : ℕ) (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (F : ℕ → E → ℝ) (hF : ∀ n, ∀ᵐ t ∂μ, 0 ≤ F n t)
    (hFm : ∀ n, AEStronglyMeasurable (F n) μ)
    (hBound : ∀ᶠ n : ℕ in atTop, ∀ᵐ t ∂μ,
      (n : ℝ) * F n t ≤
        ε n * ((1+‖t‖)^p * Real.exp (-a*‖t‖^2)) +
        (n : ℝ) * ({t : E | Real.sqrt ((4/a)*Real.log ((n : ℝ)+1)) ≤ ‖t‖} : Set E).indicator
          (fun t : E => (1+‖t‖)^p * Real.exp (-a*‖t‖^2)) t +
        (n : ℝ) * ((n : ℝ)^s * ρ^n *
          Real.exp (-b*(((n : ℝ)^k)⁻¹)^2*‖t‖^2))) :
    Tendsto (fun n : ℕ => (n : ℝ) * ∫ t, F n t ∂μ) atTop (𝓝 0) := by
  let G := fun t : E => (1+‖t‖)^p * Real.exp (-a*‖t‖^2)
  let S := fun n : ℕ => {t : E | Real.sqrt ((4/a)*Real.log ((n : ℝ)+1)) ≤ ‖t‖}
  let H := fun (n : ℕ) (t : E) => (n : ℝ)^s * ρ^n * Real.exp (-b*(((n : ℝ)^k)⁻¹)^2*‖t‖^2)
  have hG : Integrable G μ := edgeworth_integrable_polynomial_gaussian_radial ha p
  have hS (n : ℕ) : MeasurableSet (S n) := measurableSet_le measurable_const continuous_norm.measurable
  have hH (n : ℕ) (hn : 0 < n) : Integrable (H n) μ := by
    have hc : 0 < b*(((n : ℝ)^k)⁻¹)^2 := by positivity
    exact (by simpa only [zero_add, pow_zero, one_mul, neg_mul] using
      edgeworth_integrable_polynomial_gaussian_radial (μ := μ) hc 0 :
        Integrable (fun t : E => Real.exp (-b*(((n : ℝ)^k)⁻¹)^2*‖t‖^2)) μ).const_mul _
  have hhigh : Tendsto (fun n : ℕ => (n : ℝ) * ∫ t, H n t ∂μ) atTop (𝓝 0) :=
    edgeworth_gaussian_smoothed_cramer_envelope_rate (a := b) hρ hρ₁ s k
  have hmiddle : Tendsto (fun n : ℕ => (n : ℝ) * ∫ t in S n, G t ∂μ) atTop (𝓝 0) :=
    edgeworth_polynomial_gaussian_tail_rate ha p
  have hlow : Tendsto (fun n : ℕ => ε n * ∫ t, G t ∂μ) atTop (𝓝 0) := by
    simpa only [zero_mul] using hε.mul_const (∫ t, G t ∂μ)
  refine squeeze_zero' (Eventually.of_forall fun n =>
    mul_nonneg (Nat.cast_nonneg _) (integral_nonneg_of_ae (hF n))) ?_ (by
      simpa only [add_zero] using (hlow.add hmiddle).add hhigh)
  filter_upwards [hBound, eventually_gt_atTop (0 : ℕ)] with n hbound hn
  let B := fun t : E => ε n * G t + (n : ℝ) * (S n).indicator G t + (n : ℝ) * H n t
  have hB : Integrable B μ := ((hG.const_mul _).add
    ((hG.indicator (hS n)).const_mul _)).add ((hH n hn).const_mul _)
  have hN : Integrable (fun t : E => (n : ℝ) * F n t) μ := by
    apply hB.mono' ((hFm n).const_mul (n : ℝ))
    filter_upwards [hF n, hbound] with t ht htBound
    rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) ht)]
    exact htBound
  rw [← integral_const_mul]
  refine (integral_mono_ae hN hB hbound).trans_eq ?_
  dsimp [B]
  have h₁ := hG.const_mul (ε n)
  have h₂ := (hG.indicator (hS n)).const_mul (n : ℝ)
  have h₃ := (hH n hn).const_mul (n : ℝ)
  have hsplit := integral_add (h₁.add h₂) h₃
  simp only [Pi.add_apply] at hsplit
  rw [hsplit, integral_add h₁ h₂]
  simp only [integral_const_mul, integral_indicator (hS n)]



end Hansen_METRICS.Ch07
