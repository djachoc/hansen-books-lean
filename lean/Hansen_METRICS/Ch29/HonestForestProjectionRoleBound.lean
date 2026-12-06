import Hansen_METRICS.Ch29.HonestForestIncrementalityBounds
import Mathlib.Algebra.Order.Chebyshev

noncomputable section

open MeasureTheory Set

namespace Hansen_METRICS.Ch29

/-- ECON Result (29.17 Wager and Athey asymptotic normality of honest random forests).
An estimation-role second moment controls the full first projection after accounting for the
splitting-role contribution. Summing over positions avoids imposing symmetry on each role. -/
theorem forest_projection_role_bound {E : Type*} [MeasurableSpace E]
    (μ : Measure E) {s : ℕ} (A : Set E) (mass : Fin s → ℝ)
    (est split : Fin s → E → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hest : ∀ i, MemLp (est i) 2 μ) (hsplit : ∀ i, MemLp (split i) 2 μ)
    (hloc : ∀ i, c * (mass i)^2 ≤ μ.real A * ∫ z, (est i z)^2 ∂μ) :
    c * (∑ i, mass i)^2 ≤
      (s : ℝ) * μ.real A *
        (2 * (∑ i, ∫ z, (est i z + split i z)^2 ∂μ) +
          2 * ∑ i, ∫ z, (split i z)^2 ∂μ) := by
  classical
  have hmass := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := mass)
  simp only [Finset.card_univ, Fintype.card_fin] at hmass
  have hsecond (i : Fin s) : (∫ z, (est i z)^2 ∂μ) ≤
      2 * (∫ z, (est i z + split i z)^2 ∂μ) + 2 * ∫ z, (split i z)^2 ∂μ := by
    have hsum := ((hest i).add (hsplit i)).integrable_sq
    have hsplitSq := (hsplit i).integrable_sq
    simp only [Pi.add_apply] at hsum
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hsum.const_mul 2) (hsplitSq.const_mul 2)]
    exact integral_mono ((hest i).integrable_sq) ((hsum.const_mul 2).add (hsplitSq.const_mul 2))
      fun z => by
        have h := sq_nonneg (est i z + 2 * split i z)
        change (est i z)^2 ≤ 2 * (est i z + split i z)^2 + 2 * (split i z)^2
        nlinarith only [h]
  calc
    c * (∑ i, mass i)^2 ≤ c * ((s : ℝ) * ∑ i, (mass i)^2) :=
      mul_le_mul_of_nonneg_left hmass hc
    _ = (s : ℝ) * ∑ i, c * (mass i)^2 := by rw [← Finset.mul_sum]; ring
    _ ≤ (s : ℝ) * ∑ i, μ.real A * ∫ z, (est i z)^2 ∂μ :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hloc i) (Nat.cast_nonneg _)
    _ = ((s : ℝ) * μ.real A) * ∑ i, ∫ z, (est i z)^2 ∂μ := by
      rw [← Finset.mul_sum, mul_assoc]
    _ ≤ ((s : ℝ) * μ.real A) *
        ∑ i, (2 * (∫ z, (est i z + split i z)^2 ∂μ) + 2 * ∫ z, (split i z)^2 ∂μ) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hsecond i)
        (mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg)
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/-- ECON Result (29.17). A neighborhood carrying half the total honest estimation
weight controls the energy of the first projection, up to the regression signal. -/
theorem forest_projection_localized_variance
    {E : Type*} {m mΩ : MeasurableSpace E} (hm : m ≤ mΩ)
    (μ : Measure E) [IsFiniteMeasure μ] {s : ℕ}
    (w signal : Fin s → E → ℝ) (e v : E → ℝ) (A : Set E) {c scoreEnergy : ℝ}
    (hc : 0 ≤ c) (hw : ∀ i, StronglyMeasurable[m] (w i))
    (hw₂ : ∀ i, MemLp (w i) 2 μ) (hw₀ : ∀ i, 0 ≤ᵐ[μ] w i)
    (he : MemLp e 2 μ) (hwe : ∀ i, MemLp (w i * e) 2 μ)
    (hSignal : ∀ i, MemLp (signal i) 2 μ)
    (hcond : μ[e | m] =ᵐ[μ] 0) (hvar : μ[e ^ 2 | m] =ᵐ[μ] v)
    (hNear : ∀ᵐ z ∂μ.restrict A, c ≤ v z)
    (hMass : 1 / 2 ≤ ∑ i, ∫ z in A, w i z ∂μ)
    (hScore : ∀ i, (∫ z, (w i z * e z + signal i z)^2 ∂μ) = scoreEnergy) :
    c / 4 ≤ (s : ℝ) * μ.real A *
      (2 * ((s : ℝ)*scoreEnergy) + 2 * ∑ i, ∫ z, (signal i z)^2 ∂μ) := by
  have hEst (i : Fin s) : c * (∫ z in A, w i z ∂μ)^2 ≤
      μ.real A * ∫ z, (w i z * e z)^2 ∂μ := by
    simpa only [Pi.zero_apply, zero_add] using
      forest_projection_second_moment hm μ (w i) (0 : E → ℝ) e v A hc
        (hw i) stronglyMeasurable_zero (hw₂ i) (show MemLp (0 : E → ℝ) 2 μ from memLp_const (0 : ℝ)) he (hwe i) (hw₀ i)
        hcond hvar hNear
  have hRole := forest_projection_role_bound μ A (fun i => ∫ z in A, w i z ∂μ)
    (fun i => w i * e) signal hc hwe hSignal (by
      intro i
      simpa only [Pi.mul_apply] using hEst i)
  simp only [Pi.mul_apply, hScore, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hRole
  calc
    c / 4 = c * ((1 / 2 : ℝ)^2) := by ring
    _ ≤ c * (∑ i, ∫ z in A, w i z ∂μ)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hMass 2) hc
    _ ≤ _ := hRole

end Hansen_METRICS.Ch29
