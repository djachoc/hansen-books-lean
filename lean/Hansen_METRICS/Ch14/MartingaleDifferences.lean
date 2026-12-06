import Hansen_METRICS.Ch14.SecondMoments
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

noncomputable section

open Filter MeasureTheory ProbabilityTheory

namespace Hansen_METRICS.Ch14

/-- ECON Theorem 14.10. A two-sided martingale difference sequence is adapted,
integrable, and has zero conditional mean given the preceding information. -/
structure MartingaleDifferenceSequence {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (P : Measure Ω)
    (F : ℤ → MeasurableSpace Ω) (e : ℤ → Ω → E) : Prop where
  le : ∀ t, F t ≤ mΩ
  monotone : Monotone F
  adapted : ∀ t, StronglyMeasurable[F t] (e t)
  integrable : ∀ t, Integrable (e t) P
  conditional_mean : ∀ t, P[e t | F (t - 1)] =ᵐ[P] 0

/-- ECON Theorem 14.10. Martingale differences have mean zero. -/
theorem MartingaleDifferenceSequence.mean_zero {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : ℤ → MeasurableSpace Ω} {e : ℤ → Ω → E}
    (h : MartingaleDifferenceSequence P F e) (t : ℤ) : (∫ ω, e t ω ∂P) = 0 := by
  rw [← integral_condExp (h.le (t - 1)) (f := e t), integral_congr_ae (h.conditional_mean t)]
  exact integral_zero _ _

/-- ECON Theorem 14.10. Square-integrable martingale differences are
uncorrelated across every nonzero lag. -/
theorem theorem_14_10 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : ℤ → MeasurableSpace Ω} {e : ℤ → Ω → ℝ}
    (h : MartingaleDifferenceSequence P F e) (h₂ : ∀ t, MemLp (e t) 2 P)
    (t : ℤ) {k : ℕ} (hk : 0 < k) : (∫ ω, e t ω * e (t - k) ω ∂P) = 0 := by
  have hM : StronglyMeasurable[F (t - 1)] (e (t - k)) :=
    (h.adapted (t - k)).mono (h.monotone (by omega))
  have hInt : Integrable (e t * e (t - k)) P :=
    memLp_one_iff_integrable.mp ((h₂ t).mul (h₂ (t - k)))
  have hPull := condExp_mul_of_stronglyMeasurable_right hM hInt (h.integrable t)
  have hZero : P[e t * e (t - k) | F (t - 1)] =ᵐ[P] 0 := by
    refine hPull.trans ?_
    filter_upwards [h.conditional_mean t] with ω hω
    change (P[e t | F (t - 1)]) ω * e (t - k) ω = 0
    rw [hω]
    exact zero_mul _
  change (∫ ω, (e t * e (t - k)) ω ∂P) = 0
  rw [← integral_condExp (h.le (t - 1)) (f := e t * e (t - k)), integral_congr_ae hZero]
  exact integral_zero _ _

/-- ECON Theorem 14.10 (covariance form). Square-integrable martingale
differences have zero covariance at any two distinct dates, so the sequence is
serially uncorrelated. -/
theorem theorem_14_10_covariance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : ℤ → MeasurableSpace Ω} {e : ℤ → Ω → ℝ}
    (h : MartingaleDifferenceSequence P F e) (h₂ : ∀ t, MemLp (e t) 2 P)
    {s t : ℤ} (hst : s ≠ t) : cov[e s, e t; P] = 0 := by
  have key : ∀ a b : ℤ, a < b → cov[e a, e b; P] = 0 := by
    intro a b hab
    have hk : 0 < (b - a).toNat := by omega
    have hts : b - (((b - a).toNat : ℕ) : ℤ) = a := by omega
    rw [covariance_eq_sub (h₂ a) (h₂ b), h.mean_zero a, zero_mul, sub_zero]
    calc (∫ ω, (e a * e b) ω ∂P) = ∫ ω, e b ω * e (b - (((b - a).toNat : ℕ) : ℤ)) ω ∂P := by
          refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
          rw [Pi.mul_apply, hts, mul_comm]
      _ = 0 := theorem_14_10 h h₂ b hk
  rcases lt_or_gt_of_ne hst with hlt | hgt
  · exact key s t hlt
  · rw [covariance_comm]
    exact key t s hgt

end Hansen_METRICS.Ch14
