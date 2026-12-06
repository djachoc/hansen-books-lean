import Hansen_METRICS.Ch16.MartingaleMaximalBounds
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! Bounded truncation and an L² tail for martingale differences. -/

noncomputable section

open Filter Function MeasureTheory Set

namespace Hansen_METRICS.Ch16

set_option maxHeartbeats 1600000 in
/-- Truncation followed by conditional centering splits a square-integrable
martingale difference into two differences. The bounded part is capped by `2B`
and the tail part has at most four times the raw tail second moment. -/
theorem centered_martingale_truncation {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m s : MeasurableSpace Ω}
    (hms : m ≤ s) (hs : s ≤ mΩ) {X : Ω → ℝ} (hX : StronglyMeasurable[s] X)
    (hX₂ : MemLp X 2 P) (hZero : P[X | m] =ᵐ[P] 0) {B : ℝ} (hB : 0 ≤ B) :
    let T := {ω | B < |X ω|}.indicator X
    let R := T - P[T | m]
    let C := X - R
    (StronglyMeasurable[s] C ∧ MemLp C 2 P ∧ P[C | m] =ᵐ[P] 0 ∧ ∀ᵐ ω ∂P, |C ω| ≤ 2*B) ∧
    (StronglyMeasurable[s] R ∧ MemLp R 2 P ∧ P[R | m] =ᵐ[P] 0 ∧
      (∫ ω, (R ω)^2 ∂P) ≤ 4 * ∫ ω, (T ω)^2 ∂P) := by
  intro T R C
  have hm : m ≤ mΩ := hms.trans hs
  have hset : MeasurableSet[s] {ω | B < |X ω|} := by
    let _ : MeasurableSpace Ω := s
    exact measurableSet_lt measurable_const (continuous_abs.measurable.comp hX.measurable)
  have hT : StronglyMeasurable[s] T := hX.indicator hset
  have hT₂ : MemLp T 2 P := MemLp.indicator (hs _ hset) hX₂
  have hTi := hT₂.integrable (by norm_num)
  let Q := P[T | m]
  have hQ : StronglyMeasurable[m] Q := stronglyMeasurable_condExp
  have hQ₂ : MemLp Q 2 P := hT₂.condExp (by norm_num)
  have hR : StronglyMeasurable[s] R := hT.sub (hQ.mono hms)
  have hR₂ : MemLp R 2 P := hT₂.sub hQ₂
  have hRz : P[R | m] =ᵐ[P] 0 := by
    have h := condExp_sub hTi (integrable_condExp (f := T) (m := m)) m
    have hz : P[Q | m] = Q := condExp_of_stronglyMeasurable hm hQ integrable_condExp
    rw [hz] at h
    simpa only [R, Q, sub_self] using h
  have hCz : P[C | m] =ᵐ[P] 0 := by
    have h := condExp_sub (hX₂.integrable (by norm_num)) (hR₂.integrable (by norm_num)) m
    filter_upwards [h, hZero, hRz] with ω hw h0 h1
    simpa only [Pi.sub_apply, h0, h1, Pi.zero_apply, sub_zero] using hw
  let U := X - T
  have hU₂ : MemLp U 2 P := hX₂.sub hT₂
  have hUb (ω : Ω) : |U ω| ≤ B := by
    by_cases h : B < |X ω|
    · simp [U, T, h, hB]
    · simpa [U, T, h] using le_of_not_gt h
  have hAb : ∀ᵐ ω ∂P, |P[U | m] ω| ≤ B := by
    have hl := condExp_mono (m := m) (integrable_const (-B)) (hU₂.integrable (by norm_num))
      (Eventually.of_forall fun ω => (abs_le.1 (hUb ω)).1)
    have hu := condExp_mono (m := m) (hU₂.integrable (by norm_num)) (integrable_const B)
      (Eventually.of_forall fun ω => (abs_le.1 (hUb ω)).2)
    rw [condExp_const hm] at hl hu
    filter_upwards [hl, hu] with ω hlω huω
    exact abs_le.2 ⟨hlω, huω⟩
  have hE : P[U | m] =ᵐ[P] -Q := by
    have hu := condExp_sub (hX₂.integrable (by norm_num)) hTi m
    filter_upwards [hu, hZero] with ω hw hz
    simpa only [Pi.sub_apply, hz, Pi.zero_apply, zero_sub, Pi.neg_apply] using hw
  refine ⟨⟨hX.sub hR, hX₂.sub hR₂, hCz, ?_⟩, ⟨hR, hR₂, hRz, ?_⟩⟩
  · filter_upwards [hE, hAb] with ω he hω
    have hEq : C ω = U ω + Q ω := by simp only [C, R, U, Q, Pi.sub_apply]; ring
    have hbq : |Q ω| ≤ B := by simpa only [he, Pi.neg_apply, abs_neg] using hω
    rw [hEq]
    exact (abs_add_le _ _).trans ((add_le_add (hUb ω) hbq).trans_eq (by ring))
  · have hJ := ConvexOn.map_condExp_le_univ (μ := P) (f := T) (φ := fun x : ℝ => x^2)
      hm (by exact (show Even (2 : ℕ) by decide).convexOn_pow (𝕜 := ℝ))
      ((continuous_id.pow 2).lowerSemicontinuous) hTi hT₂.integrable_sq
    have hQb : (∫ ω, (Q ω)^2 ∂P) ≤ ∫ ω, (T ω)^2 ∂P := by
      have h := integral_mono_ae hQ₂.integrable_sq integrable_condExp hJ
      rwa [integral_condExp hm] at h
    have hDom : (∫ ω, (R ω)^2 ∂P) ≤ ∫ ω, 2*(T ω)^2 + 2*(Q ω)^2 ∂P := by
      apply integral_mono hR₂.integrable_sq ((hT₂.integrable_sq.const_mul 2).add (hQ₂.integrable_sq.const_mul 2))
      intro ω
      change (T ω - Q ω)^2 ≤ 2*(T ω)^2 + 2*(Q ω)^2
      nlinarith only [sq_nonneg (T ω + Q ω)]
    refine hDom.trans ?_
    rw [integral_add (hT₂.integrable_sq.const_mul 2) (hQ₂.integrable_sq.const_mul 2),
      integral_const_mul, integral_const_mul]
    linarith only [hQb]

end Hansen_METRICS.Ch16
