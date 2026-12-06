import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

noncomputable section

open Set MeasureTheory

namespace Hansen_PSE.Ch09.SmoothEdgeworth

/-- PSE Theorem 9.11. A uniform slope bound gives a two-sided sublevel sandwich around an
approximate curved cutoff. A measurable choice of exact cutoffs is
unnecessary. -/
theorem edgeworth_curved_sublevel_cutoff_sandwich
    {F : ℝ → ℝ} {l u α x s ε : ℝ}
    (hα : 0 < α) (hε : 0 ≤ ε) (hs : s ∈ Icc l u)
    (hSlope : ∀ y ∈ Icc l u, ∀ z ∈ Icc l u, y ≤ z → α*(z-y) ≤ F z-F y)
    (hRes : |F s-x| ≤ ε) :
    {y ∈ Icc l u | y ≤ s-ε/α} ⊆ {y ∈ Icc l u | F y ≤ x} ∧
      {y ∈ Icc l u | F y ≤ x} ⊆ {y ∈ Icc l u | y ≤ s+ε/α} := by
  have hRad : 0 ≤ ε/α := div_nonneg hε hα.le
  have hScale : α*(ε/α) = ε := by field_simp [hα.ne']
  constructor
  · intro y hy
    refine ⟨hy.1,?_⟩
    have hDist : ε/α ≤ s-y := by linarith [hy.2]
    have hyLe : y ≤ s := by linarith
    have hOrd := hSlope y hy.1 s hs hyLe
    have hE : ε ≤ α*(s-y) := by
      rw [← hScale]
      exact mul_le_mul_of_nonneg_left hDist hα.le
    linarith [(abs_le.mp hRes).2]
  · intro y hy
    refine ⟨hy.1,?_⟩
    by_contra! hBad
    have hDist : ε/α < y-s := by linarith
    have hyLe : s ≤ y := by linarith
    have hOrd := hSlope s hs y hy.1 hyLe
    have hE : ε < α*(y-s) := by
      rw [← hScale]
      exact mul_lt_mul_of_pos_left hDist hα
    linarith [(abs_le.mp hRes).1, hy.2]

/-- PSE Theorem 9.11. The signed mass by which two sublevel sets differ is controlled by
the absolute-density mass of any set containing their disagreement. -/
theorem edgeworth_signed_sublevel_disagreement_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hi : Integrable f μ)
    {A B S : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) (hS : MeasurableSet S)
    (hAgree : ∀ x ∉ S, x ∈ A ↔ x ∈ B) :
    |(∫ x in A, f x ∂μ)-(∫ x in B, f x ∂μ)| ≤ ∫ x in S, |f x| ∂μ := by
  rw [← integral_indicator hA,← integral_indicator hB,
    ← integral_sub (hi.indicator hA) (hi.indicator hB),← integral_indicator hS,
    ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le
    ((by simpa only [Real.norm_eq_abs] using hi.norm : Integrable (fun x => |f x|) μ).indicator hS)
  apply Filter.Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs]
  by_cases hs : x ∈ S
  · rw [indicator_of_mem hs]
    by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> simp [ha,hb]
  · rw [indicator_of_notMem hs]
    by_cases ha : x ∈ A
    · have hb := (hAgree x hs).1 ha
      simp [ha,hb]
    · have hb : x ∉ B := fun hb => ha ((hAgree x hs).2 hb)
      simp [ha,hb]

end Hansen_PSE.Ch09.SmoothEdgeworth
