import Hansen_METRICS.Ch29.HonestForestRelativeOccupancy

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators

namespace Hansen_METRICS.Ch29

/-- ECON Result (29.17 Wager and Athey asymptotic normality of honest random forests).
A single relative occupancy event holds simultaneously over a finite family of
boxes of probability at least p₀, with a multiplicative Chernoff bound scaled
by the size of the family. -/
theorem forest_finite_family_relative_occupancy {Ω E I J : Type*} [Fintype I]
    [MeasurableSpace Ω] [MeasurableSpace E] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : J → Ω → E) (hX : iIndepFun X μ) (hXm : ∀ j, Measurable (X j))
    (s : Finset J) (B : I → Set E) (hB : ∀ i, MeasurableSet (B i))
    (p : I → ℝ) (hp : ∀ i j, μ.real (X j ⁻¹' B i) = p i)
    {p₀ ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    let ν (i : I) := (s.card : ℝ)*p i
    let K (i : I) (ω : Ω) := ∑ j ∈ s, (B i).indicator (fun _ => (1 : ℝ)) (X j ω)
    let rate (c : ℝ) := c * log c - c + 1
    μ.real {ω | ∃ i, p₀ ≤ p i ∧
      (K i ω ≤ (1-ε)*ν i ∨ (1+ε)*ν i ≤ K i ω)} ≤
      (Fintype.card I : ℝ) *
        (exp (-((s.card : ℝ)*p₀)*rate (1-ε)) +
          exp (-((s.card : ℝ)*p₀)*rate (1+ε))) := by
  classical
  intro ν K rate
  let D (i : I) := {ω | p₀ ≤ p i ∧
    (K i ω ≤ (1-ε)*ν i ∨ (1+ε)*ν i ≤ K i ω)}
  have hUnion : {ω | ∃ i, p₀ ≤ p i ∧
      (K i ω ≤ (1-ε)*ν i ∨ (1+ε)*ν i ≤ K i ω)} = ⋃ i, D i := by
    ext ω
    simp [D]
  have hr₁ : 0 < rate (1-ε) := forest_relative_occupancy_rate_pos
    (sub_pos.mpr hε.2) (by linarith only [hε.1])
  have hr₂ : 0 < rate (1+ε) := forest_relative_occupancy_rate_pos
    (by linarith only [hε.1]) (by linarith only [hε.1])
  have hOne (i : I) : μ.real (D i) ≤
      exp (-((s.card : ℝ)*p₀)*rate (1-ε)) + exp (-((s.card : ℝ)*p₀)*rate (1+ε)) := by
    by_cases hi : p₀ ≤ p i
    · let A (j : J) := X j ⁻¹' B i
      have hId (j : J) : (A j).indicator (fun _ => (1 : ℝ)) =
          (B i).indicator (fun _ => (1 : ℝ)) ∘ X j := by
        funext ω
        rfl
      have hAIndep : iIndepFun (fun j => (A j).indicator (fun _ => (1 : ℝ))) μ := by
        simp_rw [hId]
        exact hX.comp (fun _ => (B i).indicator (fun _ => (1 : ℝ)))
          (fun _ => measurable_const.indicator (hB i))
      have hlow := (forest_occupancy_relative_chernoff (c := 1-ε) s A
        (fun j => (hXm j) (hB i)) hAIndep (hp i) (sub_pos.mpr hε.2)).2
          (by linarith only [hε.1])
      have hhigh := (forest_occupancy_relative_chernoff (c := 1+ε) s A
        (fun j => (hXm j) (hB i)) hAIndep (hp i) (by linarith only [hε.1])).1
          (by linarith only [hε.1])
      have hDl : D i = {ω | K i ω ≤ (1-ε)*ν i} ∪ {ω | (1+ε)*ν i ≤ K i ω} := by
        ext ω
        simp [D,hi]
      have hMean : (s.card : ℝ)*p₀ ≤ ν i :=
        mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _)
      rw [hDl]
      apply (measureReal_union_le _ _).trans
      refine add_le_add ((show μ.real {ω | K i ω ≤ (1-ε)*ν i} ≤
        exp (-ν i*rate (1-ε)) from hlow).trans ?_)
        ((show μ.real {ω | (1+ε)*ν i ≤ K i ω} ≤ exp (-ν i*rate (1+ε)) from hhigh).trans ?_)
      · exact exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg hMean) hr₁.le)
      · exact exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg hMean) hr₂.le)
    · have hEmpty : D i = ∅ := by ext ω; simp [D,hi]
      rw [hEmpty,measureReal_empty]
      positivity
  rw [hUnion]
  calc
    _ ≤ ∑ i, μ.real (D i) := measureReal_iUnion_fintype_le D
    _ ≤ ∑ _ : I, (exp (-((s.card : ℝ)*p₀)*rate (1-ε)) +
        exp (-((s.card : ℝ)*p₀)*rate (1+ε))) := Finset.sum_le_sum fun i _ => hOne i
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

end Hansen_METRICS.Ch29
