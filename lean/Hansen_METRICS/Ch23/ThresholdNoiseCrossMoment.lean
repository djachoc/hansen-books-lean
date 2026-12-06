import Hansen_METRICS.Ch23.ThresholdSampleCrossMoment
import Hansen_METRICS.Ch23.ThresholdScaledNoise

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Matrix AsymptoticStatistics.EmpiricalProcess
open scoped BigOperators Matrix Topology

namespace Hansen_METRICS.Ch23

local notation "E[" k "]" => EuclideanSpace ℝ (Fin k)

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). Rescaled error cross moments vanish uniformly on a compact cutoff
interval when the population regressors and errors are orthogonal. -/
theorem threshold_noise_crossMoment_uniform {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Ξ} [IsProbabilityMeasure μ] {k₁ k₂ : ℕ}
    (X : ℕ → Ξ → Ω) (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hLaw : μ.map (X 0) = P) (x₁ : Ω → E[k₁]) (x₂ : Ω → E[k₂]) (q e : Ω → ℝ)
    (hx₁ : Measurable x₁) (hx₂ : Measurable x₂) (hq : Measurable q) (he : Measurable e)
    (h₁ : MemLp x₁ 4 P) (h₂ : MemLp x₂ 4 P) (he₄ : MemLp e 4 P)
    (hZero : ∀ t, Ch02.crossMoment P (thresholdPopulationFeature x₁ x₂ q t) e = 0)
    {a b : ℝ} (hab : a ≤ b) (s : ℕ → ℝ)
    (hs : Tendsto (fun n : ℕ => |s n| / Real.sqrt n) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n => μ.real {ξ | ∃ t ∈ Icc a b, ε ≤
      ‖s n • thresholdNormalizedSampleCrossMoment (n := n) (fun r => x₁ (X r ξ))
        (fun r => x₂ (X r ξ)) (fun r => q (X r ξ)) (fun r => e (X r ξ)) t‖}) atTop (𝓝 0) := by
  intro ε hε
  let I := Fin k₁ ⊕ Fin k₂
  let D (n : ℕ) (ξ : Ξ) (t : ℝ) := s n •
    thresholdNormalizedSampleCrossMoment (n := n) (fun r => x₁ (X r ξ))
      (fun r => x₂ (X r ξ)) (fun r => q (X r ξ)) (fun r => e (X r ξ)) t
  let bad (i : I) (n : ℕ) := {ξ | ∃ t ∈ Icc a b, ε ≤ |D n ξ t i|}
  let E := e
  have hCoord {k : ℕ} {x : Ω → E[k]} (hx : Measurable x) (hl : MemLp x 4 P) (i : Fin k) :
      let w (ω : Ω) := (x ω).ofLp i * E ω
      Measurable w ∧ MemLp w 2 P := by
    have hm := (EuclideanSpace.proj i).continuous.measurable.comp hx
    have hL : MemLp (fun ω => (x ω).ofLp i) 4 P :=
      hl.norm.mono' hm.aestronglyMeasurable (ae_of_all _ fun ω => PiLp.norm_apply_le (x ω) i)
    let _ := nlls_holder_four_four_two
    exact ⟨hm.mul he, hL.mul he₄⟩
  have hEntry (n : ℕ) (ξ : Ξ) (t : ℝ) (i : I) :
      D n ξ t i = s n * (empiricalAvg
        (fun ω => thresholdPopulationFeature x₁ x₂ q t ω i * e ω) n
        (fun r : Fin n => X r.val ξ) -
          ∫ ω, thresholdPopulationFeature x₁ x₂ q t ω i * e ω ∂P) := by
    have hz := congrFun (hZero t) i
    change (∫ ω, thresholdPopulationFeature x₁ x₂ q t ω i * e ω ∂P) = 0 at hz
    rw [hz, sub_zero]
    rfl
  have hC (i : I) : Tendsto (fun n => μ.real (bad i n)) atTop (𝓝 0) := by
    simp only [bad, hEntry]
    cases i with
    | inl j =>
      let w (ω : Ω) := (x₁ ω).ofLp j * e ω
      obtain ⟨hw, hw₂⟩ := hCoord hx₁ h₁ j
      have h := threshold_scaled_centered_upper_mark_uniform X hX hind hid hLaw
        (q := fun _ => (0 : ℝ)) measurable_const hw hw₂ (by rfl : (0 : ℝ) ≤ 0) s hs ε hε
      have hFull : (fun _ : Ω => (0 : ℝ)) ⁻¹' Ici (0 : ℝ) = univ := by ext x; simp
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
        (Eventually.of_forall fun _ => measureReal_nonneg) ?_
      refine Eventually.of_forall fun n => measureReal_mono ?_ (measure_ne_top _ _)
      rintro ξ ⟨t, _, hξ⟩
      refine ⟨0, by simp, ?_⟩
      rw [hFull, indicator_univ, Measure.restrict_univ]
      exact hξ
    | inr j =>
      let w (ω : Ω) := (x₂ ω).ofLp j * e ω
      obtain ⟨hw, hw₂⟩ := hCoord hx₂ h₂ j
      have heq (t : ℝ) : (fun ω => thresholdPopulationFeature x₁ x₂ q t ω (Sum.inr j) * e ω) =
          (q ⁻¹' Ici t).indicator w := by
        funext ω
        by_cases ht : t ≤ q ω <;> simp [thresholdPopulationFeature, thresholdDesign, w, ht]
      simp_rw [heq]
      simp only [integral_indicator (hq (measurableSet_Ici (a := _)))]
      exact threshold_scaled_centered_upper_mark_uniform X hX hind hid hLaw hq hw hw₂ hab s hs ε hε
  have hsum : Tendsto (fun n => ∑ i : I, μ.real (bad i n)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.univ : Finset I) (fun i _ => hC i)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ => measureReal_nonneg) (Eventually.of_forall fun n => ?_)
  have hsub : {ξ | ∃ t ∈ Icc a b, ε ≤ ‖D n ξ t‖} ⊆ ⋃ i : I, bad i n := by
    rintro ξ ⟨t, ht, hξ⟩
    by_contra hbad
    apply (not_lt_of_ge hξ)
    refine (pi_norm_lt_iff hε).2 fun i => ?_
    rw [Real.norm_eq_abs]
    apply lt_of_not_ge
    intro h
    exact hbad (mem_iUnion.mpr ⟨i, t, ht, h⟩)
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_iUnion_fintype_le _)

end Hansen_METRICS.Ch23
