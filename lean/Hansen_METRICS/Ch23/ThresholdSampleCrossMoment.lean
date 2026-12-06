import Hansen_METRICS.Ch23.ThresholdSampleGram

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Matrix AsymptoticStatistics.EmpiricalProcess
open scoped BigOperators Matrix Topology

namespace Hansen_METRICS.Ch23

local notation "E[" k "]" => EuclideanSpace ℝ (Fin k)

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). Sample cross moment of the cutoff design with any scalar mark. -/
def thresholdNormalizedSampleCrossMoment {n k₁ k₂ : ℕ}
    (x₁ : ℕ → E[k₁]) (x₂ : ℕ → E[k₂]) (q z : ℕ → ℝ) (γ : ℝ) :
    Fin k₁ ⊕ Fin k₂ → ℝ :=
  (n : ℝ)⁻¹ • ((thresholdDesign (n := n) x₁ x₂ q γ)ᵀ *ᵥ fun r => z r)

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). The sample cutoff-design cross moment with a fourth-integrable mark
converges uniformly in probability to its population cross moment. -/
theorem threshold_sample_crossMoment_uniform_wlln {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Ξ} [IsProbabilityMeasure μ] {k₁ k₂ : ℕ}
    (X : ℕ → Ξ → Ω) (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hLaw : HasLaw (X 0) P μ) (x₁ : Ω → E[k₁]) (x₂ : Ω → E[k₂]) (q z : Ω → ℝ)
    (hx₁ : Measurable x₁) (hx₂ : Measurable x₂) (hq : Measurable q) (hz : Measurable z)
    (h₁ : MemLp x₁ 4 P) (h₂ : MemLp x₂ 4 P) (hz₄ : MemLp z 4 P)
    (hNoAtom : ∀ t, P {x | q x = t} = 0) (a b : ℝ) :
    ∀ ε > 0, Tendsto (fun n => μ.real {ξ | ∃ t ∈ Icc a b, ε ≤
      ‖thresholdNormalizedSampleCrossMoment (n := n) (fun r => x₁ (X r ξ))
          (fun r => x₂ (X r ξ)) (fun r => q (X r ξ)) (fun r => z (X r ξ)) t -
        Ch02.crossMoment P (thresholdPopulationFeature x₁ x₂ q t) z‖}) atTop (𝓝 0) := by
  intro ε hε
  let I := Fin k₁ ⊕ Fin k₂
  let Δ (n : ℕ) (ξ : Ξ) (t : ℝ) :=
    thresholdNormalizedSampleCrossMoment (n := n) (fun r => x₁ (X r ξ))
        (fun r => x₂ (X r ξ)) (fun r => q (X r ξ)) (fun r => z (X r ξ)) t -
      Ch02.crossMoment P (thresholdPopulationFeature x₁ x₂ q t) z
  let bad (i : I) (n : ℕ) := {ξ | ∃ t ∈ Icc a b, ε ≤ |Δ n ξ t i|}
  have hproj {k : ℕ} {x : Ω → E[k]} (hx : Measurable x) (hl : MemLp x 4 P) (i : Fin k) :
      Measurable (fun ω => (x ω).ofLp i) ∧ MemLp (fun ω => (x ω).ofLp i) 4 P := by
    have hm := (EuclideanSpace.proj i).continuous.measurable.comp hx
    exact ⟨hm, hl.norm.mono' hm.aestronglyMeasurable (ae_of_all _ fun ω => PiLp.norm_apply_le (x ω) i)⟩
  let w (i : I) (ω : Ω) := Sum.elim (x₁ ω).ofLp (x₂ ω).ofLp i
  have hw (i : I) : Measurable (w i) ∧ MemLp (w i) 4 P := by
    cases i
    · exact hproj hx₁ h₁ _
    · exact hproj hx₂ h₂ _
  have hcoord (i : I) : Tendsto (fun n => μ.real (bad i n)) atTop (𝓝 0) := by
    let m (ω : Ω) := w i ω * z ω
    have hm : Measurable m := (hw i).1.mul hz
    let _ := nlls_holder_four_four_two
    have hm₂ : MemLp m 2 P := (hw i).2.mul hz₄
    let m' (t : ℝ) : Ω → ℝ := if i.isLeft then m else (q ⁻¹' Ici t).indicator m
    have heq (t : ℝ) : (fun ω => thresholdPopulationFeature x₁ x₂ q t ω i * z ω) = m' t := by
      funext ω
      cases i <;> by_cases ht : t ≤ q ω <;>
        simp [thresholdPopulationFeature, thresholdDesign, w, m, m', ht]
    have hentry (n : ℕ) (ξ : Ξ) (t : ℝ) : Δ n ξ t i =
        empiricalAvg (m' t) n (fun r : Fin n => X r.val ξ) - ∫ x, m' t x ∂P := by
      change (empiricalAvg (fun ω => thresholdPopulationFeature x₁ x₂ q t ω i * z ω)
        n (fun r : Fin n => X r.val ξ)) -
        (∫ ω, thresholdPopulationFeature x₁ x₂ q t ω i * z ω ∂P) = _
      rw [heq]
    simp only [bad, hentry]
    by_cases hs : i.isLeft = true
    · simp only [m', ite_eq_left hs]
      have h := threshold_sample_mark_wlln X hind hid hLaw hm hm₂
      have h' := (tendstoInMeasure_iff_measureReal_dist.1 h) ε hε
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h'
        (Eventually.of_forall fun _ => measureReal_nonneg)
      refine Eventually.of_forall fun _ => measureReal_mono ?_ (measure_ne_top _ _)
      rintro ξ ⟨_, _, hξ⟩
      simpa only [mem_ofPred_eq, Real.dist_eq] using hξ
    · simpa only [m', ite_eq_right hs, integral_indicator (hq (measurableSet_Ici (a := _)))] using
        threshold_weighted_upper_halfline_wlln X hind hid hLaw hq hNoAtom hm hm₂ a b ε hε
  have hs : Tendsto (fun n => ∑ i : I, μ.real (bad i n)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.univ : Finset I) (fun i _ => hcoord i)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
    (Eventually.of_forall fun _ => measureReal_nonneg) (Eventually.of_forall fun n => ?_)
  have hsub : {ξ | ∃ t ∈ Icc a b, ε ≤ ‖Δ n ξ t‖} ⊆ ⋃ i : I, bad i n := by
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
