import Hansen_METRICS.Ch23.ThresholdUniformSampleMoments
import Hansen_METRICS.Ch23.ThresholdProfileDesign
import Hansen_METRICS.Ch23.ThresholdPopulationRank
import Hansen_METRICS.Ch23.NLLSLocalScore

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Matrix AsymptoticStatistics.EmpiricalProcess
open scoped BigOperators Matrix Matrix.Norms.Elementwise Topology

namespace Hansen_METRICS.Ch23

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). The signed weighted halfline law also applies to the complementary
upper-threshold indicator used in the regression design. -/
theorem threshold_weighted_upper_halfline_wlln {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Ξ} [IsProbabilityMeasure μ]
    (X : ℕ → Ξ → Ω) (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hLaw : HasLaw (X 0) P μ) {q z : Ω → ℝ} (hq : Measurable q)
    (hNoAtom : ∀ t, P {x | q x = t} = 0) (hz : Measurable z) (hz₂ : MemLp z 2 P)
    (a b : ℝ) :
    ∀ ε > 0, Tendsto (fun n => μ.real {ξ | ∃ t ∈ Icc a b, ε ≤
      |empiricalAvg ((q ⁻¹' Ici t).indicator z) n (fun i : Fin n => X i.val ξ) -
        ∫ x in q ⁻¹' Ici t, z x ∂P|}) atTop (𝓝 0) := by
  intro ε hε
  let sample (n : ℕ) (ξ : Ξ) (w : Ω → ℝ) := empiricalAvg w n (fun i : Fin n => X i.val ξ)
  let dev (s : Set Ω) (n : ℕ) (ξ : Ξ) :=
    sample n ξ (s.indicator z) - ∫ x in s, z x ∂P
  let total (n : ℕ) (ξ : Ξ) := sample n ξ z - ∫ x, z x ∂P
  let bad (n : ℕ) := {ξ | ε/2 ≤ |total n ξ|}
  let low (n : ℕ) := {ξ | ∃ t ∈ Icc a b, ε/2 ≤ |dev (q ⁻¹' Iio t) n ξ|}
  have htot : Tendsto (fun n => μ.real (bad n)) atTop (𝓝 0) := by
    have h := threshold_sample_mark_wlln X hind hid hLaw hz hz₂
    have h' := (tendstoInMeasure_iff_measureReal_dist.1 h) (ε/2) (half_pos hε)
    simpa only [bad, total, sample, Real.dist_eq] using h'
  have hlow : Tendsto (fun n => μ.real (low n)) atTop (𝓝 0) :=
    threshold_weighted_halfline_wlln X hind hid hLaw hq hNoAtom hz hz₂ a b (ε/2) (half_pos hε)
  have hSum : Tendsto (fun n => μ.real (bad n) + μ.real (low n)) atTop (𝓝 0) := by
    simpa only [zero_add] using htot.add hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hSum
    (Eventually.of_forall fun _ => measureReal_nonneg) (Eventually.of_forall fun n => ?_)
  have hSub : {ξ | ∃ t ∈ Icc a b, ε ≤ |dev (q ⁻¹' Ici t) n ξ|} ⊆ bad n ∪ low n := by
    rintro ξ ⟨t, ht, hξ⟩
    by_contra hnot
    have hb : |total n ξ| < ε/2 := lt_of_not_ge fun h => hnot (Or.inl h)
    have hl : |dev (q ⁻¹' Iio t) n ξ| < ε/2 :=
      lt_of_not_ge fun h => hnot (Or.inr ⟨t, ht, h⟩)
    have hlim : q ⁻¹' Ici t = (q ⁻¹' Iio t)ᶜ := by ext x; simp [not_lt]
    have hp : (∫ x in q ⁻¹' Ici t, z x ∂P) =
        (∫ x, z x ∂P) - ∫ x in q ⁻¹' Iio t, z x ∂P := by
      rw [hlim]
      have h := integral_add_compl (hq (measurableSet_Iio (a := t))) (hz₂.integrable (by norm_num))
      linarith only [h]
    have hs : sample n ξ ((q ⁻¹' Ici t).indicator z) =
        sample n ξ z - sample n ξ ((q ⁻¹' Iio t).indicator z) := by
      have heq (x : Ω) : (q ⁻¹' Ici t).indicator z x = z x - (q ⁻¹' Iio t).indicator z x := by
        rw [hlim]
        by_cases hx : x ∈ q ⁻¹' Iio t <;> simp [hx]
      unfold sample empiricalAvg
      simp_rw [heq]
      rw [Finset.sum_sub_distrib, mul_sub]
    have heq : dev (q ⁻¹' Ici t) n ξ = total n ξ - dev (q ⁻¹' Iio t) n ξ := by
      dsimp only [dev, total]
      rw [hs, hp]
      ring
    rw [heq] at hξ
    exact (not_lt_of_ge hξ) ((abs_sub _ _).trans_lt (by linarith [hb, hl]))
  exact (measureReal_mono hSub (measure_ne_top _ _)).trans (measureReal_union_le _ _)

local notation "E[" k "]" => EuclideanSpace ℝ (Fin k)

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). The sample design Gram per observation. -/
def thresholdNormalizedSampleGram {n k₁ k₂ : ℕ}
    (x₁ : ℕ → E[k₁]) (x₂ : ℕ → E[k₂]) (q : ℕ → ℝ) (γ : ℝ) :
    Matrix (Fin k₁ ⊕ Fin k₂) (Fin k₁ ⊕ Fin k₂) ℝ :=
  (n : ℝ)⁻¹ •
    ((thresholdDesign (n := n) x₁ x₂ q γ)ᵀ * thresholdDesign (n := n) x₁ x₂ q γ)

private theorem threshold_normalizedSampleGram_apply {Ω Ξ : Type*} {k₁ k₂ : ℕ}
    (X : ℕ → Ξ → Ω) (x₁ : Ω → E[k₁]) (x₂ : Ω → E[k₂]) (q : Ω → ℝ)
    (t : ℝ) (n : ℕ) (ξ : Ξ) (i j : Fin k₁ ⊕ Fin k₂) :
    thresholdNormalizedSampleGram (n := n) (fun r => x₁ (X r ξ)) (fun r => x₂ (X r ξ))
        (fun r => q (X r ξ)) t i j =
      empiricalAvg (fun ω => thresholdPopulationFeature x₁ x₂ q t ω i *
        thresholdPopulationFeature x₁ x₂ q t ω j) n (fun r : Fin n => X r.val ξ) := by
  rfl

private theorem threshold_sample_constant_wlln_uniform {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
    {μ : Measure Ξ} [IsProbabilityMeasure μ]
    (X : ℕ → Ξ → Ω) (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hLaw : HasLaw (X 0) P μ) {z : Ω → ℝ} (hz : Measurable z) (hz₂ : MemLp z 2 P)
    (a b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => μ.real {ξ | ∃ _t ∈ Icc a b, ε ≤
      |empiricalAvg z n (fun i : Fin n => X i.val ξ) - ∫ x, z x ∂P|}) atTop (𝓝 0) := by
  have h := threshold_sample_mark_wlln X hind hid hLaw hz hz₂
  have h' := (tendstoInMeasure_iff_measureReal_dist.1 h) ε hε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h'
    (Eventually.of_forall fun _ => measureReal_nonneg)
  refine Eventually.of_forall fun _ => measureReal_mono ?_ (measure_ne_top _ _)
  rintro ξ ⟨_, _, hξ⟩
  simpa only [mem_ofPred_eq, Real.dist_eq] using hξ

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). The threshold sample Gram converges uniformly in probability on every
compact interval when regressor coordinates have fourth moments and the
threshold distribution is atomless. -/
theorem threshold_sample_gram_uniform_wlln {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Ξ} [IsProbabilityMeasure μ] {k₁ k₂ : ℕ}
    (X : ℕ → Ξ → Ω) (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hLaw : HasLaw (X 0) P μ) (x₁ : Ω → E[k₁]) (x₂ : Ω → E[k₂]) (q : Ω → ℝ)
    (hx₁ : Measurable x₁) (hx₂ : Measurable x₂) (hq : Measurable q)
    (h₁ : MemLp x₁ 4 P) (h₂ : MemLp x₂ 4 P)
    (hNoAtom : ∀ t, P {x | q x = t} = 0) (a b : ℝ) :
    ∀ ε > 0, Tendsto (fun n => μ.real {ξ | ∃ t ∈ Icc a b, ε ≤
      ‖thresholdNormalizedSampleGram (n := n) (fun r => x₁ (X r ξ)) (fun r => x₂ (X r ξ))
          (fun r => q (X r ξ)) t -
        Ch02.gramMatrix P (thresholdPopulationFeature x₁ x₂ q t)‖}) atTop (𝓝 0) := by
  intro ε hε
  let I := Fin k₁ ⊕ Fin k₂
  let Δ (n : ℕ) (ξ : Ξ) (t : ℝ) :=
    thresholdNormalizedSampleGram (n := n) (fun r => x₁ (X r ξ)) (fun r => x₂ (X r ξ))
        (fun r => q (X r ξ)) t -
      Ch02.gramMatrix P (thresholdPopulationFeature x₁ x₂ q t)
  let bad (i : I × I) (n : ℕ) := {ξ | ∃ t ∈ Icc a b, ε ≤ |Δ n ξ t i.1 i.2|}
  have hproj {k : ℕ} {x : Ω → E[k]} (hx : Measurable x) (hl : MemLp x 4 P) (i : Fin k) :
      Measurable (fun ω => (x ω).ofLp i) ∧ MemLp (fun ω => (x ω).ofLp i) 4 P := by
    have hm := (EuclideanSpace.proj i).continuous.measurable.comp hx
    exact ⟨hm, hl.norm.mono' hm.aestronglyMeasurable (ae_of_all _ fun ω => PiLp.norm_apply_le (x ω) i)⟩
  let w (i : I) (ω : Ω) := Sum.elim (x₁ ω).ofLp (x₂ ω).ofLp i
  have hw (i : I) : Measurable (w i) ∧ MemLp (w i) 4 P := by
    cases i
    · exact hproj hx₁ h₁ _
    · exact hproj hx₂ h₂ _
  have hcoord (i j : I) : Tendsto (fun n => μ.real (bad (i,j) n)) atTop (𝓝 0) := by
    let z (ω : Ω) := w i ω * w j ω
    have hz : Measurable z := (hw i).1.mul (hw j).1
    let _ := nlls_holder_four_four_two
    have hz₂ : MemLp z 2 P := (hw i).2.mul (hw j).2
    let z' (t : ℝ) : Ω → ℝ := if i.isLeft && j.isLeft then z else (q ⁻¹' Ici t).indicator z
    have heq (t : ℝ) : (fun ω => thresholdPopulationFeature x₁ x₂ q t ω i *
        thresholdPopulationFeature x₁ x₂ q t ω j) = z' t := by
      funext ω
      cases i <;> cases j <;> by_cases ht : t ≤ q ω <;>
        simp [thresholdPopulationFeature, thresholdDesign, w, z, z', ht]
    have hentry (n : ℕ) (ξ : Ξ) (t : ℝ) : Δ n ξ t i j =
        empiricalAvg (z' t) n (fun r : Fin n => X r.val ξ) - ∫ x, z' t x ∂P := by
      change (thresholdNormalizedSampleGram (n := n) (fun r => x₁ (X r ξ)) (fun r => x₂ (X r ξ))
        (fun r => q (X r ξ)) t i j) - (∫ ω, thresholdPopulationFeature x₁ x₂ q t ω i *
          thresholdPopulationFeature x₁ x₂ q t ω j ∂P) = _
      rw [threshold_normalizedSampleGram_apply X x₁ x₂ q, heq]
    simp only [bad, hentry]
    by_cases hs : (i.isLeft && j.isLeft) = true
    · simpa only [z', ite_eq_left hs] using
        threshold_sample_constant_wlln_uniform X hind hid hLaw hz hz₂ a b hε
    · simpa only [z', ite_eq_right hs, integral_indicator (hq (measurableSet_Ici (a := _)))] using
        threshold_weighted_upper_halfline_wlln X hind hid hLaw hq hNoAtom hz hz₂ a b ε hε
  have hs : Tendsto (fun n => ∑ i : I × I, μ.real (bad i n)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.univ : Finset (I × I)) (fun i _ => hcoord i.1 i.2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
    (Eventually.of_forall fun _ => measureReal_nonneg) (Eventually.of_forall fun n => ?_)
  have hsub : {ξ | ∃ t ∈ Icc a b, ε ≤ ‖Δ n ξ t‖} ⊆ ⋃ i : I × I, bad i n := by
    rintro ξ ⟨t, ht, hξ⟩
    by_contra hbad
    apply (not_lt_of_ge hξ)
    refine (Matrix.norm_lt_iff hε).2 fun i j => ?_
    rw [Real.norm_eq_abs]
    apply lt_of_not_ge
    intro h
    exact hbad (mem_iUnion.mpr ⟨(i,j), t, ht, h⟩)
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_iUnion_fintype_le _)

end Hansen_METRICS.Ch23
