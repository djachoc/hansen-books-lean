import Hansen_METRICS.Ch23.ThresholdScoreUnbounded

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set AsymptoticStatistics.EmpiricalProcess
open scoped ENNReal

namespace Hansen_METRICS.Ch23

private theorem threshold_shell_measure_le_outer {Ξ : Type*} [MeasurableSpace Ξ]
    (μ : Measure Ξ) (E : Set Ξ) : μ E ≤ μ.outerMeasureStar E := by
  unfold Measure.outerMeasureStar outerExpectation
  refine le_iInf fun U => ?_
  have hLe : E ⊆ {ξ | (1 : ℝ≥0∞) ≤ U.val ξ} := by
    intro x hx
    have h := U.property.2 x
    simpa only [mem_ofPred_eq, indicator_of_mem hx, Pi.one_apply] using h
  exact (measure_mono hLe).trans (by
    simpa using meas_ge_le_lintegral_div U.property.1.aemeasurable
      (by simp : (1 : ℝ≥0∞) ≠ 0) (by simp))

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). The fluctuations of a marked threshold score relative to an anchor
inside a band are bounded in outer probability by the band L² envelope. -/
theorem threshold_band_score_tail :
    ∃ K : ℝ≥0∞, K < ∞ ∧
      ∀ {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
        (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure Ξ) [IsProbabilityMeasure μ]
        (X : ℕ → Ξ → Ω) (_ : ∀ i, Measurable (X i))
        (_ : iIndepFun X μ) (_ : ∀ i, IdentDistrib (X i) (X 0) μ μ)
        (_ : μ.map (X 0) = P) {q w : Ω → ℝ} (_ : Measurable q) (_ : Measurable w)
        (_ : MemLp w 2 P) (γ h : ℝ) {lo hi : ℝ} (a : Icc lo hi) (n : ℕ)
        {ε : ℝ} (_ : 0 < ε),
      μ {ξ | ∃ t : Icc lo hi, ε ≤
        |empiricalProcess P n (fun i : Fin n => X i.val ξ)
          ((thresholdLocalBin q γ h lo t.val).indicator w) -
        empiricalProcess P n (fun i : Fin n => X i.val ξ)
          ((thresholdLocalBin q γ h lo a.val).indicator w)|} ≤
      (2 * (K * eLpNorm ((thresholdLocalBin q γ h lo hi).indicator (fun x => |w x|)) 2 P +
        ENNReal.ofReal (2 * (Real.sqrt n * ((n : ℝ)+1)⁻¹) *
          (∫ x in thresholdLocalBin q γ h lo hi, (w x)^2 ∂P)))) / ENNReal.ofReal ε := by
  obtain ⟨K, hK, hMax⟩ := threshold_unbounded_score_maximal_bound
  refine ⟨K, hK, ?_⟩
  intro Ω Ξ mΩ mΞ P hP μ hμ X hX hind hid hLaw q w hq hw hw₂ γ h lo hi a n ε hε
  let A := fun t : Icc lo hi => (thresholdLocalBin q γ h lo t.val).indicator w
  let F := range A
  let Pn (ξ : Ξ) := empiricalProcess P n (fun i : Fin n => X i.val ξ)
  let Z (ξ : Ξ) := supNormOver F (Pn ξ)
  let E := {ξ | ∃ t : Icc lo hi, ε ≤ |Pn ξ (A t) - Pn ξ (A a)|}
  have hSub : E ⊆ {ξ | ENNReal.ofReal ε ≤ (2 : ℝ≥0∞) * Z ξ} := by
    rintro ξ ⟨t, ht⟩
    refine (ENNReal.ofReal_le_ofReal ht).trans ?_
    calc
      _ ≤ ENNReal.ofReal (|Pn ξ (A t)| + |Pn ξ (A a)|) :=
        ENNReal.ofReal_le_ofReal (abs_sub _ _)
      _ = _ := ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
      _ ≤ Z ξ + Z ξ := add_le_add
        (le_supNormOver (z := Pn ξ) (mem_range_self t))
        (le_supNormOver (z := Pn ξ) (mem_range_self a))
      _ = _ := (two_mul _).symm
  refine (measure_mono hSub).trans ((threshold_shell_measure_le_outer μ _).trans ?_)
  refine (outerExpectation_markov _ (ENNReal.ofReal_ne_zero_iff.mpr hε)
    ENNReal.ofReal_ne_top).trans ?_
  refine ENNReal.div_le_div_right ?_ _
  rw [show (fun ξ => (2 : ℝ≥0∞) * Z ξ) = (2 : ℝ≥0∞) • Z from rfl,
    outerExpectation_const_smul _ (by norm_num)]
  exact mul_le_mul_right (hMax P μ X hX hind hid hLaw hq hw hw₂ γ h (a.prop.1.trans a.prop.2) n) _

end Hansen_METRICS.Ch23
