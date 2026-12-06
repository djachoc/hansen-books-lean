import Hansen_METRICS.Ch23.ThresholdScoreEntropy
import Hansen_METRICS.Ch23.ThresholdScoreVC
import StatLean.AsymptoticStatistics.EmpiricalProcess.UniformCoveringBookMaximal

/-!
Maximal inequality for bounded marked threshold bins.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set AsymptoticStatistics.EmpiricalProcess
open scoped ENNReal

namespace Hansen_METRICS.Ch23

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). A single constant controls the expected supremum of the bounded
threshold-bin score by the L² norm of its marked envelope. The constant is
independent of the interval, bandwidth, sample size, and bound on the mark. -/
theorem threshold_bounded_score_maximal_bound :
    ∃ K : ℝ≥0∞, K < ∞ ∧
      ∀ {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
        (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure Ξ) [IsProbabilityMeasure μ]
        (X : ℕ → Ξ → Ω) (_ : ∀ i, Measurable (X i))
        (_ : iIndepFun X μ) (_ : ∀ i, IdentDistrib (X i) (X 0) μ μ)
        (_ : μ.map (X 0) = P) {q w : Ω → ℝ} (_ : Measurable q) (_ : Measurable w)
        {L : ℝ} (_ : ∀ x, |w x| ≤ L) (γ h : ℝ) {lo hi : ℝ} (_ : lo ≤ hi) (n : ℕ),
      outerExpectation μ (fun ξ =>
        supNormOver (range (fun t : Icc lo hi => (thresholdLocalBin q γ h lo t.val).indicator w))
          (empiricalProcess P n (fun i : Fin n => X i.val ξ))) ≤
      K * eLpNorm ((thresholdLocalBin q γ h lo hi).indicator (fun x => |w x|)) 2 P := by
  obtain ⟨J, hJ, hBound⟩ := threshold_nested_weighted_score_entropy_uniform_bound
  refine ⟨156 * J, ENNReal.mul_lt_top (by norm_num) hJ, ?_⟩
  intro Ω Ξ mΩ mΞ P hP μ hμ X hX hind hid hLaw q w hq hw L hwBound γ h lo hi hRange n
  let A (t : Icc lo hi) := thresholdLocalBin q γ h lo t.val
  let B := thresholdLocalBin q γ h lo hi
  let F := range (fun t : Icc lo hi => (A t).indicator w)
  let Φ := B.indicator (fun x => |w x|)
  have hA (t : Icc lo hi) : MeasurableSet (A t) :=
    thresholdLocalBin_measurableSet hq _ _ _ _
  have hB : MeasurableSet B := thresholdLocalBin_measurableSet hq _ _ _ _
  have hFam (s t : Icc lo hi) (hst : s.val ≤ t.val) : A s ⊆ A t :=
    fun _ hx => ⟨hx.1, hx.2.trans_le hst⟩
  have hSub (t : Icc lo hi) : A t ⊆ B := fun _ hx => ⟨hx.1, hx.2.trans_le t.property.2⟩
  have hComp (s t : Icc lo hi) : A s ⊆ A t ∨ A t ⊆ A s :=
    (le_total s.val t.val).imp (hFam s t) (hFam t s)
  have hLp (Q : ProbabilityMeasure Ω) : MemLp w 2 (Q : Measure Ω) :=
    MemLp.of_bound hw.aestronglyMeasurable L (ae_of_all _ fun x => by
      simpa only [Real.norm_eq_abs] using hwBound x)
  have hμP : MemLp w 2 P := hLp ⟨P, hP⟩
  have hΦm : Measurable Φ := (continuous_abs.measurable.comp hw).indicator hB
  have hDense : EmpProcPointwiseDense F P :=
    threshold_weighted_bin_pointwiseDense (hμP.integrable (by norm_num)) γ h hRange
  have hMeas : ∀ u ∈ F, Measurable u := by
    rintro _ ⟨t, rfl⟩
    exact hw.indicator (hA t)
  have hEnv : IsEnvelope F Φ := by
    rintro _ ⟨t, rfl⟩ x
    change |(A t).indicator w x| ≤ Φ x
    by_cases hx : x ∈ A t
    · simp only [Φ, indicator_of_mem hx, indicator_of_mem (hSub t hx), le_rfl]
    · rw [indicator_of_notMem hx, abs_zero]
      exact indicator_nonneg (fun _ _ => abs_nonneg _) _
  have hZero : (fun _ : Ω => 0) ∈ F := by
    refine ⟨⟨lo, left_mem_Icc.2 hRange⟩, ?_⟩
    funext x
    apply indicator_of_notMem
    intro hx
    exact (not_lt_of_ge hx.1) hx.2
  exact (outer_empiricalProcessSup_le_bookUniformEntropy_of_zero_mem
    P μ X hX hind hid hLaw F hZero hDense hMeas Φ hEnv hΦm n).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (hBound hw hLp A hA B hB hSub hComp) zero_le) zero_le)

end Hansen_METRICS.Ch23
