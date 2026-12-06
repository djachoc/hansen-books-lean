import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic

noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace Hansen_METRICS.Ch29

/-- ECON Result (29.17 Wager and Athey asymptotic normality of honest random forests).
Conditionally measurable honest-tree weights pull out of the conditional mean of the estimate. -/
theorem forest_weighted_condExp {Ω ι : Type*} [Fintype ι] {m mΩ : MeasurableSpace Ω}
    (hm : m ≤ mΩ) (μ : Measure Ω) (w Y M : ι → Ω → ℝ)
    (hw : ∀ i, StronglyMeasurable[m] (w i))
    (hWeight : ∀ i, ∀ᵐ ω ∂μ, w i ω ∈ Icc (0 : ℝ) 1)
    (hY : ∀ i, Integrable (Y i) μ) (hM : ∀ i, μ[Y i | m] =ᵐ[μ] M i) :
    μ[∑ i, w i * Y i | m] =ᵐ[μ] ∑ i, w i * M i := by
  have hi (i : ι) : Integrable (w i * Y i) μ := (hY i).bdd_mul
    (((hw i).mono hm).aestronglyMeasurable) (by
      filter_upwards [hWeight i] with ω hω
      simpa only [Real.norm_of_nonneg hω.1] using hω.2)
  refine (condExp_finsetSum (fun i _ => hi i) m).trans ?_
  have hc (i : ι) : μ[w i * Y i | m] =ᵐ[μ] w i * M i := by
    refine (condExp_mul_of_stronglyMeasurable_left (hw i) (hi i) (hY i)).trans ?_
    filter_upwards [hM i] with ω hω
    simp only [Pi.mul_apply, hω]
  filter_upwards [ae_all_iff.mpr hc] with ω hω
  simp only [Finset.sum_apply, hω]

/-- ECON Result (29.17 Wager and Athey asymptotic normality of honest random forests).
The bias of an honest tree's conditionally averaged responses is bounded by the
weighted distances of its leaf points from the query. -/
theorem forest_weighted_lipschitz_bias {E ι : Type*} [PseudoMetricSpace E] [Fintype ι]
    {S : Set E} {x : E} (hx : x ∈ S) {L : ℝ≥0} {m : E → ℝ}
    (hm : LipschitzOnWith L m S) (X : ι → E) (hX : ∀ i, X i ∈ S)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) :
    |(∑ i, w i * m (X i)) - m x| ≤ (L : ℝ) * ∑ i, w i * dist (X i) x := by
  have hEq : (∑ i, w i * m (X i)) - m x = ∑ i, w i * (m (X i) - m x) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
  rw [hEq, Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul, abs_of_nonneg (hw i), mul_left_comm (L : ℝ)]
  exact mul_le_mul_of_nonneg_left (by simpa only [Real.dist_eq] using hm.dist_le_mul (X i) (hX i) x hx)
    (hw i)

end Hansen_METRICS.Ch29
