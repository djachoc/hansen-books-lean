import StatLean.HypothesisTesting.Bootstrap.Edgeworth
import Mathlib.Analysis.Normed.Group.Bounded

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace Hansen_PSE.Ch09.SmoothEdgeworth

open StatLean.HypothesisTesting

/-- PSE Theorem 9.11.
A multivariate Cramér bound outside compact sets implies a uniform bound
strictly below one on every region separated from the origin. -/
theorem edgeworth_cramer_away_from_origin
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure E} [IsProbabilityMeasure μ] (hCramer : VecCramerCondition μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, c < 1 ∧ ∀ t : E, ε ≤ ‖t‖ → ‖charFun μ t‖ ≤ c := by
  apply exists_bound_lt_one_of_projLaw_cramer μ hCramer _ hε
  intro t ht
  obtain ⟨c, hc, hfar⟩ := hCramer
  have hRay : Tendsto (fun u : ℝ => u • t) (cocompact ℝ) (cocompact E) := by
    have hnorm : Tendsto (fun u : ℝ => ‖u • t‖) (cocompact ℝ) atTop := by
      simp only [norm_smul]
      exact tendsto_norm_cocompact_atTop.atTop_mul_const (norm_pos_iff.mpr ht)
    simpa only [Metric.cobounded_eq_cocompact] using tendsto_norm_atTop_iff_cobounded.mp hnorm
  refine ⟨c, hc, (hRay.eventually hfar).mono fun u hu => ?_⟩
  rw [← charFun_smul_eq_charFun_map_inner μ t u]
  exact hu

end Hansen_PSE.Ch09.SmoothEdgeworth
