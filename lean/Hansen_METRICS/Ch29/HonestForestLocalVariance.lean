import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Tactic

noncomputable section

open Filter Set
open scoped Topology NNReal

namespace Hansen_METRICS.Ch29

/-- ECON Result (29.17 Wager and Athey asymptotic normality of honest random forests).
The model's positive conditional variance at the query is bounded away from zero
on a relative neighborhood in the feature support. -/
theorem forest_conditional_variance_positive_near {E : Type*} [PseudoMetricSpace E]
    {S : Set E} {x : E} (hx : x ∈ S) {L L₂ : ℝ≥0} {m m₂ : E → ℝ}
    (hm : LipschitzOnWith L m S) (hm₂ : LipschitzOnWith L₂ m₂ S)
    (hv : 0 < m₂ x - (m x)^2) :
    ∃ ε > 0, ∀ y ∈ S, dist y x < ε → (m₂ x - (m x)^2) / 2 ≤ m₂ y - (m y)^2 := by
  have hCont : ContinuousWithinAt (fun y => m₂ y - (m y)^2) S x :=
    (hm₂.continuousOn x hx).sub ((hm.continuousOn x hx).pow 2)
  have hNear : {y | (m₂ x - (m x)^2) / 2 < m₂ y - (m y)^2} ∈ 𝓝[S] x :=
    hCont.eventually (Ioi_mem_nhds (half_lt_self hv))
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhdsWithin_iff.mp hNear
  exact ⟨ε,hε,fun y hy hd => (hsub ⟨hd,hy⟩).le⟩

end Hansen_METRICS.Ch29
