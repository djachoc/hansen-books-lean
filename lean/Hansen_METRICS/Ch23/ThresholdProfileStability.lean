import Hansen_METRICS.Ch23.ThresholdProjectionScale
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
Uniform stability of the threshold projection correction.
-/

noncomputable section

open Matrix Set
open scoped Matrix Matrix.Norms.Elementwise Topology

namespace Hansen_METRICS.Ch23

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). On a bounded score range, nearby Gram and score inputs give nearby
profile corrections uniformly around a fixed nonsingular Gram. -/
theorem thresholdGramScoreGain_uniform_stability {κ : Type*}
    [Fintype κ] [DecidableEq κ] {Q : Matrix κ κ ℝ} (hQ : IsUnit Q.det)
    (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ G H : Matrix κ κ ℝ, dist G Q < δ → dist H Q < δ →
      ∀ x y : κ → ℝ, dist x 0 ≤ M → dist y 0 ≤ M → dist x y < δ →
        |thresholdGramScoreGain G x - thresholdGramScoreGain H y| < ε := by
  have hb : {G : Matrix κ κ ℝ | G.det ≠ 0} ∈ 𝓝 Q := by
    exact continuous_id.matrix_det.continuousAt.eventually_ne hQ.ne_zero
  obtain ⟨R, hR, hBall⟩ := Metric.mem_nhds_iff.1 hb
  let K := Metric.closedBall Q (R/2) ×ˢ Metric.closedBall (0 : κ → ℝ) M
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  let obj (p : Matrix κ κ ℝ × (κ → ℝ)) := thresholdGramScoreGain p.1 p.2
  have hCont : ContinuousOn obj K := by
    rintro ⟨G, x⟩ h
    have hg : dist G Q ≤ R/2 := h.1
    have hNonzero : G.det ≠ 0 := hBall (hg.trans_lt (half_lt_self hR))
    exact (continuousAt_thresholdGramScoreGain (isUnit_iff_ne_zero.2 hNonzero) x).continuousWithinAt
  obtain ⟨d, hd, hUniform⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hCont) ε hε
  let δ := min (R/2) (d/2)
  refine ⟨δ, lt_min (half_pos hR) (half_pos hd), ?_⟩
  intro G H hG hH x y hx hy hxy
  have hmG : dist G Q < R/2 := hG.trans_le (min_le_left _ _)
  have hmH : dist H Q < R/2 := hH.trans_le (min_le_left _ _)
  have hGap : dist G H < d := by
    have h1 : dist G Q < d/2 := hG.trans_le (min_le_right _ _)
    have h2 : dist Q H < d/2 := by rw [dist_comm]; exact hH.trans_le (min_le_right _ _)
    linarith only [dist_triangle G Q H, h1, h2]
  have hGx : (G,x) ∈ K := ⟨hmG.le, hx⟩
  have hHy : (H,y) ∈ K := ⟨hmH.le, hy⟩
  have hDist : dist (G,x) (H,y) < d := by
    rw [Prod.dist_eq]
    exact max_lt hGap (hxy.trans_le ((min_le_right _ _).trans (half_le_self hd.le)))
  simpa only [Real.dist_eq, obj] using hUniform (G,x) hGx (H,y) hHy hDist

end Hansen_METRICS.Ch23
