import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

noncomputable section

open Set Metric Filter MeasureTheory
open scoped Topology ContDiff

namespace Hansen_PSE.Ch09.SmoothEdgeworth

/-- PSE Theorem 9.11. A locally smooth statistic has a measurable extension agreeing
with it on a ball. The two statistics have the same derivatives there. -/
theorem edgeworth_measurable_local_extension
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {F : E → ℝ} (hF : ContDiffAt ℝ 4 F 0) :
    ∃ r : ℝ, 0 < r ∧ ∃ G : E → ℝ, Measurable G ∧ ContDiffAt ℝ 4 G 0 ∧
      G 0 = F 0 ∧ fderiv ℝ G 0 = fderiv ℝ F 0 ∧ ∀ z : E, ‖z‖ < r → G z = F z := by
  classical
  obtain ⟨U,hU,hLoc⟩ := hF.contDiffOn (m := 4) le_rfl (by simp)
  obtain ⟨r,hr,hSub⟩ := Metric.mem_nhds_iff.1 hU
  let S := ball (0 : E) r
  let G := S.piecewise F (fun _ => 0)
  have hS : MeasurableSet S := isOpen_ball.measurableSet
  have hC : ContinuousOn F S := (hLoc.mono hSub).continuousOn
  have hM : Measurable G := hC.measurable_piecewise continuous_const.continuousOn hS
  have hEq (z : E) (hz : ‖z‖ < r) : G z = F z :=
    piecewise_eq_of_mem S F _ (by simpa [S,dist_zero_right] using hz)
  have he : G =ᶠ[𝓝 (0 : E)] F := by
    filter_upwards [Metric.ball_mem_nhds (0 : E) hr] with z hz
    exact hEq z (by simpa [dist_zero_right] using hz)
  exact ⟨r,hr,G,hM,hF.congr_of_eventuallyEq he, hEq 0 (by simpa using hr),he.fderiv_eq,hEq⟩

end Hansen_PSE.Ch09.SmoothEdgeworth
