import Hansen_METRICS.Ch23.ThresholdProfileStability
import Mathlib.Analysis.Matrix.PosDef

noncomputable section

open Matrix Set
open scoped Matrix Matrix.Norms.Elementwise Topology

namespace Hansen_METRICS.Ch23

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). A
compact family of positive definite population Grams has a uniform invertibility
neighborhood, with inverses bounded throughout the neighborhood. -/
theorem thresholdGram_compact_invertible {κ : Type*} [Fintype κ] [DecidableEq κ]
    {K : Set (Matrix κ κ ℝ)} (hK : IsCompact K) (hKpos : ∀ Q ∈ K, Q.PosDef) :
    ∃ δ > 0, ∃ C : ℝ, ∀ Q ∈ K, ∀ G : Matrix κ κ ℝ, dist G Q < δ →
      G.PosSemidef → G.PosDef ∧ ‖G⁻¹‖ ≤ C := by
  let U : Set (Matrix κ κ ℝ) := {G | G.det ≠ 0}
  have hU : IsOpen U := isOpen_ne_fun continuous_id.matrix_det continuous_const
  have hKU : K ⊆ U := fun Q hQ =>
    (Matrix.isUnit_iff_isUnit_det Q).mp (hKpos Q hQ).isUnit |>.ne_zero
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open hU hKU
  let L := Metric.cthickening δ K
  have hL : IsCompact L := hK.cthickening
  have hInv : ContinuousOn (fun G : Matrix κ κ ℝ => G⁻¹) L := by
    intro G hG
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_matrix_inv
    rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ (hsub hG)
  have hIm := (hL.image_of_continuousOn hInv).isBounded
  obtain ⟨C, hC⟩ := Metric.isBounded_iff_subset_closedBall 0 |>.1 hIm
  refine ⟨δ, hδ, C, fun Q hQ G hG hPs => ?_⟩
  have hA : G ∈ L := Metric.thickening_subset_cthickening _ _
    (Metric.mem_thickening_iff.mpr ⟨Q, hQ, hG⟩)
  refine ⟨hPs.isHermitian.posDef_iff_eigenvalues_pos.mpr ?_,
    by simpa [dist_zero_right] using (hC (mem_image_of_mem _ hA))⟩
  intro i
  refine lt_of_le_of_ne (hPs.eigenvalues_nonneg i) fun hzero => hsub hA ?_
  rw [hPs.isHermitian.det_eq_prod_eigenvalues]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simpa using hzero.symm)

end Hansen_METRICS.Ch23
