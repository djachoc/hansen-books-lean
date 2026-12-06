import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Add

noncomputable section

open Set Filter Metric
open scoped NNReal Topology

namespace Hansen_PSE.Ch09.SmoothEdgeworth

/-- PSE Theorem 9.11. On a small ball, a locally smooth statistic differs from its
linearization by a function with Lipschitz constant at most one half.
The radius works for all pairs of points in that ball. -/
theorem edgeworth_local_linear_residual_lipschitz
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → ℝ}
    (hF : ContDiffAt ℝ 1 F 0) :
    ∃ r : ℝ, 0 < r ∧
      ∀ z w : E, ‖z‖ < r → ‖w‖ < r →
        |F z-F w-fderiv ℝ F 0 (z-w)| ≤ ‖z-w‖/2 := by
  let L := fderiv ℝ F 0
  have hG : HasStrictFDerivAt (fun x : E => F x-L x) (0 : E →L[ℝ] ℝ) 0 := by
    change HasStrictFDerivAt (F - (L : E → ℝ)) (0 : E →L[ℝ] ℝ) 0
    simpa only [L,sub_self] using (hF.hasStrictFDerivAt one_ne_zero).sub L.hasStrictFDerivAt
  obtain ⟨s, hs, hLip⟩ := hG.exists_lipschitzOnWith_of_nnnorm_lt (1/2 : ℝ≥0) (by norm_num)
  obtain ⟨r,hr,hSub⟩ := Metric.mem_nhds_iff.1 hs
  refine ⟨r,hr,fun z w hz hw => ?_⟩
  have hz' : z ∈ s := hSub (by simpa [mem_ball,dist_zero_right] using hz)
  have hw' : w ∈ s := hSub (by simpa [mem_ball,dist_zero_right] using hw)
  have h := lipschitzOnWith_iff_norm_sub_le.1 hLip hz' hw'
  simp only [Real.norm_eq_abs,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] at h
  have hEq : F z-F w-fderiv ℝ F 0 (z-w) = (F z-L z)-(F w-L w) := by
    rw [map_sub]
    dsimp [L]
    ring
  rw [hEq]
  simpa [div_eq_mul_inv,mul_comm] using h

/-- PSE Theorem 9.11. The same local linear residual proves a uniform lower slope along
the leading unit direction, including after rescaling the statistic. -/
theorem edgeworth_local_normalized_direction_slope
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → ℝ}
    (hF : ContDiffAt ℝ 1 F 0) {u : E}
    (hu : ‖u‖ = 1) (hL : fderiv ℝ F 0 u = 1) :
    ∃ r : ℝ, 0 < r ∧
      ∀ (v : E) (h a b : ℝ), 0 < h → a ≤ b →
        ‖h • (v+a • u)‖ < r → ‖h • (v+b • u)‖ < r →
        (b-a)/2 ≤ F (h • (v+b • u))/h - F (h • (v+a • u))/h := by
  obtain ⟨r,hr,hRes⟩ := edgeworth_local_linear_residual_lipschitz hF
  refine ⟨r,hr,fun v h a b hh hab ha hb => ?_⟩
  have hRem := hRes (h • (v+b • u)) (h • (v+a • u)) hb ha
  have hEq : h • (v+b • u)-h • (v+a • u) = (h*(b-a)) • u := by
    rw [← smul_sub, add_sub_add_left_eq_sub, ← sub_smul,smul_smul]
  rw [hEq,map_smul,hL,smul_eq_mul,mul_one,norm_smul,hu,mul_one,
    Real.norm_of_nonneg (mul_nonneg hh.le (sub_nonneg.mpr hab)) ] at hRem
  rw [← sub_div,le_div_iff₀ hh]
  nlinarith [(abs_le.mp hRem).1]

end Hansen_PSE.Ch09.SmoothEdgeworth
