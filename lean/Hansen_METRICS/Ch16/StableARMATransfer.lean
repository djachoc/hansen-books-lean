import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Ring.Units

noncomputable section

open Set Metric
open scoped ENNReal NNReal Matrix Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch16

private theorem closedBall_subset_open_larger {s : Set ℂ}
    (hOpen : IsOpen s) (hSub : closedBall (0 : ℂ) 1 ⊆ s) :
    ∃ R : ℝ≥0, 1 < R ∧ closedBall (0 : ℂ) R ⊆ s := by
  obtain ⟨δ, hδ, hS⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open hOpen hSub
  let R : ℝ≥0 := ⟨1 + δ / 2, by positivity⟩
  have hR : (1 : ℝ) < R := by change 1 < 1 + δ / 2; linarith
  refine ⟨R, by exact_mod_cast hR, fun z hz => hS (mem_thickening_iff.mpr ?_)⟩
  have hzR : ‖z‖ ≤ (R : ℝ) := by simpa [mem_closedBall, dist_zero_right] using hz
  by_cases hz₁ : ‖z‖ ≤ 1
  · exact ⟨z, by simpa [mem_closedBall, dist_zero_right] using hz₁, by simpa using hδ⟩
  have hzn : 0 < ‖z‖ := by linarith
  let w : ℂ := (‖z‖⁻¹ : ℝ) • z
  have hw : ‖w‖ = 1 := by
    simp only [w, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hzn.le)]
    exact inv_mul_cancel₀ hzn.ne'
  refine ⟨w, by simp [mem_closedBall, dist_zero_right, hw], ?_⟩
  rw [dist_eq_norm, show z - w = (1 - ‖z‖⁻¹ : ℝ) • z from by simp [w, sub_smul],
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ (le_of_not_ge hz₁))),
    sub_mul, one_mul, inv_mul_cancel₀ hzn.ne']
  change ‖z‖ ≤ 1 + δ / 2 at hzR
  linarith

/-- ECON Result (16.5 long-run variance of ARMA differences). A matrix transfer function whose denominator is nonsingular on
the closed unit disk has geometrically summable Taylor coefficients. -/
theorem stable_transfer_series {m : ℕ}
    (A B : ℂ → Matrix (Fin m) (Fin m) ℂ)
    (hA : Differentiable ℂ A) (hB : Differentiable ℂ B)
    (hStable : ∀ z : ℂ, ‖z‖ ≤ 1 → IsUnit (A z)) :
    ∃ r : ℝ≥0, 1 < r ∧ ∃ psi : ℕ → Matrix (Fin m) (Fin m) ℂ,
      Summable (fun n => ‖psi n‖ * (r : ℝ) ^ n) ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 → HasSum (fun n => z^n • psi n) ((A z)⁻¹ * B z) := by
  let s : Set ℂ := A ⁻¹' {x | IsUnit x}
  have hOpen : IsOpen s := Units.isOpen.preimage hA.continuous
  have hSub : closedBall (0 : ℂ) 1 ⊆ s := fun z hz => hStable z (by simpa using hz)
  obtain ⟨R, hR, hSubR⟩ := closedBall_subset_open_larger hOpen hSub
  obtain ⟨r, hr, hrR⟩ := exists_between hR
  have hDiff : DifferentiableOn ℂ (fun z => (A z)⁻¹ * B z) (closedBall (0 : ℂ) R) := by
    simp_rw [Matrix.nonsing_inv_eq_ringInverse]
    exact (hA.differentiableOn.inverse (fun z hz => hSubR hz)).mul hB.differentiableOn
  have hPS := hDiff.hasFPowerSeriesOnBall (zero_lt_one.trans hR)
  let p := cauchyPowerSeries (fun z => (A z)⁻¹ * B z) (0 : ℂ) R
  let psi (n : ℕ) := p n (fun _ => (1 : ℂ))
  refine ⟨r, hr, psi, ?_, ?_⟩
  · have hrp : (r : ℝ≥0∞) < p.radius := (ENNReal.coe_lt_coe.mpr hrR).trans_le hPS.r_le
    refine (p.summable_norm_mul_pow hrp).of_nonneg_of_le
      (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg r.property _)) (fun n => ?_)
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg r.property _)
    simpa only [norm_one, Finset.prod_const_one, mul_one] using
      (p n).le_opNorm (fun _ => (1 : ℂ))
  · intro z hz
    have hzR : z ∈ eball (0 : ℂ) R := by
      rw [mem_eball_zero_iff, enorm_lt_coe]
      exact (show ‖z‖₊ ≤ 1 from hz).trans_lt hR
    have hterm (n : ℕ) : p n (fun _ => z) = z^n • psi n := by
      simpa only [smul_eq_mul, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        (p n).map_smul_univ (fun _ => z) (fun _ => (1 : ℂ))
    have hh := hPS.hasSum hzR
    change HasSum (fun n => p n (fun _ => z)) ((A (0 + z))⁻¹ * B (0 + z)) at hh
    simpa only [zero_add, hterm] using hh

end Hansen_METRICS.Ch16

