import Hansen_METRICS.Ch23.ThresholdProjectionScale
import Mathlib.Analysis.Matrix.Normed

noncomputable section

open Matrix
open scoped BigOperators Matrix Matrix.Norms.Elementwise

namespace Hansen_METRICS.Ch23

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). Positive definiteness of the Gram makes the profiling correction nonnegative. -/
theorem thresholdGramScoreGain_nonneg {κ : Type*} [Fintype κ] [DecidableEq κ]
    {G : Matrix κ κ ℝ} (hG : G.PosDef) (u : κ → ℝ) :
    0 ≤ thresholdGramScoreGain G u := by
  simpa only [star_trivial, thresholdGramScoreGain] using
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp hG.inv.posSemidef).2 u

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). An elementwise bound on the inverse Gram controls the profile adjustment. -/
theorem thresholdGramScoreGain_abs_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    (G : Matrix κ κ ℝ) (u : κ → ℝ) :
    |thresholdGramScoreGain G u| ≤
      (Fintype.card κ : ℝ)^2 * ‖G⁻¹‖ * ‖u‖^2 := by
  let M := G⁻¹
  let d := (Fintype.card κ : ℝ)
  have hu (i : κ) : |u i| ≤ ‖u‖ := by
    simpa only [Real.norm_eq_abs] using (pi_norm_le_iff_of_nonneg (norm_nonneg u)).1 le_rfl i
  have hM (i j : κ) : |M i j| ≤ ‖M‖ := by
    simpa only [Real.norm_eq_abs] using (Matrix.norm_le_iff (norm_nonneg M)).1 le_rfl i j
  have hMu (i : κ) : |(M *ᵥ u) i| ≤ d * (‖M‖ * ‖u‖) := by
    rw [Matrix.mulVec, dotProduct]
    calc
      _ ≤ ∑ j : κ, |M i j * u j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : κ, ‖M‖ * ‖u‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul]
        exact mul_le_mul (hM i j) (hu j) (abs_nonneg _) (norm_nonneg _)
      _ = _ := by simp [d, nsmul_eq_mul]
  change |u ⬝ᵥ (M *ᵥ u)| ≤ d^2 * ‖M‖ * ‖u‖^2
  rw [dotProduct]
  calc
    _ ≤ ∑ i : κ, |u i * (M *ᵥ u) i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : κ, ‖u‖ * (d * (‖M‖ * ‖u‖)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul]
      exact mul_le_mul (hu i) (hMu i) (abs_nonneg _) (norm_nonneg _)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change d * (‖u‖ * (d * (‖M‖ * ‖u‖))) = _
      ring

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). An additive score discrepancy contributes at most a quadratic
increase in the profile adjustment. -/
theorem thresholdGramScoreGain_add_upper {κ : Type*} [Fintype κ] [DecidableEq κ]
    {G : Matrix κ κ ℝ} (u v : κ → ℝ) {C A B : ℝ}
    (hC : ‖G⁻¹‖ ≤ C) (hA : ‖u‖ ≤ A) (hB : ‖v‖ ≤ B) :
    thresholdGramScoreGain G (u+v) ≤ 2 * ((Fintype.card κ : ℝ)^2 * C) * (A^2+B^2) := by
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans hC
  have hSum : ‖u+v‖ ≤ A+B := (norm_add_le _ _).trans (add_le_add hA hB)
  have hSq : ‖u+v‖^2 ≤ (A+B)^2 := pow_le_pow_left₀ (norm_nonneg _) hSum 2
  have hAB : (A+B)^2 ≤ 2*(A^2+B^2) := by nlinarith only [sq_nonneg (A-B)]
  calc
    _ ≤ |thresholdGramScoreGain G (u+v)| := le_abs_self _
    _ ≤ ((Fintype.card κ : ℝ)^2 * ‖G⁻¹‖) * ‖u+v‖^2 := thresholdGramScoreGain_abs_le G _
    _ ≤ ((Fintype.card κ : ℝ)^2 * C) * (2*(A^2+B^2)) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hC (sq_nonneg _)) (hSq.trans hAB)
        (sq_nonneg _) (mul_nonneg (sq_nonneg _) hC₀)
    _ = _ := by ring

end Hansen_METRICS.Ch23
