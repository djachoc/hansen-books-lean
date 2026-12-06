import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

noncomputable section

open Filter Set Function
open scoped ENNReal NNReal Topology

namespace Hansen_METRICS.Ch10

universe u

set_option maxHeartbeats 1400000 in
private theorem global_derivative_growth {E F : Type u} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedSpace ℝ E] [NormedSpace ℝ F] {g : E → F} {p : ℕ}
    (hg : ContDiff ℝ p g) (hB : ∃ B : ℝ, ∀ x, ‖iteratedFDeriv ℝ p g x‖ ≤ B) (μ : E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖g x‖ ≤ C * (max 1 ‖x - μ‖) ^ p := by
  induction p generalizing F with
  | zero =>
    obtain ⟨B, hB⟩ := hB
    simp only [norm_iteratedFDeriv_zero] at hB
    exact ⟨B, (norm_nonneg _).trans (hB μ), fun x => by simpa only [pow_zero, mul_one] using hB x⟩
  | succ p ih =>
    have hg' : ContDiff ℝ p (fderiv ℝ g) := hg.fderiv_right (by norm_cast)
    have hB' : ∃ B : ℝ, ∀ x, ‖iteratedFDeriv ℝ p (fderiv ℝ g) x‖ ≤ B := by
      obtain ⟨B, hB⟩ := hB
      exact ⟨B, fun x => by rw [norm_iteratedFDeriv_fderiv]; exact hB x⟩
    obtain ⟨D, hD, hbound⟩ := ih hg' hB'
    refine ⟨‖g μ‖ + D, by positivity, fun x => ?_⟩
    let R := max 1 ‖x - μ‖
    have hR : 1 ≤ R := le_max_left _ _
    have hx : x ∈ Metric.closedBall μ R := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact le_max_right _ _
    have hμ : μ ∈ Metric.closedBall μ R := Metric.mem_closedBall_self (zero_le_one.trans hR)
    have hder (y : E) (hy : y ∈ Metric.closedBall μ R) : ‖fderiv ℝ g y‖ ≤ D * R ^ p := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hy
      exact (hbound y).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) (max_le hR hy) p) hD)
    have hDiff : ‖g x - g μ‖ ≤ D * R ^ p * ‖x - μ‖ :=
      (convex_closedBall μ R).norm_image_sub_le_of_norm_fderiv_le
        (fun y _ => hg.differentiable (by norm_cast) y) hder hμ hx
    calc
      ‖g x‖ = ‖(g x - g μ) + g μ‖ := by rw [sub_add_cancel]
      _ ≤ D * R ^ p * ‖x - μ‖ + ‖g μ‖ := (norm_add_le _ _).trans (add_le_add_left hDiff _)
      _ ≤ D * R ^ p * R + ‖g μ‖ * R ^ (p + 1) :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
          (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hR))
      _ = (‖g μ‖ + D) * R ^ (p + 1) := by rw [pow_succ]; ring

set_option maxHeartbeats 1600000 in
/-- ECON Theorem 10.10. A bounded highest derivative controls the fourth power
of a smooth increment by the scaled first and highest powers of its input. -/
theorem smooth_scaled_increment_fourth_le {E F : Type u}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ E] [NormedSpace ℝ F]
    {g : E → F} {p : ℕ} (hp : 1 ≤ p) (hg : ContDiff ℝ p g)
    (hB : ∃ B : ℝ, ∀ x, ‖iteratedFDeriv ℝ p g x‖ ≤ B) (μ : E) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (x y : E) (a : ℝ), ‖x - μ‖ ≤ 1 → 1 ≤ a →
      ‖a • (g y - g x)‖ ^ 4 ≤ D * (‖a • (y - x)‖ ^ 4 + ‖a • (y - x)‖ ^ (4 * p)) := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by omega)
  have hdiff : ContDiff ℝ p (fderiv ℝ g) := hg.fderiv_right (by norm_cast)
  have hb : ∃ B : ℝ, ∀ x, ‖iteratedFDeriv ℝ p (fderiv ℝ g) x‖ ≤ B := by
    obtain ⟨B, hB⟩ := hB
    exact ⟨B, fun x => by rw [norm_iteratedFDeriv_fderiv]; exact hB x⟩
  obtain ⟨B, hB, hb⟩ := global_derivative_growth hdiff hb μ
  let C := B * (2 : ℝ) ^ p
  have hC : 0 ≤ C := by positivity
  refine ⟨C ^ 4, by positivity, fun x y a hx ha => ?_⟩
  have ha0 : 0 ≤ a := zero_le_one.trans ha
  let U := ‖a • (y - x)‖
  have hU : 0 ≤ U := norm_nonneg _
  have hUr : ‖y - x‖ ≤ U := by
    dsimp only [U]
    rw [norm_smul, Real.norm_of_nonneg ha0]
    exact le_mul_of_one_le_left (norm_nonneg _) ha
  let R := 2 * max 1 U
  have hR : 1 ≤ R := by
    have h : 1 ≤ max (1 : ℝ) U := le_max_left _ _
    dsimp only [R]
    linarith
  have hxR : x ∈ Metric.closedBall μ R := by rw [Metric.mem_closedBall, dist_eq_norm]; exact hx.trans hR
  have hyR : y ∈ Metric.closedBall μ R := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    calc
      ‖y - μ‖ ≤ ‖y - x‖ + ‖x - μ‖ := by
        rw [← sub_add_sub_cancel y x μ]
        exact norm_add_le _ _
      _ ≤ U + 1 := add_le_add hUr hx
      _ ≤ R := by
        dsimp only [R]
        linarith [le_max_left (1 : ℝ) U, le_max_right (1 : ℝ) U]
  have hDer (z : E) (hz : z ∈ Metric.closedBall μ R) : ‖fderiv ℝ g z‖ ≤ B * R ^ p := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    exact (hb z).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) (max_le hR hz) _) hB)
  have hL : ‖g y - g x‖ ≤ B * R ^ p * ‖y - x‖ :=
    (convex_closedBall μ R).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hg.differentiable (by norm_cast) z) hDer hxR hyR
  have hScale : ‖a • (g y - g x)‖ ≤ C * (max 1 U) ^ p * U := by
    rw [norm_smul, Real.norm_of_nonneg ha0]
    calc
      _ ≤ a * (B * R ^ p * ‖y - x‖) := mul_le_mul_of_nonneg_left hL ha0
      _ = _ := by
        dsimp only [C, R, U]
        rw [norm_smul, Real.norm_of_nonneg ha0, mul_pow]
        ring
  refine (pow_le_pow_left₀ (norm_nonneg _) hScale 4).trans ?_
  rcases le_or_gt U 1 with h | h
  · rw [max_eq_left h, one_pow, mul_one, mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pow_nonneg hU _)) (pow_nonneg hC _)
  · rw [max_eq_right h.le, mul_assoc, ← pow_succ, mul_pow, ← pow_mul, Nat.mul_comm (p + 1) 4]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (pow_nonneg hU _)) (pow_nonneg hC _)

set_option maxHeartbeats 1200000 in
/-- ECON Theorem 10.10. An even Euclidean moment is bounded by a dimensional
constant times the sum of the coordinate moments. -/
theorem euclidean_even_norm_le {m s : ℕ} (hs : 0 < s) (x : EuclideanSpace ℝ (Fin m)) :
    ‖x‖ ^ (2 * s) ≤ (m : ℝ) ^ s * ∑ j : Fin m, |x j| ^ (2 * s) := by
  let A := ∑ j : Fin m, |x j| ^ (2 * s)
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => pow_nonneg (abs_nonneg _) _
  have hsR : 0 < (s : ℝ) := Nat.cast_pos.mpr hs
  have hbound (j : Fin m) : (x j) ^ 2 ≤ A ^ (s : ℝ)⁻¹ := by
    apply (Real.le_rpow_inv_iff_of_pos (sq_nonneg _) hA hsR).2
    rw [Real.rpow_natCast, ← sq_abs (x j), ← pow_mul]
    exact Finset.single_le_sum (fun i _ => pow_nonneg (abs_nonneg (x i)) _) (Finset.mem_univ j)
  calc
    ‖x‖ ^ (2 * s) = (∑ j : Fin m, (x j) ^ 2) ^ s := by rw [pow_mul, EuclideanSpace.real_norm_sq_eq]
    _ ≤ ((m : ℝ) * A ^ (s : ℝ)⁻¹) ^ s := by
      apply pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) _ _
      simpa using (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hbound j)
    _ = (m : ℝ) ^ s * A := by
      rw [mul_pow, ← Real.rpow_natCast (A ^ (s : ℝ)⁻¹), ← Real.rpow_mul hA,
        inv_mul_cancel₀ hsR.ne', Real.rpow_one]

end Hansen_METRICS.Ch10
