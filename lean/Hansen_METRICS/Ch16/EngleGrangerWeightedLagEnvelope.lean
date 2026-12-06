import Hansen_METRICS.Ch16.ARMALongRunCovariance
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

noncomputable section

open MeasureTheory Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology RealInnerProductSpace

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.20. Second weighted summability of moving-average coefficients transfers
through the covariance fibers. -/
theorem engleGranger_weighted_lag_envelope {m : ℕ}
    (θ : ℕ → Matrix (Fin m) (Fin m) ℝ) (S : Matrix (Fin m) (Fin m) ℝ)
    (hθ : Summable fun j : ℕ => ((j : ℝ)+1)^2*‖θ j‖)
    (Γ : ℤ → Matrix (Fin m) (Fin m) ℝ)
    (hΓ : ∀ l, Γ l = ∑' p : {p : ℕ × ℕ // (p.1 : ℤ) - (p.2 : ℤ) = l},
      θ p.val.1 * S * (θ p.val.2)ᵀ) :
    Summable fun l : ℤ => (|(l : ℝ)|+1)^2*‖Γ l‖ := by
  let lag (p : ℕ × ℕ) : ℤ := (p.1 : ℤ)-(p.2 : ℤ)
  let c (j : ℕ) := ((j : ℝ)+1)^2*‖θ j‖
  let F (p : ℕ × ℕ) := θ p.1 * S * (θ p.2)ᵀ
  let w (l : ℤ) := (|(l : ℝ)|+1)^2
  have hc : Summable c := hθ
  have hC : Summable fun p : ℕ × ℕ => (‖S‖ * c p.1) * c p.2 := by
    apply (summable_prod_of_nonneg (fun p => by dsimp [c]; positivity)).2
    constructor
    · exact fun a => hθ.mul_left (‖S‖ * c a)
    · simpa only [tsum_mul_left, mul_assoc] using (hc.mul_left ‖S‖).mul_right (∑' j, c j)
  have hP (p : ℕ × ℕ) : w (lag p) * ‖F p‖ ≤ (‖S‖ * c p.1) * c p.2 := by
    have hN : ‖F p‖ ≤ ‖θ p.1‖ * ‖S‖ * ‖θ p.2‖ := by
      calc
        _ ≤ ‖θ p.1 * S‖ * ‖(θ p.2)ᵀ‖ := norm_mul_le _ _
        _ ≤ _ := by
          rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
          exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    have hpos₁ : 0 ≤ (p.1 : ℝ) := Nat.cast_nonneg _
    have hpos₂ : 0 ≤ (p.2 : ℝ) := Nat.cast_nonneg _
    have hT : |(lag p : ℝ)|+1 ≤ ((p.1 : ℝ)+1)*((p.2 : ℝ)+1) := by
      have h := abs_sub (p.1 : ℝ) (p.2 : ℝ)
      simp only [abs_of_nonneg hpos₁, abs_of_nonneg hpos₂] at h
      dsimp [lag]
      push_cast
      nlinarith [mul_nonneg hpos₁ hpos₂]
    have hW : w (lag p) ≤ ((p.1 : ℝ)+1)^2*((p.2 : ℝ)+1)^2 := by
      dsimp [w]
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hT 2
    calc
      _ ≤ (((p.1 : ℝ)+1)^2*((p.2 : ℝ)+1)^2) * (‖θ p.1‖ * ‖S‖ * ‖θ p.2‖) :=
        mul_le_mul hW hN (norm_nonneg _) (by positivity)
      _ = _ := by dsimp [c]; ring
  have hMajor : Summable fun p => w (lag p) * ‖F p‖ :=
    Summable.of_nonneg_of_le (fun p => by dsimp [w]; positivity) hP hC
  have hOne (p : ℕ × ℕ) : 1 ≤ w (lag p) := by
    dsimp [w]
    nlinarith only [abs_nonneg (lag p : ℝ), sq_nonneg (|(lag p : ℝ)|)]
  have hF : Summable fun p => ‖F p‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p =>
      le_mul_of_one_le_left (norm_nonneg _) (hOne p)) hMajor
  have hFiber := (hMajor.hasSum.tsum_fiberwise lag).summable
  refine Summable.of_nonneg_of_le (fun l => by positivity) (fun l => ?_) hFiber
  rw [hΓ l]
  let sub := {p : ℕ × ℕ // lag p = l}
  have hf : Summable fun p : sub => ‖F p.val‖ := hF.subtype _
  have hnorm := norm_tsum_le_tsum_norm hf
  calc
    _ ≤ w l * ∑' p : sub, ‖F p.val‖ := mul_le_mul_of_nonneg_left hnorm (sq_nonneg _)
    _ = ∑' p : sub, w (lag p.val) * ‖F p.val‖ := by
      rw [← tsum_mul_left]
      exact tsum_congr fun p => by rw [p.property]

end Hansen_METRICS.Ch16
