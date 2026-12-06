import Hansen_PSE.Ch09.Edgeworth.ThresholdExpansion
import Hansen_PSE.Ch09.Edgeworth.WeightedBoundaryTaylor
import Hansen_PSE.Ch09.Edgeworth.LogWindow

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace Hansen_PSE.Ch09.SmoothEdgeworth

private theorem edgeworth_window_abs_le_sq {M : ℝ} (hM : 1 ≤ M) : M ≤ M^2 := by
  nlinarith [mul_nonneg (show 0 ≤ M by linarith) (show 0 ≤ M-1 by linarith)]

/-- PSE Theorem 9.11. Uniform bounds for the position and residual of the explicit
second-order curved cutoff. All local coefficients and moduli can be
bounded by the same polynomial envelope M on the log window. -/
theorem edgeworth_curved_cutoff_uniform_numeric_bound
    {A B G : ℝ → ℝ} {h x D M : ℝ} (hh : 0 ≤ h) (hh₁ : h ≤ 1) (hM : 1 ≤ M)
    (hA : |A x| ≤ M) (hD : |D| ≤ M) (hB : |B x| ≤ M)
    (hQuad : ∀ z, |z-x| ≤ 3*h*M^2 → |A z-A x-D*(z-x)| ≤ M*(z-x)^2)
    (hCubic : ∀ z, |z-x| ≤ 3*h*M^2 → |B z-B x| ≤ M*|z-x|)
    (hTaylor : ∀ z, |z-x| ≤ 3*h*M^2 → |G z-(z+h*A z+h^2*B z)| ≤ h^3*M) :
    let c := D*A x-B x
    let z := x-h*A x+h^2*c
    |z-x| ≤ 3*h*M^2 ∧ |G z-x| ≤ 15*h^3*M^5 := by
  intro c z
  have hM₀ : 0 ≤ M := by linarith
  have hM₂ := edgeworth_window_abs_le_sq hM
  have hc : |c| ≤ 2*M^2 := by
    dsimp [c]
    calc
      _ ≤ |D*A x|+|B x| := abs_sub _ _
      _ = |D| *|A x|+|B x| := by rw [abs_mul]
      _ ≤ M*M+M := add_le_add (mul_le_mul hD hA (abs_nonneg _) hM₀) hB
      _ ≤ _ := by nlinarith
  let T := |A x|+h*|c|
  have hT₀ : 0 ≤ T := by dsimp [T]; positivity
  have hT : T ≤ 3*M^2 := by
    have h := mul_le_of_le_one_left (abs_nonneg c) hh₁
    dsimp [T]
    linarith [h, hc,hA,hM₂]
  have hz : |z-x| ≤ 3*h*M^2 := by
    rw [show z-x = -(h*A x)+h^2*c by dsimp [z]; ring]
    calc
      _ ≤ |-(h*A x)|+|h^2*c| := abs_add_le _ _
      _ = h*T := by simp only [abs_neg,abs_mul,abs_pow,abs_of_nonneg hh,T]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hT hh).trans_eq (by ring)
  refine ⟨hz,?_⟩
  have hRes := edgeworth_curved_threshold_cubic_residual hM₀ hM₀ c rfl z rfl
    (hQuad z hz) (hCubic z hz)
  rw [abs_of_nonneg hh] at hRes
  change |z+h*A z+h^2*B z-x| ≤ h^3*(|D*c|+M*T^2+M*T) at hRes
  have hDC : |D*c| ≤ 2*M^3 := by
    rw [abs_mul]
    exact (mul_le_mul hD hc (abs_nonneg _) hM₀).trans_eq (by ring)
  have hM₃ : M^3 ≤ M^5 := by exact pow_le_pow_right₀ hM (by decide)
  have h₁ : |D*c|+M*T^2+M*T ≤ 14*M^5 := by
    calc
      _ ≤ 2*M^3+M*(3*M^2)^2+M*(3*M^2) := add_le_add
        (add_le_add hDC (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT₀ hT 2) hM₀))
        (mul_le_mul_of_nonneg_left hT hM₀)
      _ ≤ _ := by nlinarith
  have hM₅ : M ≤ M^5 := by simpa only [pow_one] using pow_le_pow_right₀ hM (show 1 ≤ 5 by decide)
  calc
    _ = |(G z-(z+h*A z+h^2*B z))+(z+h*A z+h^2*B z-x)| := by congr 1; ring
    _ ≤ |G z-(z+h*A z+h^2*B z)|+|z+h*A z+h^2*B z-x| := abs_add_le _ _
    _ ≤ h^3*M + h^3*(14*M^5) := add_le_add (hTaylor z hz)
      (hRes.trans (mul_le_mul_of_nonneg_left h₁ (by positivity)))
    _ ≤ _ := by
      have hh' := mul_le_mul_of_nonneg_left hM₅ (pow_nonneg hh 3)
      linarith

/-- PSE Theorem 9.11. Any fixed polynomial in the logarithmic radius multiplied by the
cubic sample factor is o(n⁻¹). -/
theorem edgeworth_cubic_log_window_remainder
    {a : ℝ} (ha : 0 ≤ a) (p : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ)*((Real.sqrt (n : ℝ))⁻¹)^3 *
      (1+Real.sqrt (a*Real.log ((n : ℝ)+1)))^p) atTop (𝓝 0) := by
  refine (edgeworth_logarithmic_window_rate ha (show 0 < (1/2 : ℝ) by norm_num) p).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hs : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.2 hnR).ne'
  have hScale : (n : ℝ)*((Real.sqrt (n : ℝ))⁻¹)^3 = (Real.sqrt (n : ℝ))⁻¹ := by
    conv_lhs =>
      enter [1]
      rw [← Real.sq_sqrt hnR.le]
    rw [inv_pow]
    field_simp [hs]
  rw [← Real.sqrt_eq_rpow,hScale,div_eq_mul_inv,mul_comm]

end Hansen_PSE.Ch09.SmoothEdgeworth
