import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section

open Set MeasureTheory
open scoped Interval

namespace Hansen_PSE.Ch09.SmoothEdgeworth

/-- PSE Theorem 9.11. A uniform second-order bound for a weighted sublevel integral after a
scalar boundary displacement. Applied conditionally to the orthogonal
Gaussian coordinates, the weight includes the two Edgeworth polynomial
corrections. -/
theorem edgeworth_sublevel_boundary_shift_taylor
    {f : ℝ → ℝ} (hI : Integrable f) {x d D K : ℝ} (hK : 0 ≤ K)
    (hLocal : ∀ t : ℝ, |t-x| ≤ |d| → |f t-f x-D*(t-x)| ≤ K*(t-x)^2) :
    |(∫ t in Iic (x+d), f t) - (∫ t in Iic x, f t) -
      f x*d-D*d^2/2| ≤ K*|d|^3 := by
  have hiF : IntervalIntegrable f volume x (x+d) := hI.intervalIntegrable
  have hCt : IntervalIntegrable (fun _ : ℝ => f x) volume x (x+d) :=
    intervalIntegrable_const
  have hLin : IntervalIntegrable (fun t : ℝ => D*(t-x)) volume x (x+d) :=
    (continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable _ _
  have hShift (t : ℝ) (ht : t ∈ Ι x (x+d)) : |t-x| ≤ |d| := by
    have ht' : t ∈ [[x,x+d]] := uIoc_subset_uIcc ht
    by_cases hd : 0 ≤ d
    · rw [uIcc_of_le (by linarith : x ≤ x+d)] at ht'
      rw [abs_of_nonneg hd, abs_of_nonneg (sub_nonneg.2 ht'.1)]
      linarith [ht'.2]
    · have hd' : d ≤ 0 := le_of_not_ge hd
      rw [uIcc_of_ge (by linarith : x+d ≤ x)] at ht'
      rw [abs_of_nonpos hd', abs_of_nonpos (sub_nonpos.2 ht'.2)]
      linarith [ht'.1]
  have hErr (t : ℝ) (ht : t ∈ Ι x (x+d)) :
      ‖f t-f x-D*(t-x)‖ ≤ K*|d|^2 := by
    rw [Real.norm_eq_abs]
    have h := pow_le_pow_left₀ (abs_nonneg _) (hShift t ht) 2
    rw [sq_abs] at h
    exact (hLocal t (hShift t ht)).trans (mul_le_mul_of_nonneg_left h hK)
  have hBound := intervalIntegral.norm_integral_le_of_norm_le_const hErr
  have hI₀ : IntervalIntegrable (fun t : ℝ => t) volume x (x+d) :=
    continuous_id.intervalIntegrable _ _
  have hI₁ : IntervalIntegrable (fun _ : ℝ => x) volume x (x+d) :=
    intervalIntegrable_const
  have hLinear : (∫ t in x..x+d, D*(t-x)) = D*d^2/2 := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hI₀ hI₁,
      integral_id, intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  rw [intervalIntegral.integral_sub (hiF.sub hCt) hLin, intervalIntegral.integral_sub hiF hCt,
    intervalIntegral.integral_const, hLinear] at hBound
  simp only [smul_eq_mul, Real.norm_eq_abs] at hBound
  have hSet := intervalIntegral.integral_Iic_sub_Iic (a := x) (b := x+d)
    hI.integrableOn hI.integrableOn
  have h₀ : (x+d-x) = d := by ring
  rw [h₀] at hBound
  rw [hSet]
  convert hBound using 1 <;> ring

end Hansen_PSE.Ch09.SmoothEdgeworth
