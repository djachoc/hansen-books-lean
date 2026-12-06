import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section

open Set MeasureTheory

namespace Hansen_METRICS.Ch16

private theorem intervalIntegral_min_inside {a b t : ℝ} (hat : a ≤ t) (htb : t ≤ b) :
    (∫ s in a..b, min s t) = (t^2-a^2)/2 + t*(b-t) := by
  have h₁ : IntervalIntegrable (fun s : ℝ => min s t) volume a t :=
    (continuous_id.min continuous_const).intervalIntegrable _ _
  have h₂ : IntervalIntegrable (fun s : ℝ => min s t) volume t b :=
    (continuous_id.min continuous_const).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂]
  have hleft : (∫ s in a..t, min s t) = ∫ s in a..t, s :=
    intervalIntegral.integral_congr fun s hs => by
      rw [uIcc_of_le hat] at hs
      exact min_eq_left hs.2
  have hright : (∫ s in t..b, min s t) = ∫ _ in t..b, t :=
    intervalIntegral.integral_congr fun s hs => by
      rw [uIcc_of_le htb] at hs
      exact min_eq_right hs.1
  rw [hleft, hright, intervalIntegral.integral_const]
  have hid : (∫ s in a..t, s) = (t^2-a^2)/2 := by
    simpa only [pow_one, Nat.reduceAdd, Nat.cast_one, one_add_one_eq_two] using (integral_pow (a := a) (b := t) (n := 1))
  rw [hid]
  simp only [smul_eq_mul]
  ring

private theorem double_integral_min_same {a b : ℝ} (hab : a ≤ b) :
    (∫ t in a..b, ∫ s in a..b, min s t) = (b-a)^2 * (a+(b-a)/3) := by
  have h : (∫ t in a..b, ∫ s in a..b, min s t) =
      ∫ t in a..b, -(1/2 : ℝ)*t^2 + b*t - a^2/2 := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hab] at ht
    change (∫ s in a..b, min s t) = _
    rw [intervalIntegral_min_inside ht.1 ht.2]
    ring
  rw [h, intervalIntegral.integral_sub, intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const]
  · have hid : (∫ s in a..b, s) = (b^2-a^2)/2 := by
      simpa only [pow_one, Nat.reduceAdd, Nat.cast_one, one_add_one_eq_two] using
        (integral_pow (a := a) (b := b) (n := 1))
    rw [hid, integral_pow (n := 2)]
    simp only [smul_eq_mul, Nat.reduceAdd, Nat.cast_ofNat]
    ring
  all_goals
    apply Continuous.intervalIntegrable
    fun_prop

/-- ECON Result (16.6 sample mean and linear trend regression under a unit root).
The variances and covariance of the two Brownian half-interval means use
the exact min(s,t) kernel, and their difference has variance one third. -/
theorem brownian_half_mean_covariance_kernel :
    4 * (∫ t in (0 : ℝ)..(1/2), ∫ s in (0 : ℝ)..(1/2), min s t) = 1/6 ∧
    4 * (∫ t in (1/2 : ℝ)..1, ∫ s in (0 : ℝ)..(1/2), min s t) = 1/4 ∧
    4 * (∫ t in (1/2 : ℝ)..1, ∫ s in (1/2 : ℝ)..1, min s t) = 2/3 ∧
    4 * ((∫ t in (0 : ℝ)..(1/2), ∫ s in (0 : ℝ)..(1/2), min s t) +
      (∫ t in (1/2 : ℝ)..1, ∫ s in (1/2 : ℝ)..1, min s t) -
      2 * (∫ t in (1/2 : ℝ)..1, ∫ s in (0 : ℝ)..(1/2), min s t)) = 1/3 := by
  have hL := double_integral_min_same (a := 0) (b := 1/2) (by norm_num)
  have hR := double_integral_min_same (a := 1/2) (b := 1) (by norm_num)
  have hC : (∫ t in (1/2 : ℝ)..1, ∫ s in (0 : ℝ)..(1/2), min s t) = 1/16 := by
    calc
      _ = ∫ _ in (1/2 : ℝ)..1, ∫ s in (0 : ℝ)..(1/2), s := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le (show (1/2 : ℝ) ≤ 1 by norm_num)] at ht
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le (show (0 : ℝ) ≤ 1/2 by norm_num)] at hs
        exact min_eq_left (hs.2.trans ht.1)
      _ = _ := by
        rw [intervalIntegral.integral_const]
        have h : (∫ s in (0 : ℝ)..(1/2), s) = ((1/2 : ℝ)^2-0^2)/2 := by
          simpa only [pow_one, Nat.reduceAdd, Nat.cast_one, one_add_one_eq_two] using
            (integral_pow (a := (0 : ℝ)) (b := 1/2) (n := 1))
        rw [h]
        norm_num [smul_eq_mul]
  rw [hL, hR, hC]
  norm_num

end Hansen_METRICS.Ch16
