import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter Asymptotics
open scoped Topology

namespace Hansen_PSE.Ch09.SmoothEdgeworth

/-- PSE Theorem 9.11. Every fixed power of the logarithmic window is
smaller than every positive sample-size power. This controls the
quartic Taylor and logarithm remainder windows simultaneously. -/
theorem edgeworth_logarithmic_window_rate
    {a r : ℝ} (ha : 0 ≤ a) (hr : 0 < r) (p : ℕ) :
    Tendsto (fun n : ℕ => (1+Real.sqrt (a*Real.log ((n : ℝ)+1)))^p / (n : ℝ)^r)
      atTop (𝓝 0) := by
  let K := (1+Real.sqrt (a*(1+Real.log 2)))^p
  have h0 := (isLittleO_log_rpow_rpow_atTop ((p : ℝ)/2) hr).tendsto_div_nhds_zero
  have hconst : Tendsto (fun x : ℝ => K * (Real.log x ^ ((p : ℝ)/2) / x^r))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using h0.const_mul K
  have hr' : Tendsto (fun x : ℝ => (1+Real.sqrt (a*Real.log (x+1)))^p / x^r)
      atTop (𝓝 0) := by
    refine squeeze_zero' ((eventually_ge_atTop (1 : ℝ)).mono fun x hx => by positivity) ?_ hconst
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ),
      eventually_ge_atTop (1 : ℝ)] with x hxlog hx
    have hx' : 0 < x := zero_lt_one.trans_le hx
    have hlog₂ : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hlog : Real.log (x+1) ≤ (1+Real.log 2)*Real.log x := by
      calc
        _ ≤ Real.log (2*x) := Real.log_le_log (by positivity) (by linarith)
        _ = Real.log 2 + Real.log x := Real.log_mul (by norm_num) hx'.ne'
        _ ≤ _ := by nlinarith
    have hh : 0 ≤ Real.log x := zero_le_one.trans hxlog
    have h₁ : 1 ≤ Real.sqrt (Real.log x) := by
      calc
        (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ _ := Real.sqrt_le_sqrt hxlog
    have hsqrt : Real.sqrt (a*Real.log (x+1)) ≤
        Real.sqrt (a*(1+Real.log 2)) * Real.sqrt (Real.log x) := by
      rw [← Real.sqrt_mul (by positivity), mul_assoc]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlog ha)
    have hbase : 1+Real.sqrt (a*Real.log (x+1)) ≤
        (1+Real.sqrt (a*(1+Real.log 2))) * Real.sqrt (Real.log x) := by
      rw [add_mul, one_mul]
      exact add_le_add h₁ hsqrt
    have hp := pow_le_pow_left₀ (by positivity) hbase p
    have hsqrtP : (Real.sqrt (Real.log x))^p = Real.log x ^ ((p : ℝ)/2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hh]
      congr 1
      ring
    rw [mul_pow, hsqrtP] at hp
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hp (by positivity)
  change Tendsto ((fun x : ℝ => (1+Real.sqrt (a*Real.log (x+1)))^p / x^r) ∘
    ((↑) : ℕ → ℝ)) atTop (𝓝 0)
  exact hr'.comp tendsto_natCast_atTop_atTop

end Hansen_PSE.Ch09.SmoothEdgeworth
