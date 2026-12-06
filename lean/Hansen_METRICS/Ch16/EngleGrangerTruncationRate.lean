import Hansen_METRICS.Ch16.ADFProbabilityTools
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section

open Filter Real
open scoped Topology

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.20. For every marginal moment order `r > 2`,
the growing-lag rate permits a cutoff that makes both the truncated
covariance error and the squared absolute tail-mean bound vanish. -/
theorem engleGranger_truncation_rates (q : ℕ → ℕ) {r : ℝ} (hr : 2 < r)
    (hRate : Tendsto (fun n : ℕ => (q n : ℝ)^3/n) atTop (𝓝 0)) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1/6 ∧
      Tendsto (fun n : ℕ => (n : ℝ)^κ) atTop atTop ∧
      Tendsto (fun n : ℕ => (q n : ℝ)*(n : ℝ)^κ/Real.sqrt n) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => (q n : ℝ)*((n : ℝ)^κ)^(2-2*r)) atTop (𝓝 0) := by
  let c : ℝ := 1/(6*(r-1))
  let κ := (c+1/6)/2
  have hR : 0 < r-1 := by linarith
  have hc₀ : 0 < c := div_pos zero_lt_one (mul_pos (by norm_num) hR)
  have hc : c < 1/6 := by
    dsimp [c]
    rw [div_lt_div_iff₀ (by positivity : 0 < 6*(r-1)) (by norm_num : (0:ℝ) < 6)]
    nlinarith
  have hκ₀ : 0 < κ := by dsimp only [κ]; linarith
  have hκ₁ : κ < 1/6 := by dsimp only [κ]; linarith
  have hcκ : c < κ := by dsimp only [κ]; linarith
  have hPower : 1/3 + κ*(2-2*r) < 0 := by
    have h : 1 < κ*(6*(r-1)) := (div_lt_iff₀ (by positivity : 0 < 6*(r-1))).1 hcκ
    nlinarith
  have hNat : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hQ : ∀ᶠ (n : ℕ) in atTop, 0 < (n:ℝ) ∧ (q n:ℝ) ≤ (n:ℝ)^(1/3:ℝ) := by
    have hE := hRate.eventually (Iio_mem_nhds zero_lt_one)
    filter_upwards [eventually_gt_atTop (0:ℕ),hE] with n hn he
    have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
    have hv : (q n:ℝ)^3 ≤ (n:ℝ) := by simpa only [one_mul] using ((div_lt_iff₀ hn').1 he).le
    refine ⟨hn', ?_⟩
    have hh := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg (q n)) 3) hv
      (by norm_num : (0:ℝ) ≤ 1/3)
    convert hh using 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg (q n))]
    norm_num
  refine ⟨κ,hκ₀,hκ₁,(tendsto_rpow_atTop hκ₀).comp hNat,?_,?_⟩
  · have hlim : Tendsto (fun n : ℕ => (n:ℝ)^(κ-1/6)) atTop (𝓝 0) :=
      by
        have h := (tendsto_rpow_neg_atTop (by linarith : 0 < 1/6-κ)).comp hNat
        have hExp : -(1/6-κ) = κ-1/6 := by ring
        change Tendsto ((fun x : ℝ => x^(κ-1/6)) ∘ fun n : ℕ => (n:ℝ)) atTop (𝓝 0)
        simpa only [hExp] using h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun n => by positivity) ?_
    filter_upwards [hQ] with n ⟨hn,hq⟩
    calc
      _ ≤ (n:ℝ)^(1/3:ℝ)*(n:ℝ)^κ/Real.sqrt n := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hq (by positivity)) (Real.sqrt_nonneg _)
      _ = _ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn, ← Real.rpow_sub hn]
        ring_nf
  · have hlim : Tendsto (fun n : ℕ => (n:ℝ)^(1/3 + κ*(2-2*r))) atTop (𝓝 0) :=
      by
        have h := (tendsto_rpow_neg_atTop (neg_pos.mpr hPower)).comp hNat
        change Tendsto ((fun x : ℝ => x^(1/3+κ*(2-2*r))) ∘ fun n : ℕ => (n:ℝ)) atTop (𝓝 0)
        simpa only [neg_neg] using h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun n => by positivity) ?_
    filter_upwards [hQ] with n ⟨hn,hq⟩
    calc
      _ ≤ (n:ℝ)^(1/3:ℝ)*((n:ℝ)^κ)^(2-2*r) :=
        mul_le_mul_of_nonneg_right hq (by positivity)
      _ = _ := by rw [← Real.rpow_mul hn.le, ← Real.rpow_add hn]

end Hansen_METRICS.Ch16
