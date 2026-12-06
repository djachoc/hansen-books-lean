import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

noncomputable section

open Filter
open scoped Topology

namespace Hansen_METRICS.Ch29

/-- ECON Result (29.17 Wager and Athey asymptotic normality of honest random forests).
The stated subsample exponent leaves strictly positive slack between the diameter-based
bias rate and the first-projection standard deviation. -/
theorem forest_exists_bias_variance_exponents {d : ℕ} (hd : 0 < d)
    {α π β : ℝ} (hα : 0 < α) (hαmax : α ≤ 1 / 5) (hπ : 0 < π) (hβ₁ : β < 1)
    (hβ : 1 - (1 + ((d : ℝ) / π) * Real.log (α⁻¹) / Real.log ((1 - α)⁻¹))⁻¹ < β) :
    ∃ a ε : ℝ, 0 < a ∧ 0 < ε ∧
      a < (π / (d : ℝ)) * Real.log ((1 - α)⁻¹) / (2 * Real.log (α⁻¹)) ∧
      1 - β + ε < 2 * β * a ∧ β + ε < 1 := by
  have hα₁ : α < 1 := by linarith
  have hαinv : 1 < α⁻¹ := by simpa only [one_div] using (one_lt_div hα).2 hα₁
  have hαlog : 0 < Real.log (α⁻¹) := Real.log_pos hαinv
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  have h1αinv : 1 < (1 - α)⁻¹ := by
    simpa only [one_div] using (one_lt_div h1α).2 (by linarith : 1 - α < 1)
  have h1αlog : 0 < Real.log ((1 - α)⁻¹) := Real.log_pos h1αinv
  have hdR : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  let c := (d : ℝ) / π * Real.log (α⁻¹) / Real.log ((1 - α)⁻¹)
  have hc : 0 < c := by unfold c; positivity
  have hsum : 0 < 1 + c := by positivity
  have hp : 0 < β := by
    apply lt_trans _ hβ
    change 0 < 1 - (1 + c)⁻¹
    exact sub_pos.mpr (by simpa only [one_div] using (div_lt_one hsum).2 (by linarith : 1 < 1 + c))
  have hratio : (1 - β) * c < β := by
    have hb : 1 - β < 1 / (1 + c) := by
      change 1 - (1 + c)⁻¹ < β at hβ
      rw [one_div]
      linarith
    have hh := (lt_div_iff₀ hsum).mp hb
    nlinarith [hh]
  have hcap : (π / (d : ℝ)) * Real.log ((1 - α)⁻¹) / (2 * Real.log (α⁻¹)) =
      1 / (2 * c) := by
    dsimp [c]
    field_simp
  have hden : 0 < 2 * β := by positivity
  have hlo : 0 < (1 - β) / (2 * β) := div_pos (by linarith) hden
  have hsep : (1 - β) / (2 * β) < 1 / (2 * c) := by
    apply (div_lt_div_iff₀ hden (by positivity : 0 < 2*c)).2
    nlinarith [hratio]
  obtain ⟨a, ha₀, ha₁⟩ := exists_between hsep
  have hb : 1 - β < 2 * β * a := by
    rw [mul_comm (2 * β)]
    exact (div_lt_iff₀ hden).1 ha₀
  let ε := min (2 * β * a - (1 - β)) (1 - β) / 2
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεL : ε < 2 * β * a - (1 - β) := by
    dsimp [ε]
    have h := min_le_left (2 * β * a - (1 - β)) (1 - β)
    linarith
  have hεR : ε < 1 - β := by
    dsimp [ε]
    have h := min_le_right (2 * β * a - (1 - β)) (1 - β)
    linarith
  exact ⟨a, ε, hlo.trans ha₀, hε, hcap.symm ▸ ha₁, by linarith, by linarith⟩

/-- ECON Result (29.17 Wager and Athey asymptotic normality of honest random forests).
A lower bound on subsample growth transfers a bias bound at the tree sample size
to the smaller scale required for the forest limit. -/
theorem forest_bias_power_tendsto {s : ℕ → ℕ} {a b β c : ℝ}
    (ha : 0 ≤ a) (hc : 0 < c) (hRate : b < a * β)
    (hLo : ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ β ≤ s n) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ b * (s n : ℝ) ^ (-a)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => c ^ (-a) * (n : ℝ) ^ (b - β * a)) atTop (𝓝 0) := by
    have hExp : b - β * a < 0 := by linarith only [hRate, mul_comm β a]
    have h := (tendsto_rpow_neg_atTop (neg_pos.mpr hExp)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [mul_zero, neg_neg, Function.comp_apply] using h.const_mul (c ^ (-a))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [hLo, eventually_gt_atTop (0 : ℕ)] with n hn hn₀
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn₀
  have hc' : 0 < c * (n : ℝ)^β := mul_pos hc (Real.rpow_pos_of_pos hp _)
  calc
    (n : ℝ) ^ b * (s n : ℝ) ^ (-a) ≤ (n : ℝ)^b * (c * (n : ℝ)^β)^(-a) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hc' hn (neg_nonpos.mpr ha)) (by positivity)
    _ = c ^ (-a) * (n : ℝ) ^ (b - β * a) := by
      rw [Real.mul_rpow hc.le (Real.rpow_nonneg hp.le _), ← Real.rpow_mul hp.le,
        mul_left_comm, ← Real.rpow_add hp]
      congr 2
      ring

/-- ECON Result (29.17 Wager and Athey asymptotic normality of honest random forests).
The upper polynomial bound with a sublinear exponent makes the sampling fraction vanish. -/
theorem forest_subsampling_fraction_tendsto {s : ℕ → ℕ} {β C : ℝ}
    (hβ : β < 1) (hHi : ∀ᶠ n in atTop, (s n : ℝ) ≤ C * (n : ℝ)^β) :
    Tendsto (fun n : ℕ => (s n : ℝ) / n) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => C * (n : ℝ) ^ (β - 1)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (sub_pos.mpr hβ)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [mul_zero, neg_sub, Function.comp_apply] using h.const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [hHi, eventually_gt_atTop (0 : ℕ)] with n hn hn₀
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn₀
  rw [Real.rpow_sub hp, Real.rpow_one, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hn hp.le

end Hansen_METRICS.Ch29
