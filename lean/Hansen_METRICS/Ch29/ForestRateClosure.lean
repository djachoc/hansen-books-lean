import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter
open scoped Topology

namespace Hansen_METRICS.Ch29

theorem forest_tendsto_ratio_of_rpow_bounds (f g : ℕ → ℝ)
    {C c a b : ℝ} (_hC : 0 ≤ C) (hc : 0 < c) (hab : a < b)
    (hNum : ∀ᶠ n : ℕ in atTop, |f n| ≤ C * (n : ℝ)^a)
    (hDen : ∀ᶠ n : ℕ in atTop, c * (n : ℝ)^b ≤ g n) :
    Tendsto (fun n => f n / g n) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hPow : Tendsto (fun n : ℕ => (n : ℝ)^(a-b)) atTop (𝓝 0) := by
    rw [show a - b = -(b-a) by ring]
    exact (tendsto_rpow_neg_atTop (sub_pos.2 hab)).comp tendsto_natCast_atTop_atTop
  have hUp : Tendsto (fun n : ℕ => (C/c)* (n : ℝ)^(a-b)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hPow.const_mul (C/c)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUp
  · exact Eventually.of_forall fun n => norm_nonneg (f n / g n)
  · filter_upwards [hNum, hDen, eventually_gt_atTop (0 : ℕ)] with n hf hg hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hLow : 0 < c * (n : ℝ)^b := mul_pos hc (Real.rpow_pos_of_pos hn' _)
    have hg' := hLow.trans_le hg
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hg']
    calc
      |f n| / g n ≤ (C * (n : ℝ)^a) / (c * (n : ℝ)^b) :=
        div_le_div_of_nonneg_left (abs_nonneg _) hLow hg |>.trans
          (div_le_div_of_nonneg_right hf hLow.le)
      _ = (C/c) * (n : ℝ)^(a-b) := by
        rw [Real.rpow_sub hn', div_mul_div_comm]

/-- Polynomial lower bounds on the one-coordinate variance and subsample size
imply all inverse-variance and truncation rates used by the subsample limit. -/
theorem forest_truncation_rpow_rates (s : ℕ → ℕ) (v : ℕ → ℝ)
    {β ε δ c κ : ℝ} (hδ : 0 < δ) (hc : 0 < c) (hκ : 0 < κ)
    (hε : 0 < ε) (hSlack : ε * (2 + δ) < δ * (1 - β))
    (hS : ∀ᶠ n : ℕ in atTop, c * (n : ℝ)^β ≤ s n)
    (hV : ∀ᶠ n : ℕ in atTop, κ * (n : ℝ)^(-β-ε) ≤ v n) :
    ∃ γ : ℝ, 0 < γ ∧
      Tendsto (fun n : ℕ => ((n : ℝ) * v n)⁻¹) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => (n : ℝ)^γ * (Real.sqrt (v n))⁻¹ / Real.sqrt n) atTop (𝓝 0) ∧
      Tendsto (fun n => ((s n : ℝ) * v n * ((n : ℝ)^γ)^δ)⁻¹) atTop (𝓝 0) := by
  have hBounds : ε / δ < (1 - β - ε) / 2 := by
    apply (div_lt_iff₀ hδ).2
    nlinarith only [hSlack]
  obtain ⟨γ, hγL, hγU⟩ := exists_between hBounds
  have hγ : 0 < γ := (div_pos hε hδ).trans hγL
  have hδγ : 0 < γ * δ - ε := by
    have h := (div_lt_iff₀ hδ).1 hγL
    linarith
  have hOne : 0 < 1 - β - ε := by linarith
  have hnPos : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop 0
  have hVpos : ∀ᶠ n : ℕ in atTop, 0 < v n := by
    filter_upwards [hnPos, hV] with n hn hv
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    exact (mul_pos hκ (Real.rpow_pos_of_pos hn' _)).trans_le hv
  have hNV : ∀ᶠ n : ℕ in atTop, κ * (n : ℝ)^(1-β-ε) ≤ (n : ℝ) * v n := by
    filter_upwards [hnPos, hV] with n hn hv
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    calc
      κ * (n : ℝ)^(1-β-ε) = (n : ℝ) * (κ * (n : ℝ)^(-β-ε)) := by
        rw [show 1 - β - ε = 1 + (-β-ε) by ring, Real.rpow_add hn', Real.rpow_one]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hv hn'.le
  refine ⟨γ, hγ, ?_, ?_, ?_⟩
  · simp only [← one_div]
    exact forest_tendsto_ratio_of_rpow_bounds (fun _ => 1) (fun n => (n : ℝ) * v n)
      (a := 0) zero_le_one hκ hOne
      (Eventually.of_forall fun n => by simp) hNV
  · have hDen : ∀ᶠ n : ℕ in atTop,
        Real.sqrt κ * (n : ℝ)^((1-β-ε)/2) ≤ Real.sqrt (v n) * Real.sqrt n := by
      filter_upwards [hnPos, hVpos, hNV] with n hn hv hnv
      have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
      have hPow : Real.sqrt ((n : ℝ)^(1-β-ε)) = (n : ℝ)^((1-β-ε)/2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn'.le]
        congr 1
        ring
      have h := Real.sqrt_le_sqrt hnv
      rwa [Real.sqrt_mul hκ.le, hPow, Real.sqrt_mul hn'.le,
        mul_comm (Real.sqrt (n : ℝ))] at h
    have h := forest_tendsto_ratio_of_rpow_bounds
      (fun n : ℕ => (n : ℝ)^γ) (fun n : ℕ => Real.sqrt (v n) * Real.sqrt n)
      (a := γ) (b := (1-β-ε)/2) zero_le_one (Real.sqrt_pos.2 hκ) hγU
      (Eventually.of_forall fun n => by simp [abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)])
      hDen
    simpa only [← div_eq_mul_inv, div_div] using h
  · have hDen : ∀ᶠ n : ℕ in atTop,
        (c * κ) * (n : ℝ)^(γ*δ-ε) ≤ (s n : ℝ) * v n * ((n : ℝ)^γ)^δ := by
      filter_upwards [hnPos, hS, hV, hVpos] with n hn hs hv hvpos
      have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
      calc
        _ = (c * κ) * (((n : ℝ)^β * (n : ℝ)^(-β-ε)) * (n : ℝ)^(γ*δ)) := by
          rw [← Real.rpow_add hn', ← Real.rpow_add hn']
          congr 2
          ring
        _ = (c * (n : ℝ)^β) * (κ * (n : ℝ)^(-β-ε)) * ((n : ℝ)^γ)^δ := by
          rw [← Real.rpow_mul hn'.le]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul hs hv (by positivity) (by positivity)) (by positivity)
    simp only [← one_div]
    exact forest_tendsto_ratio_of_rpow_bounds (fun _ => 1) (fun n => (s n : ℝ) * v n * ((n : ℝ)^γ)^δ)
      (a := 0) zero_le_one (mul_pos hc hκ) hδγ
      (Eventually.of_forall fun n => by simp) hDen

/-- A sufficiently small positive variance slack leaves room for the truncation
cutoff for every positive additional moment exponent. -/
theorem forest_exists_truncation_slack {β δ a : ℝ}
    (hβ : β < 1) (hδ : 0 < δ) (ha : 1 - β < 2 * β * a) :
    ∃ ε : ℝ, 0 < ε ∧ 1 - β + ε < 2 * β * a ∧
      ε * (2 + δ) < δ * (1 - β) := by
  let ε := min (2 * β * a - (1 - β)) (δ * (1 - β) / (2 + δ)) / 2
  have hε : 0 < ε := by
    dsimp [ε]
    exact div_pos (lt_min (by linarith) (by positivity)) (by norm_num)
  have ht₁ : ε < 2 * β * a - (1 - β) := by
    have h := min_le_left (2 * β * a - (1 - β)) (δ * (1 - β) / (2 + δ))
    dsimp [ε] at *
    linarith
  have ht₂ : ε < δ * (1 - β) / (2 + δ) := by
    have h := min_le_right (2 * β * a - (1 - β)) (δ * (1 - β) / (2 + δ))
    dsimp [ε] at *
    linarith
  exact ⟨ε, hε, by linarith, (lt_div_iff₀ (by positivity)).1 ht₂⟩

/-- A diameter-based bias bound is negligible against the first-order standard
deviation when the subsampling and variance exponents leave a strict gap. -/
theorem forest_normalized_bias_rpow_rate (s : ℕ → ℕ) (v B : ℕ → ℝ)
    {β ε a c κ K : ℝ} (ha : 0 < a) (hc : 0 < c) (hκ : 0 < κ) (hK : 0 ≤ K)
    (hGap : 1 - β + ε < 2 * β * a)
    (hS : ∀ᶠ n : ℕ in atTop, c * (n : ℝ)^β ≤ s n)
    (hV : ∀ᶠ n : ℕ in atTop, κ * (n : ℝ)^(-β-ε) ≤ v n)
    (hBias : ∀ᶠ n : ℕ in atTop, |B n| ≤ K * (s n : ℝ)^(-a)) :
    Tendsto (fun n => B n / Real.sqrt (((s n : ℝ)^2 / n) * v n)) atTop (𝓝 0) := by
  have hnPos : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop 0
  have hNum : ∀ᶠ n : ℕ in atTop, |B n| ≤ (K * c^(-a)) * (n : ℝ)^(-β*a) := by
    filter_upwards [hnPos, hS, hBias] with n hn hsn hBn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hLow : 0 < c * (n : ℝ)^β := mul_pos hc (Real.rpow_pos_of_pos hn' _)
    calc
      |B n| ≤ K * (s n : ℝ)^(-a) := hBn
      _ ≤ K * (c * (n : ℝ)^β)^(-a) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hLow hsn (by linarith)) hK
      _ = _ := by
        rw [Real.mul_rpow hc.le (Real.rpow_nonneg hn'.le _), ← Real.rpow_mul hn'.le]
        rw [show β * -a = -β * a by ring]
        ring
  have hDen : ∀ᶠ n : ℕ in atTop,
      (c * Real.sqrt κ) * (n : ℝ)^((β-1-ε)/2) ≤
        Real.sqrt (((s n : ℝ)^2 / n) * v n) := by
    filter_upwards [hnPos, hS, hV] with n hn hsn hv
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hs0 := mul_pos hc (Real.rpow_pos_of_pos hn' β)
    have hLow : 0 ≤ κ * (n : ℝ)^(-β-ε) := by positivity
    have hLow' :
        ((c * (n : ℝ)^β)^2 / n) * (κ * (n : ℝ)^(-β-ε)) ≤
          ((s n : ℝ)^2 / n) * v n :=
      mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ hs0.le hsn 2) hn'.le)
        hv hLow (by positivity)
    have hAlgebra :
        ((c * (n : ℝ)^β)^2 / n) * (κ * (n : ℝ)^(-β-ε)) =
          (c^2 * κ) * (n : ℝ)^(β-1-ε) := by
      calc
        _ = (c^2 * κ) * (((n : ℝ)^β)^2 / n * (n : ℝ)^(-β-ε)) := by ring
        _ = _ := by
          have hsq : ((n : ℝ)^β)^2 = (n : ℝ)^(2*β) := by
            rw [← Real.rpow_two, ← Real.rpow_mul hn'.le]
            congr 1
            ring
          rw [hsq, ← Real.rpow_sub_one hn'.ne', ← Real.rpow_add hn']
          congr 2
          ring
    have h := Real.sqrt_le_sqrt hLow'
    rw [hAlgebra, Real.sqrt_mul (by positivity : 0 ≤ c^2 * κ),
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc.le] at h
    have hPow : Real.sqrt ((n : ℝ)^(β-1-ε)) = (n : ℝ)^((β-1-ε)/2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn'.le]
      congr 1
      ring
    rwa [hPow] at h
  exact forest_tendsto_ratio_of_rpow_bounds B (fun n => Real.sqrt (((s n : ℝ)^2 / n) * v n))
    (a := -β*a) (b := (β-1-ε)/2) (by positivity) (by positivity)
    (by linarith only [hGap]) hNum hDen


/-- A subsample-size lower bound on projected variance implies a sample-size
lower bound using the polynomial upper bound on sizes. -/
theorem forest_score_lower_bound_rpow (s : ℕ → ℕ) (v : ℕ → ℝ)
    {β ε C κ : ℝ} (hβ : β ≤ 1) (hε : 0 < ε) (hC : 0 < C) (hκ : 0 < κ)
    (hSpos : ∀ᶠ n : ℕ in atTop, 0 < s n)
    (hSmax : ∀ᶠ n : ℕ in atTop, (s n : ℝ) ≤ C * (n : ℝ)^β)
    (hIncrementality : ∀ᶠ n : ℕ in atTop, κ * (s n : ℝ)^(-ε) ≤ (s n : ℝ) * v n) :
    ∃ κ' > (0 : ℝ), ∀ᶠ n : ℕ in atTop, κ' * (n : ℝ)^(-β-ε) ≤ v n := by
  refine ⟨κ * C^(-1-ε), mul_pos hκ (Real.rpow_pos_of_pos hC _), ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ), hSpos, hSmax, hIncrementality] with n hn hs hsmax hv
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hs' : 0 < (s n : ℝ) := by exact_mod_cast hs
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hPow := Real.rpow_le_rpow_of_nonpos hs' hsmax (by linarith : (-1 : ℝ) - ε ≤ 0)
  have hExp : -β-ε ≤ β * (-1-ε) := by nlinarith [mul_nonneg (sub_nonneg.2 hβ) hε.le]
  have hVar : κ * (s n : ℝ)^(-1-ε) ≤ v n := by
    rw [show (-1 : ℝ) - ε = -ε - 1 by ring, Real.rpow_sub_one hs'.ne', ← mul_div_assoc]
    exact (div_le_iff₀ hs').2 (by simpa only [mul_comm (v n)] using hv)
  calc
    (κ * C^(-1-ε)) * (n : ℝ)^(-β-ε) ≤
        (κ * C^(-1-ε)) * (n : ℝ)^(β*(-1-ε)) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn₁ hExp) (by positivity)
    _ = κ * (C * (n : ℝ)^β)^(-1-ε) := by
      rw [Real.mul_rpow hC.le (Real.rpow_nonneg hn'.le _), ← Real.rpow_mul hn'.le]
      ring
    _ ≤ κ * (s n : ℝ)^(-1-ε) := mul_le_mul_of_nonneg_left hPow hκ.le
    _ ≤ _ := hVar


end Hansen_METRICS.Ch29
