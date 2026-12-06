import Hansen_METRICS.Ch23.ThresholdDyadicCover
import Mathlib.Analysis.Real.Sqrt

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Hansen_METRICS.Ch23

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). The sum over dyadic shells of the drift and marked-score tail rates
decays at the inverse square root of the first effective shell size. -/
theorem threshold_dyadic_rate_budget {Ξ : Type*} [MeasurableSpace Ξ]
    (μ : Measure Ξ) {D E : Set Ξ} {B : ℕ → Set Ξ}
    (hCover : D ⊆ E ∪ ⋃ j, B j)
    {C K M : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) (hM : 1 ≤ M)
    (hTail : ∀ j, μ (B j) ≤ ENNReal.ofReal (C/(M*2^j) + K/Real.sqrt (M*2^j))) :
    μ D ≤ μ E + ENNReal.ofReal ((C+K)/Real.sqrt M) *
      (1-ENNReal.ofReal (Real.sqrt 2)⁻¹)⁻¹ := by
  let q := (Real.sqrt 2)⁻¹
  have hq : 0 ≤ q := by positivity
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hPow (j : ℕ) : Real.sqrt ((2 : ℝ)^j) = (Real.sqrt 2)^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]
  refine threshold_dyadic_probability_bound μ hCover ?_
  intro j
  refine (hTail j).trans ?_
  have hTwo : 1 ≤ (2 : ℝ)^j := one_le_pow₀ (by norm_num)
  have hMul : 1 ≤ M*(2 : ℝ)^j := by
    simpa only [one_mul] using mul_le_mul hM hTwo (by norm_num) hM₀
  have hSqrt : Real.sqrt (M*(2 : ℝ)^j) ≤ M*(2 : ℝ)^j := by
    refine Real.sqrt_le_iff.2 ⟨zero_le_one.trans hMul, ?_⟩
    nlinarith only [mul_le_mul_of_nonneg_right hMul (zero_le_one.trans hMul)]
  have hSqrt₀ : 0 < Real.sqrt (M*(2 : ℝ)^j) := Real.sqrt_pos.mpr (zero_lt_one.trans_le hMul)
  have hL : C/(M*2^j) ≤ C/Real.sqrt (M*2^j) :=
    div_le_div_of_nonneg_left hC hSqrt₀ hSqrt
  calc
    _ ≤ ENNReal.ofReal ((C+K)/Real.sqrt (M*2^j)) := by
      apply ENNReal.ofReal_le_ofReal
      rw [add_div]
      exact add_le_add_left hL _
    _ = ENNReal.ofReal (((C+K)/Real.sqrt M) * q^j) := by
      congr 1
      rw [Real.sqrt_mul hM₀, hPow, div_eq_mul_inv, mul_inv]
      simp only [q, inv_pow, div_eq_mul_inv, mul_assoc]
    _ = _ := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hq]

end Hansen_METRICS.Ch23
