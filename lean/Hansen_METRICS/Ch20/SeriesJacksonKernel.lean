import Hansen_METRICS.Ch20.SeriesPolynomialPrimitives
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section

open Set Filter MeasureTheory
open scoped Topology Interval

namespace Hansen_METRICS.Ch20

/-- ECON Theorem 20.1. The cosine sum used to build a nonnegative Jackson
approximation kernel. -/
def seriesJacksonCosSum (q : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range q, Real.cos ((k : ℝ) * t)

/-- ECON Theorem 20.1. Take the fourth power of the cosine sum to give a
nonnegative trigonometric kernel with a finite first-moment bound. -/
def seriesJacksonKernel (q : ℕ) (t : ℝ) : ℝ := seriesJacksonCosSum q t ^ 4

/-- ECON Theorem 20.1. The kernel is continuous, even, and nonnegative. -/
theorem seriesJacksonKernel_properties (q : ℕ) :
    Continuous (seriesJacksonKernel q) ∧ Function.Even (seriesJacksonKernel q) ∧
      ∀ t, 0 ≤ seriesJacksonKernel q t := by
  refine ⟨?_, ?_, fun t => by unfold seriesJacksonKernel; positivity⟩
  · have h : Continuous (seriesJacksonCosSum q) := by
      unfold seriesJacksonCosSum
      exact continuous_finsetSum _ (fun k _ => Real.continuous_cos.comp (continuous_const.mul continuous_id))
    exact h.pow 4
  · intro t
    simp only [seriesJacksonKernel, seriesJacksonCosSum, mul_neg, Real.cos_neg]

private theorem jacksonCosSum_abs_le (q : ℕ) (t : ℝ) : |seriesJacksonCosSum q t| ≤ q := by
  calc
    _ ≤ ∑ k ∈ Finset.range q, |Real.cos ((k : ℝ) * t)| := by
      simpa only [seriesJacksonCosSum, Real.norm_eq_abs] using
        norm_sum_le (Finset.range q) (fun k => Real.cos ((k : ℝ) * t))
    _ ≤ ∑ _ ∈ Finset.range q, (1 : ℝ) := Finset.sum_le_sum fun k _ => Real.abs_cos_le_one _
    _ = q := by simp

private theorem jacksonCosSum_abs_le_tail (q : ℕ) {t : ℝ} (ht : 0 < t) (hp : t ≤ Real.pi) :
    |seriesJacksonCosSum q t| ≤ Real.pi / t := by
  let F (k : ℕ) := Real.sin ((k : ℝ) * t - t/2)
  have hTelescope : (2 * Real.sin (t/2)) * seriesJacksonCosSum q t = F q - F 0 := by
    rw [seriesJacksonCosSum, Finset.mul_sum, ← Finset.sum_range_sub F q]
    apply Finset.sum_congr rfl
    intro k _
    change _ = Real.sin (((k+1 : ℕ) : ℝ) * t - t/2) - Real.sin ((k : ℝ) * t - t/2)
    rw [show ((k+1 : ℕ) : ℝ) * t - t/2 = (k : ℝ) * t + t/2 by push_cast; ring,
      Real.sin_add, Real.sin_sub]
    ring
  have hSin : t / Real.pi ≤ Real.sin (t/2) := by
    convert Real.mul_le_sin (by positivity : 0 ≤ t/2) (by linarith : t/2 ≤ Real.pi/2) using 1
    ring
  have hSin0 : 0 ≤ Real.sin (t/2) := (div_nonneg ht.le Real.pi_pos.le).trans hSin
  have h : 2 * (t/Real.pi) * |seriesJacksonCosSum q t| ≤ 2 := calc
    _ ≤ (2 * Real.sin (t/2)) * |seriesJacksonCosSum q t| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSin (by norm_num)) (abs_nonneg _)
    _ = |(2 * Real.sin (t/2)) * seriesJacksonCosSum q t| := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) hSin0)]
    _ = |F q - F 0| := by rw [hTelescope]
    _ ≤ 2 := (abs_sub _ _).trans (by
      dsimp only [F]
      linarith [Real.abs_sin_le_one ((q : ℝ) * t - t/2), Real.abs_sin_le_one ((0 : ℝ) * t - t/2)])
  apply (le_div_iff₀ ht).mpr
  have h' : (2 * t * |seriesJacksonCosSum q t|) / Real.pi ≤ 2 := by
    convert h using 1
    ring
  have h'' := (div_le_iff₀ Real.pi_pos).mp h'
  nlinarith

private theorem jacksonCosSum_near (q : ℕ) (hq : 0 < q) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) (2 * (q : ℝ))⁻¹) : (q : ℝ)/2 ≤ seriesJacksonCosSum q t := by
  have hqR : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  calc
    _ = ∑ _ ∈ Finset.range q, (1/2 : ℝ) := by simp [nsmul_eq_mul, div_eq_mul_inv]
    _ ≤ seriesJacksonCosSum q t := by
      apply Finset.sum_le_sum
      intro k hk
      have hkR : (k : ℝ) ≤ q := Nat.cast_le.mpr (Finset.mem_range.mp hk).le
      have hSmall : |(k : ℝ) * t| ≤ 1/2 := by
        rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) ht.1)]
        calc
          _ ≤ (q : ℝ) * t := mul_le_mul_of_nonneg_right hkR ht.1
          _ ≤ (q : ℝ) * (2 * (q : ℝ))⁻¹ := mul_le_mul_of_nonneg_left ht.2 hqR.le
          _ = 1/2 := by field_simp [hqR.ne']
      have hc := Real.abs_cos_sub_cos_le ((k : ℝ) * t) 0
      rw [Real.cos_zero, sub_zero] at hc
      linarith [(abs_le.mp (hc.trans hSmall)).1]

/-- ECON Theorem 20.1. The kernel mass grows at least cubically, from the
central interval on which every cosine term is at least one half. -/
theorem seriesJacksonKernel_mass_lower {q : ℕ} (hq : 0 < q) :
    (q : ℝ)^3 / 32 ≤ ∫ t in -Real.pi..Real.pi, seriesJacksonKernel q t := by
  have hqR : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  let δ := (2 * (q : ℝ))⁻¹
  have hδ : 0 ≤ δ := inv_nonneg.mpr (by positivity)
  have hδπ : δ ≤ Real.pi := by
    have hδ1 : δ ≤ 1 := (inv_le_one₀ (mul_pos two_pos hqR)).mpr (by linarith)
    exact hδ1.trans (by linarith [Real.pi_gt_three])
  obtain ⟨hCont, _, hPos⟩ := seriesJacksonKernel_properties q
  calc
    _ = ∫ _ in (0 : ℝ)..δ, ((q : ℝ)/2)^4 := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      dsimp only [δ]
      field_simp [hqR.ne']
      norm_num
    _ ≤ ∫ t in (0 : ℝ)..δ, seriesJacksonKernel q t := by
      apply intervalIntegral.integral_mono_on hδ intervalIntegrable_const (hCont.intervalIntegrable _ _)
      intro t ht
      exact pow_le_pow_left₀ (by positivity : 0 ≤ (q : ℝ)/2) (jacksonCosSum_near q hq ht) _
    _ ≤ _ := intervalIntegral.integral_mono_interval (neg_nonpos.mpr Real.pi_pos.le) hδ hδπ
      (ae_of_all _ hPos) (hCont.intervalIntegrable _ _)

private theorem jacksonKernel_abs_pow (q : ℕ) (t : ℝ) :
    seriesJacksonKernel q t = |seriesJacksonCosSum q t| ^ 4 := by
  change seriesJacksonCosSum q t ^ 4 = |seriesJacksonCosSum q t| ^ 4
  rw [← abs_pow, abs_of_nonneg (by positivity)]

/-- ECON Theorem 20.1. The first absolute moment of the unnormalized kernel
grows at most quadratically in the number of cosines. -/
theorem seriesJacksonKernel_first_moment {q : ℕ} (hq : 0 < q) :
    (∫ t in -Real.pi..Real.pi, |t| * seriesJacksonKernel q t) ≤
      (1 + Real.pi^4) * (q : ℝ)^2 := by
  have hqR : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  let d := (q : ℝ)⁻¹
  have hd : 0 < d := inv_pos.mpr hqR
  have hdπ : d ≤ Real.pi := ((inv_le_one₀ hqR).mpr hq1).trans (by linarith [Real.pi_gt_three])
  let F (t : ℝ) := |t| * seriesJacksonKernel q t
  obtain ⟨hK, hKeven, _⟩ := seriesJacksonKernel_properties q
  have hF : Continuous F := continuous_abs.mul hK
  have hEven (t : ℝ) : F (-t) = F t := by simp only [F, abs_neg, hKeven t]
  have hNeg : (∫ t in -Real.pi..(0 : ℝ), F t) = ∫ t in (0 : ℝ)..Real.pi, F t := by
    simpa only [neg_zero, hEven] using
      (intervalIntegral.integral_comp_neg (f := F) (a := 0) (b := Real.pi)).symm
  have hFull : (∫ t in -Real.pi..Real.pi, F t) = 2 * (∫ t in (0 : ℝ)..Real.pi, F t) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable (-Real.pi) 0)
      (hF.intervalIntegrable 0 Real.pi), hNeg]
    ring
  have hNear : (∫ t in (0 : ℝ)..d, F t) ≤ (q : ℝ)^2 / 2 := by
    calc
      _ ≤ ∫ t in (0 : ℝ)..d, (q : ℝ)^4 * t := by
        apply intervalIntegral.integral_mono_on hd.le (hF.intervalIntegrable _ _)
          ((continuous_const.mul continuous_id).intervalIntegrable _ _)
        intro t ht
        change |t| * seriesJacksonKernel q t ≤ (q : ℝ)^4 * t
        rw [abs_of_nonneg ht.1, jacksonKernel_abs_pow, mul_comm ((q : ℝ)^4) t]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (abs_nonneg _) (jacksonCosSum_abs_le q t) _) ht.1
      _ = (q : ℝ)^2 / 2 := by
        rw [intervalIntegral.integral_const_mul, integral_id]
        dsimp only [d]
        field_simp [hqR.ne']
        ring
  have hNot : (0 : ℝ) ∉ Set.uIcc d Real.pi := by
    rw [Set.uIcc_of_le hdπ]
    exact fun h => hd.not_ge h.1
  have hTail : (∫ t in d..Real.pi, F t) ≤ Real.pi^4 * ((q : ℝ)^2 / 2) := by
    calc
      _ ≤ ∫ t in d..Real.pi, Real.pi^4 * t^(-3 : ℤ) := by
        apply intervalIntegral.integral_mono_on hdπ (hF.intervalIntegrable _ _)
          ((intervalIntegral.intervalIntegrable_zpow (Or.inr hNot)).const_mul _)
        intro t ht
        have ht0 := hd.trans_le ht.1
        change |t| * seriesJacksonKernel q t ≤ _
        rw [abs_of_nonneg ht0.le, jacksonKernel_abs_pow]
        calc
          _ ≤ t * (Real.pi/t)^4 := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (abs_nonneg _) (jacksonCosSum_abs_le_tail q ht0 ht.2) _) ht0.le
          _ = _ := by
            rw [show (-3 : ℤ) = -(3 : ℤ) by rfl, zpow_neg]
            field_simp [ht0.ne']
      _ ≤ _ := by
        rw [intervalIntegral.integral_const_mul, integral_zpow (Or.inr ⟨by decide, hNot⟩)]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        norm_num [d, zpow_neg, inv_pow]
        linarith [show 0 ≤ (Real.pi^2)⁻¹ by positivity]
  change (∫ t in -Real.pi..Real.pi, F t) ≤ _
  rw [hFull, ← intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable 0 d)
    (hF.intervalIntegrable d Real.pi)]
  calc
    _ ≤ 2 * ((q : ℝ)^2/2 + Real.pi^4 * ((q : ℝ)^2/2)) :=
      mul_le_mul_of_nonneg_left (add_le_add hNear hTail) (by norm_num)
    _ = _ := by ring

end Hansen_METRICS.Ch20
