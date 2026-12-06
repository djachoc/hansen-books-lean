import Hansen_METRICS.Ch16.TimeSeriesModels
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology

namespace Hansen_METRICS.Ch16

/-- Right-endpoint Riemann sums over consecutive cells of the regular unit
grid converge to the integral when the endpoints of the cells converge. -/
theorem tendsto_right_grid_sum {f : ℝ → ℝ} (hf : Continuous f)
    (start count : ℕ → ℕ) (hgrid : ∀ n, start n + count n ≤ n)
    {a b : ℝ}
    (ha : Tendsto (fun n : ℕ => (start n : ℝ) / n) atTop (𝓝 a))
    (hb : Tendsto (fun n : ℕ => ((start n + count n : ℕ) : ℝ) / n) atTop (𝓝 b)) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
      ∑ j ∈ Finset.range (count n), f (((start n + j + 1 : ℕ) : ℝ) / n))
      atTop (𝓝 (∫ t in a..b, f t)) := by
  let u (n j : ℕ) : ℝ := ((start n + j : ℕ) : ℝ) / n
  let R (n : ℕ) : ℝ := (n : ℝ)⁻¹ * ∑ j ∈ Finset.range (count n), f (u n (j+1))
  let I (n : ℕ) : ℝ := ∫ t in u n 0..u n (count n), f t
  have hI : Tendsto I atTop (𝓝 (∫ t in a..b, f t)) := by
    have hc := intervalIntegral.continuous_primitive (μ := volume) (fun x y => hf.intervalIntegrable x y) 0
    have hA := hc.continuousAt.tendsto.comp ha
    have hB := hc.continuousAt.tendsto.comp hb
    convert hB.sub hA using 1
    · funext n
      simpa [I,u] using (intervalIntegral.integral_interval_sub_left
        (hf.intervalIntegrable 0 (((start n + count n : ℕ) : ℝ) / n))
        (hf.intervalIntegrable 0 ((start n : ℝ) / n))).symm
    · congr 1
      exact (intervalIntegral.integral_interval_sub_left
        (hf.intervalIntegrable 0 b) (hf.intervalIntegrable 0 a)).symm
  have hdiff : Tendsto (fun n => R n - I n) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hUC : UniformContinuousOn f (Icc (0 : ℝ) 1) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn
    obtain ⟨δ,hδ,hmod⟩ := Metric.uniformContinuousOn_iff.mp hUC (ε/2) (by positivity)
    have hInv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    filter_upwards [eventually_gt_atTop (0 : ℕ), hInv.eventually_lt_const (by simpa using hδ)]
      with n hn hsmall
    have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hwidth (j : ℕ) : u n (j+1) - u n j = (n : ℝ)⁻¹ := by
      dsimp [u]
      push_cast
      ring
    have hle (j : ℕ) : u n j ≤ u n (j+1) := by linarith [hwidth j, inv_nonneg.mpr hnR.le]
    have hu0 (j : ℕ) : 0 ≤ u n j := by dsimp [u]; positivity
    have hu1 (j : ℕ) (hj : j ≤ count n) : u n j ≤ 1 := by
      exact (div_le_one hnR).2 (by exact_mod_cast (Nat.add_le_add_left hj _).trans (hgrid n))
    have hcell (j : ℕ) (hj : j ∈ Finset.range (count n)) :
        |(n : ℝ)⁻¹ * f (u n (j+1)) - ∫ t in u n j..u n (j+1), f t| ≤
          ε / 2 * (n : ℝ)⁻¹ := by
      have hj' : j+1 ≤ count n := Finset.mem_range.mp hj
      have hconst : (∫ _ in u n j..u n (j+1), f (u n (j+1))) = (n : ℝ)⁻¹ * f (u n (j+1)) := by
        rw [intervalIntegral.integral_const, hwidth, smul_eq_mul]
      rw [← hconst, ← intervalIntegral.integral_sub intervalIntegrable_const (hf.intervalIntegrable _ _),
        ← Real.norm_eq_abs, ← hwidth j, ← abs_of_nonneg (sub_nonneg.mpr (hle j))]
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro t ht
      rw [uIoc_of_le (hle j)] at ht
      have hEnd : u n (j+1) ∈ Icc (0 : ℝ) 1 := ⟨hu0 _,hu1 _ hj'⟩
      have htI : t ∈ Icc (0 : ℝ) 1 := ⟨(hu0 j).trans ht.1.le, ht.2.trans hEnd.2⟩
      have hdist : dist (u n (j+1)) t < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.2)]
        calc
          u n (j+1) - t ≤ u n (j+1) - u n j := sub_le_sub_left ht.1.le _
          _ = (n : ℝ)⁻¹ := hwidth j
          _ < δ := hsmall
      exact (hmod _ hEnd _ htI hdist).le
    rw [Real.dist_eq, sub_zero]
    calc
      _ = |∑ j ∈ Finset.range (count n),
          ((n : ℝ)⁻¹ * f (u n (j+1)) - ∫ t in u n j..u n (j+1), f t)| := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum,
          intervalIntegral.sum_integral_adjacent_intervals (fun j _ => hf.intervalIntegrable _ _)]
      _ ≤ ∑ j ∈ Finset.range (count n),
          |(n : ℝ)⁻¹ * f (u n (j+1)) - ∫ t in u n j..u n (j+1), f t| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Finset.range (count n), ε / 2 * (n : ℝ)⁻¹ :=
        Finset.sum_le_sum hcell
      _ ≤ ε / 2 := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [show (count n : ℝ) * (ε / 2 * (n : ℝ)⁻¹) = ((count n : ℝ)/n) * (ε/2) from by ring]
        exact mul_le_of_le_one_left (by positivity)
          ((div_le_one hnR).2 (by exact_mod_cast (Nat.le_add_left _ _).trans (hgrid n)))
      _ < ε := by linarith
  have h := hdiff.add hI
  rw [zero_add] at h
  convert h using 1
  funext n
  simp [R, u, Nat.add_assoc]

end Hansen_METRICS.Ch16

