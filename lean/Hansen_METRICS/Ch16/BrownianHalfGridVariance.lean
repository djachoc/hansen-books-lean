import Hansen_METRICS.Ch16.BrownianGridCovariance
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section

open Set Filter MeasureTheory
open scoped Topology Matrix

namespace Hansen_METRICS.Ch16

/-- Weights of the second half mean minus the first half mean on an even grid. -/
def halfDifferenceWeights (k : ℕ) (i : Fin (k+k)) : ℝ :=
  if i.val < k then -(k : ℝ)⁻¹ else (k : ℝ)⁻¹

private theorem sum_tail_const (n r : ℕ) (c : ℝ) :
    (∑ i : Fin n, if r ≤ i.val then c else 0) = ((n-r : ℕ) : ℝ) * c := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => if r ≤ i then c else 0), Finset.sum_ite]
  have heq : (Finset.range n).filter (fun i : ℕ => r ≤ i) = Finset.Ico r n := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    tauto
  simp [heq]

private def triangleWeight (t : ℝ) : ℝ := 2 * min t (1-t)

private theorem halfWeights_tail {k : ℕ} (hk : 0 < k) (i : Fin (k+k)) :
    gridWeightTail (halfDifferenceWeights k) i = triangleWeight ((i.val : ℝ) / ((k+k : ℕ) : ℝ)) := by
  let r : ℕ := i.val
  change (∑ j : Fin (k+k), if r ≤ j.val then halfDifferenceWeights k j else 0) = _
  rw [Fin.sum_univ_add]
  have hL : (∑ j : Fin k, if r ≤ (Fin.castAdd k j).val then
      halfDifferenceWeights k (Fin.castAdd k j) else 0) = ((k-r : ℕ) : ℝ) * (-(k : ℝ)⁻¹) := by
    have hB (j : Fin k) : halfDifferenceWeights k (Fin.castAdd k j) = -(k : ℝ)⁻¹ :=
      ite_eq_left j.isLt
    simp only [Fin.val_castAdd, hB]
    exact sum_tail_const k r (-(k : ℝ)⁻¹)
  have hR : (∑ j : Fin k, if r ≤ (Fin.natAdd k j).val then
      halfDifferenceWeights k (Fin.natAdd k j) else 0) = ((k-(r-k) : ℕ) : ℝ) * (k : ℝ)⁻¹ := by
    have hB (j : Fin k) : halfDifferenceWeights k (Fin.natAdd k j) = (k : ℝ)⁻¹ := by
      simp [halfDifferenceWeights]
    simp_rw [hB, Fin.val_natAdd, show ∀ j : Fin k, r ≤ k+j.val ↔ r-k ≤ j.val from fun j => by omega]
    exact sum_tail_const k (r-k) ((k : ℝ)⁻¹)
  change ((∑ j : Fin k, if r ≤ (Fin.castAdd k j).val then
    halfDifferenceWeights k (Fin.castAdd k j) else 0) +
    ∑ j : Fin k, if r ≤ (Fin.natAdd k j).val then halfDifferenceWeights k (Fin.natAdd k j) else 0) = _
  rw [hL,hR]
  have hkR : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hnR : 0 < ((k+k : ℕ) : ℝ) := by positivity
  have ht : r < k+k := i.isLt
  change ((k-r : ℕ) : ℝ) * (-(k : ℝ)⁻¹) + ((k-(r-k) : ℕ) : ℝ) * (k : ℝ)⁻¹ =
    2 * min ((r : ℝ) / ((k+k : ℕ) : ℝ)) (1 - (r : ℝ) / ((k+k : ℕ) : ℝ))
  by_cases hr : r ≤ k
  · have hMin : (r : ℝ) / ((k+k : ℕ) : ℝ) ≤ 1 - (r : ℝ) / ((k+k : ℕ) : ℝ) := by
      have hr' : (r : ℝ) ≤ k := Nat.cast_le.mpr hr
      rw [le_sub_iff_add_le, ← add_div, div_le_one hnR, Nat.cast_add]
      linarith
    rw [Nat.sub_eq_zero_of_le hr, Nat.sub_zero, Nat.cast_sub hr, min_eq_left hMin, Nat.cast_add]
    field_simp
    ring
  · have hr' : k ≤ r := Nat.le_of_not_ge hr
    have hRk : r-k ≤ k := by omega
    have hMin : 1 - (r : ℝ) / ((k+k : ℕ) : ℝ) ≤ (r : ℝ) / ((k+k : ℕ) : ℝ) := by
      have hr'' : (k : ℝ) ≤ r := Nat.cast_le.mpr hr'
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hnR, one_mul, Nat.cast_add]
      linarith
    rw [Nat.sub_eq_zero_of_le hr', Nat.cast_zero, zero_mul, zero_add,
      Nat.cast_sub hRk, Nat.cast_sub hr', min_eq_right hMin, Nat.cast_add]
    field_simp
    ring

private theorem triangleVariance_integral :
    (∫ t in (0 : ℝ)..1, (triangleWeight t)^2) = 1/3 := by
  have hc : Continuous (fun t : ℝ => (triangleWeight t)^2) := by
    unfold triangleWeight
    fun_prop
  have hL : (∫ t in (0 : ℝ)..(1/2), (triangleWeight t)^2) = ∫ t in (0 : ℝ)..(1/2), 4 * t^2 := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (show (0 : ℝ) ≤ 1/2 by norm_num)] at ht
    change (triangleWeight t)^2 = 4 * t^2
    unfold triangleWeight
    rw [min_eq_left (by linarith [ht.2])]
    ring
  have hR : (∫ t in (1/2 : ℝ)..1, (triangleWeight t)^2) = ∫ t in (1/2 : ℝ)..1, 4*(1-t)^2 := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (show (1/2 : ℝ) ≤ 1 by norm_num)] at ht
    change (triangleWeight t)^2 = 4 * (1-t)^2
    unfold triangleWeight
    rw [min_eq_right (by linarith [ht.1])]
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (1/2))
    (hc.intervalIntegrable (1/2) 1), hL, hR,
    intervalIntegral.integral_comp_sub_left (fun t : ℝ => 4*t^2) 1]
  norm_num [intervalIntegral.integral_const_mul, integral_pow]

/-- Grid sizes with two equally sized, nonempty blocks. -/
abbrev evenGridSize (n : ℕ) : ℕ := (n+1)+(n+1)

theorem evenGridSize_tendsto : Tendsto evenGridSize atTop atTop :=
  tendsto_atTop_mono (by intro n; simp [evenGridSize]; omega) tendsto_id

/-- The finite-grid variance factors for the difference of half means
converge to one third. -/
theorem tendsto_halfDifferenceGrid_variance :
    Tendsto (fun n : ℕ => (evenGridSize n : ℝ)⁻¹ * ∑ i : Fin (evenGridSize n),
      (gridWeightTail (halfDifferenceWeights (n+1)) i)^2) atTop (𝓝 (1/3)) := by
  have hc : Continuous (fun t : ℝ => (triangleWeight t)^2) := by
    unfold triangleWeight
    fun_prop
  have h0 : Tendsto (fun n : ℕ => ((0 : ℕ) : ℝ) / n) atTop (𝓝 0) := by simp
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) / n) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact (div_self (Nat.cast_ne_zero.mpr hn.ne')).symm
  have h := tendsto_right_grid_sum hc (fun _ => 0) id (by simp) h0 (by simpa using h1)
  rw [triangleVariance_integral] at h
  refine (h.comp evenGridSize_tendsto).congr fun n => ?_
  let N := evenGridSize n
  have hN : 0 < N := by simp [N,evenGridSize]
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  let g (j : ℕ) := (triangleWeight ((j : ℝ) / (N : ℝ)))^2
  have hg0 : g 0 = 0 := by simp [g,triangleWeight]
  have hgN : g N = 0 := by simp [g,triangleWeight, hNR]
  have hShift : (∑ i ∈ Finset.range N, g (i+1)) = ∑ i ∈ Finset.range N, g i := by
    have hA := Finset.sum_range_succ g N
    have hB := Finset.sum_range_succ' g N
    rw [hgN, add_zero] at hA
    rw [hg0, add_zero] at hB
    exact hB.symm.trans hA
  change (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, g (0+j+1) =
    (N : ℝ)⁻¹ * ∑ i : Fin N, (gridWeightTail (halfDifferenceWeights (n+1)) i)^2
  simp only [zero_add]
  rw [hShift, ← Fin.sum_univ_eq_sum_range g]
  congr 1
  exact Finset.sum_congr rfl fun i _ => congrArg (fun x : ℝ => x^2)
    (halfWeights_tail (Nat.succ_pos n) i).symm

end Hansen_METRICS.Ch16

