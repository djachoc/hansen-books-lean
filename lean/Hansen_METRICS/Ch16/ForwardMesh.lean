import Hansen_METRICS.Ch16.ForwardSumExtensions
import Mathlib.Order.Interval.Set.Union

/-! Deterministic subdivision of fine-grid terms by a fixed coarse mesh. -/

noncomputable section

open Finset Set
open scoped Matrix

namespace Hansen_METRICS.Ch16

private def meshEndpoint (n k : ℕ) (i : Fin (k+1)) : ℕ := (seriesGridIndex n (unitTimeGrid k i)).val

private theorem meshEndpoint_mono (n k : ℕ) : Monotone (meshEndpoint n k) := by
  intro i j hij
  apply seriesGridIndex_mono n
  change (i.val : ℝ)/k ≤ (j.val : ℝ)/k
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (Nat.cast_nonneg k)

private theorem meshEndpoint_zero (n k : ℕ) : meshEndpoint n k 0 = 0 := by
  simp [meshEndpoint, seriesGridIndex_val, unitTimeGrid]

private theorem meshEndpoint_last (n : ℕ) {k : ℕ} (hk : 0 < k) :
    meshEndpoint n k (Fin.last k) = n := by
  dsimp [meshEndpoint]
  rw [seriesGridIndex_val]
  change ⌊(n : ℝ) * ((k : ℝ) / k)⌋₊ = n
  rw [div_self (Nat.cast_ne_zero.mpr hk.ne'), mul_one, Nat.floor_natCast]

private def inMesh (n k i : ℕ) (j : Fin k) : Prop :=
  meshEndpoint n k j.castSucc ≤ i ∧ i < meshEndpoint n k j.succ

private theorem inMesh_unique {n k i : ℕ} {j l : Fin k}
    (hj : inMesh n k i j) (hl : inMesh n k i l) : j = l := by
  rcases lt_trichotomy j l with h | h | h
  · exact ((not_lt_of_ge ((meshEndpoint_mono n k (Fin.succ_le_castSucc_iff.2 h)).trans hl.1)) hj.2).elim
  · exact h
  · exact ((not_lt_of_ge ((meshEndpoint_mono n k (Fin.succ_le_castSucc_iff.2 h)).trans hj.1)) hl.2).elim

private theorem exists_inMesh {n k i : ℕ} (hk : 0 < k) (hi : i < n) : ∃ j, inMesh n k i j := by
  let a (j : ℕ) := meshEndpoint n k ⟨min j k, Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hzero : a 0 = 0 := meshEndpoint_zero n k
  have hlast : a k = n := by
    have he : (⟨min k k, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (k+1)) = Fin.last k :=
      Fin.ext (min_self k)
    rw [show a k = _ from congrArg (meshEndpoint n k) he, meshEndpoint_last n hk]
  have hm : i ∈ Set.Ico (a 0) (a k) := by rw [hzero, hlast]; exact ⟨Nat.zero_le _, hi⟩
  have hCover := Ico_subset_biUnion_Ico k a hm
  simp only [mem_iUnion, Finset.mem_range] at hCover
  obtain ⟨j, hj, hCell⟩ := hCover
  let b : Fin k := ⟨j,hj⟩
  have hleft : a j = meshEndpoint n k b.castSucc :=
    congrArg (meshEndpoint n k) (Fin.ext (min_eq_left hj.le))
  have hright : a (j+1) = meshEndpoint n k b.succ :=
    congrArg (meshEndpoint n k) (Fin.ext (min_eq_left (Nat.succ_le_of_lt hj)))
  rw [hleft, hright] at hCell
  exact ⟨b,hCell.1,hCell.2⟩

/-- The fine-grid index of the left endpoint of the containing coarse interval. -/
def forwardMeshLeft (n k i : ℕ) : ℕ := by
  classical
  exact if h : ∃ j, inMesh n k i j then meshEndpoint n k h.choose.castSucc else 0

/-- The coarse left endpoint never comes after the fine-grid index. -/
theorem forwardMeshLeft_le (n k i : ℕ) : forwardMeshLeft n k i ≤ i := by
  classical
  by_cases h : ∃ j, inMesh n k i j
  · simpa [forwardMeshLeft, h] using h.choose_spec.1
  · simp [forwardMeshLeft, h]

private theorem forwardMeshLeft_eq_of_mem {n k i : ℕ} {j : Fin k} (hj : inMesh n k i j) :
    forwardMeshLeft n k i = meshEndpoint n k j.castSucc := by
  classical
  have he : ∃ l, inMesh n k i l := ⟨j,hj⟩
  simp [forwardMeshLeft, he, inMesh_unique he.choose_spec hj]

/-- The time gap from a fine-grid point to the coarse left endpoint is bounded by the two mesh widths. -/
theorem forwardMeshLeft_time_gap {n k i : ℕ} (hk : 0 < k) (hi : i < n) :
    (i : ℝ)/n - (forwardMeshLeft n k i : ℝ)/n < 1/(k : ℝ)+1/(n : ℝ) := by
  obtain ⟨j,hj⟩ := exists_inMesh hk hi
  rw [forwardMeshLeft_eq_of_mem hj]
  let l := meshEndpoint n k j.castSucc
  let h := meshEndpoint n k j.succ
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hi)
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hLow : (n : ℝ)*((j.val : ℝ)/k) < (l : ℝ)+1 := by
    change (n : ℝ)*((j.val : ℝ)/k) < ((seriesGridIndex n (unitTimeGrid k j.castSucc)).val : ℝ)+1
    rw [seriesGridIndex_val]
    exact Nat.lt_floor_add_one _
  have hUp : (h : ℝ) ≤ (n : ℝ)*(((j.val : ℝ)+1)/k) := by
    change ((seriesGridIndex n (unitTimeGrid k j.succ)).val : ℝ) ≤ _
    rw [seriesGridIndex_val]
    have hFloor := Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) (unitTimeGrid k j.succ).property.1)
    simpa only [unitTimeGrid, Fin.val_succ, Nat.cast_succ] using hFloor
  have hh : (i : ℝ) < h := Nat.cast_lt.mpr hj.2
  have hSum : (n : ℝ)*(((j.val : ℝ)+1)/k) = (n : ℝ)*((j.val : ℝ)/k) + (n : ℝ)/k := by ring
  have hh' : (i : ℝ) - (l : ℝ) < (n : ℝ)/k + 1 := by
    rw [hSum] at hUp
    linarith only [hh,hUp,hLow]
  rw [← sub_div]
  apply (div_lt_iff₀ hn').2
  convert hh' using 1
  field_simp [hn'.ne', hk'.ne']


private theorem coarse_sum_reindex {n k : ℕ} (hk : 0 < k) (f : ℕ → ℕ → ℝ) :
    (∑ j : Fin k, ∑ s ∈ Finset.Ico (meshEndpoint n k j.castSucc) (meshEndpoint n k j.succ),
      f (meshEndpoint n k j.castSucc) s) = ∑ s ∈ Finset.range n, f (forwardMeshLeft n k s) s := by
  classical
  have hEach (j : Fin k) : (∑ s ∈ Finset.Ico (meshEndpoint n k j.castSucc) (meshEndpoint n k j.succ),
      f (meshEndpoint n k j.castSucc) s) =
      ∑ s ∈ Finset.range n, if inMesh n k s j then f (meshEndpoint n k j.castSucc) s else 0 := by
    have hSets : Finset.Ico (meshEndpoint n k j.castSucc) (meshEndpoint n k j.succ) =
        (Finset.range n).filter (fun s => inMesh n k s j) := by
      ext s
      rw [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]
      have hh := (seriesGridIndex n (unitTimeGrid k j.succ)).isLt
      change meshEndpoint n k j.succ < n+1 at hh
      constructor
      · intro hs
        exact ⟨by omega, hs⟩
      · exact And.right
    rw [hSets, Finset.sum_filter]
  simp_rw [hEach]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s hs
  obtain ⟨j,hj⟩ := exists_inMesh hk (Finset.mem_range.1 hs)
  rw [Finset.sum_eq_single j]
  · simp [hj, forwardMeshLeft_eq_of_mem hj]
  · intro l _ hl
    simp [show ¬inMesh n k s l from fun h => hl (inMesh_unique h hj)]
  · simp

set_option maxHeartbeats 2000000 in
/-- A fixed mesh forward sum of fine-grid paths is a predictable fine-grid sum
with each integrand coefficient held at its coarse left endpoint. -/
theorem unitForwardSum_coarse_sample {Ω : Type*} {a b : ℕ} (X : VectorSeries Ω a)
    (e : VectorSeries Ω b) (n : ℕ) {k : ℕ} (hk : 0 < k) (ω : Ω) :
    unitForwardSum k (seriesStepPath n (fun t => X t ω)) (normalizedPartialSumPath e n ω) =
      fun i j => (Real.sqrt n)⁻¹ * ∑ t ∈ Finset.range n,
        (X (forwardMeshLeft n k t) ω).ofLp i * (e ((t : ℤ)+1) ω).ofLp j := by
  ext i j
  simp only [unitForwardSum, normalizedPartialSumPath, seriesStepPath]
  let h (t : ℕ) := (e ((t : ℤ)+1) ω).ofLp j
  have hPrefix (t : ℕ) : (vectorPartialSum e t ω).ofLp j = ∑ u ∈ Finset.range t, h u := by
    change (EuclideanSpace.proj (𝕜 := ℝ) j) (∑ i : Fin t, e ((i.val : ℤ)+1) ω) = _
    rw [map_sum]
    exact Fin.sum_univ_eq_sum_range h t
  change (∑ t : Fin k, (X (meshEndpoint n k t.castSucc) ω).ofLp i *
    ((Real.sqrt n)⁻¹ * (vectorPartialSum e (meshEndpoint n k t.succ) ω).ofLp j -
     (Real.sqrt n)⁻¹ * (vectorPartialSum e (meshEndpoint n k t.castSucc) ω).ofLp j)) = _
  simp_rw [← mul_sub, hPrefix, ← Finset.sum_Ico_eq_sub h
    (meshEndpoint_mono n k (Fin.castSucc_le_succ _))]
  calc
    _ = (Real.sqrt n)⁻¹ * ∑ t : Fin k,
        ∑ s ∈ Finset.Ico (meshEndpoint n k t.castSucc) (meshEndpoint n k t.succ),
          (X (meshEndpoint n k t.castSucc) ω).ofLp i * h s := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      rw [← Finset.mul_sum]
      ring
    _ = _ := by rw [coarse_sum_reindex hk (fun l s => (X l ω).ofLp i * h s)]

end Hansen_METRICS.Ch16
