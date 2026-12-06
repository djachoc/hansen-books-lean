import Hansen_METRICS.Ch23.ThresholdLocalMoments

noncomputable section

open Set
open scoped BigOperators

namespace Hansen_METRICS.Ch23

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). A displacement of the cutoff changes the original upper-threshold
indicator by the corresponding increment of a cumulative local bin. -/
theorem threshold_local_indicator_difference {Ω : Type*} (q : Ω → ℝ)
    {γ h lo t : ℝ} (hh : 0 < h) (hlo : lo ≤ 0) (hlt : lo ≤ t) (x : Ω) :
    (if γ ≤ q x then (1 : ℝ) else 0) - (if γ + h*t ≤ q x then 1 else 0) =
      (thresholdLocalBin q γ h lo t).indicator (fun _ => (1 : ℝ)) x -
        (thresholdLocalBin q γ h lo 0).indicator (fun _ => 1) x := by
  let v := (q x-γ)/h
  have hZero : γ ≤ q x ↔ 0 ≤ v := by
    dsimp only [v]
    rw [le_div_iff₀ hh, zero_mul, sub_nonneg]
  have hTime : γ + h*t ≤ q x ↔ t ≤ v := by
    dsimp only [v]
    rw [le_div_iff₀ hh, mul_comm t h, le_sub_iff_add_le, add_comm]
  simp only [hZero, hTime]
  by_cases hl : lo ≤ v
  · by_cases h₀ : 0 ≤ v <;> by_cases ht : t ≤ v
    all_goals
      have hBin0 : x ∈ thresholdLocalBin q γ h lo 0 ↔ v < 0 :=
        and_iff_right hl
      have hBinT : x ∈ thresholdLocalBin q γ h lo t ↔ v < t :=
        and_iff_right hl
      simp only [Set.indicator, hBin0, hBinT, ← not_le]
      simp [h₀, ht]
  · have hvl : v < lo := lt_of_not_ge hl
    have hv0 := hvl.trans_le hlo
    have hvt := hvl.trans_le hlt
    have h0 : x ∉ thresholdLocalBin q γ h lo 0 := fun hx => hl hx.1
    have ht : x ∉ thresholdLocalBin q γ h lo t := fun hx => hl hx.1
    simp [indicator_of_notMem h0, indicator_of_notMem ht, not_le_of_gt hv0, not_le_of_gt hvt]

/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). The finite-sample threshold mismatch separates exactly into the
increment of a nonnegative cumulative squared mark and the increment
of a signed cumulative error mark. -/
theorem threshold_local_profile_mark_decomposition {ι : Type*} [Fintype ι]
    (q d e : ι → ℝ) {γ h lo t : ℝ} (hh : 0 < h)
    (hlo : lo ≤ 0) (hlt : lo ≤ t) (δ : ℝ) :
    let r := fun i => ((if γ ≤ q i then (1 : ℝ) else 0) -
      (if γ+h*t ≤ q i then 1 else 0)) * (δ * d i)
    let sig := fun u => ∑ i, (thresholdLocalBin q γ h lo u).indicator (fun i => (d i)^2) i
    let score := fun u => ∑ i, (thresholdLocalBin q γ h lo u).indicator (fun i => e i * d i) i
    (∑ i, (r i)^2) = δ^2 * |sig t - sig 0| ∧
      (∑ i, e i * r i) = δ * (score t - score 0) := by
  let A (u : ℝ) := thresholdLocalBin q γ h lo u
  let I (u : ℝ) (i : ι) := A u |>.indicator (fun _ => (1 : ℝ)) <| i
  let r (i : ι) := (I t i - I 0 i) * (δ * d i)
  let sig (u : ℝ) := ∑ i, (A u).indicator (fun i => (d i)^2) i
  let score (u : ℝ) := ∑ i, (A u).indicator (fun i => e i*d i) i
  have hMon {u v : ℝ} (h : u ≤ v) : A u ⊆ A v := fun _ hx => ⟨hx.1, hx.2.trans_le h⟩
  have hSig (u : ℝ) (i : ι) : (A u).indicator (fun i => (d i)^2) i = I u i * (d i)^2 := by
    by_cases hx : i ∈ A u <;> simp [I, hx]
  have hScore (u : ℝ) (i : ι) : (A u).indicator (fun i => e i*d i) i = I u i * (e i*d i) := by
    by_cases hx : i ∈ A u <;> simp [I, hx]
  have hSq0 {u v : ℝ} (h : u ≤ v) (i : ι) : (I v i - I u i)^2 = I v i - I u i := by
    by_cases hu : i ∈ A u
    · simp [I, hu, hMon h hu]
    · by_cases hv : i ∈ A v <;> simp [I, hu, hv]
  have hMono {u v : ℝ} (h : u ≤ v) : sig u ≤ sig v := by
    apply Finset.sum_le_sum
    intro i _
    exact indicator_le_indicator_of_subset (hMon h) (fun i => sq_nonneg (d i)) i
  dsimp only
  simp_rw [threshold_local_indicator_difference q hh hlo hlt]
  change (∑ i, (r i)^2) = δ^2 * |sig t - sig 0| ∧ (∑ i, e i * r i) = δ * (score t - score 0)
  constructor
  · rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg (sub_nonneg.mpr (hMono ht))]
      unfold sig r
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_pow, hSq0 ht, hSig, hSig]
      ring
    · rw [abs_of_nonpos (sub_nonpos.mpr (hMono ht)), neg_sub]
      unfold sig r
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_pow, ← neg_sub (I 0 i) (I t i), neg_sq, hSq0 ht, hSig, hSig]
      ring
  · unfold r score
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hScore, hScore]
    ring

end Hansen_METRICS.Ch23
