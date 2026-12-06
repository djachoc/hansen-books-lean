import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal Classical

namespace Hansen_METRICS.Ch29

private theorem forest_coordinate_power_bin {b : ℝ}
    {N : ℕ} {t : ℝ} (ht : b^N < t) (h1 : t ≤ 1) :
    ∃ j : Fin N, b^(j.val+1) < t ∧ t ≤ b^j.val := by
  induction N with
  | zero => simp at ht; exact (not_lt_of_ge h1 ht).elim
  | succ N ih =>
    by_cases hN : t ≤ b^N
    · exact ⟨⟨N, Nat.lt_succ_self N⟩, ht, hN⟩
    · obtain ⟨j, hj, hj'⟩ := ih (lt_of_not_ge hN)
      exact ⟨j.castSucc, hj, hj'⟩

private theorem forest_slab_volume {d : ℕ} (x : Fin d → ℝ) (j : Fin d) {u : ℝ} :
    (volume : Measure (Fin d → ℝ))
      {z | z ∈ Icc (0 : Fin d → ℝ) (fun _ => 1) ∧ |z j - x j| ≤ u}
        ≤ ENNReal.ofReal (2*u) := by
  let l : Fin d → ℝ := Function.update 0 j (x j - u)
  let v : Fin d → ℝ := Function.update (fun _ => 1) j (x j + u)
  have hs : {z | z ∈ Icc (0 : Fin d → ℝ) (fun _ => 1) ∧ |z j - x j| ≤ u} ⊆ Icc l v := by
    rintro z ⟨⟨h₀,h₁⟩, hz⟩
    have he := abs_le.mp hz
    constructor <;> intro i
    · by_cases hi : i = j
      · subst i
        dsimp [l]
        rw [Function.update_self]
        linarith only [he.1]
      · simpa [l, Function.update_of_ne hi] using h₀ i
    · by_cases hi : i = j
      · subst i
        dsimp [v]
        rw [Function.update_self]
        linarith only [he.2]
      · simpa [v, Function.update_of_ne hi] using h₁ i
  refine (measure_mono hs).trans_eq ?_
  rw [Real.volume_Icc_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  have ho : (∏ i ∈ (Finset.univ : Finset (Fin d)).erase j,
      ENNReal.ofReal (v i - l i)) = 1 := by
    apply Finset.prod_eq_one
    intro i hi
    simp [v, l, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [ho,mul_one]
  congr 1
  simp [v,l]
  ring

private theorem forest_centered_box_volume {d : ℕ} (x : Fin d → ℝ) (k : Fin d → ℕ)
    {b : ℝ} (hb : 0 ≤ b) :
    (volume : Measure (Fin d → ℝ)) {z | ∀ i, |z i - x i| ≤ b^(k i)} =
      ENNReal.ofReal ((2 : ℝ)^d * b^(∑ i, k i)) := by
  have hs : {z | ∀ i, |z i - x i| ≤ b^(k i)} =
      Icc (fun i => x i - b^(k i)) (fun i => x i + b^(k i)) := by
    ext z
    constructor
    · intro h
      exact ⟨fun i => by have H := (abs_le.mp (h i)).1; linarith,
        fun i => by have H := (abs_le.mp (h i)).2; linarith⟩
    · intro ⟨hl,hr⟩ i
      exact abs_le.mpr ⟨by have H := hl i; linarith, by have H := hr i; linarith⟩
  rw [hs, Real.volume_Icc_pi, ← ENNReal.ofReal_prod_of_nonneg]
  · congr 1
    calc
      _ = ∏ i : Fin d, 2 * b^(k i) := Finset.prod_congr rfl fun _ _ => by ring
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, Finset.prod_pow_eq_pow_sum]
  · intro i _
    linarith only [pow_nonneg hb (k i)]

/-- ECON Result (29.17 Wager and Athey asymptotic normality of honest random forests).
The uniform mass of points whose coordinate rectangle with the query has
volume at most bᴺ. Increasing the fixed integer N makes the exponent of
the second bound arbitrarily close to one as a power of bᴺ. -/
theorem forest_small_rectangle_mass {d N : ℕ} (hN : d ≤ N)
    (x : Fin d → ℝ) (hx : x ∈ Icc (0 : Fin d → ℝ) (fun _ => 1))
    {b : ℝ} (hb : 0 < b) (hb₁ : b < 1) :
    (volume : Measure (Fin d → ℝ))
      {z | z ∈ Icc (0 : Fin d → ℝ) (fun _ => 1) ∧ ∏ i, |z i - x i| ≤ b^N} ≤
      (d : ℝ≥0∞) * ENNReal.ofReal (2*b^N) +
        ((N^d : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ)^d * b^(N-d)) := by
  let μ := (volume : Measure (Fin d → ℝ))
  let T (i : Fin d) := {z | z ∈ Icc (0 : Fin d → ℝ) (fun _ => 1) ∧ |z i - x i| ≤ b^N}
  let B (k : Fin d → Fin N) : Set (Fin d → ℝ) :=
    if N - d ≤ ∑ i, (k i).val then {z | ∀ i, |z i - x i| ≤ b^(k i).val} else ∅
  have hs :
      {z | z ∈ Icc (0 : Fin d → ℝ) (fun _ => 1) ∧ ∏ i, |z i - x i| ≤ b^N} ⊆
        (⋃ i, T i) ∪ (⋃ k, B k) := by
    rintro z ⟨hz,hprod⟩
    by_cases hsmall : ∃ i : Fin d, |z i - x i| ≤ b^N
    · obtain ⟨i,hi⟩ := hsmall
      exact Or.inl (mem_iUnion.mpr ⟨i,hz,hi⟩)
    · have hcoord (i : Fin d) : |z i - x i| ≤ 1 := by
        have hzl : 0 ≤ z i := hz.1 i
        have hzh : z i ≤ 1 := hz.2 i
        have hxl : 0 ≤ x i := hx.1 i
        have hxh : x i ≤ 1 := hx.2 i
        exact abs_le.mpr ⟨by linarith,by linarith⟩
      have hbig (i : Fin d) : b^N < |z i - x i| := lt_of_not_ge fun hi => hsmall ⟨i,hi⟩
      choose k hkl hkh using fun i => forest_coordinate_power_bin (hbig i) (hcoord i)
      have hp : b^((∑ i, (k i).val) + d) ≤ b^N := by
        calc
          _ = ∏ i : Fin d, b^((k i).val+1) := by
            rw [Finset.prod_pow_eq_pow_sum]
            simp [Finset.sum_add_distrib]
          _ ≤ ∏ i : Fin d, |z i - x i| :=
            Finset.prod_le_prod₀ (fun i _ => pow_nonneg hb.le _) fun i _ => (hkl i).le
          _ ≤ _ := hprod
      have hsum : N-d ≤ ∑ i, (k i).val := by
        by_contra! h
        have hN' : (∑ i, (k i).val) + d < N := by omega
        exact (not_lt_of_ge hp) (pow_lt_pow_right_of_lt_one₀ hb hb₁ hN')
      exact Or.inr (mem_iUnion.mpr ⟨k, by simpa only [B, ite_eq_left hsum, mem_ofPred_eq] using hkh⟩)
  have hT (i : Fin d) : μ (T i) ≤ ENNReal.ofReal (2*b^N) :=
    forest_slab_volume x i
  have hB (k : Fin d → Fin N) : μ (B k) ≤ ENNReal.ofReal ((2 : ℝ)^d * b^(N-d)) := by
    by_cases h : N-d ≤ ∑ i, (k i).val
    · simp only [B, ite_eq_left h, μ, forest_centered_box_volume x (fun i => (k i).val) hb.le]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hb.le hb₁.le h) (by positivity))
    · rw [show B k = ∅ by simp only [B, ite_eq_right h], measure_empty]
      exact zero_le
  calc
    _ ≤ μ ((⋃ i, T i) ∪ (⋃ k, B k)) := measure_mono hs
    _ ≤ μ (⋃ i, T i) + μ (⋃ k, B k) := measure_union_le _ _
    _ ≤ (∑ i, μ (T i)) + ∑ k, μ (B k) := add_le_add
      (measure_iUnion_fintype_le μ T) (measure_iUnion_fintype_le μ B)
    _ ≤ (∑ _ : Fin d, ENNReal.ofReal (2*b^N)) +
        ∑ _ : Fin d → Fin N, ENNReal.ofReal ((2 : ℝ)^d * b^(N-d)) :=
      add_le_add (Finset.sum_le_sum fun i _ => hT i) (Finset.sum_le_sum fun k _ => hB k)
    _ = _ := by simp [Fintype.card_pi, nsmul_eq_mul]

end Hansen_METRICS.Ch29
