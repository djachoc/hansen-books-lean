import Hansen_METRICS.Ch29.HonestForestGeometry
import Mathlib.Algebra.Order.Floor.Semiring

noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace Hansen_METRICS.Ch29

private theorem forest_prod_abs_sub_le_sum {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i, a i ∈ Icc (0 : ℝ) 1) (hb : ∀ i, b i ∈ Icc (0 : ℝ) 1) :
    |(∏ i ∈ s, a i) - (∏ i ∈ s, b i)| ≤ ∑ i ∈ s, |a i-b i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hnot ih =>
    let A := ∏ i ∈ t, a i
    let B := ∏ i ∈ t, b i
    have hBpos : 0 ≤ B := Finset.prod_nonneg fun i _ => (hb i).1
    have hB : B ≤ 1 := le_trans (Finset.prod_le_prod₀ (g := fun _ => 1) (fun i _ => (hb i).1)
      (fun i _ => (hb i).2)) (by simp)
    rw [Finset.prod_insert hnot,Finset.prod_insert hnot,Finset.sum_insert hnot]
    change |a j * A - b j * B| ≤ |a j-b j| + ∑ i ∈ t, |a i-b i|
    calc
      _ = |a j*(A-B)+(a j-b j)*B| := by
        congr 1
        ring
      _ ≤ |a j*(A-B)|+|(a j-b j)*B| := abs_add_le _ _
      _ = a j * |A-B| + |a j-b j| * B := by
        rw [abs_mul,abs_mul,abs_of_nonneg (ha j).1,abs_of_nonneg hBpos]
      _ ≤ 1 * |A-B| + |a j-b j| * 1 :=
        add_le_add (mul_le_mul_of_nonneg_right (ha j).2 (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hB (abs_nonneg _))
      _ ≤ _ := by
        rw [one_mul,mul_one,add_comm |A-B|]
        exact add_le_add le_rfl ih

private theorem forest_box_measureReal_eq_width_prod {d : ℕ} {a b : Fin d → ℝ}
    (h : a ≤ b) :
    (volume : Measure (Fin d → ℝ)).real (Icc a b) = ∏ i, (b i-a i) := by
  rw [MeasureTheory.measureReal_def,Real.volume_Icc_pi,
    ← ENNReal.ofReal_prod_of_nonneg (fun i _ => sub_nonneg.mpr (h i))]
  exact ENNReal.toReal_ofReal (Finset.prod_nonneg (fun i _ => sub_nonneg.mpr (h i)))

/-- ECON Result (29.17 Wager and Athey asymptotic normality of honest random forests).
Within the unit cube, moving both endpoints of every side by at most δ changes
the volume of a coordinate rectangle by at most 2dδ. -/
theorem forest_box_measureReal_abs_sub_le_of_mesh {d : ℕ}
    (a b a' b' : Fin d → ℝ)
    (ha : ∀ i, a i ∈ Icc (0 : ℝ) 1) (hb : ∀ i, b i ∈ Icc (0 : ℝ) 1)
    (ha' : ∀ i, a' i ∈ Icc (0 : ℝ) 1) (hb' : ∀ i, b' i ∈ Icc (0 : ℝ) 1)
    (hab : a ≤ b) (hab' : a' ≤ b') {δ : ℝ}
    (hl : ∀ i, |a i-a' i| ≤ δ) (hr : ∀ i, |b i-b' i| ≤ δ) :
    |(volume : Measure (Fin d → ℝ)).real (Icc a b) - volume.real (Icc a' b')| ≤
      2*(d : ℝ)*δ := by
  have hw (i : Fin d) : b i-a i ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (hab i),by linarith only [(ha i).1,(hb i).2]⟩
  have hw' (i : Fin d) : b' i-a' i ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (hab' i),by linarith only [(ha' i).1,(hb' i).2]⟩
  rw [forest_box_measureReal_eq_width_prod hab,forest_box_measureReal_eq_width_prod hab']
  calc
    _ ≤ ∑ i : Fin d, |(b i-a i) - (b' i-a' i)| := forest_prod_abs_sub_le_sum _ _ _ hw hw'
    _ ≤ ∑ _ : Fin d, (δ+δ) := by
      apply Finset.sum_le_sum
      intro i _
      have h : (b i-a i)-(b' i-a' i) = (b i-b' i)+(a' i-a i) := by ring
      rw [h]
      refine (abs_add_le _ _).trans (add_le_add (hr i) ?_)
      rw [abs_sub_comm]
      exact hl i
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring

private theorem forest_grid_rounding {m : ℕ} (hm : 0 < m) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    ∃ l u : Fin (m+1),
      l.val / (m : ℝ) ≤ x ∧ x ≤ u.val / (m : ℝ) ∧
      |x - l.val / (m : ℝ)| ≤ 1/(m : ℝ) ∧ |x - u.val / (m : ℝ)| ≤ 1/(m : ℝ) := by
  have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  let y := x*(m:ℝ)
  have hy₀ : 0 ≤ y := mul_nonneg hx.1 hmR.le
  have hy₁ : y ≤ m := mul_le_of_le_one_left hmR.le hx.2
  let l : Fin (m+1) := ⟨⌊y⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le hy₁)⟩
  let u : Fin (m+1) := ⟨⌈y⌉₊, Nat.lt_succ_of_le (Nat.ceil_le.mpr hy₁)⟩
  have hlo : (l.val : ℝ)/(m : ℝ) ≤ x :=
    (div_le_iff₀ hmR).2 (Nat.floor_le hy₀)
  have hhi : x ≤ (u.val : ℝ)/(m : ℝ) :=
    (le_div_iff₀ hmR).2 (Nat.le_ceil y)
  refine ⟨l,u,hlo,hhi,?_,?_⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
    apply (le_div_iff₀ hmR).2
    rw [sub_mul,div_mul_cancel₀ _ hmR.ne']
    have hp : y < (⌊y⌋₊ : ℝ)+1 := Nat.lt_floor_add_one y
    change y - (⌊y⌋₊ : ℝ) ≤ 1
    linarith only [hp]
  · rw [abs_of_nonpos (sub_nonpos.mpr hhi),neg_sub]
    apply (le_div_iff₀ hmR).2
    rw [sub_mul,div_mul_cancel₀ _ hmR.ne']
    have hp : (⌈y⌉₊ : ℝ) < y+1 := Nat.ceil_lt_add_one hy₀
    change (⌈y⌉₊ : ℝ) - y ≤ 1
    linarith only [hp]

/-- ECON Result (29.17 Wager and Athey asymptotic normality of honest random forests).
A cube rectangle whose sides are at least twice the mesh can be bracketed
by grid rectangles on the two sides, with explicit errors in their volumes. -/
theorem forest_cube_box_finite_grid_bracket {d m : ℕ} (hm : 0 < m)
    (a b : Fin d → ℝ) (ha : ∀ i, a i ∈ Icc (0 : ℝ) 1)
    (hb : ∀ i, b i ∈ Icc (0 : ℝ) 1) (hWidth : ∀ i, 2/(m:ℝ) ≤ b i-a i) :
    ∃ al au bl bu : Fin d → Fin (m+1),
      let grid (v : Fin d → Fin (m+1)) (i : Fin d) := (v i).val/(m:ℝ)
      let inner := Icc (grid au) (grid bl)
      let outer := Icc (grid al) (grid bu)
      inner ⊆ Icc a b ∧ Icc a b ⊆ outer ∧
      |(volume : Measure (Fin d → ℝ)).real (Icc a b) - volume.real inner| ≤ 2*(d:ℝ)/(m:ℝ) ∧
      |(volume : Measure (Fin d → ℝ)).real (Icc a b) - volume.real outer| ≤ 2*(d:ℝ)/(m:ℝ) := by
  choose al au hAl hAu hAlErr hAuErr using fun i => forest_grid_rounding hm (ha i)
  choose bl bu hBl hBu hBlErr hBuErr using fun i => forest_grid_rounding hm (hb i)
  let g (v : Fin d → Fin (m+1)) (i : Fin d) : ℝ := (v i).val/(m:ℝ)
  have hmR : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hG (v : Fin d → Fin (m+1)) (i : Fin d) : g v i ∈ Icc (0 : ℝ) 1 := by
    refine ⟨by positivity,(div_le_one hmR).2 ?_⟩
    have hNat : (v i).val ≤ m := Nat.le_of_lt_succ (v i).isLt
    exact_mod_cast hNat
  have hab (i : Fin d) : a i ≤ b i :=
    sub_nonneg.mp ((div_nonneg (by norm_num) hmR.le).trans (hWidth i))
  have hInner (i : Fin d) : g au i ≤ g bl i := by
    have h₁ : g au i-a i ≤ 1/(m:ℝ) := (le_abs_self (g au i-a i)).trans (by
      rw [abs_sub_comm]
      exact hAuErr i)
    have h₂ := (le_abs_self (b i-g bl i)).trans (hBlErr i)
    have he : (2:ℝ)/(m:ℝ) = 1/(m:ℝ)+1/(m:ℝ) := by ring
    linarith only [h₁,h₂,hWidth i,he]
  have hOuter (i : Fin d) : g al i ≤ g bu i :=
    (hAl i).trans ((hab i).trans (hBu i))
  refine ⟨al,au,bl,bu,?_,?_,?_,?_⟩
  · intro z hz
    exact ⟨fun i => (hAu i).trans (hz.1 i),fun i => (hz.2 i).trans (hBl i)⟩
  · intro z hz
    exact ⟨fun i => (hAl i).trans (hz.1 i),fun i => (hz.2 i).trans (hBu i)⟩
  · simpa only [mul_one_div] using
      forest_box_measureReal_abs_sub_le_of_mesh a b (g au) (g bl)
        ha hb (hG au) (hG bl) hab hInner hAuErr hBlErr
  · simpa only [mul_one_div] using
      forest_box_measureReal_abs_sub_le_of_mesh a b (g al) (g bu)
        ha hb (hG al) (hG bu) hab hOuter hAlErr hBuErr

end Hansen_METRICS.Ch29
