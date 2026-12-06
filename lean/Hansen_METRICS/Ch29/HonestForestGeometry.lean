import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

noncomputable section

open MeasureTheory Set
open scoped Classical ENNReal

namespace Hansen_METRICS.Ch29

/-- ECON Result (29.17 Wager and Athey asymptotic normality of honest random forests).
An axis-aligned regression tree. -/
inductive AxisTree (d : ℕ)
  | leaf
  | split (axis : Fin d) (cut : ℝ) (left right : AxisTree d)

/-- ECON Result (29.17 Wager and Athey asymptotic normality of honest random forests).
The sequence of branches followed by a test point. -/
def AxisTree.predictPath {d : ℕ} (x : Fin d → ℝ) : AxisTree d → List Bool
  | .leaf => []
  | .split j cut l r =>
    if x j ≤ cut then false :: predictPath x l else true :: predictPath x r

/-- ECON Result (29.17 Wager and Athey asymptotic normality of honest random forests).
Regular splits retain the required proportion of the estimation points and
terminal nodes contain between k and 2k−1 of them. -/
def AxisTree.regular {d s : ℕ} (data : Fin s → (Fin d → ℝ) × ℝ)
    (α : ℝ) (k : ℕ) : AxisTree d → Finset (Fin s) → Prop
  | .leaf, I => k ≤ I.card ∧ I.card ≤ 2 * k - 1
  | .split j cut l r, I =>
    let Il := I.filter fun i => (data i).1 j ≤ cut
    let Ir := I.filter fun i => cut < (data i).1 j
    α * (I.card : ℝ) ≤ Il.card ∧ α * (I.card : ℝ) ≤ Ir.card ∧
      regular data α k l Il ∧ regular data α k r Ir

/-- ECON Result (29.17 Wager and Athey asymptotic normality of honest random forests).
The closed coordinate rectangle between two points. -/
def forestBetweenBox {d : ℕ} (x y : Fin d → ℝ) : Set (Fin d → ℝ) :=
  {z | ∀ j, min (x j) (y j) ≤ z j ∧ z j ≤ max (x j) (y j)}

/-- ECON Result (29.17 Wager and Athey asymptotic normality of honest random forests).
Points in the coordinate rectangle between two points in the same leaf share that leaf. -/
theorem AxisTree.predictPath_eq_of_between {d : ℕ} (tree : AxisTree d)
    {x y z : Fin d → ℝ} (hxy : tree.predictPath x = tree.predictPath y)
    (hz : z ∈ forestBetweenBox x y) : tree.predictPath x = tree.predictPath z := by
  induction tree with
  | leaf => rfl
  | split j cut l r ihl ihr =>
    rw [predictPath] at hxy ⊢
    rw [predictPath] at hxy ⊢
    have hb := hz j
    by_cases hx : x j ≤ cut <;> by_cases hy : y j ≤ cut
    · have hzc := hb.2.trans (max_le hx hy)
      simp only [ite_eq_left hx, ite_eq_left hy, List.cons.injEq, true_and] at hxy
      simp only [ite_eq_left hx, ite_eq_left hzc, List.cons.injEq, true_and]
      exact ihl hxy
    · simp [hx, hy] at hxy
    · simp [hx, hy] at hxy
    · have hzc : ¬ z j ≤ cut :=
        not_le_of_gt ((lt_min (lt_of_not_ge hx) (lt_of_not_ge hy)).trans_le hb.1)
      simp only [ite_eq_right hx, ite_eq_right hy, List.cons.injEq, true_and] at hxy
      simp only [ite_eq_right hx, ite_eq_right hzc, List.cons.injEq, true_and]
      exact ihr hxy

/-- ECON Result (29.17 Wager and Athey asymptotic normality of honest random forests).
The points that follow a fixed query route satisfy the regular terminal-node count. -/
theorem AxisTree.regular_predictPath_card {d s : ℕ}
    (data : Fin s → (Fin d → ℝ) × ℝ) {α : ℝ} {k : ℕ}
    (tree : AxisTree d) {I : Finset (Fin s)} (hreg : tree.regular data α k I)
    (x : Fin d → ℝ) :
    k ≤ (I.filter fun i => tree.predictPath (data i).1 = tree.predictPath x).card ∧
      (I.filter fun i => tree.predictPath (data i).1 = tree.predictPath x).card ≤ 2*k-1 := by
  induction tree generalizing I with
  | leaf => simpa [predictPath, regular] using hreg
  | split j cut l r ihl ihr =>
    have h := hreg.2.2
    by_cases hx : x j ≤ cut
    · have hset : I.filter (fun i => (AxisTree.split j cut l r).predictPath (data i).1 =
          (AxisTree.split j cut l r).predictPath x) =
          (I.filter fun i => (data i).1 j ≤ cut).filter
            (fun i => l.predictPath (data i).1 = l.predictPath x) := by
        ext i
        by_cases hi : (data i).1 j ≤ cut <;> simp [predictPath, hx, hi]
      rw [hset]
      exact ihl h.1
    · have hset : I.filter (fun i => (AxisTree.split j cut l r).predictPath (data i).1 =
          (AxisTree.split j cut l r).predictPath x) =
          (I.filter fun i => cut < (data i).1 j).filter
            (fun i => r.predictPath (data i).1 = r.predictPath x) := by
        ext i
        by_cases hi : (data i).1 j ≤ cut <;> simp [predictPath, hx, hi, not_le.mp]
      rw [hset]
      exact ihr h.2

/-- ECON Result (29.17 Wager and Athey asymptotic normality of honest random forests).
A training point selected by a regular leaf has at most 2k−1 estimation
points in the coordinate rectangle between the point and the test point. -/
theorem AxisTree.regular_between_card {d s : ℕ}
    (data : Fin s → (Fin d → ℝ) × ℝ) {α : ℝ} {k : ℕ}
    (tree : AxisTree d) {I : Finset (Fin s)} (hreg : tree.regular data α k I)
    (x : Fin d → ℝ) {i : Fin s} (hi : tree.predictPath (data i).1 = tree.predictPath x) :
    (I.filter fun j => (data j).1 ∈ forestBetweenBox x (data i).1).card ≤ 2*k-1 := by
  apply le_trans (Finset.card_le_card ?_) (tree.regular_predictPath_card data hreg x).2
  intro j hj
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1,
    (tree.predictPath_eq_of_between hi.symm (Finset.mem_filter.mp hj).2).symm⟩


/-- ECON Result (29.17 Wager and Athey asymptotic normality of honest random forests).
Each additional split multiplies the bounds on query-leaf occupancy by α
and 1−α respectively. -/
theorem AxisTree.regular_path_count_bounds {d s : ℕ}
    (data : Fin s → (Fin d → ℝ) × ℝ) {α : ℝ} (hα : 0 ≤ α)
    (hα₁ : α ≤ 1) {k : ℕ} (tree : AxisTree d)
    {I : Finset (Fin s)} (hreg : tree.regular data α k I) (x : Fin d → ℝ) :
    let b : ℝ := (I.filter fun i => tree.predictPath (data i).1 = tree.predictPath x).card
    α^(tree.predictPath x).length * (I.card : ℝ) ≤ b ∧
      b ≤ (1-α)^(tree.predictPath x).length * (I.card : ℝ) := by
  dsimp only
  induction tree generalizing I with
  | leaf => simp [predictPath]
  | split j cut l r ihl ihr =>
    let L := I.filter fun i => (data i).1 j ≤ cut
    let R := I.filter fun i => cut < (data i).1 j
    have hadd : (L.card : ℝ) + (R.card : ℝ) = I.card := by
      exact_mod_cast (show L.card + R.card = I.card by
        simpa [L, R, not_le] using Finset.card_filter_add_card_filter_not
          (s := I) (p := fun i => (data i).1 j ≤ cut))
    have hl : (L.card : ℝ) ≤ (1-α) * (I.card : ℝ) := by
      have hr := hreg.2.1
      change α * (I.card : ℝ) ≤ (R.card : ℝ) at hr
      nlinarith
    have hr : (R.card : ℝ) ≤ (1-α) * (I.card : ℝ) := by
      have hl' := hreg.1
      change α * (I.card : ℝ) ≤ (L.card : ℝ) at hl'
      nlinarith
    have combine (C : Finset (Fin s)) (m : ℕ) (b : ℝ)
        (hC : α * (I.card : ℝ) ≤ C.card) (hC' : (C.card : ℝ) ≤ (1-α) * (I.card : ℝ))
        (hb : α^m * (C.card : ℝ) ≤ b ∧ b ≤ (1-α)^m * (C.card : ℝ)) :
        α^(m+1) * (I.card : ℝ) ≤ b ∧ b ≤ (1-α)^(m+1) * (I.card : ℝ) := by
      simp only [pow_succ, mul_assoc]
      exact ⟨(mul_le_mul_of_nonneg_left hC (pow_nonneg hα _)).trans hb.1,
        hb.2.trans (mul_le_mul_of_nonneg_left hC' (pow_nonneg (sub_nonneg.mpr hα₁) _))⟩
    by_cases hx : x j ≤ cut
    · have hset : I.filter (fun i => (AxisTree.split j cut l r).predictPath (data i).1 =
          (AxisTree.split j cut l r).predictPath x) =
          L.filter (fun i => l.predictPath (data i).1 = l.predictPath x) := by
        ext i
        by_cases hi : (data i).1 j ≤ cut <;> simp [L, predictPath, hx, hi]
      simp only [hset]
      simpa only [predictPath, ite_eq_left hx, List.length_cons] using
        combine L (l.predictPath x).length _ hreg.1 hl (ihl hreg.2.2.1)
    · have hset : I.filter (fun i => (AxisTree.split j cut l r).predictPath (data i).1 =
          (AxisTree.split j cut l r).predictPath x) =
          R.filter (fun i => r.predictPath (data i).1 = r.predictPath x) := by
        ext i
        by_cases hi : (data i).1 j ≤ cut <;> simp [R, predictPath, hx, hi, not_le.mp]
      simp only [hset]
      simpa only [predictPath, ite_eq_right hx, List.length_cons] using
        combine R (r.predictPath x).length _ hreg.2.1 hr (ihr hreg.2.2.2)


/-- ECON Result (29.17 Wager and Athey asymptotic normality of honest random forests).
The volume of the between-points rectangle is the product of its side lengths. -/
theorem forestBetweenBox_volume {d : ℕ} (x y : Fin d → ℝ) :
    (volume : Measure (Fin d → ℝ)) (forestBetweenBox x y) =
      ENNReal.ofReal (∏ i, |x i-y i|) := by
  have hSet : forestBetweenBox x y = Icc (fun i => min (x i) (y i)) (fun i => max (x i) (y i)) := by
    ext z
    exact ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩, fun h i => ⟨h.1 i, h.2 i⟩⟩
  rw [hSet, Real.volume_Icc_pi]
  have he (i : Fin d) : max (x i) (y i) - min (x i) (y i) = |x i-y i| := by
    rcases le_total (x i) (y i) with h | h
    · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
  simp_rw [he]
  rw [← ENNReal.ofReal_prod_of_nonneg]
  exact fun i _ => abs_nonneg _

end Hansen_METRICS.Ch29
