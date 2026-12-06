import Hansen_METRICS.Ch29.HonestForestCubeOccupancy
import Hansen_METRICS.Ch29.HonestForestAdaptiveRouteMoment
import Hansen_METRICS.Ch29.HonestForestWidthContraction

noncomputable section

open MeasureTheory Set
open scoped Classical BigOperators

namespace Hansen_METRICS.Ch29

private structure ForestCubeCell (d : ℕ) where
  lower : Fin d → ℝ
  upper : Fin d → ℝ
  region : Set (Fin d → ℝ)
  lower_mem : lower ∈ Icc (0 : Fin d → ℝ) 1
  upper_mem : upper ∈ Icc (0 : Fin d → ℝ) 1
  ordered : lower ≤ upper
  inward : forestOpenBox lower upper ⊆ region
  outward : region ⊆ Icc lower upper

private def ForestCubeCell.unitCube (d : ℕ) : ForestCubeCell d where
  lower := 0
  upper := 1
  region := Icc 0 1
  lower_mem := ⟨le_rfl, zero_le_one⟩
  upper_mem := ⟨zero_le_one, le_rfl⟩
  ordered := zero_le_one
  inward := fun _ hz => ⟨fun i => (hz i (mem_univ i)).1.le,
    fun i => (hz i (mem_univ i)).2.le⟩
  outward := Subset.rfl

private def ForestCubeCell.left {d : ℕ} (B : ForestCubeCell d) (j : Fin d) (c : ℝ)
    (hc : c ∈ Icc (B.lower j) (B.upper j)) : ForestCubeCell d where
  lower := B.lower
  upper := Function.update B.upper j c
  region := B.region ∩ {z | z j ≤ c}
  lower_mem := B.lower_mem
  upper_mem := by
    constructor <;> intro i <;> by_cases hi : i = j
    · subst i
      simpa using (B.lower_mem.1 j).trans hc.1
    · simpa [Function.update_of_ne hi] using B.upper_mem.1 i
    · subst i
      simpa using hc.2.trans (B.upper_mem.2 j)
    · simpa [Function.update_of_ne hi] using B.upper_mem.2 i
  ordered := by
    intro i
    by_cases hi : i = j
    · subst i
      simpa using hc.1
    · simpa [Function.update_of_ne hi] using B.ordered i
  inward := by
    intro z hz
    have hCut : z j < c := by simpa using (hz j (mem_univ j)).2
    refine ⟨B.inward ?_, hCut.le⟩
    intro i _
    refine ⟨(hz i (mem_univ i)).1, ?_⟩
    by_cases hi : i = j
    · subst i
      exact hCut.trans_le hc.2
    · simpa [Function.update_of_ne hi] using (hz i (mem_univ i)).2
  outward := by
    intro z hz
    have hb := B.outward hz.1
    refine ⟨hb.1, ?_⟩
    intro i
    by_cases hi : i = j
    · subst i
      simpa using hz.2
    · simpa [Function.update_of_ne hi] using hb.2 i

private def ForestCubeCell.right {d : ℕ} (B : ForestCubeCell d) (j : Fin d) (c : ℝ)
    (hc : c ∈ Icc (B.lower j) (B.upper j)) : ForestCubeCell d where
  lower := Function.update B.lower j c
  upper := B.upper
  region := B.region ∩ {z | c < z j}
  lower_mem := by
    constructor <;> intro i <;> by_cases hi : i = j
    · subst i
      simpa using (B.lower_mem.1 j).trans hc.1
    · simpa [Function.update_of_ne hi] using B.lower_mem.1 i
    · subst i
      simpa using hc.2.trans (B.upper_mem.2 j)
    · simpa [Function.update_of_ne hi] using B.lower_mem.2 i
  upper_mem := B.upper_mem
  ordered := by
    intro i
    by_cases hi : i = j
    · subst i
      simpa using hc.2
    · simpa [Function.update_of_ne hi] using B.ordered i
  inward := by
    intro z hz
    have hCut : c < z j := by simpa using (hz j (mem_univ j)).1
    refine ⟨B.inward ?_, hCut⟩
    intro i _
    refine ⟨?_, (hz i (mem_univ i)).2⟩
    by_cases hi : i = j
    · subst i
      exact hc.1.trans_lt hCut
    · simpa [Function.update_of_ne hi] using (hz i (mem_univ i)).1
  outward := by
    intro z hz
    have hb := B.outward hz.1
    refine ⟨?_, hb.2⟩
    intro i
    by_cases hi : i = j
    · subst i
      simpa using hz.2.le
    · simpa [Function.update_of_ne hi] using hb.1 i

private def ForestCubeCell.width {d : ℕ} (B : ForestCubeCell d) (i : Fin d) : ℝ :=
  B.upper i - B.lower i

/-- The population contraction factor when the grid relative error is ε. -/
def forestGridContraction (α ε : ℝ) : ℝ := (1-α)*(1+ε)^2/(1-ε)^2

private theorem ForestCubeCell.width_contracts {J : Type*} {d m : ℕ} (hm : 0 < m)
    (U : Finset J) (X : J → Fin d → ℝ) {α p₀ ε : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (hp₀ : 0 < p₀)
    (hMesh : 2/(m:ℝ) ≤ p₀) (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hDelta : 2*(d:ℝ)/(m:ℝ) ≤ ε*p₀) (hGood : ¬ ForestGridBad (m := m) U X p₀ ε)
    (B B' : ForestCubeCell d) (j : Fin d) (hSame : ∀ i, i ≠ j → B'.width i = B.width i)
    (hLarge : ∀ C ∈ ({B,B'} : Set (ForestCubeCell d)),
      (1+ε)*(U.card:ℝ)*(p₀+2*(2*(d:ℝ)/(m:ℝ))) < forestOccupancyCount U X C.region)
    (hSplit : forestOccupancyCount U X B'.region ≤
      (1-α)*forestOccupancyCount U X B.region) :
    B'.width j ≤ forestGridContraction α ε * B.width j := by
  let N : ℝ := U.card
  let p (C : ForestCubeCell d) := (volume : Measure (Fin d → ℝ)).real (Icc C.lower C.upper)
  let K (C : ForestCubeCell d) := forestOccupancyCount U X C.region
  have h (C : ForestCubeCell d) (hC : C ∈ ({B,B'} : Set (ForestCubeCell d))) :
      0 < p C ∧ (1-ε)^2*N*p C ≤ K C ∧ K C ≤ (1+ε)^2*N*p C :=
    forest_cube_good_grid_occupancy_relative hm U X hp₀ hMesh hε hDelta hGood
      C.lower_mem C.upper_mem C.ordered C.region C.inward C.outward (hLarge C hC)
  have hB := h B (by simp)
  have hB' := h B' (by simp)
  have hN : 0 < N := by
    by_contra! hn
    have h0 : U = ∅ := Finset.card_eq_zero.mp (Nat.cast_eq_zero.mp
      (le_antisymm hn (Nat.cast_nonneg U.card)))
    have hL := hLarge B (by simp)
    simp [h0, forestOccupancyCount] at hL
  have hCross : ((1-ε)^2*N)*p B' ≤ (1-α)*(((1+ε)^2*N)*p B) := by
    calc
      _ ≤ K B' := hB'.2.1
      _ ≤ (1-α)*K B := hSplit
      _ ≤ _ := mul_le_mul_of_nonneg_left hB.2.2 (sub_nonneg.mpr hα.2.le)
  have hOne : 0 < 1-ε := sub_pos.mpr hε.2
  have hP : p B' ≤ forestGridContraction α ε * p B := by
    refine le_of_mul_le_mul_left (hCross.trans_eq ?_) (mul_pos (pow_pos hOne 2) hN)
    unfold forestGridContraction
    field_simp [hOne.ne']
  have hp (C : ForestCubeCell d) : p C = ∏ i, C.width i :=
    Real.volume_Icc_pi_toReal C.ordered
  rw [hp, hp] at hP
  exact forest_split_width_le_of_volume_le j B.width B'.width
    (fun i => hB.1.trans_le (forest_cube_box_volume_le_width B.lower_mem B.upper_mem B.ordered i))
    hSame hP

private theorem forest_node_count_eq {d s : ℕ} (U I : Finset (Fin s))
    (X : Fin s → Fin d → ℝ) (B : ForestCubeCell d)
    (hI : I = U.filter fun i => X i ∈ B.region) :
    forestOccupancyCount U X B.region = (I.card : ℝ) := by
  rw [forestOccupancyCount_eq_card_filter, hI]

private theorem forest_regular_child_counts {d s : ℕ} {α : ℝ} {k : ℕ}
    (data : Fin s → (Fin d → ℝ) × ℝ) (I : Finset (Fin s))
    (j : Fin d) (c : ℝ) (l r : AxisTree d)
    (hReg : (AxisTree.split j c l r).regular data α k I) :
    let Il := I.filter fun i => (data i).1 j ≤ c
    let Ir := I.filter fun i => c < (data i).1 j
    (α*(I.card:ℝ) ≤ Il.card ∧ (Il.card:ℝ) ≤ (1-α)*I.card) ∧
    (α*(I.card:ℝ) ≤ Ir.card ∧ (Ir.card:ℝ) ≤ (1-α)*I.card) := by
  intro Il Ir
  have hSum : (Il.card:ℝ) + Ir.card = I.card := by
    exact_mod_cast (show Il.card + Ir.card = I.card from by
      simp only [Il, Ir, ← not_le]
      exact Finset.card_filter_add_card_filter_not _)
  exact ⟨⟨hReg.1, by linarith only [hSum,hReg.2.1]⟩,⟨hReg.2.1, by linarith only [hSum,hReg.1]⟩⟩


private theorem AxisTree.regular_prefix_cube_widths_aux {d s m k : ℕ} {α p₀ ε : ℝ}
    (hm : 0 < m) (hα : α ∈ Ioo (0 : ℝ) 1) (hp₀ : 0 < p₀)
    (hMesh : 2/(m:ℝ) ≤ p₀) (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hDelta : 2*(d:ℝ)/(m:ℝ) ≤ ε*p₀) (U : Finset (Fin s))
    (data : Fin s → (Fin d → ℝ) × ℝ) (x : Fin d → ℝ)
    (hGood : ¬ ForestGridBad (m := m) U (fun i => (data i).1) p₀ ε)
    (tree : AxisTree d) (B : ForestCubeCell d) (I : Finset (Fin s))
    (hxB : x ∈ B.region) (hI : I = U.filter fun i => (data i).1 ∈ B.region)
    (hReg : tree.regular data α k I) (n : ℕ) (hn : n ≤ (tree.querySplits x).length)
    (hLarge : (1+ε)*(U.card:ℝ)*(p₀+2*(2*(d:ℝ)/(m:ℝ))) < α^n*(I.card:ℝ)) :
    ∃ lo hi : Fin d → ℝ,
      (∀ y ∈ B.region, tree.predictPath y = tree.predictPath x → y ∈ Icc lo hi) ∧
      (∀ j, hi j - lo j ≤ forestGridContraction α ε ^ forestQueryAxisCount tree x n j * B.width j) := by
  classical
  let G := (1+ε)*(U.card:ℝ)*(p₀+2*(2*(d:ℝ)/(m:ℝ)))
  let X (i : Fin s) := (data i).1
  let θ := forestGridContraction α ε
  have hG : 0 ≤ G := by
    dsimp only [G]
    apply mul_nonneg (mul_nonneg (by linarith only [hε.1]) (Nat.cast_nonneg _))
    positivity
  have hθ : 0 ≤ θ := by
    unfold θ forestGridContraction
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hα.2.le) (sq_nonneg _)) (sq_nonneg _)
  induction tree generalizing n B I with
  | leaf =>
    have hn' : n = 0 := by simpa [querySplits] using hn
    subst n
    refine ⟨B.lower, B.upper, fun y hy _ => B.outward hy, ?_⟩
    intro j
    simp [forestQueryAxisCount, ForestCubeCell.width]
  | split axis c l r ihl ihr =>
    cases n with
    | zero =>
      refine ⟨B.lower, B.upper, fun y hy _ => B.outward hy, ?_⟩
      intro j
      simp [forestQueryAxisCount, ForestCubeCell.width]
    | succ n =>
      let Il := I.filter fun i => X i axis ≤ c
      let Ir := I.filter fun i => c < X i axis
      have hcL : α*(I.card:ℝ) ≤ Il.card ∧ (Il.card:ℝ) ≤ (1-α)*I.card :=
        (forest_regular_child_counts data I axis c l r hReg).1
      have hcR : α*(I.card:ℝ) ≤ Ir.card ∧ (Ir.card:ℝ) ≤ (1-α)*I.card :=
        (forest_regular_child_counts data I axis c l r hReg).2
      have hCard : (0 : ℝ) < I.card := by
        by_contra! h
        exact hLarge.not_ge (le_trans (mul_nonpos_of_nonneg_of_nonpos
          (pow_nonneg hα.1.le _) h) hG)
      have hK : G < (I.card:ℝ) := hLarge.trans_le
        (mul_le_of_le_one_left hCard.le (pow_le_one₀ hα.1.le hα.2.le))
      have hBounds (i : Fin s) (hi : i ∈ I) : X i ∈ Icc B.lower B.upper := by
        have hi' : i ∈ U.filter (fun i => X i ∈ B.region) := hI ▸ hi
        exact B.outward (Finset.mem_filter.mp hi').2
      obtain ⟨iL, hiL⟩ := Finset.card_pos.mp
        (Nat.cast_pos.mp ((mul_pos hα.1 hCard).trans_le hcL.1))
      obtain ⟨iR, hiR⟩ := Finset.card_pos.mp
        (Nat.cast_pos.mp ((mul_pos hα.1 hCard).trans_le hcR.1))
      obtain ⟨hiL', hLeft⟩ := Finset.mem_filter.mp hiL
      obtain ⟨hiR', hRight⟩ := Finset.mem_filter.mp hiR
      have hc : c ∈ Icc (B.lower axis) (B.upper axis) :=
        ⟨(hBounds iL hiL').1 axis |>.trans hLeft,
          hRight.le.trans ((hBounds iR hiR').2 axis)⟩
      let bl := B.left axis c hc
      let br := B.right axis c hc
      let B' := if x axis ≤ c then bl else br
      let I' := if x axis ≤ c then Il else Ir
      let t := if x axis ≤ c then l else r
      have hI' : I' = U.filter fun i => X i ∈ B'.region := by
        by_cases hx : x axis ≤ c
        · simp only [I', B', ite_eq_left hx]
          ext i
          simp [Il, hI, bl, ForestCubeCell.left, X, and_assoc]
        · simp only [I', B', ite_eq_right hx]
          ext i
          simp [Ir, hI, br, ForestCubeCell.right, X, and_assoc]
      have hxB' : x ∈ B'.region := by
        by_cases hx : x axis ≤ c
        · simpa [B', hx] using (show x ∈ bl.region from ⟨hxB,hx⟩)
        · simpa [B', hx] using (show x ∈ br.region from ⟨hxB, lt_of_not_ge hx⟩)
      have hSame (j : Fin d) (hj : j ≠ axis) : B'.width j = B.width j := by
        by_cases hx : x axis ≤ c
        · simp [B', hx, bl, ForestCubeCell.left, ForestCubeCell.width, Function.update_of_ne hj]
        · simp [B', hx, br, ForestCubeCell.right, ForestCubeCell.width, Function.update_of_ne hj]
      have hCounts : α*(I.card:ℝ) ≤ I'.card ∧ (I'.card:ℝ) ≤ (1-α)*I.card := by
        by_cases hx : x axis ≤ c
        · simpa only [I', ite_eq_left hx] using hcL
        · simpa only [I', ite_eq_right hx] using hcR
      have hK' : G < α^n*(I'.card:ℝ) := hLarge.trans_le (by
        rw [pow_succ, mul_assoc]
        exact mul_le_mul_of_nonneg_left hCounts.1 (pow_nonneg hα.1.le _))
      have hK'₀ : G < (I'.card:ℝ) := hK'.trans_le
        (mul_le_of_le_one_left (Nat.cast_nonneg _) (pow_le_one₀ hα.1.le hα.2.le))
      have hStep : B'.width axis ≤ θ*B.width axis := by
        apply ForestCubeCell.width_contracts hm U X hα hp₀ hMesh hε hDelta hGood B B' axis hSame
        · intro C hC
          simp only [mem_insert_iff, mem_singleton_iff] at hC
          rcases hC with hC | hC
          · rw [hC, forest_node_count_eq U I X B hI]
            exact hK
          · rw [hC, forest_node_count_eq U I' X B' hI']
            exact hK'₀
        · rw [forest_node_count_eq U I X B hI, forest_node_count_eq U I' X B' hI']
          exact hCounts.2
      have hn' : n ≤ (t.querySplits x).length := by
        by_cases hx : x axis ≤ c <;> simpa [t, AxisTree.querySplits, hx] using hn
      have hEx : ∃ lo hi : Fin d → ℝ,
          (∀ y ∈ B'.region, t.predictPath y = t.predictPath x → y ∈ Icc lo hi) ∧
          ∀ j, hi j - lo j ≤ θ^forestQueryAxisCount t x n j * B'.width j := by
        by_cases hx : x axis ≤ c
        · rw [show t = l by simp [t, hx]]
          exact ihl B' I' hxB' hI' (by simpa only [I', ite_eq_left hx] using hReg.2.2.1)
            n (by simpa only [t, ite_eq_left hx] using hn') hK'
        · rw [show t = r by simp [t, hx]]
          exact ihr B' I' hxB' hI' (by simpa only [I', ite_eq_right hx] using hReg.2.2.2)
            n (by simpa only [t, ite_eq_right hx] using hn') hK'
      obtain ⟨lo,hi,hLeaf,hWidth⟩ := hEx
      refine ⟨lo,hi,?_,?_⟩
      · intro y hy hPath
        by_cases hx : x axis ≤ c <;> by_cases hy' : y axis ≤ c
        · exact hLeaf y (by simpa [B', hx, bl, ForestCubeCell.left] using ⟨hy,hy'⟩)
            (by simpa [t, predictPath, hx, hy'] using hPath)
        · simp [predictPath, hx, hy'] at hPath
        · simp [predictPath, hx, hy'] at hPath
        · exact hLeaf y (by simpa [B', hx, br, ForestCubeCell.right] using ⟨hy,lt_of_not_ge hy'⟩)
            (by simpa [t, predictPath, hx, hy'] using hPath)
      · intro j
        rw [forest_queryAxisCount_split]
        change hi j-lo j ≤ θ^((if axis = j then 1 else 0) + forestQueryAxisCount t x n j)*B.width j
        by_cases hj : j = axis
        · subst j
          simp only [ite_true, pow_add, pow_one]
          calc
            _ ≤ θ^forestQueryAxisCount t x n axis*B'.width axis := hWidth axis
            _ ≤ θ^forestQueryAxisCount t x n axis*(θ*B.width axis) :=
              mul_le_mul_of_nonneg_left hStep (pow_nonneg hθ _)
            _ = _ := by ring
        · simp only [ite_eq_right (Ne.symm hj), zero_add]
          rw [← hSame j hj]
          exact hWidth j

/-- ECON Result (29.17). On the uniform occupancy event, the actual regular
query route bounds the coordinatewise distance of every point in its terminal
leaf by a geometric factor raised to its number of prefix splits. -/
theorem AxisTree.regular_prefix_cube_distance {d s m k : ℕ} {α p₀ ε : ℝ}
    (hm : 0 < m) (hα : α ∈ Ioo (0 : ℝ) 1) (hp₀ : 0 < p₀)
    (hMesh : 2/(m:ℝ) ≤ p₀) (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hDelta : 2*(d:ℝ)/(m:ℝ) ≤ ε*p₀) (U : Finset (Fin s))
    (data : Fin s → (Fin d → ℝ) × ℝ) (x : Fin d → ℝ)
    (hCube : ∀ i ∈ U, (data i).1 ∈ Icc (0 : Fin d → ℝ) 1)
    (hx : x ∈ Icc (0 : Fin d → ℝ) 1)
    (hGood : ¬ ForestGridBad (m := m) U (fun i => (data i).1) p₀ ε)
    (tree : AxisTree d) (hReg : tree.regular data α k U)
    (n : ℕ) (hn : n ≤ (tree.querySplits x).length)
    (hLarge : (1+ε)*(U.card:ℝ)*(p₀+2*(2*(d:ℝ)/(m:ℝ))) < α^n*(U.card:ℝ)) :
    ∀ y ∈ Icc (0 : Fin d → ℝ) 1, tree.predictPath y = tree.predictPath x → ∀ j,
      |y j-x j| ≤ forestGridContraction α ε ^ forestQueryAxisCount tree x n j := by
  let B := ForestCubeCell.unitCube d
  have hU : U = U.filter fun i => (data i).1 ∈ B.region := by
    ext i
    exact ⟨fun hi => Finset.mem_filter.mpr ⟨hi, hCube i hi⟩, fun hi => (Finset.mem_filter.mp hi).1⟩
  obtain ⟨lo,hi,hLeaf,hWidth⟩ := tree.regular_prefix_cube_widths_aux hm hα hp₀ hMesh hε hDelta
    U data x hGood B U hx hU hReg n hn hLarge
  intro y hy hyPath j
  have hx' := hLeaf x hx rfl
  have hy' := hLeaf y hy hyPath
  have hDist : |y j-x j| ≤ hi j-lo j := abs_le.mpr
    ⟨by linarith only [hy'.1 j, hx'.2 j], by linarith only [hy'.2 j, hx'.1 j]⟩
  exact hDist.trans (by simpa [B, ForestCubeCell.unitCube, ForestCubeCell.width] using hWidth j)

end Hansen_METRICS.Ch29
