import Hansen_METRICS.Ch29.HonestForestAdaptiveRoute
import Hansen_METRICS.Ch29.HonestForestAdaptedSplits
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

noncomputable section

open Filter MeasureTheory Set ProbabilityTheory
open scoped Classical BigOperators

namespace Hansen_METRICS.Ch29
private theorem AxisTree.splitHistory_queryPrefix {d : ℕ} (x : Fin d → ℝ)
    (tree : AxisTree d) (n : ℕ) :
    tree.splitHistory (tree.queryPrefix x n) = (tree.querySplits x).take n := by
  induction n generalizing tree with
  | zero => rfl
  | succ n ih =>
    cases tree with
    | leaf => simp [queryPrefix, splitHistory, querySplits]
    | split j c l r =>
      by_cases h : x j ≤ c <;> simp [queryPrefix, splitHistory, querySplits,h,ih]

private theorem AxisTree.splitNextAxis_queryPrefix {d : ℕ} (x : Fin d → ℝ)
    (tree : AxisTree d) (n : ℕ) :
    tree.splitNextAxis (tree.queryPrefix x n) = ((tree.querySplits x)[n]?).map Prod.fst := by
  induction n generalizing tree with
  | zero =>
    cases tree <;> simp [queryPrefix,splitNextAxis,querySplits]
  | succ n ih =>
    cases tree with
    | leaf => simp [queryPrefix,splitNextAxis,querySplits]
    | split j c l r =>
      by_cases h : x j ≤ c <;> simp [queryPrefix,splitNextAxis,querySplits,h,ih]

private theorem forestQueryHistory_truncate {d : ℕ} (x : Fin d → ℝ) (tree : AxisTree d)
    {n k : ℕ} (hnk : n ≤ k) (i : ℕ) :
    forestQueryHistory x n tree i =
      if i < n then forestQueryHistory x k tree i else (0,0) := by
  simp only [forestQueryHistory,forestFixedHistory,AxisTree.splitHistory_queryPrefix]
  by_cases hi : i < n
  · rw [ite_eq_left hi,List.getElem?_take_of_lt hi,List.getElem?_take_of_lt (hi.trans_le hnk)]
  · rw [ite_eq_right hi,List.getElem?_take_eq_none (Nat.le_of_not_gt hi)]
    rfl

private theorem forestQueryHistory_next {d : ℕ} (x : Fin d → ℝ) (tree : AxisTree d) (n : ℕ) :
    (forestQueryHistory x (n+1) tree n).1 = forestQueryNext x n tree := by
  simp only [forestQueryHistory,forestFixedHistory,AxisTree.splitHistory_queryPrefix,
    List.getElem?_take_of_succ,forestQueryNext,forestFixedNext,AxisTree.splitNextAxis_queryPrefix]
  cases (tree.querySplits x)[n]? <;> rfl

private theorem forestQueryNext_nonzero_of_lt {d : ℕ} (x : Fin d → ℝ) (tree : AxisTree d)
    {i : ℕ} (hi : i < (tree.querySplits x).length) :
    forestQueryNext x i tree ≠ 0 := by
  simp only [forestQueryNext,forestFixedNext,AxisTree.splitNextAxis_queryPrefix,
    List.getElem?_eq_getElem hi,Option.map_some]
  positivity


/-- Number of visits to one coordinate among the first n decisions of the actual query. -/
def forestQueryAxisCount {d : ℕ} (tree : AxisTree d) (x : Fin d → ℝ) (n : ℕ) (j : Fin d) : ℕ :=
  ((Finset.range n).filter fun i => forestQueryNext x i tree = (j.val : ℝ)+1).card

/-- ECON Result (29.17). The expected multiplicative width penalty is bounded
on the actual randomized route. Inactive steps count as successes while
forming the filtration, and then disappear when the route reaches depth n. -/
theorem forest_query_split_width_moment {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
    (tree : Ω → AxisTree d) (x : Fin d → ℝ) (j : Fin d) {p q : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1)
    (hFixedHistory : ∀ b, Measurable (fun ω => forestFixedHistory b (tree ω)))
    (hFixedNext : ∀ b, Measurable (fun ω => forestFixedNext b (tree ω)))
    (hFixed : ∀ b,
      let H := fun ω => forestFixedHistory b (tree ω)
      let N := fun ω => forestFixedNext b (tree ω)
      let g := MeasurableSpace.comap H inferInstance
      ∀ᵐ ω ∂μ, p * μ[{u | N u ≠ 0}.indicator (fun _ => (1 : ℝ)) | g] ω ≤
        μ[{u | N u = (j.val : ℝ)+1}.indicator (fun _ => (1 : ℝ)) | g] ω)
    (n : ℕ) (hn : ∀ᵐ ω ∂μ, n ≤ ((tree ω).querySplits x).length) :
    (∫ ω, q ^ forestQueryAxisCount (tree ω) x n j ∂μ) ≤ (1-(1-q)*p)^n := by
  classical
  let H (n : ℕ) (ω : Ω) := forestQueryHistory x n (tree ω)
  let N (n : ℕ) (ω : Ω) := forestQueryNext x n (tree ω)
  have hLocal (n : ℕ) := forest_query_split_conditional_probability (μ := μ)
    tree x n j p hFixedHistory hFixedNext hFixed
  have hHM (n : ℕ) : Measurable (H n) := (hLocal n).1
  have hNM (n : ℕ) : Measurable (N n) := (hLocal n).2.1
  let F : Filtration ℕ mΩ :=
    { seq := fun n => MeasurableSpace.comap (H n) inferInstance
      mono' := by
        intro n k hnk
        apply measurable_iff_comap_le.mp
        show Measurable[MeasurableSpace.comap (H k) inferInstance, _] (H n)
        let trunc (v : ℕ → ℝ × ℝ) (i : ℕ) := if i < n then v i else (0,0)
        have hTrunc : Measurable trunc := by
          apply Measurable.of_eval
          intro i
          by_cases hi : i < n
          · simpa [trunc,hi] using (measurable_pi_apply i :
              Measurable (fun v : ℕ → ℝ × ℝ => v i))
          · simp [trunc,hi]
        have hEq : H n = trunc ∘ H k := by
          funext ω i
          exact forestQueryHistory_truncate x _ hnk i
        rw [hEq]
        exact hTrunc.comp (measurable_iff_comap_le.mpr le_rfl)
      le' := fun n => (hHM n).comap_le }
  let A (i : ℕ) : Set Ω := {ω | N i ω ≠ 0}
  let C (i : ℕ) : Set Ω := {ω | N i ω = (j.val : ℝ)+1}
  let D (i : ℕ) := (A i)ᶜ ∪ C i
  have hCA (i : ℕ) : C i ⊆ A i := by
    intro ω hω
    change N i ω = (j.val : ℝ)+1 at hω
    change N i ω ≠ 0
    rw [hω]
    positivity
  have hCond (i : ℕ) : ∀ᵐ ω ∂μ,
      p ≤ μ[(D i).indicator (fun _ => (1 : ℝ)) | F i] ω :=
    forest_padded_split_probability (F.le i) ((hNM i (measurableSet_singleton 0)).compl)
      (hNM i (measurableSet_singleton ((j.val : ℝ)+1))) (hCA i) hp.2 (hLocal i).2.2
  have hMeasD (i : ℕ) : MeasurableSet[F (i+1)] (D i) := by
    have hNext : Measurable[F (i+1), _] (N i) := by
      have he : N i = (fun v : ℕ → ℝ × ℝ => (v i).1) ∘ H (i+1) := by
        funext ω
        exact (forestQueryHistory_next x (tree ω) i).symm
      rw [he]
      exact (measurable_fst.comp (measurable_pi_apply i)).comp (measurable_iff_comap_le.mpr le_rfl)
    exact ((hNext (measurableSet_singleton 0)).compl.compl).union
      (hNext (measurableSet_singleton ((j.val : ℝ)+1)))

  let X (i : ℕ) := (D i).indicator (fun _ => (1 : ℝ))
  have hXm (i : ℕ) : StronglyMeasurable[F (i+1)] (X i) :=
    (measurable_const.indicator (hMeasD i)).stronglyMeasurable
  have hUnit (i : ℕ) (ω : Ω) : X i ω ∈ Icc (0 : ℝ) 1 := by
    by_cases hω : ω ∈ D i <;> simp [X, hω]
  have hProd := forest_adapted_split_product_moment F X hXm hUnit hp hq hCond n
  have hEq : (fun ω => q ^ forestQueryAxisCount (tree ω) x n j) =ᵐ[μ]
      (fun ω => ∏ i ∈ Finset.range n, (1 - (1-q)*X i ω)) := by
    filter_upwards [hn] with ω hω
    have hFactor (i : ℕ) (hi : i ∈ Finset.range n) :
        1 - (1-q)*X i ω = if N i ω = (j.val : ℝ)+1 then q else 1 := by
      have hA : ω ∈ A i :=
        forestQueryNext_nonzero_of_lt x (tree ω) ((Finset.mem_range.mp hi).trans_le hω)
      by_cases hC : N i ω = (j.val : ℝ)+1 <;> simp [X, D, C, hA, hC]
    rw [Finset.prod_congr rfl hFactor, ← Finset.prod_filter, Finset.prod_const]
    rfl
  rw [integral_congr_ae hEq]
  exact hProd


theorem forest_queryAxisCount_split {d : ℕ} (axis j : Fin d) (c : ℝ)
    (l r : AxisTree d) (x : Fin d → ℝ) (n : ℕ) :
    forestQueryAxisCount (.split axis c l r) x (n+1) j =
      (if axis = j then 1 else 0) +
        forestQueryAxisCount (if x axis ≤ c then l else r) x n j := by
  classical
  have h0 : forestQueryNext x 0 (.split axis c l r) = (axis.val : ℝ)+1 := rfl
  have hs (i : ℕ) :
      forestQueryNext x (i+1) (.split axis c l r) =
        forestQueryNext x i (if x axis ≤ c then l else r) := by
    by_cases h : x axis ≤ c <;> simp [forestQueryNext, forestFixedNext,
      AxisTree.queryPrefix, AxisTree.splitNextAxis, h]
  have hc : ((axis.val : ℝ)+1 = (j.val : ℝ)+1) ↔ axis = j := by
    rw [add_left_inj, Nat.cast_inj]
    exact Fin.val_inj
  have hSum (t : AxisTree d) (m : ℕ) : forestQueryAxisCount t x m j =
      ∑ i ∈ Finset.range m, if forestQueryNext x i t = (j.val : ℝ)+1 then 1 else 0 :=
    (Finset.sum_boole (R := ℕ) _ _).symm
  rw [hSum, hSum]
  rw [Finset.sum_range_succ']
  simp only [h0, hs, hc, Nat.add_comm]

end Hansen_METRICS.Ch29
