import Hansen_METRICS.Ch29.HonestForestQueryMeasurability
import Hansen_METRICS.Ch29.HonestForestRoutePartition
import Hansen_METRICS.Ch29.HonestForestGeometry
import Hansen_METRICS.Ch29.HonestForestSplitExponential
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Data.List.OfFn

noncomputable section

open MeasureTheory Set ProbabilityTheory
open scoped Classical

namespace Hansen_METRICS.Ch29

/-- ECON Result (29.17 Wager and Athey asymptotic normality of honest random forests).
The training rule's ordered list of split coordinates and cutoffs along a query path. -/
def AxisTree.querySplits {d : ℕ} (x : Fin d → ℝ) : AxisTree d → List (Fin d × ℝ)
  | .leaf => []
  | .split j c l r => (j,c) :: if x j ≤ c then querySplits x l else querySplits x r

/-- ECON Result (29.17 Wager and Athey asymptotic normality of honest random forests).
The split history for a fixed sequence of branches, recoded to the information
used by the random split model. -/
def AxisTree.splitHistory {d : ℕ} : List Bool → AxisTree d → List (Fin d × ℝ)
  | [], _ => []
  | _ :: _, .leaf => []
  | b :: bs, .split j c l r => (j,c) :: splitHistory bs (if b then r else l)

/-- ECON Result (29.17 Wager and Athey asymptotic normality of honest random forests).
Read the next split coordinate at a fixed sequence of branches. -/
def AxisTree.splitNextAxis {d : ℕ} : List Bool → AxisTree d → Option (Fin d)
  | [], .split j _ _ _ => some j
  | [], .leaf => none
  | _ :: _, .leaf => none
  | b :: bs, .split _ _ l r => splitNextAxis bs (if b then r else l)

/-- ECON Result (29.17 Wager and Athey asymptotic normality of honest random forests).
The query records one coordinate and cutoff per branch. -/
theorem AxisTree.querySplits_length {d : ℕ} (x : Fin d → ℝ) (tree : AxisTree d) :
    (tree.querySplits x).length = (tree.predictPath x).length := by
  induction tree with
  | leaf => rfl
  | split j c l r hl hr =>
    by_cases h : x j ≤ c
    · simpa only [querySplits, predictPath, ite_eq_left h, List.length_cons] using congrArg Nat.succ hl
    · simpa only [querySplits, predictPath, ite_eq_right h, List.length_cons] using congrArg Nat.succ hr

/-- ECON Result (29.17 Wager and Athey asymptotic normality of honest random forests).
The fixed-branch history evaluated at the actual query prefix is the corresponding
prefix of the query's split history. -/
theorem AxisTree.splitHistory_take_predictPath {d : ℕ} (x : Fin d → ℝ) (tree : AxisTree d)
    (n : ℕ) : tree.splitHistory ((tree.predictPath x).take n) = (tree.querySplits x).take n := by
  induction tree generalizing n with
  | leaf => simp [splitHistory, predictPath, querySplits]
  | split j c l r hl hr =>
    cases n with
    | zero => rfl
    | succ n =>
      by_cases h : x j ≤ c
      · simp [querySplits, predictPath, h, splitHistory, hl]
      · simp [querySplits, predictPath, h, splitHistory, hr]

/-- ECON Result (29.17 Wager and Athey asymptotic normality of honest random forests).
The fixed-branch next-coordinate readout agrees with the actual coordinate at that
depth, including the absence of a split beyond the query leaf. -/
theorem AxisTree.splitNextAxis_take_predictPath {d : ℕ} (x : Fin d → ℝ) (tree : AxisTree d)
    (n : ℕ) :
    tree.splitNextAxis ((tree.predictPath x).take n) =
      ((tree.querySplits x)[n]?).map Prod.fst := by
  induction tree generalizing n with
  | leaf => simp [splitNextAxis, predictPath, querySplits]
  | split j c l r hl hr =>
    cases n with
    | zero => simp [splitNextAxis, querySplits]
    | succ n =>
      by_cases h : x j ≤ c
      · simp [querySplits, predictPath, h, splitNextAxis, hl]
      · simp [querySplits, predictPath, h, splitNextAxis, hr]

/-- ECON Result (29.17 Wager and Athey asymptotic normality of honest random forests).
The first n decisions along a query path, padded with false beyond its leaf. -/
def AxisTree.queryPrefix {d : ℕ} (x : Fin d → ℝ) : ℕ → AxisTree d → List Bool
  | 0, _ => []
  | n+1, .leaf => false :: List.replicate n false
  | n+1, .split j c l r =>
    if x j ≤ c then false :: queryPrefix x n l else true :: queryPrefix x n r

def forestBranchChecks {d : ℕ} (x : Fin d → ℝ) :
    List Bool → List (Fin d × ℝ) → Prop
  | [], _ => True
  | b :: bs, [] => b = false ∧ forestBranchChecks x bs []
  | b :: bs, (j,c) :: cs => b = decide (c < x j) ∧ forestBranchChecks x bs cs

/-- ECON Result (29.17 Wager and Athey asymptotic normality of honest random forests).
The event that a query follows a given branch can be read from the split
coordinates and cutoffs recorded along that branch. -/
theorem AxisTree.forestBranchChecks_iff_queryPrefix {d : ℕ} (x : Fin d → ℝ)
    (tree : AxisTree d) (p : List Bool) :
    forestBranchChecks x p (tree.splitHistory p) ↔ tree.queryPrefix x p.length = p := by
  induction p generalizing tree with
  | nil => simp [forestBranchChecks,queryPrefix]
  | cons b bs ih =>
    cases tree with
    | leaf =>
      have hl (p : List Bool) : (AxisTree.leaf : AxisTree d).splitHistory p = [] := by
        cases p <;> rfl
      have hq (n : ℕ) : (AxisTree.leaf : AxisTree d).queryPrefix x n = List.replicate n false := by
        cases n <;> simp [queryPrefix,List.replicate_succ]
      have hj := ih (AxisTree.leaf : AxisTree d)
      rw [hl,hq] at hj
      cases b <;> simp [forestBranchChecks,hl,hq,List.replicate_succ,hj]
    | split j c l r =>
      by_cases h : x j ≤ c
      · cases b <;>
          simp [forestBranchChecks,splitHistory,queryPrefix,h,not_lt.mpr h,ih]
      · cases b <;>
          simp [forestBranchChecks,splitHistory,queryPrefix,h,lt_of_not_ge h,ih]

/-- ECON Result (29.17 Wager and Athey asymptotic normality of honest random forests).
The number of decisions in the padded query prefix is its specified length. -/
theorem AxisTree.queryPrefix_length {d : ℕ} (x : Fin d → ℝ) (n : ℕ) (tree : AxisTree d) :
    (tree.queryPrefix x n).length = n := by
  induction n generalizing tree with
  | zero => simp [queryPrefix]
  | succ n ih =>
    cases tree with
    | leaf => simp [queryPrefix]
    | split j c l r =>
      by_cases h : x j ≤ c <;> simp [queryPrefix,h,ih]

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

private def forestSplitCode {d : ℕ} : Option (Fin d × ℝ) → ℝ × ℝ
  | none => (0,0)
  | some (j,c) => (j.val+1,c)

private def forestSplitGoesRight {d : ℕ} (x : Fin d → ℝ) (v : ℝ × ℝ) : Prop :=
  ∃ j : Fin d, v.1 = (j.val : ℝ)+1 ∧ v.2 < x j

private theorem measurableSet_forestSplitGoesRight {d : ℕ} (x : Fin d → ℝ) :
    MeasurableSet {v : ℝ × ℝ | forestSplitGoesRight x v} := by
  have he : {v : ℝ × ℝ | forestSplitGoesRight x v} =
      ⋃ j : Fin d, {v : ℝ × ℝ | v.1 = (j.val : ℝ)+1} ∩ {v : ℝ × ℝ | v.2 < x j} := by
    ext v
    simp [forestSplitGoesRight]
  rw [he]
  refine MeasurableSet.iUnion (fun j => ?_)
  exact ((measurableSet_singleton ((j.val : ℝ)+1)).preimage measurable_fst).inter
    ((measurableSet_Iio : MeasurableSet (Iio (x j))).preimage measurable_snd)

private theorem forestSplitGoesRight_code {d : ℕ} (x : Fin d → ℝ)
    (v : Option (Fin d × ℝ)) :
    forestSplitGoesRight x (forestSplitCode v) ↔
      (match v with | none => False | some (j,c) => c < x j) := by
  cases v with
  | none =>
    refine iff_false_intro (fun ⟨j,hj,_⟩ => ?_)
    change (0 : ℝ) = (j.val : ℝ)+1 at hj
    linarith only [hj, Nat.cast_nonneg (α := ℝ) j.val]
  | some u =>
    rcases u with ⟨j,c⟩
    refine ⟨?_,fun hc => ⟨j,rfl,hc⟩⟩
    rintro ⟨l,hl,hc⟩
    change (j.val : ℝ)+1 = (l.val : ℝ)+1 at hl
    change c < x l at hc
    have hjl : (j.val : ℝ) = l.val := add_right_cancel hl
    have h : j = l := Fin.ext (by exact_mod_cast hjl)
    simpa [h] using hc

private theorem forestBranchChecks_iff_index {d : ℕ} (x : Fin d → ℝ)
    (p : List Bool) (steps : List (Fin d × ℝ)) :
    forestBranchChecks x p steps ↔
      ∀ i, i < p.length → p[i]?.getD false =
        decide (forestSplitGoesRight x (forestSplitCode steps[i]?)) := by
  induction p generalizing steps with
  | nil => simp [forestBranchChecks]
  | cons b bs ih =>
    cases steps with
    | nil =>
      rw [forestBranchChecks,ih []]
      have hn : ¬ forestSplitGoesRight x (forestSplitCode none) := fun h =>
        (forestSplitGoesRight_code x none).mp h
      constructor
      · rintro ⟨hb,hrest⟩ i hi
        cases i with
        | zero => simpa [hn] using hb
        | succ i => simpa using hrest i (by simpa using hi)
      · intro h
        refine ⟨?_,fun i hi => ?_⟩
        · simpa [hn] using h 0 (by simp)
        · simpa using h (i+1) (by simpa using hi)
    | cons a steps =>
      rcases a with ⟨j,c⟩
      rw [forestBranchChecks,ih steps]
      have hc := forestSplitGoesRight_code x (some (j,c))
      constructor
      · rintro ⟨hb,hrest⟩ i hi
        cases i with
        | zero => simpa [hc] using hb
        | succ i => simpa using hrest i (by simpa using hi)
      · intro h
        refine ⟨?_,fun i hi => ?_⟩
        · simpa [hc] using h 0 (by simp)
        · simpa using h (i+1) (by simpa using hi)

/-- ECON Result (29.17 Wager and Athey asymptotic normality of honest random forests).
The real-valued coded coordinate and cutoff at a fixed branch step. -/
def forestFixedHistory {d : ℕ} (p : List Bool) (tree : AxisTree d) (i : ℕ) : ℝ × ℝ :=
  forestSplitCode (tree.splitHistory p)[i]?

/-- ECON Result (29.17 Wager and Athey asymptotic normality of honest random forests).
The event that the query takes a given padded route belongs to the sigma
algebra generated by the corresponding coded fixed-branch history. -/
theorem forest_queryPrefix_event_measurable {d : ℕ} {Ω : Type*}
    {m : MeasurableSpace Ω} (tree : Ω → AxisTree d) (x : Fin d → ℝ) (p : List Bool)
    (h : Measurable (fun ω => forestFixedHistory p (tree ω))) :
    MeasurableSet[m] {ω | (tree ω).queryPrefix x p.length = p} := by
  let check (i : Fin p.length) (ω : Ω) :=
    decide (forestSplitGoesRight x (forestFixedHistory p (tree ω) i.val))
  let S (i : Fin p.length) := {ω : Ω | check i ω = p[i.val]?.getD false}
  have hs (i : Fin p.length) : MeasurableSet[m] (S i) := by
    let branch := fun ω => forestFixedHistory p (tree ω) i.val
    have hBranch : Measurable branch := (measurable_pi_apply i.val).comp h
    have hRight : MeasurableSet[m] (branch ⁻¹' {v | forestSplitGoesRight x v}) :=
      (measurableSet_forestSplitGoesRight x).preimage hBranch
    cases hb : p[i.val]?.getD false with
    | false =>
      have he : S i = (branch ⁻¹' {v | forestSplitGoesRight x v})ᶜ := by
        ext ω
        change decide (forestSplitGoesRight x (branch ω)) = p[i.val]?.getD false ↔
          ¬ forestSplitGoesRight x (branch ω)
        rw [hb]
        simp
      exact he ▸ hRight.compl
    | true =>
      have he : S i = branch ⁻¹' {v | forestSplitGoesRight x v} := by
        ext ω
        change decide (forestSplitGoesRight x (branch ω)) = p[i.val]?.getD false ↔
          forestSplitGoesRight x (branch ω)
        rw [hb]
        simp
      exact he ▸ hRight
  have he : {ω | (tree ω).queryPrefix x p.length = p} = ⋂ i : Fin p.length, S i := by
    ext ω
    simp only [Set.mem_ofPred_eq,Set.mem_iInter,S]
    rw [← AxisTree.forestBranchChecks_iff_queryPrefix,
      forestBranchChecks_iff_index]
    constructor
    · intro h i
      exact (h i.val i.isLt).symm
    · intro h i hi
      exact (h ⟨i,hi⟩).symm
  rw [he]
  exact MeasurableSet.iInter hs

private def forestQueryRoute {d : ℕ} (x : Fin d → ℝ) (n : ℕ) (tree : AxisTree d) :
    Fin n → Bool :=
  fun i => (tree.queryPrefix x n)[i.val]'(by rw [tree.queryPrefix_length]; exact i.isLt)

private theorem forestQueryRoute_ofFn {d : ℕ} (x : Fin d → ℝ) (n : ℕ) (tree : AxisTree d) :
    List.ofFn (forestQueryRoute x n tree) = tree.queryPrefix x n := by
  apply List.ext_getElem
  · simp [tree.queryPrefix_length]
  · intro i hi hj
    simp [forestQueryRoute]

/-- ECON Result (29.17 Wager and Athey asymptotic normality of honest random forests).
The coded axis for the next split of a branch. Zero represents an inactive node. -/
def forestFixedNext {d : ℕ} (p : List Bool) (tree : AxisTree d) : ℝ :=
  match tree.splitNextAxis p with
  | none => 0
  | some j => (j.val : ℝ)+1

/-- ECON Result (29.17 Wager and Athey asymptotic normality of honest random forests).
The coded split history of the branch taken by the query up to the given depth. -/
def forestQueryHistory {d : ℕ} (x : Fin d → ℝ) (n : ℕ) (tree : AxisTree d) : ℕ → ℝ × ℝ :=
  forestFixedHistory (tree.queryPrefix x n) tree

/-- ECON Result (29.17 Wager and Athey asymptotic normality of honest random forests).
The coded next split of the branch taken by the query. -/
def forestQueryNext {d : ℕ} (x : Fin d → ℝ) (n : ℕ) (tree : AxisTree d) : ℝ :=
  forestFixedNext (tree.queryPrefix x n) tree

/-- ECON Result (29.17 Wager and Athey asymptotic normality of honest random forests).
The history and next split along the random query route are measurable. The
fixed-branch conditional lower bound for each coordinate transfers to the
query's history at that depth. -/
theorem forest_query_split_conditional_probability {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {d : ℕ}
    (tree : Ω → AxisTree d) (x : Fin d → ℝ) (n : ℕ) (j : Fin d) (p : ℝ)
    (hFixedHistory : ∀ b, Measurable (fun ω => forestFixedHistory b (tree ω)))
    (hFixedNext : ∀ b, Measurable (fun ω => forestFixedNext b (tree ω)))
    (hFixed : ∀ b,
      let H := fun ω => forestFixedHistory b (tree ω)
      let N := fun ω => forestFixedNext b (tree ω)
      let g := MeasurableSpace.comap H inferInstance
      ∀ᵐ ω ∂μ, p * μ[{u | N u ≠ 0}.indicator (fun _ => (1 : ℝ)) | g] ω ≤
        μ[{u | N u = (j.val : ℝ)+1}.indicator (fun _ => (1 : ℝ)) | g] ω) :
    let H := fun ω => forestQueryHistory x n (tree ω)
    let N := fun ω => forestQueryNext x n (tree ω)
    let m := MeasurableSpace.comap H inferInstance
    Measurable[mΩ, _] H ∧ Measurable[mΩ, _] N ∧ ∀ᵐ ω ∂μ,
      p * μ[{u | N u ≠ 0}.indicator (fun _ => (1 : ℝ)) | m] ω ≤
        μ[{u | N u = (j.val : ℝ)+1}.indicator (fun _ => (1 : ℝ)) | m] ω := by
  classical
  intro H N m
  let I := Fin n → Bool
  let route (ω : Ω) : I := forestQueryRoute x n (tree ω)
  let Hfixed (i : I) (ω : Ω) := forestFixedHistory (List.ofFn i) (tree ω)
  let Nfixed (i : I) (ω : Ω) := forestFixedNext (List.ofFn i) (tree ω)
  let g (i : I) := MeasurableSpace.comap (Hfixed i) inferInstance
  have hRouteEq (i : I) : {ω | route ω = i} =
      {ω | (tree ω).queryPrefix x (List.ofFn i).length = List.ofFn i} := by
    ext ω
    change route ω = i ↔ _
    rw [← List.ofFn_inj]
    simp [route,forestQueryRoute_ofFn]
  have hRoute (i : I) : MeasurableSet[g i] {ω | route ω = i} := by
    rw [hRouteEq]
    exact forest_queryPrefix_event_measurable tree x (List.ofFn i) (measurable_iff_comap_le.mpr le_rfl)
  have hLength (i : I) {ω : Ω} (hω : ω ∈ {ω | route ω = i}) :
      (tree ω).queryPrefix x n = List.ofFn i := by
    change route ω = i at hω
    rw [← hω]
    exact (forestQueryRoute_ofFn x n _).symm
  have hHeq (i : I) : EqOn H (Hfixed i) {ω | route ω = i} := by
    intro ω hω
    change forestFixedHistory ((tree ω).queryPrefix x n) (tree ω) = _
    rw [hLength i hω]
  have hNeq (i : I) : EqOn N (Nfixed i) {ω | route ω = i} := by
    intro ω hω
    change forestFixedNext ((tree ω).queryPrefix x n) (tree ω) = _
    rw [hLength i hω]
  have hg (i : I) : g i ≤ mΩ := (hFixedHistory (List.ofFn i)).comap_le
  have hRouteM (i : I) : @MeasurableSet Ω mΩ {ω | route ω = i} :=
    hg i _ (hRoute i)
  have hH : Measurable[mΩ, _] H :=
    forest_measurable_query_history (mΩ := mΩ) Hfixed (fun _ => hFixedHistory _) route hRouteM hHeq
  have hN : Measurable[mΩ, _] N :=
    forest_measurable_query_history (mΩ := mΩ) Nfixed (fun _ => hFixedNext _) route hRouteM hNeq
  refine ⟨hH,hN,?_⟩
  let a (M : Ω → ℝ) := {u | M u ≠ 0}.indicator (fun _ => (1 : ℝ))
  let b (M : Ω → ℝ) := {u | M u = (j.val : ℝ)+1}.indicator (fun _ => (1 : ℝ))
  have ha {M : Ω → ℝ} (hM : Measurable[mΩ, _] M) : Integrable (a M) μ :=
    (integrable_const (1 : ℝ)).indicator ((hM (measurableSet_singleton 0)).compl)
  have hb {M : Ω → ℝ} (hM : Measurable[mΩ, _] M) : Integrable (b M) μ :=
    (integrable_const (1 : ℝ)).indicator (hM (measurableSet_singleton ((j.val : ℝ)+1)))
  have hScaled : μ[p • a N | m] ≤ᵐ[μ] μ[b N | m] := by
    apply forest_condExp_inequality_on_routes (mΩ := mΩ) hH.comap_le g hg route
      (fun i s hs => forest_query_history_trace (measurable_iff_comap_le.mpr le_rfl) (hRoute i) (hHeq i) hs)
      ((ha hN).smul p) (hb hN) (fun i => p • a (Nfixed i)) (fun i => b (Nfixed i))
      (fun _ => (ha (hFixedNext _)).smul p) (fun _ => hb (hFixedNext _))
    · intro i ω hω
      have he : N ω = Nfixed i ω := hNeq i hω
      simp [a,Pi.smul_apply,indicator_apply,he]
    · intro i ω hω
      have he : N ω = Nfixed i ω := hNeq i hω
      simp [b,indicator_apply,he]
    · intro i
      filter_upwards [hFixed (List.ofFn i), condExp_smul (μ := μ) (m := g i) p (a (Nfixed i))]
        with ω hω hw
      rw [hw,Pi.smul_apply,smul_eq_mul]
      exact hω
  filter_upwards [hScaled,condExp_smul (μ := μ) (m := m) p (a N)] with ω hω hw
  rw [hw,Pi.smul_apply,smul_eq_mul] at hω
  exact hω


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

/-- ECON Result (29.17 Wager and Athey asymptotic normality of honest random forests).
Fixed-branch random split probabilities give an exponential lower-tail bound
for the split count on the actual query route, up to any depth it reaches
almost surely. -/
theorem forest_query_split_count_exponential {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
    (tree : Ω → AxisTree d) (x : Fin d → ℝ) (j : Fin d) {p r : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) (hr : 0 ≤ r) (hrp : r < p)
    (hFixedHistory : ∀ b, Measurable (fun ω => forestFixedHistory b (tree ω)))
    (hFixedNext : ∀ b, Measurable (fun ω => forestFixedNext b (tree ω)))
    (hFixed : ∀ b,
      let H := fun ω => forestFixedHistory b (tree ω)
      let N := fun ω => forestFixedNext b (tree ω)
      let g := MeasurableSpace.comap H inferInstance
      ∀ᵐ ω ∂μ, p * μ[{u | N u ≠ 0}.indicator (fun _ => (1 : ℝ)) | g] ω ≤
        μ[{u | N u = (j.val : ℝ)+1}.indicator (fun _ => (1 : ℝ)) | g] ω) :
    ∃ ρ ∈ Ico (0 : ℝ) 1, ∀ n : ℕ,
      (∀ᵐ ω ∂μ, n ≤ ((tree ω).querySplits x).length) →
      μ.real {ω | (((Finset.range n).filter fun i =>
        forestQueryNext x i (tree ω) = (j.val : ℝ)+1).card : ℝ) ≤ r*n} ≤ ρ^n := by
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
  obtain ⟨ρ,hρ,hTail⟩ := forest_adapted_split_count_exponential F D hMeasD hp hr hrp hCond
  refine ⟨ρ,hρ,?_⟩
  intro n hn
  apply le_trans ?_ (hTail n)
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [hn] with ω hω hcount
  refine le_trans ?_ hcount
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter] at hi ⊢
  obtain ⟨hi,hDi⟩ := hi
  refine ⟨hi,?_⟩
  have hNZ : ω ∈ A i :=
    forestQueryNext_nonzero_of_lt x (tree ω) ((Finset.mem_range.mp hi).trans_le hω)
  have hCi : ω ∈ C i := by simpa [D,hNZ] using hDi
  exact hCi

end Hansen_METRICS.Ch29
