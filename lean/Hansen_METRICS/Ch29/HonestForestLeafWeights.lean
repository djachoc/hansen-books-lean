import Hansen_METRICS.Ch29.HonestForestGeometry
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section

open Filter MeasureTheory
open scoped Classical Topology

namespace Hansen_METRICS.Ch29

/-- ECON Result (29.17 Wager and Athey asymptotic normality of honest random forests).
The contribution of an estimation point to a query's terminal-node average. -/
def AxisTree.leafWeight {d s : ℕ} (tree : AxisTree d) (I : Finset (Fin s))
    (X : Fin s → Fin d → ℝ) (x : Fin d → ℝ) (i : Fin s) : ℝ :=
  let J := I.filter fun j => tree.predictPath (X j) = tree.predictPath x
  if i ∈ J then (J.card : ℝ)⁻¹ else 0

/-- ECON Result (29.17 Wager and Athey asymptotic normality of honest random forests).
The weighted-response representation of a terminal-node average. -/
theorem AxisTree.sum_leafWeight_mul {d s : ℕ} (tree : AxisTree d) (I : Finset (Fin s))
    (X : Fin s → Fin d → ℝ) (x : Fin d → ℝ) (Y : Fin s → ℝ) :
    let J := I.filter fun j => tree.predictPath (X j) = tree.predictPath x
    ∑ i, tree.leafWeight I X x i * Y i = (J.card : ℝ)⁻¹ * ∑ i ∈ J, Y i := by
  dsimp only
  rw [Finset.mul_sum]
  simp only [leafWeight, ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp

/-- ECON Result (29.17 Wager and Athey asymptotic normality of honest random forests).
Regular terminal-node weights are nonnegative, have total one, and are bounded by 1/k. -/
theorem AxisTree.regular_leafWeight {d s : ℕ}
    (data : Fin s → (Fin d → ℝ) × ℝ) {α : ℝ} {k : ℕ} (hk : 0 < k)
    (tree : AxisTree d) {I : Finset (Fin s)} (hreg : tree.regular data α k I)
    (x : Fin d → ℝ) :
    let w := tree.leafWeight I (fun i => (data i).1) x
    (∑ i, w i) = 1 ∧ ∀ i, 0 ≤ w i ∧ w i ≤ (k : ℝ)⁻¹ := by
  dsimp only
  have hkJ := (tree.regular_predictPath_card data hreg x).1
  have hJpos := hk.trans_le hkJ
  constructor
  · simpa [Finset.sum_const, nsmul_eq_mul, ne_of_gt (Nat.cast_pos.mpr hJpos : (0 : ℝ) < _)] using
      tree.sum_leafWeight_mul I (fun i => (data i).1) x (fun _ => 1)
  · intro i
    simp only [leafWeight]
    split
    · exact ⟨inv_nonneg.mpr (Nat.cast_nonneg _),
        inv_anti₀ (Nat.cast_pos.mpr hk) (Nat.cast_le.mpr hkJ)⟩
    · exact ⟨le_rfl, inv_nonneg.mpr (Nat.cast_nonneg _)⟩

/-- ECON Result (29.17 Wager and Athey asymptotic normality of honest random forests).
A point receiving positive weight belongs to the estimation sample and has few estimation
points in the rectangle leading to the query. -/
theorem AxisTree.regular_between_card_of_leafWeight_pos {d s : ℕ}
    (data : Fin s → (Fin d → ℝ) × ℝ) {α : ℝ} {k : ℕ}
    (tree : AxisTree d) {I : Finset (Fin s)} (hreg : tree.regular data α k I)
    (x : Fin d → ℝ) {i : Fin s}
    (hi : 0 < tree.leafWeight I (fun j => (data j).1) x i) :
    i ∈ I ∧ (I.filter fun j => (data j).1 ∈ forestBetweenBox x (data i).1).card ≤ 2*k-1 := by
  simp only [leafWeight] at hi
  split at hi
  next h =>
    exact ⟨(Finset.mem_filter.mp h).1,
      tree.regular_between_card data hreg x (Finset.mem_filter.mp h).2⟩
  next => exact (lt_irrefl _ hi).elim

/-- ECON Result (29.17 Wager and Athey asymptotic normality of honest random forests).
All leaf weights lie between zero and one, including in empty terminal nodes. -/
theorem AxisTree.leafWeight_mem_Icc {d s : ℕ} (tree : AxisTree d)
    (I : Finset (Fin s)) (X : Fin s → Fin d → ℝ) (x : Fin d → ℝ) (i : Fin s) :
    tree.leafWeight I X x i ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [leafWeight]
  split
  next hi =>
    exact ⟨inv_nonneg.mpr (Nat.cast_nonneg _), inv_le_one_of_one_le₀
      (Nat.one_le_cast.mpr (Finset.card_pos.mpr ⟨i, hi⟩))⟩
  next => exact ⟨le_rfl, zero_le_one⟩

/-- ECON Result (29.17 Wager and Athey asymptotic normality of honest random forests).
Measurability of honest-tree predictions implies joint measurability of the actual
leaf weights. Changing one response by a large amount recovers its weight, so no
separate measurability premise on the underlying tree or estimation set is required. -/
theorem forest_measurable_leafWeight {d s : ℕ} {Seed : Type*} [MeasurableSpace Seed]
    (tree : (Fin s → (Fin d → ℝ) × ℝ) → Seed → AxisTree d) (I : Seed → Finset (Fin s))
    (x : Fin d → ℝ) (i : Fin s)
    (hHonest : ∀ seed (a b : Fin s → (Fin d → ℝ) × ℝ),
      (∀ j, (a j).1 = (b j).1) → (∀ j ∉ I seed, (a j).2 = (b j).2) →
      tree a seed = tree b seed)
    (hPred : Measurable (fun z : (Fin s → (Fin d → ℝ) × ℝ) × Seed =>
      ∑ j, (tree z.1 z.2).leafWeight (I z.2) (fun t => (z.1 t).1) x j * (z.1 j).2)) :
    Measurable (fun z : (Fin s → (Fin d → ℝ) × ℝ) × Seed =>
      (tree z.1 z.2).leafWeight (I z.2) (fun t => (z.1 t).1) x i) := by
  let update (n : ℕ) (data : Fin s → (Fin d → ℝ) × ℝ) (j : Fin s) :=
    ((data j).1, (data j).2 + if j = i then (n : ℝ) + 1 else 0)
  let W (seed : Seed) (data a : Fin s → (Fin d → ℝ) × ℝ) :=
    (tree a seed).leafWeight (I seed) (fun j => (data j).1) x
  let T (z : (Fin s → (Fin d → ℝ) × ℝ) × Seed) :=
    ∑ j, W z.2 z.1 z.1 j * (z.1 j).2
  let f (n : ℕ) (z : (Fin s → (Fin d → ℝ) × ℝ) × Seed) :=
    T (update n z.1, z.2) / ((n : ℝ) + 1)
  apply measurable_of_tendsto_metrizable (f := f)
  · intro n
    have hU : Measurable (update n) := measurable_pi_iff.mpr fun j =>
      ((measurable_pi_apply j).fst).prodMk
        (((measurable_pi_apply j).snd).add_const _)
    exact (hPred.comp ((hU.comp measurable_fst).prodMk measurable_snd)).div_const _
  rw [tendsto_pi_nhds]
  intro z
  obtain ⟨data, seed⟩ := z
  change Tendsto (fun n => f n (data, seed)) atTop (𝓝 (W seed data data i))
  have hdenom : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hl (c : ℝ) : Tendsto (fun n : ℕ => c / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    Tendsto.div_atTop (tendsto_const_nhds (x := c)) hdenom
  have hzero (a : Fin s → (Fin d → ℝ) × ℝ) (hj : i ∉ I seed) :
      W seed data a i = 0 := by
    simp only [W, AxisTree.leafWeight, Finset.mem_filter, hj, false_and, ite_false]
  by_cases hi : i ∈ I seed
  · have he (n : ℕ) : tree (update n data) seed = tree data seed := by
      exact hHonest seed _ _ (fun _ => rfl) (fun j hj => by
        have hji : j ≠ i := fun h => hj (h ▸ hi)
        simp [update, hji])
    have hf (n : ℕ) : f n (data, seed) =
        T (data, seed) / ((n : ℝ) + 1) + W seed data data i := by
      have hW (j : Fin s) : W seed (update n data) (update n data) j =
          W seed data data j := by
        unfold W
        rw [he]
      change (∑ j, W seed (update n data) (update n data) j * (update n data j).2) /
        ((n : ℝ) + 1) = _
      simp only [hW, update, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [← mul_add]
      change (T (data, seed) + W seed data data i * ((n : ℝ) + 1)) / ((n : ℝ) + 1) = _
      rw [add_div, mul_div_cancel_right₀ _ (by positivity)]
    rw [show (fun n => f n (data, seed)) = _ from funext hf]
    simpa using (hl (T (data, seed))).add_const (W seed data data i)
  · rw [hzero data hi]
    refine squeeze_zero_norm' (Eventually.of_forall ?_) (hl (∑ j, |(data j).2|))
    intro n
    have hbound : |T (update n data, seed)| ≤ ∑ j, |(data j).2| := by
      change |∑ j, W seed (update n data) (update n data) j * (update n data j).2| ≤ _
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      by_cases hj : j = i
      · subst j
        have hzero' : W seed (update n data) (update n data) i = 0 := hzero _ hi
        simp [hzero']
      · have hb := (tree (update n data) seed).leafWeight_mem_Icc (I seed)
          (fun j => (update n data j).1) x j
        change 0 ≤ W seed (update n data) (update n data) j ∧
          W seed (update n data) (update n data) j ≤ 1 at hb
        rw [abs_mul, abs_of_nonneg hb.1, show (update n data j).2 = (data j).2 by
          simp [update, hj]]
        exact mul_le_of_le_one_left (abs_nonneg _) hb.2
    rw [Real.norm_eq_abs, show f n (data, seed) = _ from rfl, abs_div,
      abs_of_pos (by positivity : 0 < (n : ℝ) + 1)]
    exact div_le_div_of_nonneg_right hbound (by positivity)

end Hansen_METRICS.Ch29
