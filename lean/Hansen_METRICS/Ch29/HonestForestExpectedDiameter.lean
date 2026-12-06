import Hansen_METRICS.Ch29.HonestForestPrefixDiameter
import Hansen_METRICS.Ch29.HonestForestGridProbability
import Hansen_METRICS.Ch29.HonestForestWeightedMean

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Classical BigOperators

namespace Hansen_METRICS.Ch29

private theorem AxisTree.regular_query_depth_ge {d s k : ℕ} {α : ℝ} (hk : 0 < k)
    (hα : α ∈ Ioo (0 : ℝ) 1) (data : Fin s → (Fin d → ℝ) × ℝ)
    (x : Fin d → ℝ) (tree : AxisTree d) {I : Finset (Fin s)}
    (hReg : tree.regular data α k I) (n : ℕ)
    (hGate : ((2*k-1 : ℕ) : ℝ) ≤ α^n*(I.card:ℝ)) : n ≤ (tree.querySplits x).length := by
  have hC := tree.regular_predictPath_card data hReg x
  have hI : (0 : ℝ) < I.card :=
    Nat.cast_pos.mpr (hk.trans_le (hC.1.trans (Finset.card_filter_le _ _)))
  have hOcc := (tree.regular_path_count_bounds data hα.1.le hα.2.le hReg x).1
  rw [tree.querySplits_length x]
  exact (pow_le_pow_iff_right_of_lt_one₀ hα.1 hα.2).mp
    (le_of_mul_le_mul_right (hOcc.trans ((Nat.cast_le.mpr hC.2).trans hGate)) hI)

/-- The weighted distance of an honest tree's contributing points to the query. -/
def forestLeafDistance {d s : ℕ} (tree : AxisTree d) (I : Finset (Fin s))
    (X : Fin s → Fin d → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ i, tree.leafWeight I X x i * dist (X i) x

private theorem AxisTree.regular_leafDistance_le {d s k : ℕ} (hk : 0 < k) {α : ℝ}
    (data : Fin s → (Fin d → ℝ) × ℝ) (x : Fin d → ℝ) (tree : AxisTree d)
    {I : Finset (Fin s)} (hReg : tree.regular data α k I) (C : ℝ)
    (hCap : ∀ i ∈ I, tree.predictPath (data i).1 = tree.predictPath x →
      dist (data i).1 x ≤ C) :
    forestLeafDistance tree I (fun i => (data i).1) x ≤ C := by
  let w := tree.leafWeight I (fun i => (data i).1) x
  have hW := tree.regular_leafWeight data hk hReg x
  change (∑ i, w i) = 1 ∧ _ at hW
  calc
    _ ≤ ∑ i, w i * C := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : 0 < w i
      · obtain ⟨hmem,hpath⟩ : i ∈ I ∧ tree.predictPath (data i).1 = tree.predictPath x := by
          simp only [w, AxisTree.leafWeight] at hi
          split at hi
          next h => exact Finset.mem_filter.mp h
          next => exact (lt_irrefl _ hi).elim
        exact mul_le_mul_of_nonneg_left (hCap i hmem hpath) hi.le
      · have h0 : w i = 0 := le_antisymm (not_lt.mp hi) (hW.2 i).1
        change w i * dist (data i).1 x ≤ w i * C
        simp [h0]
    _ = C := by rw [← Finset.sum_mul, hW.1, one_mul]

/-- Any two points of the unit cube are within one in the product metric. -/
theorem forest_unitCube_dist_le_one {d : ℕ} {x y : Fin d → ℝ}
    (hx : x ∈ Icc (0 : Fin d → ℝ) 1) (hy : y ∈ Icc (0 : Fin d → ℝ) 1) :
    dist y x ≤ 1 := by
  rw [dist_eq_norm, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Pi.sub_apply, Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith only [(show 0 ≤ y i from hy.1 i), (show x i ≤ 1 from hx.2 i)],
    by linarith only [(show y i ≤ 1 from hy.2 i), (show 0 ≤ x i from hx.1 i)]⟩

private theorem forest_measurable_axis_width {Seed : Type*} [MeasurableSpace Seed]
    {d : ℕ} (tree : Seed → AxisTree d) (x : Fin d → ℝ) (n : ℕ) (j : Fin d) (q : ℝ)
    (hNext : ∀ i, Measurable (fun seed => forestQueryNext x i (tree seed))) :
    Measurable (fun seed => q^forestQueryAxisCount (tree seed) x n j) := by
  classical
  have he :
      (fun seed => q^forestQueryAxisCount (tree seed) x n j) =
      (fun seed => ∏ i ∈ Finset.range n, if forestQueryNext x i (tree seed) = (j.val : ℝ)+1
        then q else 1) := by
    funext seed
    rw [forestQueryAxisCount, ← Finset.prod_const, Finset.prod_filter]
  rw [he]
  exact Finset.measurable_prod _ fun i _ =>
    Measurable.ite ((hNext i) (measurableSet_singleton _)) measurable_const measurable_const

/-- ECON Result (29.17). The expected weighted distance from the query, for the
actual regular randomized tree, is bounded by the grid exception probability
plus the split contraction term. The estimation subset may vary with the seed. -/
theorem forest_expected_leaf_distance_le {Ω Seed : Type*} [MeasurableSpace Ω]
    [mSeed : MeasurableSpace Seed] {μ : Measure Ω} {ν : Measure Seed} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {d s m k n : ℕ} {α ε p₀ p N : ℝ}
    (hm : 0 < m) (hk : 0 < k) (hα : α ∈ Ioo (0 : ℝ) 1) (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hp : p ∈ Icc (0 : ℝ) 1) (hq : forestGridContraction α ε ∈ Icc (0 : ℝ) 1)
    (hp₀ : 0 < p₀) (hMesh : 2/(m:ℝ) ≤ p₀) (hDelta : 2*(d:ℝ)/(m:ℝ) ≤ ε*p₀)
    (hLarge : (1+ε)*(p₀+2*(2*(d:ℝ)/(m:ℝ))) < α^n)
    (data : Ω → Fin s → (Fin d → ℝ) × ℝ) (hData : Measurable data)
    (hIndependent : iIndepFun (fun i (ω : Ω) => (data ω i).1) μ)
    (hUniform : ∀ i, Measure.map (fun ω => (data ω i).1) μ =
      volume.restrict (Icc (0 : Fin d → ℝ) 1))
    (hCube : ∀ᵐ ω ∂μ, ∀ i, (data ω i).1 ∈ Icc (0 : Fin d → ℝ) 1)
    (tree : (Fin s → (Fin d → ℝ) × ℝ) → Seed → AxisTree d)
    (I : Seed → Finset (Fin s)) (hN : ∀ seed, N ≤ (I seed).card)
    (hDepthGate : ∀ seed, ((2*k-1 : ℕ) : ℝ) ≤ α^n*((I seed).card:ℝ))
    (hReg : ∀ᵐ z ∂μ.prod ν, (tree (data z.1) z.2).regular (data z.1) α k (I z.2))
    (x : Fin d → ℝ) (hx : x ∈ Icc (0 : Fin d → ℝ) 1)
    (hHonest : ∀ seed (a b : Fin s → (Fin d → ℝ) × ℝ),
      (∀ j, (a j).1 = (b j).1) → (∀ j ∉ I seed, (a j).2 = (b j).2) →
      tree a seed = tree b seed)
    (hPred : ∀ x : Fin d → ℝ, Measurable (fun z : (Fin s → (Fin d → ℝ) × ℝ) × Seed =>
      ∑ j, (tree z.1 z.2).leafWeight (I z.2) (fun t => (z.1 t).1) x j * (z.1 j).2))
    (hSplit : ∀ data b (j : Fin d),
      let H := fun seed => forestFixedHistory b (tree data seed)
      let R := fun seed => forestFixedNext b (tree data seed)
      let g := MeasurableSpace.comap H inferInstance
      Measurable[mSeed, _] H ∧ Measurable[mSeed, _] R ∧
        ∀ᵐ seed ∂ν, p*ν[{u | R u ≠ 0}.indicator (fun _ => (1 : ℝ)) | g] seed ≤
          ν[{u | R u = (j.val : ℝ)+1}.indicator (fun _ => (1 : ℝ)) | g] seed) :
    let rate (c : ℝ) := c * log c - c + 1
    let D (z : Ω × Seed) := forestLeafDistance (tree (data z.1) z.2) (I z.2)
      (fun i => (data z.1 i).1) x
    (∫ z, D z ∂μ.prod ν) ≤
      (Fintype.card (ForestGridIndex d m) : ℝ) *
        (exp (-(N*p₀)*rate (1-ε)) + exp (-(N*p₀)*rate (1+ε))) +
      (d:ℝ)*(1-(1-forestGridContraction α ε)*p)^n := by
  classical
  intro rate D
  let X (i : Fin s) (ω : Ω) := (data ω i).1
  let θ := forestGridContraction α ε
  let bad := {z : Ω × Seed | ForestGridBad (m := m) (I z.2) (fun i => X i z.1) p₀ ε}
  let W (j : Fin s) (z : Ω × Seed) :=
    (tree (data z.1) z.2).leafWeight (I z.2) (fun i => X i z.1) x j
  have hXm (i : Fin s) : Measurable (X i) := ((measurable_pi_apply i).comp hData).fst
  have hIm (i : Fin s) : MeasurableSet {seed | i ∈ I seed} :=
    forest_measurableSet_estimateSet_mem tree I i (hPred 0)
  have hBadM : MeasurableSet bad := forest_measurableSet_seed_gridBad X hXm I hIm p₀ ε
  have hBadBound := forest_cube_seed_grid_bad_probability (μ := μ) (ν := ν) hm X hIndependent hXm hUniform I hIm hN hp₀.le hε
  have hWM (i : Fin s) : Measurable (W i) :=
    (forest_measurable_leafWeight tree I x i hHonest (hPred x)).comp
      ((hData.comp measurable_fst).prodMk measurable_snd)
  have hDM : Measurable D := Finset.measurable_sum _ fun i _ =>
    (hWM i).mul (((hXm i).comp measurable_fst).dist measurable_const)
  have hDnonneg (z : Ω × Seed) : 0 ≤ D z := Finset.sum_nonneg fun i _ =>
    mul_nonneg ((tree (data z.1) z.2).leafWeight_mem_Icc (I z.2) (fun i => X i z.1) x i).1
      dist_nonneg
  have hDle : ∀ᵐ z ∂μ.prod ν, D z ≤ 1 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hCube, hReg] with z hz hR
    exact (tree (data z.1) z.2).regular_leafDistance_le hk (data z.1) x hR 1
      (fun i _ _ => forest_unitCube_dist_le_one hx (hz i))
  have hDInt : Integrable D (μ.prod ν) := by
    refine Integrable.of_bound hDM.aestronglyMeasurable 1 ?_
    filter_upwards [hDle] with z hz
    simpa only [Real.norm_of_nonneg (hDnonneg z)] using hz
  have hBad : (∫ z, bad.indicator D z ∂μ.prod ν) ≤ (μ.prod ν).real bad := by
    rw [← setIntegral_one_eq_measureReal, ← integral_indicator hBadM]
    apply integral_mono_ae (hDInt.indicator hBadM) ((integrable_const (1 : ℝ)).indicator hBadM)
    filter_upwards [hDle] with z hz
    by_cases hzb : z ∈ bad <;> simp [hzb, hz]
  have hGInt : Integrable (badᶜ.indicator D) (μ.prod ν) := hDInt.indicator hBadM.compl
  have hGood : (∫ z, badᶜ.indicator D z ∂μ.prod ν) ≤ (d:ℝ)*(1-(1-θ)*p)^n := by
    rw [integral_prod _ hGInt]
    calc
      _ ≤ ∫ _ω : Ω, (d:ℝ)*(1-(1-θ)*p)^n ∂μ := by
        apply integral_mono_ae hGInt.integral_prod_left (integrable_const _)
        filter_upwards [hCube, Measure.ae_ae_of_ae_prod hReg, hGInt.prod_right_ae] with ω hXC hR hSecInt
        let T := tree (data ω)
        let M (j : Fin d) (seed : Seed) := θ^forestQueryAxisCount (T seed) x n j
        have hDepth : ∀ᵐ seed ∂ν, n ≤ ((T seed).querySplits x).length :=
          hR.mono fun seed hreg => (T seed).regular_query_depth_ge hk hα (data ω) x hreg n (hDepthGate seed)
        have hNext (j : Fin d) (i : ℕ) : Measurable (fun seed => forestQueryNext x i (T seed)) :=
          (forest_query_split_conditional_probability (μ := ν) T x i j p
            (fun b => (hSplit (data ω) b j).1) (fun b => (hSplit (data ω) b j).2.1)
            (fun b => (hSplit (data ω) b j).2.2)).2.1
        have hMInt (j : Fin d) : Integrable (M j) ν := by
          refine Integrable.of_bound (forest_measurable_axis_width T x n j θ (hNext j)).aestronglyMeasurable 1 ?_
          exact Eventually.of_forall fun seed => by
            change ‖θ^forestQueryAxisCount (T seed) x n j‖ ≤ 1
            rw [Real.norm_of_nonneg (pow_nonneg hq.1 _)]
            exact pow_le_one₀ hq.1 hq.2
        have hSection : ∀ᵐ seed ∂ν, badᶜ.indicator D (ω,seed) ≤ ∑ j, M j seed := by
          filter_upwards [hR, hDepth] with seed hreg hdep
          by_cases hz : (ω,seed) ∈ bad
          · rw [indicator_of_notMem (by simpa using hz)]
            exact Finset.sum_nonneg fun _ _ => pow_nonneg hq.1 _
          · rw [indicator_of_mem (by simpa using hz)]
            have hCard : 0 < ((I seed).card : ℝ) := Nat.cast_pos.mpr
              (hk.trans_le (((T seed).regular_predictPath_card (data ω) hreg x).1.trans (Finset.card_filter_le _ _)))
            have hL : (1+ε)*((I seed).card:ℝ)*(p₀+2*(2*(d:ℝ)/(m:ℝ))) <
                α^n*((I seed).card:ℝ) := by
              convert mul_lt_mul_of_pos_right hLarge hCard using 1
              ring
            apply (T seed).regular_leafDistance_le hk (data ω) x hreg
            intro i _ hpath
            have hPer := (T seed).regular_prefix_cube_distance hm hα hp₀ hMesh hε hDelta
              (I seed) (data ω) x (fun a _ => hXC a) hx hz hreg n hdep hL (X i ω) (hXC i) hpath
            have hNonneg : 0 ≤ ∑ j, M j seed := Finset.sum_nonneg fun _ _ => pow_nonneg hq.1 _
            rw [dist_eq_norm, pi_norm_le_iff_of_nonneg hNonneg]
            intro j
            rw [Pi.sub_apply, Real.norm_eq_abs]
            exact (hPer j).trans (Finset.single_le_sum (f := fun i => M i seed)
              (fun _ _ => pow_nonneg hq.1 _) (Finset.mem_univ j))
        refine (integral_mono_ae hSecInt (integrable_finsetSum _ fun j _ => hMInt j) hSection).trans ?_
        rw [integral_finsetSum _ (fun j _ => hMInt j)]
        calc
          _ ≤ ∑ _j : Fin d, (1-(1-θ)*p)^n := by
            apply Finset.sum_le_sum
            intro j _
            exact forest_query_split_width_moment T x j hp hq
              (fun b => (hSplit (data ω) b j).1) (fun b => (hSplit (data ω) b j).2.1)
              (fun b => (hSplit (data ω) b j).2.2) n hDepth
          _ = _ := by simp
      _ = _ := by simp
  have hDecomp : (fun z => bad.indicator D z + badᶜ.indicator D z) = D := by
    funext z
    by_cases hz : z ∈ bad <;> simp [hz]
  calc
    _ = (∫ z, bad.indicator D z ∂μ.prod ν) + (∫ z, badᶜ.indicator D z ∂μ.prod ν) := by
      rw [← integral_add (hDInt.indicator hBadM) hGInt]
      exact congrArg _ hDecomp.symm
    _ ≤ _ := add_le_add (hBad.trans hBadBound) hGood

end Hansen_METRICS.Ch29
