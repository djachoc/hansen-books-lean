import Hansen_METRICS.Ch29.ForestKernelProjection
import Hansen_METRICS.Ch29.ForestSeedMoment
import Hansen_METRICS.Ch29.HonestForestExpectedDiameter

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Classical ENNReal NNReal Topology

namespace Hansen_METRICS.Ch29

variable {E Ω Seed : Type*} [MeasurableSpace E] [MeasurableSpace Ω] [MeasurableSpace Seed]

/-- An almost-everywhere kernel equality induces the corresponding equality of
the one-coordinate scores under the observation law. -/
theorem forest_kernelScore_congr_ae (Q : Measure E) [IsProbabilityMeasure Q] {s : ℕ}
    {f g : (Fin s → E) → ℝ} (h : f =ᵐ[Measure.pi (fun _ : Fin s => Q)] g) (i : Fin s) :
    forestKernelScore Q f i =ᵐ[Q] forestKernelScore Q g i := by
  let P := Measure.pi (fun _ : Fin s => Q)
  let A (z : E × (Fin s → E)) := Function.update z.2 i z.1
  have hA : MeasurePreserving A (Q.prod P) P :=
    StatLean.ConcentrationInequalities.measurePreserving_updateAt_swap (fun _ : Fin s => Q) i
  have hMark : ∀ᵐ z ∂Q, (fun y => f (Function.update y i z)) =ᵐ[P]
      (fun y => g (Function.update y i z)) :=
    Measure.ae_ae_of_ae_prod (hA.quasiMeasurePreserving.ae h)
  filter_upwards [hMark] with z hz
  unfold forestKernelScore
  rw [integral_congr_ae hz, integral_congr_ae h]

/-- Coordinate scores are additive for integrable kernels. -/
theorem forest_kernelScore_add_ae (Q : Measure E) [IsProbabilityMeasure Q] {s : ℕ}
    {f g : (Fin s → E) → ℝ} (hf : Integrable f (Measure.pi (fun _ : Fin s => Q)))
    (hg : Integrable g (Measure.pi (fun _ : Fin s => Q))) (i : Fin s) :
    forestKernelScore Q (fun u => f u + g u) i =ᵐ[Q]
      fun z => forestKernelScore Q f i z + forestKernelScore Q g i z := by
  let P := Measure.pi (fun _ : Fin s => Q)
  let A (z : E × (Fin s → E)) := Function.update z.2 i z.1
  have hA : MeasurePreserving A (Q.prod P) P :=
    StatLean.ConcentrationInequalities.measurePreserving_updateAt_swap (fun _ : Fin s => Q) i
  have hMark (u : (Fin s → E) → ℝ) (hu : Integrable u P) :
      ∀ᵐ z ∂Q, Integrable (fun y => u (Function.update y i z)) P :=
    (hA.integrable_comp_of_integrable hu).prod_right_ae
  filter_upwards [hMark f hf,hMark g hg] with z hz hz'
  unfold forestKernelScore
  rw [integral_add hz hz', integral_add hf hg]
  ring

/-- Adding a constant to an integrable kernel leaves the score unchanged. -/
theorem forest_kernelScore_add_const_ae (Q : Measure E) [IsProbabilityMeasure Q] {s : ℕ}
    {f : (Fin s → E) → ℝ} (hf : Integrable f (Measure.pi (fun _ : Fin s => Q)))
    (i : Fin s) (b : ℝ) :
    forestKernelScore Q (fun u => f u + b) i =ᵐ[Q] forestKernelScore Q f i := by
  filter_upwards [forest_kernelScore_add_ae Q hf (integrable_const b) i] with z hz
  rw [hz]
  have hb : forestKernelScore Q (fun _ : Fin s → E => b) i z = 0 := by simp [forestKernelScore]
  rw [hb, add_zero]


/-- The score of a seed-averaged kernel decomposes into its residual and
regression-signal scores when their joint kernels decompose up to a constant. -/
theorem forest_seed_score_decomposition_ae (Q : Measure E) [IsProbabilityMeasure Q]
    (ν : Measure Seed) [IsProbabilityMeasure ν] {s : ℕ}
    {K R F : (Fin s → E) × Seed → ℝ} (b : ℝ) (i : Fin s)
    (hR : Integrable R ((Measure.pi (fun _ : Fin s => Q)).prod ν))
    (hF : Integrable F ((Measure.pi (fun _ : Fin s => Q)).prod ν))
    (hK : K =ᵐ[(Measure.pi (fun _ : Fin s => Q)).prod ν] fun z => R z + F z + b) :
    let τ (v : Fin s → E) := ∫ seed, K (v, seed) ∂ν
    let r (v : Fin s → E) := ∫ seed, R (v, seed) ∂ν
    let f (v : Fin s → E) := ∫ seed, F (v, seed) ∂ν
    forestKernelScore Q τ i =ᵐ[Q] fun z => forestKernelScore Q r i z + forestKernelScore Q f i z := by
  let P := Measure.pi (fun _ : Fin s => Q)
  let τ (v : Fin s → E) := ∫ seed, K (v, seed) ∂ν
  let r (v : Fin s → E) := ∫ seed, R (v, seed) ∂ν
  let f (v : Fin s → E) := ∫ seed, F (v, seed) ∂ν
  have hr : Integrable r P := hR.integral_prod_left
  have hf : Integrable f P := hF.integral_prod_left
  have hτ : τ =ᵐ[P] fun v => r v + f v + b := by
    filter_upwards [Measure.ae_ae_of_ae_prod hK,hR.prod_right_ae,hF.prod_right_ae] with v hv hRv hFv
    change (∫ seed, K (v,seed) ∂ν) = (∫ seed, R (v,seed) ∂ν) + (∫ seed, F (v,seed) ∂ν) + b
    have hSum : Integrable (fun y : Seed => R (v,y) + F (v,y)) ν := hRv.add hFv
    rw [integral_congr_ae hv, integral_add hSum (integrable_const b), integral_add hRv hFv]
    simp
  exact (forest_kernelScore_congr_ae Q hτ i).trans
    ((forest_kernelScore_add_const_ae Q (hr.add hf) i b).trans (forest_kernelScore_add_ae Q hr hf i))


/-- The sum of the singleton-score energies is bounded by the original
kernel's second moment. Symmetry of the kernel is unnecessary. -/
theorem forest_kernelScore_coordinate_energy_le (Q : Measure E) [IsProbabilityMeasure Q]
    {s : ℕ} {F : (Fin s → E) → ℝ} (hF : Measurable F)
    (hF₂ : MemLp F 2 (Measure.pi (fun _ : Fin s => Q))) :
    (∑ i : Fin s, ∫ z, (forestKernelScore Q F i z)^2 ∂Q) ≤
      ∫ x, (F x)^2 ∂Measure.pi (fun _ : Fin s => Q) := by
  let P := Measure.pi (fun _ : Fin s => Q)
  let p (A : Finset (Fin s)) := ∫ x, (forestProductComponent (fun _ : Fin s => Q) F A x)^2 ∂P
  let A₁ := (Finset.univ : Finset (Fin s)).image (fun j => ({j} : Finset (Fin s)))
  have hEval (j : Fin s) : p {j} = ∫ z, (forestKernelScore Q F j z)^2 ∂Q := by
    have hScore (x : Fin s → E) :
        forestProductComponent (fun _ : Fin s => Q) F {j} x = forestKernelScore Q F j (x j) :=
      forest_product_component_embedding_singleton Q (Function.Embedding.refl _) hF j x
    dsimp only [p]
    simp_rw [hScore]
    exact forest_integral_comp_meas (measurePreserving_eval (fun _ : Fin s => Q) j)
      ((forest_kernelScore_measurable Q hF j).pow_const 2)
  have hSum : (∑ i : Fin s, ∫ z, (forestKernelScore Q F i z)^2 ∂Q) = ∑ A ∈ A₁, p A := by
    unfold A₁
    rw [Finset.sum_image (fun _ _ _ _ h => Finset.singleton_injective h)]
    simp only [hEval]
  rw [hSum, ← forest_product_component_sq_sum _ hF hF₂]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A₁) fun _ _ _ =>
    integral_nonneg fun _ => sq_nonneg _

/-- Averaging a measurable regression signal over the seed and taking all its
one-coordinate projections costs at most its joint squared energy. -/
theorem forest_seed_signal_coordinate_energy_le (Q : Measure E) [IsProbabilityMeasure Q]
    (ν : Measure Seed) [IsProbabilityMeasure ν] {s : ℕ}
    {F : (Fin s → E) × Seed → ℝ} (hF : Measurable F)
    (hF₂ : Integrable (fun z => (F z)^2) ((Measure.pi (fun _ : Fin s => Q)).prod ν)) :
    let f (data : Fin s → E) := ∫ u, F (data,u) ∂ν
    (∑ i : Fin s, ∫ z, (forestKernelScore Q f i z)^2 ∂Q) ≤
      ∫ z, (F z)^2 ∂((Measure.pi (fun _ : Fin s => Q)).prod ν) := by
  let P := Measure.pi (fun _ : Fin s => Q)
  let f (data : Fin s → E) := ∫ u, F (data,u) ∂ν
  have hf : Measurable f := hF.stronglyMeasurable.integral_prod_right'.measurable
  have hJ := forest_seed_average_rpow_moment P ν (by norm_num : (1 : ℝ) ≤ 2) hF
    (by simpa only [Real.rpow_two, sq_abs] using hF₂)
  have hf₂ : Integrable (fun x => (f x)^2) P := by
    simpa only [Real.rpow_two, sq_abs] using hJ.1
  have hBound : (∫ x, (f x)^2 ∂P) ≤ ∫ z, (F z)^2 ∂(P.prod ν) := by
    simpa only [Real.rpow_two, sq_abs] using hJ.2
  exact (forest_kernelScore_coordinate_energy_le Q hf
    ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 hf₂)).trans hBound

/-- Extend the regression function by its query value outside the feature cube. -/
noncomputable def forestRegressionOnCube {d : ℕ}
    (m : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : (Fin d → ℝ) → ℝ :=
  (Icc (0 : Fin d → ℝ) 1).piecewise m (fun _ => m x)

theorem forest_regressionOnCube_measurable {d : ℕ} {m : (Fin d → ℝ) → ℝ}
    {L : ℝ≥0} (hm : LipschitzOnWith L m (Icc (0 : Fin d → ℝ) 1)) (x : Fin d → ℝ) :
    Measurable (forestRegressionOnCube m x) :=
  hm.continuousOn.measurable_piecewise continuous_const.continuousOn measurableSet_Icc

theorem forest_regressionOnCube_eq {d : ℕ} (m : (Fin d → ℝ) → ℝ) (x y : Fin d → ℝ)
    (hy : y ∈ Icc (0 : Fin d → ℝ) 1) : forestRegressionOnCube m x y = m y :=
  piecewise_eq_of_mem _ _ _ hy

/-- The honest tree's weighted regression signal minus its query value. -/
noncomputable def forestRegressionSignal {d s : ℕ}
    (M : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ)
    (tree : (Fin s → (Fin d → ℝ) × ℝ) → Seed → AxisTree d)
    (I : Seed → Finset (Fin s)) (z : (Fin s → (Fin d → ℝ) × ℝ) × Seed) : ℝ :=
  (∑ i, (tree z.1 z.2).leafWeight (I z.2) (fun j => (z.1 j).1) x i * M (z.1 i).1) - M x

theorem forest_regressionOnCube_abs_le {d : ℕ} {m : (Fin d → ℝ) → ℝ}
    {x : Fin d → ℝ} (hx : x ∈ Icc (0 : Fin d → ℝ) 1)
    {L : ℝ≥0} (hm : LipschitzOnWith L m (Icc (0 : Fin d → ℝ) 1)) (y : Fin d → ℝ) :
    |forestRegressionOnCube m x y| ≤ |m x| + (L : ℝ) := by
  by_cases hy : y ∈ Icc (0 : Fin d → ℝ) 1
  · rw [forest_regressionOnCube_eq m x y hy]
    have h := (hm.dist_le_mul y hy x hx).trans
      (mul_le_of_le_one_right L.coe_nonneg (forest_unitCube_dist_le_one hx hy))
    rw [Real.dist_eq] at h
    have ht := abs_add_le (m y - m x) (m x)
    rw [sub_add_cancel] at ht
    linarith only [h,ht]
  · unfold forestRegressionOnCube
    rw [piecewise_eq_of_notMem _ _ _ hy]
    exact le_add_of_nonneg_right L.coe_nonneg

theorem forest_regressionSignal_integrable
    (ν : Measure Seed) [IsProbabilityMeasure ν]
    {d s : ℕ} (Q : Measure ((Fin d → ℝ) × ℝ)) [IsProbabilityMeasure Q]
    (M : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) (B : ℝ)
    (hM : Measurable M) (hBound : ∀ y, |M y| ≤ B)
    (tree : (Fin s → (Fin d → ℝ) × ℝ) → Seed → AxisTree d)
    (I : Seed → Finset (Fin s))
    (hHonest : ∀ seed (v w : Fin s → (Fin d → ℝ) × ℝ),
      (∀ j, (v j).1 = (w j).1) → (∀ j ∉ I seed, (v j).2 = (w j).2) → tree v seed = tree w seed)
    (hPred : Measurable (fun z : (Fin s → (Fin d → ℝ) × ℝ) × Seed =>
      ∑ j, (tree z.1 z.2).leafWeight (I z.2) (fun t => (z.1 t).1) x j * (z.1 j).2)) :
    Integrable (forestRegressionSignal M x tree I) ((Measure.pi (fun _ : Fin s => Q)).prod ν) := by
  let T := (Fin s → (Fin d → ℝ) × ℝ) × Seed
  let W (i : Fin s) (z : T) := (tree z.1 z.2).leafWeight (I z.2) (fun j => (z.1 j).1) x i
  have hW (i : Fin s) : Measurable (W i) := forest_measurable_leafWeight tree I x i hHonest hPred
  have hF : Measurable (forestRegressionSignal M x tree I) := by
    unfold forestRegressionSignal
    apply Measurable.sub_const
    exact Finset.measurable_sum _ fun i _ => (hW i).mul
      (hM.comp (((measurable_pi_apply i).comp measurable_fst).fst))
  apply Integrable.of_bound hF.aestronglyMeasurable ((s : ℝ)*B+B)
  apply Eventually.of_forall
  intro z
  rw [Real.norm_eq_abs]
  change |(∑ i, W i z * M (z.1 i).1) - M x| ≤ (s : ℝ)*B+B
  calc
    _ ≤ |∑ i, W i z * M (z.1 i).1| + |M x| := abs_sub _ _
    _ ≤ (∑ i, |W i z * M (z.1 i).1|) + B :=
      add_le_add (Finset.abs_sum_le_sum_abs _ _) (hBound x)
    _ ≤ (∑ i : Fin s, B) + B := by
      apply add_le_add _ (le_refl B)
      apply Finset.sum_le_sum
      intro j _
      have hWj : W j z ∈ Icc (0 : ℝ) 1 :=
        (tree z.1 z.2).leafWeight_mem_Icc (I z.2) (fun i => (z.1 i).1) x j
      rw [abs_mul, abs_of_nonneg hWj.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hWj.2).trans (hBound _)
    _ = _ := by simp


set_option maxHeartbeats 550000 in
/-- The regression-signal correction to all first projections has total squared
energy bounded by the expected weighted leaf distance times the squared Lipschitz constant. -/
theorem forest_seed_regression_score_energy_le_leaf_distance
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Seed) [IsProbabilityMeasure ν]
    {d s k : ℕ} {α : ℝ} (hk : 0 < k)
    (Q : Measure ((Fin d → ℝ) × ℝ)) [IsProbabilityMeasure Q]
    (hCube : ∀ᵐ z ∂Q, z.1 ∈ Icc (0 : Fin d → ℝ) 1)
    (m M : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) (L : ℝ≥0)
    (hx : x ∈ Icc (0 : Fin d → ℝ) 1) (hm : LipschitzOnWith L m (Icc (0 : Fin d → ℝ) 1))
    (hM : Measurable M) (hAgree : ∀ y ∈ Icc (0 : Fin d → ℝ) 1, M y = m y)
    (data : Ω → Fin s → (Fin d → ℝ) × ℝ)
    (hData : MeasurePreserving data μ (Measure.pi (fun _ : Fin s => Q)))
    (tree : (Fin s → (Fin d → ℝ) × ℝ) → Seed → AxisTree d)
    (I : Seed → Finset (Fin s))
    (hHonest : ∀ seed (v w : Fin s → (Fin d → ℝ) × ℝ),
      (∀ j, (v j).1 = (w j).1) → (∀ j ∉ I seed, (v j).2 = (w j).2) → tree v seed = tree w seed)
    (hPred : Measurable (fun z : (Fin s → (Fin d → ℝ) × ℝ) × Seed =>
      ∑ j, (tree z.1 z.2).leafWeight (I z.2) (fun t => (z.1 t).1) x j * (z.1 j).2))
    (hReg : ∀ᵐ z ∂μ.prod ν, (tree (data z.1) z.2).regular (data z.1) α k (I z.2)) :
    let F := forestRegressionSignal M x tree I
    let f (v : Fin s → (Fin d → ℝ) × ℝ) := ∫ seed, F (v,seed) ∂ν
    (∑ i : Fin s, ∫ z, (forestKernelScore Q f i z)^2 ∂Q) ≤
      (L : ℝ)^2 * ∫ z, forestLeafDistance (tree (data z.1) z.2) (I z.2)
        (fun j => (data z.1 j).1) x ∂μ.prod ν := by
  let E' := (Fin d → ℝ) × ℝ
  let T := (Fin s → E') × Seed
  let P := Measure.pi (fun _ : Fin s => Q)
  let J := P.prod ν
  let A (z : Ω × Seed) : T := (data z.1,z.2)
  let F := forestRegressionSignal M x tree I
  let f (v : Fin s → E') := ∫ seed, F (v,seed) ∂ν
  let D (z : T) := forestLeafDistance (tree z.1 z.2) (I z.2) (fun j => (z.1 j).1) x
  let W (i : Fin s) (z : T) := (tree z.1 z.2).leafWeight (I z.2) (fun j => (z.1 j).1) x i
  have hA : MeasurePreserving A (μ.prod ν) J := hData.prod (MeasurePreserving.id ν)
  have hEval (i : Fin s) : MeasurePreserving (fun z : T => z.1 i) J Q :=
    (measurePreserving_eval (fun _ : Fin s => Q) i).comp measurePreserving_fst
  have hCoordinateCube : ∀ᵐ z ∂J, ∀ i : Fin s, (z.1 i).1 ∈ Icc (0 : Fin d → ℝ) 1 :=
    ae_all_iff.2 fun i => (hEval i).quasiMeasurePreserving.ae hCube
  have hWeight (i : Fin s) : Measurable (W i) :=
    forest_measurable_leafWeight tree I x i hHonest hPred
  have hW₀ (i : Fin s) (z : T) : 0 ≤ W i z :=
    ((tree z.1 z.2).leafWeight_mem_Icc (I z.2) (fun j => (z.1 j).1) x i).1
  have hF : Measurable F := by
    unfold F forestRegressionSignal
    apply Measurable.sub_const
    exact Finset.measurable_sum _ fun i _ => (hWeight i).mul (hM.comp (hEval i).measurable.fst)
  have hD : Measurable D := by
    unfold D forestLeafDistance
    exact Finset.measurable_sum _ fun i _ => (hWeight i).mul ((hEval i).measurable.fst.dist measurable_const)
  have hPoint : ∀ᵐ z ∂J, (F z)^2 ≤ (L : ℝ)^2 * D z ∧ 0 ≤ D z ∧ D z ≤ 1 := by
    have hSet : MeasurableSet {z : T | (F z)^2 ≤ (L : ℝ)^2 * D z ∧ 0 ≤ D z ∧ D z ≤ 1} :=
      (measurableSet_le (hF.pow_const (2 : ℕ)) (measurable_const.mul hD)).inter
        ((measurableSet_le measurable_const hD).inter (measurableSet_le hD measurable_const))
    rw [← hA.map_eq, ae_map_iff hA.measurable.aemeasurable hSet]
    filter_upwards [hA.quasiMeasurePreserving.ae hCoordinateCube,hReg] with ω hz hreg
    let z := A ω
    change (F z)^2 ≤ (L : ℝ)^2 * D z ∧ 0 ≤ D z ∧ D z ≤ 1
    have hWsum : ∑ i, W i z = 1 := ((tree z.1 z.2).regular_leafWeight z.1 hk hreg x).1
    have hFval : F z = (∑ i, W i z * m (z.1 i).1) - m x := by
      change (∑ i, W i z * M (z.1 i).1) - M x = _
      rw [hAgree x hx]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      have hi : M (z.1 i).1 = m (z.1 i).1 := hAgree _ (hz i)
      rw [hi]
    have hb : |F z| ≤ (L : ℝ)* D z := by
      rw [hFval]
      exact forest_weighted_lipschitz_bias hx hm (fun i => (z.1 i).1) hz
        (fun i => W i z) (fun i => hW₀ i z) hWsum
    have hD₀ : 0 ≤ D z := Finset.sum_nonneg fun i _ => mul_nonneg (hW₀ i z) dist_nonneg
    have hD₁ : D z ≤ 1 := by
      change (∑ i, W i z * dist (z.1 i).1 x) ≤ 1
      rw [← hWsum]
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_of_le_one_right (hW₀ i z) (forest_unitCube_dist_le_one hx (hz i))
    refine ⟨?_, hD₀,hD₁⟩
    calc
      (F z)^2 = |F z|^2 := (sq_abs _).symm
      _ ≤ ((L : ℝ)*D z)^2 := pow_le_pow_left₀ (abs_nonneg _) hb 2
      _ = (L : ℝ)^2 * (D z)^2 := mul_pow _ _ _
      _ ≤ (L : ℝ)^2 * D z := mul_le_mul_of_nonneg_left
        (by simpa only [sq] using mul_le_of_le_one_right hD₀ hD₁) (sq_nonneg _)
  have hDInt : Integrable D J := by
    apply Integrable.of_bound hD.aestronglyMeasurable 1
    filter_upwards [hPoint] with z hz
    simpa only [Real.norm_of_nonneg hz.2.1] using hz.2.2
  have hF₂ : Integrable (fun z => (F z)^2) J := by
    apply Integrable.of_bound (hF.pow_const (2 : ℕ)).aestronglyMeasurable ((L : ℝ)^2)
    filter_upwards [hPoint] with z hz
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hz.1.trans (mul_le_of_le_one_right (sq_nonneg _) hz.2.2)
  have hFbound : (∫ z, (F z)^2 ∂J) ≤ (L : ℝ)^2 * ∫ z, D z ∂J := by
    rw [← integral_const_mul]
    exact integral_mono_ae hF₂ (hDInt.const_mul _) (hPoint.mono fun _ hz => hz.1)
  change (∑ i : Fin s, ∫ z, (forestKernelScore Q f i z)^2 ∂Q) ≤ _
  refine (forest_seed_signal_coordinate_energy_le Q ν hF hF₂).trans (hFbound.trans_eq ?_)
  exact congrArg ((L : ℝ)^2 * ·) (forest_integral_comp_meas hA hD).symm

end Hansen_METRICS.Ch29
