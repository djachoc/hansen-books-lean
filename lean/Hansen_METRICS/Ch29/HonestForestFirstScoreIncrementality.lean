import Hansen_METRICS.Ch29.HonestForestLocalization
import Hansen_METRICS.Ch29.HonestForestResidualScore
import Hansen_METRICS.Ch29.HonestForestResidualVarianceLaw
import Hansen_METRICS.Ch29.HonestForestWeightedMoment
import Hansen_METRICS.Ch29.HonestForestProjectionRoleBound
import Hansen_METRICS.Ch29.HonestForestIncrementalityRate
import Hansen_METRICS.Ch29.ForestRegressionSignal
import Hansen_METRICS.Ch29.ForestGaussianClosure

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Real
open scoped Classical BigOperators NNReal Topology

namespace Hansen_METRICS.Ch29

set_option maxHeartbeats 500000 in
private theorem forest_actual_first_score_decomposition {Seed : Type*} [MeasurableSpace Seed]
    {ν : Measure Seed} [IsProbabilityMeasure ν] {d s : ℕ}
    {Q : Measure ((Fin d → ℝ) × ℝ)} [IsProbabilityMeasure Q]
    (M : (Fin d → ℝ) → ℝ) (hM : Measurable M) (B : ℝ) (hB : ∀ y, |M y| ≤ B)
    (hR₂ : MemLp (fun z => z.2-M z.1) 2 Q)
    (hCenter : Q[(fun z => z.2-M z.1) | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[Q] 0)
    (tree : (Fin s → (Fin d → ℝ) × ℝ) → Seed → AxisTree d) (I : Seed → Finset (Fin s))
    (x : Fin d → ℝ)
    (hHonest : ∀ seed (v w : Fin s → (Fin d → ℝ) × ℝ),
      (∀ j, (v j).1 = (w j).1) → (∀ j ∉ I seed, (v j).2 = (w j).2) →
      tree v seed = tree w seed)
    (hPred : Measurable (fun z : (Fin s → (Fin d → ℝ) × ℝ) × Seed =>
      ∑ j, (tree z.1 z.2).leafWeight (I z.2) (fun t => (z.1 t).1) x j * (z.1 j).2)) :
    let τ (v : Fin s → (Fin d → ℝ) × ℝ) := ∫ seed,
      ∑ j, (tree v seed).leafWeight (I seed) (fun t => (v t).1) x j*(v j).2 ∂ν
    let f (v : Fin s → (Fin d → ℝ) × ℝ) := ∫ seed, forestRegressionSignal M x tree I (v,seed) ∂ν
    ∀ i : Fin s,
      let a := forestMarkedLeafWeight Q ν tree I x i
      Measurable a ∧ (∀ y, a y ∈ Icc (0 : ℝ) 1) ∧ MemLp (forestKernelScore Q f i) 2 Q ∧
        forestKernelScore Q τ i =ᵐ[Q]
          fun z => a z.1*(z.2-M z.1)+forestKernelScore Q f i z := by
  classical
  intro τ f i a
  let E := (Fin d → ℝ) × ℝ
  let P := Measure.pi (fun _ : Fin s => Q)
  let J := P.prod ν
  let V := (Fin s → E) × Seed
  let r (z : E) := z.2-M z.1
  let W (j : Fin s) (z : V) := (tree z.1 z.2).leafWeight (I z.2) (fun t => (z.1 t).1) x j
  let R (z : V) := ∑ j, W j z*r (z.1 j)
  let F := forestRegressionSignal M x tree I
  let K (z : V) := ∑ j, W j z*(z.1 j).2
  have hW (j : Fin s) : Measurable (W j) := forest_measurable_leafWeight tree I x j hHonest hPred
  have hWunit (j : Fin s) (z : V) : W j z ∈ Icc (0 : ℝ) 1 :=
    (tree z.1 z.2).leafWeight_mem_Icc (I z.2) (fun t => (z.1 t).1) x j
  have hF : Measurable F := by
    unfold F forestRegressionSignal
    exact (Finset.measurable_sum _ fun j _ =>
      (hW j).mul (hM.comp (((measurable_pi_apply j).comp measurable_fst).fst))).sub_const _
  have href (z : V) : ‖F z‖ ≤ 2*B := by
    rw [Real.norm_eq_abs]
    change |(∑ j, W j z*M (z.1 j).1)-M x| ≤ _
    calc
      _ ≤ |∑ j, W j z*M (z.1 j).1| + |M x| := abs_sub _ _
      _ ≤ (∑ j, |W j z*M (z.1 j).1|) + B :=
        add_le_add (Finset.abs_sum_le_sum_abs _ _) (hB x)
      _ ≤ (∑ j, W j z*B) + B := by
        apply add_le_add_left
        exact Finset.sum_le_sum fun j _ => by
          rw [abs_mul, abs_of_nonneg (hWunit j z).1]
          exact mul_le_mul_of_nonneg_left (hB _) (hWunit j z).1
      _ = (∑ j, W j z)*B+B := by rw [← Finset.sum_mul]
      _ ≤ 2*B := by
        have hSum : (∑ j, W j z) ≤ 1 :=
          (tree z.1 z.2).sum_leafWeight_le_one (I z.2) (fun t => (z.1 t).1) x
        have h := mul_le_mul_of_nonneg_right hSum ((abs_nonneg _).trans (hB x))
        linarith only [h]
  have hFI : Integrable F J := Integrable.of_bound hF.aestronglyMeasurable _ (Eventually.of_forall href)
  have hfM : Measurable f := hF.stronglyMeasurable.integral_prod_right'.measurable
  have hf₂ : MemLp f 2 P := by
    apply MemLp.of_bound hfM.aestronglyMeasurable (2*B)
    refine Eventually.of_forall fun v => ?_
    change ‖∫ seed, F (v,seed) ∂ν‖ ≤ _
    simpa only [probReal_univ,mul_one] using
      norm_integral_le_of_norm_le_const (μ := ν) (Eventually.of_forall fun seed => href (v,seed))
  have hr : Integrable r Q := hR₂.integrable one_le_two
  have hRI : Integrable R J := by
    apply integrable_finsetSum
    intro j _
    have hEval : MeasurePreserving (fun z : V => z.1 j) J Q :=
      (measurePreserving_eval (fun _ : Fin s => Q) j).comp measurePreserving_fst
    exact (hEval.integrable_comp_of_integrable hr).bdd_mul (hW j).aestronglyMeasurable
      (Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (hWunit j z).1]
        exact (hWunit j z).2)
  have hPoint : K =ᵐ[J] fun z => R z + F z + M x := Eventually.of_forall fun z => by
    simp only [K,R,F,r,W,forestRegressionSignal,mul_sub,Finset.sum_sub_distrib]
    ring
  have h := forest_seed_marked_residual_score (ν := ν) r hr hCenter tree I x i hHonest hPred
  have hDecomp := forest_seed_score_decomposition_ae Q ν (M x) i hRI hFI hPoint
  refine ⟨h.1,h.2.1,forest_kernelScore_memLp Q hfM hf₂ i,?_⟩
  filter_upwards [hDecomp] with z hz
  have he : forestKernelScore Q (fun v => ∫ seed, R (v,seed) ∂ν) i z = a z.1*r z := h.2.2.2.2 z
  rw [hz,he]

set_option maxHeartbeats 1000000 in
/-- ECON Result (29.17). Incrementality of the first projection of the original
honest estimator. Localization applies to the marked residual coefficients.
The aggregate regression correction is bounded by the tree's leaf distance. -/
theorem forest_honest_tree_first_score_incrementality {Ω Seed : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Seed] {μ : Measure Ω} {ν : Measure Seed}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {d k : ℕ} {α a B : ℝ}
    (hk : 0 < k) (ha : 0 < a)
    (Z : ℕ → Ω → (Fin d → ℝ) × ℝ) (hZ : ∀ i, Measurable (Z i))
    (hindep : iIndepFun Z μ) (hident : ∀ i, IdentDistrib (Z i) (Z 0) μ μ)
    (hUniform : μ.map (fun ω => (Z 0 ω).1) = volume.restrict (Icc (0 : Fin d → ℝ) 1))
    (m m₂ : (Fin d → ℝ) → ℝ) (L L₂ : ℝ≥0) (x : Fin d → ℝ)
    (hx : x ∈ Icc (0 : Fin d → ℝ) 1)
    (hm : LipschitzOnWith L m (Icc (0 : Fin d → ℝ) 1))
    (hm₂ : LipschitzOnWith L₂ m₂ (Icc (0 : Fin d → ℝ) 1))
    (hVar : 0 < m₂ x-(m x)^2)
    (hY : MemLp (fun ω => (Z 0 ω).2) 2 μ)
    (hMean : μ[(fun ω => (Z 0 ω).2) | MeasurableSpace.comap (fun ω => (Z 0 ω).1) inferInstance] =ᵐ[μ]
      fun ω => m (Z 0 ω).1)
    (hSecond : μ[(fun ω => (Z 0 ω).2^2) | MeasurableSpace.comap (fun ω => (Z 0 ω).1) inferInstance] =ᵐ[μ]
      fun ω => m₂ (Z 0 ω).1)
    (s : ℕ → ℕ) (hs : Tendsto s atTop atTop)
    (tree : (n : ℕ) → (Fin (s n) → (Fin d → ℝ) × ℝ) → Seed → AxisTree d)
    (I : (n : ℕ) → Seed → Finset (Fin (s n)))
    (hEstimateSize : ∀ n seed, (I n seed).card = s n ∨ (I n seed).card = s n/2 ∨
      s n - (I n seed).card = s n/2)
    (hReg : ∀ n, k ≤ s n/2 → ∀ᵐ z ∂μ.prod ν,
      let data := fun i : Fin (s n) => Z i.val z.1
      (tree n data z.2).regular data α k (I n z.2))
    (hHonest : ∀ n seed (v w : Fin (s n) → (Fin d → ℝ) × ℝ),
      (∀ j, (v j).1 = (w j).1) → (∀ j ∉ I n seed, (v j).2 = (w j).2) →
      tree n v seed = tree n w seed)
    (hPred : ∀ n (y : Fin d → ℝ), Measurable (fun z : (Fin (s n) → (Fin d → ℝ) × ℝ) × Seed =>
      ∑ j, (tree n z.1 z.2).leafWeight (I n z.2) (fun t => (z.1 t).1) y j * (z.1 j).2))
    (hSymmetric : ∀ n (v : Fin (s n) → (Fin d → ℝ) × ℝ) (p : Equiv.Perm (Fin (s n))),
      ν.map (fun seed => ∑ i, (tree n (v ∘ p) seed).leafWeight (I n seed)
        (fun j => (v (p j)).1) x i*(v (p i)).2) =
      ν.map (fun seed => ∑ i, (tree n v seed).leafWeight (I n seed) (fun j => (v j).1) x i*(v i).2))
    (hDistance : ∀ᶠ n in atTop,
      (∫ z : Ω × Seed,
        forestLeafDistance (tree n (fun i => Z i.val z.1) z.2) (I n z.2)
          (fun i => (Z i.val z.1).1) x ∂μ.prod ν) ≤ B*(s n:ℝ)^(-a)) :
    let Q := μ.map (Z 0)
    let τ (n : ℕ) (v : Fin (s n) → (Fin d → ℝ) × ℝ) := ∫ seed,
      ∑ i, (tree n v seed).leafWeight (I n seed) (fun j => (v j).1) x i*(v i).2 ∂ν
    ∀ ε : ℝ, 0 < ε → ∃ κ > (0 : ℝ), ∀ᶠ n in atTop,
      κ*(s n:ℝ)^(-ε) ≤ (s n:ℝ)*forestScoreSecondMoment Q (forestFirstKernelScore Q (τ n)) := by
  classical
  intro Q τ
  let E := (Fin d → ℝ) × ℝ
  let _ : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff (hZ 0).aemeasurable).2 inferInstance
  let data (n : ℕ) (ω : Ω) (i : Fin (s n)) := Z i.val ω
  let M := forestRegressionOnCube m x
  let M₂ := forestRegressionOnCube m₂ x
  let r (z : E) := z.2-M z.1
  let variance (z : E) := M₂ z.1-(M z.1)^2
  let c := (m₂ x-(m x)^2)/2
  have hc : 0 < c := half_pos hVar
  have hM : Measurable M := forest_regressionOnCube_measurable hm x
  have hM₂ : Measurable M₂ := forest_regressionOnCube_measurable hm₂ x
  have hAgree : EqOn M m (Icc (0 : Fin d → ℝ) 1) :=
    fun y hy => forest_regressionOnCube_eq m x y hy
  have hAgree₂ : EqOn M₂ m₂ (Icc (0 : Fin d → ℝ) 1) :=
    fun y hy => forest_regressionOnCube_eq m₂ x y hy
  obtain ⟨hCube,hRM,hR₂,hCenter,hVarQ⟩ := forest_residual_mean_variance_of_observation_law
    (Z 0) (hZ 0) m m₂ M M₂ L L₂ x hx hm hm₂ hM hM₂ hAgree hAgree₂ hY hUniform hMean hSecond
  have hUniformQ : Measure.map (Prod.fst : E → Fin d → ℝ) Q = volume.restrict (Icc (0 : Fin d → ℝ) 1) := by
    change Measure.map Prod.fst (Measure.map (Z 0) μ) = _
    rw [Measure.map_map measurable_fst (hZ 0)]
    exact hUniform
  have hData (n : ℕ) : Measurable (data n) := measurable_pi_iff.mpr fun i => hZ i.val
  have hInd (n : ℕ) : iIndepFun (fun (i : Fin (s n)) => Z i.val) μ :=
    hindep.precomp Fin.val_injective
  have hXInd (n : ℕ) : iIndepFun (fun i (ω : Ω) => (data n ω i).1) μ :=
    (hInd n).comp (fun _ => Prod.fst) (fun _ => measurable_fst)
  have hXLaw (n : ℕ) (i : Fin (s n)) : Measure.map (fun ω => (data n ω i).1) μ =
      volume.restrict (Icc (0 : Fin d → ℝ) 1) := by
    change Measure.map (Prod.fst ∘ Z i.val) μ = _
    rw [← Measure.map_map measurable_fst (hZ i.val), (hident i.val).map_eq,
      Measure.map_map measurable_fst (hZ 0)]
    exact hUniform
  have hLaw (n : ℕ) : MeasurePreserving (data n) μ (Measure.pi (fun _ : Fin (s n) => Q)) := by
    refine ⟨hData n, ?_⟩
    change Measure.map (fun ω (i : Fin (s n)) => Z i.val ω) μ = _
    rw [(hInd n).map_fun_eq_pi_map (fun i : Fin (s n) => (hZ i.val).aemeasurable)]
    congr 1
    funext i
    exact (hident i.val).map_eq
  let D (n : ℕ) := ∫ z : Ω × Seed,
    forestLeafDistance (tree n (data n z.1) z.2) (I n z.2) (fun i => (data n z.1 i).1) x ∂μ.prod ν
  let v (n : ℕ) := forestScoreSecondMoment Q (forestFirstKernelScore Q (τ n))
  let f (n : ℕ) (u : Fin (s n) → E) := ∫ seed, forestRegressionSignal M x (tree n) (I n) (u,seed) ∂ν
  let signal (n : ℕ) (i : Fin (s n)) := forestKernelScore Q (f n) i
  let u (n : ℕ) := ∑ i, ∫ z, (signal n i z)^2 ∂Q
  let w (n : ℕ) (i : Fin (s n)) (z : E) := forestMarkedLeafWeight Q ν (tree n) (I n) x i z.1
  have hDistance₀ : Tendsto D atTop (𝓝 0) :=
    forest_expected_leaf_distance_tendsto_of_power_rate hs ha (fun n ω i => (data n ω i).1)
      (fun n z => tree n (data n z.1) z.2) I x hDistance
  have hEnough : ∀ᶠ n in atTop, 2*k ≤ s n := tendsto_atTop.1 hs _
  have hSignal : ∀ᶠ n in atTop, u n ≤ ((L:ℝ)^2*B)*(s n:ℝ)^(-a) := by
    filter_upwards [hEnough,hDistance] with n hn hd
    have hEnergy := forest_seed_regression_score_energy_le_leaf_distance
      μ ν hk Q hCube m M x L hx hm hM hAgree (data n) (hLaw n) (tree n) (I n)
      (hHonest n) (hPred n x) (hReg n (by omega))
    exact hEnergy.trans ((mul_le_mul_of_nonneg_left hd (sq_nonneg (L:ℝ))).trans_eq (by ring))
  have hDecomp (n : ℕ) (i : Fin (s n)) :=
    forest_actual_first_score_decomposition (ν := ν) M hM (|m x|+(L:ℝ))
      (forest_regressionOnCube_abs_le hx hm) hR₂ hCenter (tree n) (I n) x
      (hHonest n) (hPred n x) i
  have hτM (n : ℕ) : Measurable (τ n) := (hPred n x).stronglyMeasurable.integral_prod_right'.measurable
  have hτSym (n : ℕ) (v : Fin (s n) → E) (p : Equiv.Perm (Fin (s n))) :
      τ n (v ∘ p) = τ n v := forest_seed_average_symmetric ν _ (hPred n x) (hSymmetric n) v p
  have hw (n : ℕ) (i : Fin (s n)) : StronglyMeasurable[MeasurableSpace.comap Prod.fst inferInstance] (w n i) :=
    ((hDecomp n i).1.comp (measurable_iff_comap_le.mpr le_rfl)).stronglyMeasurable
  have hw₂ (n : ℕ) (i : Fin (s n)) : MemLp (w n i) 2 Q := by
    refine MemLp.of_bound ((hDecomp n i).1.comp measurable_fst).aestronglyMeasurable 1 ?_
    exact Eventually.of_forall fun z => by
      change ‖w n i z‖ ≤ 1
      have hb := (hDecomp n i).2.1 z.1
      rw [Real.norm_of_nonneg hb.1]
      exact hb.2
  have hwe (n : ℕ) (i : Fin (s n)) : MemLp (w n i*r) 2 Q :=
    forest_marked_residual_memLp_two r hR₂ _ (hDecomp n i).1 (hDecomp n i).2.1
  have hScore (n : ℕ) (hn : 0 < s n) (i : Fin (s n)) :
      (∫ z, (w n i z*r z+signal n i z)^2 ∂Q) = v n := by
    calc
      _ = ∫ z, (forestKernelScore Q (τ n) i z)^2 ∂Q := by
        apply integral_congr_ae
        filter_upwards [(hDecomp n i).2.2.2] with z hz
        exact congrArg (fun t : ℝ => t^2) hz.symm
      _ = _ := by
        unfold v forestScoreSecondMoment forestFirstKernelScore
        rw [dite_eq_left hn]
        apply integral_congr_ae
        exact Eventually.of_forall fun z => congrArg (fun t : ℝ => t^2)
          (forest_kernelScore_perm Q (hτM n) (hτSym n) i ⟨0,hn⟩ z)
  obtain ⟨radius,hRadius,hNear⟩ := forest_localized_features_variance_positive hx hm hm₂ hVar
  have hLocal (η : ℝ) (hη : 0 < η) :
      ∃ C > 0, ∀ᶠ n in atTop, c/4 ≤ C*(s n:ℝ)^η*((s n:ℝ)*v n + u n) := by
    obtain ⟨C,hC,b,hb,hLocal⟩ := forest_localized_estimation_weight_of_distance hk hη hRadius
      s hs data hData hXInd hXLaw tree I hEstimateSize hReg x hx hHonest hPred hDistance₀
    refine ⟨2*C,by positivity,?_⟩
    filter_upwards [hLocal (1/2) (by norm_num), hEnough] with n hn hkn
    obtain ⟨hVol,hWeight⟩ := hn
    let A := forestLocalizedFeatures x radius ((s n:ℝ)^(-b))
    let Aobs : Set E := Prod.fst ⁻¹' A
    have hObs : MeasurableSet Aobs := measurable_fst (forestLocalizedFeatures_measurableSet x radius _)
    have hNearQ : ∀ᵐ z ∂Q.restrict Aobs, c ≤ variance z := by
      filter_upwards [ae_restrict_mem hObs] with z hz
      change z.1 ∈ A at hz
      change c ≤ M₂ z.1-(M z.1)^2
      rw [hAgree hz.1,hAgree₂ hz.1]
      exact hNear _ z.1 hz
    have hMarked (i : Fin (s n)) : (∫ z in Aobs, w n i z ∂Q) =
        ∫ z : Ω × Seed, (tree n (data n z.1) z.2).leafWeight (I n z.2)
          (fun j => (data n z.1 j).1) x i*A.indicator (fun _ => (1:ℝ)) (data n z.1 i).1 ∂μ.prod ν :=
      forest_marked_leafWeight_setIntegral_eq (data n) (hLaw n) (tree n) (I n) x i
        (hHonest n) (hPred n x) A (forestLocalizedFeatures_measurableSet x radius _)
    have hMass : (1/2:ℝ) ≤ ∑ i, ∫ z in Aobs, w n i z ∂Q := by
      simp_rw [hMarked]
      exact le_trans (by norm_num : (1/2:ℝ) ≤ 1-1/2) hWeight
    have hRegMass : Q.real Aobs ≤ C*(s n:ℝ)^(η-1) := by
      change Q.real (Prod.fst ⁻¹' forestLocalizedFeatures x radius ((s n:ℝ)^(-b))) ≤ _
      rw [forest_localized_observation_measureReal Q hUniformQ]
      simpa only [sub_eq_add_neg,add_comm η] using hVol
    have hp : 0 < s n := by omega
    have hFinite := forest_projection_localized_variance (measurable_fst.comap_le) Q
      (w n) (signal n) r variance Aobs hc.le (hw n) (hw₂ n)
      (fun i => Eventually.of_forall fun z => (hDecomp n i).2.1 z.1 |>.1)
      hR₂ (hwe n) (fun i => (hDecomp n i).2.2.1)
      hCenter hVarQ hNearQ hMass (hScore n hp)
    exact forest_localized_projection_numeric (Nat.cast_pos.mpr hp)
      (integral_nonneg fun _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
      hRegMass hFinite
  exact forest_incrementality_of_signal_decay s hs v u ha (by positivity : 0 < c/4) hSignal hLocal

end Hansen_METRICS.Ch29
