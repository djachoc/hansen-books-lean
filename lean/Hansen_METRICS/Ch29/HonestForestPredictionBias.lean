import Hansen_METRICS.Ch29.HonestForestExpectedDiameter
import Hansen_METRICS.Ch29.HonestForestResidualMean

noncomputable section

open Filter MeasureTheory Set
open scoped Classical BigOperators NNReal

namespace Hansen_METRICS.Ch29

/-- ECON Result (29.17). Honesty removes response residuals from the expected
tree prediction. Its remaining bias is bounded by the expected leaf distance.
Only the residual integral is transported along the data law, allowing
regularity to be stated almost everywhere on the original probability space. -/
theorem forest_expected_prediction_bias_le_leaf_distance {Ω Seed : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Seed] {μ : Measure Ω} {ν : Measure Seed}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {d s k : ℕ}
    {Q : Measure ((Fin d → ℝ) × ℝ)} [IsProbabilityMeasure Q] {α : ℝ} (hk : 0 < k)
    (m : (Fin d → ℝ) → ℝ) (L : ℝ≥0) (x : Fin d → ℝ)
    (hx : x ∈ Icc (0 : Fin d → ℝ) 1) (hm : LipschitzOnWith L m (Icc (0 : Fin d → ℝ) 1))
    (hCube : ∀ᵐ z ∂Q, z.1 ∈ Icc (0 : Fin d → ℝ) 1)
    (hY : Integrable (Prod.snd : (Fin d → ℝ) × ℝ → ℝ) Q)
    (hRes : Integrable (fun z => z.2-m z.1) Q)
    (hCond : Q[(fun z => z.2-m z.1) | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[Q] 0)
    (data : Ω → Fin s → (Fin d → ℝ) × ℝ)
    (hLaw : MeasurePreserving data μ (Measure.pi (fun _ : Fin s => Q)))
    (tree : (Fin s → (Fin d → ℝ) × ℝ) → Seed → AxisTree d)
    (I : Seed → Finset (Fin s))
    (hHonest : ∀ seed (v w : Fin s → (Fin d → ℝ) × ℝ),
      (∀ j, (v j).1 = (w j).1) → (∀ j ∉ I seed, (v j).2 = (w j).2) →
      tree v seed = tree w seed)
    (hPred : Measurable (fun z : (Fin s → (Fin d → ℝ) × ℝ) × Seed =>
      ∑ j, (tree z.1 z.2).leafWeight (I z.2) (fun t => (z.1 t).1) x j * (z.1 j).2))
    (hReg : ∀ᵐ z ∂μ.prod ν, (tree (data z.1) z.2).regular (data z.1) α k (I z.2)) :
    let W (i : Fin s) (z : Ω × Seed) :=
      (tree (data z.1) z.2).leafWeight (I z.2) (fun t => (data z.1 t).1) x i
    |(∫ ω, ∫ seed, ∑ i, W i (ω,seed) * (data ω i).2 ∂ν ∂μ) - m x| ≤
      (L:ℝ) * (∫ z, forestLeafDistance (tree (data z.1) z.2) (I z.2)
        (fun i => (data z.1 i).1) x ∂μ.prod ν) := by
  classical
  intro W
  let P := Measure.pi (fun _ : Fin s => Q)
  let E := (Fin d → ℝ) × ℝ
  let ρ := μ.prod ν
  let T := (Fin s → E) × Seed
  let A (z : Ω × Seed) : T := (data z.1,z.2)
  let r (v : E) := v.2-m v.1
  let G (i : Fin s) (z : T) := (tree z.1 z.2).leafWeight (I z.2) (fun t => (z.1 t).1) x i
  let U (i : Fin s) (z : T) := G i z*r (z.1 i)
  let Y (z : Ω × Seed) := ∑ i, W i z*(data z.1 i).2
  let R (z : Ω × Seed) := ∑ i, U i (A z)
  let B (z : Ω × Seed) := Y z-R z-m x
  let D (z : Ω × Seed) := forestLeafDistance (tree (data z.1) z.2) (I z.2) (fun i => (data z.1 i).1) x
  have hA : MeasurePreserving A ρ (P.prod ν) := hLaw.prod (MeasurePreserving.id ν)
  have hG (i : Fin s) : Measurable (G i) := forest_measurable_leafWeight tree I x i hHonest hPred
  have hW (i : Fin s) : Measurable (W i) := (hG i).comp hA.measurable
  have hGunit (i : Fin s) (z : T) : G i z ∈ Icc (0 : ℝ) 1 :=
    (tree z.1 z.2).leafWeight_mem_Icc (I z.2) (fun i => (z.1 i).1) x i
  have hEval (i : Fin s) : MeasurePreserving (fun z : T => z.1 i) (P.prod ν) Q :=
    (measurePreserving_eval (fun _ : Fin s => Q) i).comp measurePreserving_fst
  have hInt (v : E → ℝ) (hv : Integrable v Q) (i : Fin s) :
      Integrable (fun z : T => G i z*v (z.1 i)) (P.prod ν) :=
    ((hEval i).integrable_comp_of_integrable hv).bdd_mul (hG i).aestronglyMeasurable
      (Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (hGunit i z).1]
        exact (hGunit i z).2)
  have hU (i : Fin s) : Integrable (U i) (P.prod ν) := hInt r hRes i
  have hYInt : Integrable Y ρ := integrable_finsetSum _ fun i _ =>
    hA.integrable_comp_of_integrable (hInt Prod.snd hY i)
  have hRInt (i : Fin s) : Integrable (fun z => U i (A z)) ρ :=
    hA.integrable_comp_of_integrable (hU i)
  have hRSumInt : Integrable R ρ := integrable_finsetSum _ fun i _ => hRInt i
  have hUZ (i : Fin s) : (∫ z, U i z ∂P.prod ν) = 0 := by
    rw [integral_prod_symm _ (hU i)]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun seed => ?_)
    exact forest_integral_honest_weighted_residual r hRes hCond (fun v => tree v seed) (I seed)
      x i (hHonest seed) ((hG i).comp (measurable_id.prodMk measurable_const))
  have hRSum0 : (∫ z, R z ∂ρ) = 0 := by
    unfold R
    rw [integral_finsetSum _ (fun i _ => hRInt i)]
    apply Finset.sum_eq_zero
    intro i _
    have hUMap : AEStronglyMeasurable (U i) (Measure.map A ρ) := by
      rw [hA.map_eq]
      exact (hU i).aestronglyMeasurable
    rw [← integral_map hA.measurable.aemeasurable hUMap, hA.map_eq]
    exact hUZ i
  have hDataCube : ∀ᵐ z ∂ρ, ∀ i : Fin s, (data z.1 i).1 ∈ Icc (0 : Fin d → ℝ) 1 := by
    rw [ae_all_iff]
    exact fun i => ((hEval i).comp hA).quasiMeasurePreserving.ae hCube
  have hDInt : Integrable D ρ := by
    have hDM : Measurable D := Finset.measurable_sum _ fun i _ =>
      (hW i).mul (((hEval i).comp hA).measurable.fst.dist measurable_const)
    apply Integrable.of_bound hDM.aestronglyMeasurable (s:ℝ)
    filter_upwards [hDataCube] with z hz
    have h_nonneg : 0 ≤ D z := Finset.sum_nonneg fun i _ =>
      mul_nonneg (hGunit i (A z)).1 dist_nonneg
    rw [Real.norm_of_nonneg h_nonneg]
    calc
      _ ≤ ∑ i : Fin s, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        exact (mul_le_of_le_one_left dist_nonneg (hGunit i (A z)).2).trans
          (forest_unitCube_dist_le_one hx (hz i))
      _ = _ := by simp
  have hBInt : Integrable B ρ := (hYInt.sub hRSumInt).sub (integrable_const _)
  have hEq : (∫ z, B z ∂ρ) = (∫ z, Y z ∂ρ) - m x := by
    unfold B
    have hsub : (∫ z, Y z - R z - m x ∂ρ) =
        (∫ z, Y z - R z ∂ρ) - ∫ _z, m x ∂ρ :=
      integral_sub (show Integrable (fun z => Y z-R z) ρ from hYInt.sub hRSumInt) (integrable_const _)
    rw [hsub, integral_sub hYInt hRSumInt, hRSum0, sub_zero]
    simp
  have hPoint : ∀ᵐ z ∂ρ, |B z| ≤ (L:ℝ)*D z := by
    filter_upwards [hDataCube, hReg] with z hz hR
    have hW' (i : Fin s) : G i (A z) = W i z := rfl
    have he : B z = (∑ i, W i z*m (data z.1 i).1)-m x := by
      simp only [B, Y, R, U, hW', A, r, mul_sub, Finset.sum_sub_distrib]
      ring
    rw [he]
    exact forest_weighted_lipschitz_bias hx hm (fun i => (data z.1 i).1) hz (fun i => W i z)
      (fun i => (hGunit i (A z)).1) ((tree (data z.1) z.2).regular_leafWeight (data z.1) hk hR x).1
  change |(∫ ω, ∫ seed, Y (ω,seed) ∂ν ∂μ)-m x| ≤ (L:ℝ)*(∫ z, D z ∂ρ)
  rw [← integral_prod Y hYInt, ← hEq, ← Real.norm_eq_abs, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae hBInt.norm (hDInt.const_mul _) ?_)
  change ∀ᵐ z ∂ρ, ‖B z‖ ≤ (L:ℝ)*D z
  simpa only [Real.norm_eq_abs] using hPoint

end Hansen_METRICS.Ch29
