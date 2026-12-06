import Hansen_METRICS.Ch29.HonestForestDiameterRate
import Hansen_METRICS.Ch29.HonestForestPredictionBias
import Hansen_METRICS.Ch29.HonestForestResidualLaw

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Classical BigOperators NNReal

namespace Hansen_METRICS.Ch29

/-- ECON Result (29.17). The expected honest-tree prediction has bias of order
s^(-a) for every a below the exponent in the subsampling condition. -/
theorem forest_honest_tree_bias_power_rate {Ω Seed : Type*} [MeasurableSpace Ω]
    [mSeed : MeasurableSpace Seed] {μ : Measure Ω} {ν : Measure Seed} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {d k : ℕ} {α p a : ℝ}
    (hk : 0 < k) (hα : 0 < α) (hαmax : α ≤ 1/5) (hp : p ∈ Ioc (0 : ℝ) 1)
    (ha : 0 < a) (hRate : a < p*log ((1-α)⁻¹)/(2*log (α⁻¹)))
    (s : ℕ → ℕ) (hs : Tendsto s atTop atTop)
    (Z : ℕ → Ω → (Fin d → ℝ) × ℝ) (hZ : ∀ i, Measurable (Z i))
    (hindep : iIndepFun Z μ) (hident : ∀ i, IdentDistrib (Z i) (Z 0) μ μ)
    (hUniform : Measure.map (fun ω => (Z 0 ω).1) μ = volume.restrict (Icc (0 : Fin d → ℝ) 1))
    (m : (Fin d → ℝ) → ℝ) (L : ℝ≥0) (hm : LipschitzOnWith L m (Icc (0 : Fin d → ℝ) 1))
    (hY : Integrable (fun ω => (Z 0 ω).2) μ)
    (hMean : μ[(fun ω => (Z 0 ω).2) | MeasurableSpace.comap (fun ω => (Z 0 ω).1) inferInstance] =ᵐ[μ]
      fun ω => m (Z 0 ω).1)
    (tree : (n : ℕ) → (Fin (s n) → (Fin d → ℝ) × ℝ) → Seed → AxisTree d)
    (I : (n : ℕ) → Seed → Finset (Fin (s n)))
    (hSize : ∀ n seed, (I n seed).card = s n ∨ (I n seed).card = s n/2 ∨
      s n - (I n seed).card = s n/2)
    (hReg : ∀ n, k ≤ s n/2 → ∀ᵐ z ∂μ.prod ν,
      let data := fun i : Fin (s n) => Z i.val z.1
      (tree n data z.2).regular data α k (I n z.2))
    (x : Fin d → ℝ) (hx : x ∈ Icc (0 : Fin d → ℝ) 1)
    (hHonest : ∀ n seed (v w : Fin (s n) → (Fin d → ℝ) × ℝ),
      (∀ j, (v j).1 = (w j).1) → (∀ j ∉ I n seed, (v j).2 = (w j).2) →
      tree n v seed = tree n w seed)
    (hPred : ∀ n (x : Fin d → ℝ), Measurable (fun z : (Fin (s n) → (Fin d → ℝ) × ℝ) × Seed =>
      ∑ j, (tree n z.1 z.2).leafWeight (I n z.2) (fun t => (z.1 t).1) x j * (z.1 j).2))
    (hSplit : ∀ n v b (j : Fin d),
      let H := fun seed => forestFixedHistory b (tree n v seed)
      let R := fun seed => forestFixedNext b (tree n v seed)
      let g := MeasurableSpace.comap H inferInstance
      Measurable[mSeed, _] H ∧ Measurable[mSeed, _] R ∧
        ∀ᵐ seed ∂ν, p*ν[{u | R u ≠ 0}.indicator (fun _ => (1 : ℝ)) | g] seed ≤
          ν[{u | R u = (j.val : ℝ)+1}.indicator (fun _ => (1 : ℝ)) | g] seed) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      |(∫ ω, ∫ seed, ∑ i : Fin (s n),
        (tree n (fun j => Z j.val ω) seed).leafWeight (I n seed) (fun j => (Z j.val ω).1) x i *
          (Z i.val ω).2 ∂ν ∂μ) - m x| ≤ C*(s n:ℝ)^(-a) := by
  let Q := Measure.map (Z 0) μ
  let : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff (hZ 0).aemeasurable).2 inferInstance
  let data (n : ℕ) (ω : Ω) (i : Fin (s n)) := Z i.val ω
  have hData (n : ℕ) : Measurable (data n) :=
    measurable_pi_iff.mpr fun i => hZ i.val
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
  obtain ⟨hCube,hYQ,hInt,hCond⟩ := forest_residual_law_of_conditional_mean (Z 0) (hZ 0)
    m L hm hY hUniform hMean
  obtain ⟨C,hC,hBound⟩ := forest_leaf_distance_power_rate hk hα hαmax hp ha hRate s hs data hData
    hXInd hXLaw tree I hSize hReg x hx hHonest hPred hSplit
  refine ⟨1+(L:ℝ)*C, by positivity, ?_⟩
  filter_upwards [hBound, tendsto_atTop.1 hs (2*k)] with n hn hnSize
  have hb := forest_expected_prediction_bias_le_leaf_distance hk m L x hx hm
    hCube hYQ hInt hCond (data n) (hLaw n) (tree n) (I n) (hHonest n) (hPred n x)
    (hReg n (by omega))
  exact hb.trans ((mul_le_mul_of_nonneg_left hn L.coe_nonneg).trans (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (rpow_nonneg (Nat.cast_nonneg _) _)))

end Hansen_METRICS.Ch29
