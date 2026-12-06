import Hansen_METRICS.Ch29.HonestForestLimitOfIncrementality
import Hansen_METRICS.Ch29.HonestForestFirstScoreIncrementality
import Hansen_METRICS.Ch29.HonestForestBiasExpectation
import Hansen_METRICS.Ch29.HonestForestJointMoment
import Hansen_METRICS.Ch29.HonestForestRateExponents
import Hansen_METRICS.Ch29.ForestSeedClosure
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal

namespace Hansen_METRICS.Ch29

/-- ECON Result (29.17 Wager and Athey asymptotic normality of honest random forests).
The pointwise forest estimate centered at the regression
function has a standard Gaussian limit after scaling by its vanishing standard deviation. -/
theorem result_29_17_wager_athey_asymptotic_normality {Ω Seed : Type*}
    [MeasurableSpace Ω] [mSeed : MeasurableSpace Seed]
    (μ : Measure Ω) (seedLaw : Measure Seed) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure seedLaw] {d : ℕ} (hd : 0 < d)
    (Z : ℕ → Ω → (Fin d → ℝ) × ℝ) (hZ : ∀ i, Measurable (Z i))
    (hindep : iIndepFun Z μ) (hident : ∀ i, IdentDistrib (Z i) (Z 0) μ μ)
    (hUniform : μ.map (fun ω => (Z 0 ω).1) =
      volume.restrict (Icc (0 : Fin d → ℝ) (fun _ => 1)))
    (m m₂ : (Fin d → ℝ) → ℝ) (hY : MemLp (fun ω => (Z 0 ω).2) 2 μ)
    (hMean : μ[fun ω => (Z 0 ω).2 |
      MeasurableSpace.comap (fun ω => (Z 0 ω).1) inferInstance] =ᵐ[μ] fun ω => m (Z 0 ω).1)
    (hSecond : μ[fun ω => (Z 0 ω).2 ^ 2 |
      MeasurableSpace.comap (fun ω => (Z 0 ω).1) inferInstance] =ᵐ[μ] fun ω => m₂ (Z 0 ω).1)
    (L L₂ : ℝ≥0) (hm : LipschitzOnWith L m (Icc (0 : Fin d → ℝ) (fun _ => 1)))
    (hm₂ : LipschitzOnWith L₂ m₂ (Icc (0 : Fin d → ℝ) (fun _ => 1)))
    (δ M : ℝ) (hδ : 0 < δ) (hM : 0 < M)
    (hMoment : let r := fun ω => |(Z 0 ω).2 - m (Z 0 ω).1| ^ (2 + δ)
      Integrable r μ ∧ ∀ᵐ ω ∂μ,
        μ[r | MeasurableSpace.comap (fun ω' => (Z 0 ω').1) inferInstance] ω ≤ M)
    (α π : ℝ) (hα : 0 < α) (hαmax : α ≤ 1 / 5) (hπ : 0 < π) (hπmax : π ≤ 1)
    (k : ℕ) (hk : 0 < k) (s : ℕ → ℕ) (hs : ∀ n, s n ≤ n)
    (β c C : ℝ) (hc : 0 < c) (hC : 0 < C)
    (hβ : 1 - (1 + ((d : ℝ) / π) * Real.log (α⁻¹) / Real.log ((1 - α)⁻¹))⁻¹ < β)
    (hβ₁ : β < 1)
    (hSize : ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ β ≤ s n ∧ (s n : ℝ) ≤ C * (n : ℝ) ^ β)
    (tree : ∀ t, (Fin t → (Fin d → ℝ) × ℝ) → Seed → AxisTree d)
    (estimateSet : ∀ t, Seed → Finset (Fin t))
    (hEstimateSize : ∀ n seed, (estimateSet (s n) seed).card = s n ∨
      (estimateSet (s n) seed).card = s n / 2 ∨
      s n - (estimateSet (s n) seed).card = s n / 2)
    (hHonest : ∀ n seed (a b : Fin (s n) → (Fin d → ℝ) × ℝ),
      (∀ i, (a i).1 = (b i).1) →
      (∀ i ∉ estimateSet (s n) seed, (a i).2 = (b i).2) →
      tree (s n) a seed = tree (s n) b seed)
    (hRegular : ∀ n, k ≤ (s n) / 2 → ∀ᵐ z ∂μ.prod seedLaw,
      let data := fun i : Fin (s n) => Z i.val z.1
      (tree (s n) data z.2).regular data α k (estimateSet (s n) z.2))
    (hPredictMeas : ∀ n x, Measurable (fun z :
      (Fin (s n) → (Fin d → ℝ) × ℝ) × Seed =>
      treePrediction (tree (s n) z.1 z.2) (estimateSet (s n) z.2) z.1 x))
    (hSymmetric : ∀ n data x (e : Equiv.Perm (Fin (s n))),
      seedLaw.map (fun seed => treePrediction (tree (s n) (data ∘ e) seed)
        (estimateSet (s n) seed) (data ∘ e) x) =
      seedLaw.map (fun seed => treePrediction (tree (s n) data seed) (estimateSet (s n) seed) data x))
    (hRandomSplit : ∀ n data path (j : Fin d),
      let past := fun seed (i : ℕ) =>
        match ((tree (s n) data seed).history path)[i]? with
        | none => ((0 : ℝ), (0 : ℝ))
        | some (axis, cut) => (axis.val + 1, cut)
      let next := fun seed : Seed =>
        match (tree (s n) data seed).nextAxis path with
        | none => (0 : ℝ)
        | some axis => axis.val + 1
      let hspace := MeasurableSpace.comap past inferInstance
      Measurable[mSeed, _] past ∧ Measurable[mSeed, _] next ∧ ∀ᵐ seed ∂seedLaw,
        (π / d) * seedLaw[{u | next u ≠ 0}.indicator (fun _ => (1 : ℝ)) | hspace] seed ≤
          seedLaw[{u | next u = (j.val : ℝ) + 1}.indicator (fun _ => (1 : ℝ)) | hspace] seed)
    (x : Fin d → ℝ) (hx : x ∈ Icc (0 : Fin d → ℝ) (fun _ => 1))
    (hVar : 0 < m₂ x - (m x) ^ 2) :
    let pred := fun (n : ℕ) ω => honestForestPrediction seedLaw tree estimateSet n (s n)
      (fun i => Z i.val ω) x
    ∃ V : ℕ → ℝ, (∀ᶠ n in atTop, 0 < V n) ∧ Tendsto V atTop (𝓝 0) ∧
      TendstoInDistribution (fun n ω => (pred n ω - m x) / Real.sqrt (V n)) atTop
        (id : ℝ → ℝ) (fun _ => μ) (gaussianReal 0 1) := by
  classical
  let t (n : ℕ) := tree (s n)
  let I (n : ℕ) := estimateSet (s n)
  let K (n : ℕ) (z : (Fin (s n) → (Fin d → ℝ) × ℝ) × Seed) : ℝ :=
    ∑ i, (t n z.1 z.2).leafWeight (I n z.2) (fun j => (z.1 j).1) x i * (z.1 i).2
  have hPredWeight (n : ℕ) (y : Fin d → ℝ) :
      Measurable (fun z : (Fin (s n) → (Fin d → ℝ) × ℝ) × Seed =>
        ∑ i, (t n z.1 z.2).leafWeight (I n z.2) (fun j => (z.1 j).1) y i * (z.1 i).2) := by
    simpa only [t,I,treePrediction,AxisTree.sum_leafWeight_mul] using hPredictMeas n y
  have hKernel (n : ℕ) (data : Fin (s n) → (Fin d → ℝ) × ℝ) (seed : Seed) :
      K n (data,seed) = treePrediction (t n data seed) (I n seed) data x :=
    (t n data seed).sum_leafWeight_mul (I n seed) (fun j => (data j).1) x (fun i => (data i).2)
  have hSymm (n : ℕ) (data : Fin (s n) → (Fin d → ℝ) × ℝ) (e : Equiv.Perm (Fin (s n))) :
      seedLaw.map (fun seed => K n (data ∘ e,seed)) = seedLaw.map (fun seed => K n (data,seed)) := by
    simpa only [hKernel,t,I] using (hSymmetric n data x e)
  have hSplit : ∀ n v b (j : Fin d),
      let H := fun seed => forestFixedHistory b (t n v seed)
      let R := fun seed => forestFixedNext b (t n v seed)
      let g := MeasurableSpace.comap H inferInstance
      Measurable[mSeed, _] H ∧ Measurable[mSeed, _] R ∧
        ∀ᵐ seed ∂seedLaw, (π/d)*seedLaw[{u | R u ≠ 0}.indicator (fun _ => (1 : ℝ)) | g] seed ≤
          seedLaw[{u | R u = (j.val : ℝ)+1}.indicator (fun _ => (1 : ℝ)) | g] seed := by
    intro n data path j
    have h := hRandomSplit n data path j
    dsimp only at h
    with_unfolding_all exact h
  obtain ⟨a,ε,ha,hε,haUpper,hGapε,_⟩ :=
    forest_exists_bias_variance_exponents hd hα hαmax hπ hβ₁ hβ
  have hGap : 1-β < 2*β*a := by linarith only [hGapε,hε]
  have hβpos : 0 < β := by
    by_contra! hb
    have ht := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num : 0 ≤ (2:ℝ)) hb) ha.le
    linarith only [hGap,hβ₁,ht]
  have hsGrowth : Tendsto s atTop atTop := by
    apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
    apply tendsto_atTop_mono' atTop
    · exact hSize.mono (fun _ h => h.1)
    · exact ((tendsto_rpow_atTop hβpos).comp tendsto_natCast_atTop_atTop).const_mul_atTop hc
  have hProbAxis : π/(d:ℝ) ∈ Ioc (0:ℝ) 1 :=
    ⟨div_pos hπ (Nat.cast_pos.mpr hd), (div_le_one (Nat.cast_pos.mpr hd)).2
      (hπmax.trans (by exact_mod_cast hd))⟩
  let data (n : ℕ) (ω : Ω) (i : Fin (s n)) := Z i.val ω
  have hData (n : ℕ) : Measurable (data n) := measurable_pi_iff.mpr fun i => hZ i.val
  have hXInd (n : ℕ) : iIndepFun (fun i (ω : Ω) => (data n ω i).1) μ :=
    (hindep.precomp (Fin.val_injective (n := s n))).comp (fun _ => Prod.fst) (fun _ => measurable_fst)
  have hXLaw (n : ℕ) (i : Fin (s n)) : Measure.map (fun ω => (data n ω i).1) μ =
      volume.restrict (Icc (0 : Fin d → ℝ) 1) := by
    change Measure.map (Prod.fst ∘ Z i.val) μ = _
    rw [← Measure.map_map measurable_fst (hZ i.val), (hident i.val).map_eq,
      Measure.map_map measurable_fst (hZ 0)]
    exact hUniform
  obtain ⟨B,_,hDistance⟩ := forest_leaf_distance_power_rate (μ := μ) (ν := seedLaw)
    hk hα hαmax hProbAxis ha haUpper s hsGrowth data hData hXInd hXLaw
    t I hEstimateSize hRegular x hx hHonest hPredWeight hSplit
  have hIncremental := forest_honest_tree_first_score_incrementality (μ := μ) (ν := seedLaw)
    (B := B) hk ha Z hZ hindep hident hUniform m m₂ L L₂ x hx hm hm₂ hVar hY hMean hSecond
    s hsGrowth t I hEstimateSize hRegular hHonest hPredWeight hSymm hDistance
  exact result_29_17_wager_athey_asymptotic_normality_of_incrementality μ seedLaw hd Z hZ hindep
    hident hUniform m m₂ hY hMean hSecond L L₂ hm hm₂ δ M hδ hM hMoment α π hα hαmax hπ hπmax k hk
    s hs β c C hc hC hβ hβ₁ hSize tree estimateSet hEstimateSize hHonest hRegular hPredictMeas
    hSymmetric (by
      intro n data path j
      have h := hRandomSplit n data path j
      dsimp only at h
      with_unfolding_all exact h)
    x hx hVar hIncremental

end Hansen_METRICS.Ch29
