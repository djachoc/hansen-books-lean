import Hansen_METRICS.Ch16.FiniteDimensionalLimits
import Hansen_METRICS.Ch16.GaussianCovarianceTransforms
import Mathlib.Data.Finset.Sort

/-! From Gaussian grid increments to the joint law of partial-sum levels. -/

noncomputable section

open Set Filter Function MeasureTheory ProbabilityTheory
open Hansen_PSE.Ch18 AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped Topology Matrix ENNReal

namespace Hansen_METRICS.Ch16

private theorem finite_grid_telescope {k : ℕ} (f : Fin (k+1) → ℝ) (i : Fin (k+1)) :
    (∑ j : Fin k, if j.val < i.val then f j.succ - f j.castSucc else 0) = f i - f 0 := by
  let g (j : ℕ) := f ⟨min j k, Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hg (j : Fin k) : g (j.val+1) - g j.val = f j.succ - f j.castSucc := by
    have hj : j.val+1 ≤ k := Nat.succ_le_of_lt j.isLt
    exact congrArg₂ (· - ·) (congrArg f (Fin.ext (min_eq_left hj)))
      (congrArg f (Fin.ext (min_eq_left j.isLt.le)))
  simp_rw [← hg]
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < i.val then g (j+1) - g j else 0),
    ← Finset.sum_filter]
  have hfilter : (Finset.range k).filter (· < i.val) = Finset.range i.val := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    have hi := i.isLt
    omega
  rw [hfilter, Finset.sum_range_sub]
  simp [g, min_eq_left (Nat.le_of_lt_succ i.isLt)]

private def cumulativeMatrix (k m : ℕ) : Matrix (Fin (k+1) × Fin m) (Fin k × Fin m) ℝ :=
  fun ia jb => if jb.1.val < ia.1.val ∧ jb.2 = ia.2 then 1 else 0

private theorem cumulativeMatrix_mulVec {k m : ℕ} (x : Fin k × Fin m → ℝ)
    (i : Fin (k+1)) (a : Fin m) :
    (cumulativeMatrix k m *ᵥ x) (i,a) = ∑ j, if j.val < i.val then x (j,a) else 0 := by
  classical
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, cumulativeMatrix]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single a]
  · by_cases hj : j.val < i.val <;> simp [hj]
  · intro b _ hb
    simp [hb]
  · simp

private theorem cumulative_covariance {k m : ℕ} (r : Fin (k+1) → UnitTime)
    (hr : Monotone r) (h0 : (r 0 : ℝ) = 0) (S : Matrix (Fin m) (Fin m) ℝ) :
    let V : Matrix (Fin k × Fin m) (Fin k × Fin m) ℝ := fun ia jb =>
      if ia.1 = jb.1 then ((r ia.1.succ : ℝ) - (r ia.1.castSucc : ℝ)) * S ia.2 jb.2 else 0
    cumulativeMatrix k m * V * (cumulativeMatrix k m)ᵀ =
      (fun ia jb => min (r ia.1 : ℝ) (r jb.1 : ℝ) * S ia.2 jb.2) := by
  classical
  intro V
  let ℓ (j : Fin k) := (r j.succ : ℝ) - (r j.castSucc : ℝ)
  have hAV (i : Fin (k+1)) (a : Fin m) (j : Fin k) (b : Fin m) :
      (cumulativeMatrix k m * V) (i,a) (j,b) = if j.val < i.val then ℓ j * S a b else 0 := by
    exact (cumulativeMatrix_mulVec (fun h => V h (j,b)) i a).trans (by
      rw [Finset.sum_eq_single j]
      · simp [V, ℓ]
      · intro h _ hh
        simp [V, hh]
      · simp)
  ext ia qb
  rcases ia with ⟨i, a⟩
  rcases qb with ⟨q, b⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [hAV, Matrix.transpose_apply, cumulativeMatrix]
  calc
    _ = ∑ j : Fin k, if j.val < (min i q).val then ℓ j * S a b else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_eq_single b]
      · by_cases hi : j.val < i.val <;> by_cases hq : j.val < q.val <;> simp [hi, hq]
      · intro b' _ hb'
        simp [hb']
      · simp
    _ = (∑ j : Fin k, if j.val < (min i q).val then ℓ j else 0) * S a b := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      split <;> simp_all
    _ = _ := by
      rw [show (∑ j : Fin k, if j.val < (min i q).val then ℓ j else 0) =
        (r (min i q) : ℝ) - (r 0 : ℝ) from finite_grid_telescope (fun j => (r j : ℝ)) (min i q),
        h0, sub_zero]
      rcases le_total i q with hi | hi
      · simp [min_eq_left hi, min_eq_left (show (r i : ℝ) ≤ (r q : ℝ) from hr hi)]
      · simp [min_eq_right hi, min_eq_right (show (r q : ℝ) ≤ (r i : ℝ) from hr hi)]

set_option maxHeartbeats 2200000 in
/-- ECON Result (16.2 Functional Central Limit Theorem). Gaussian block increment limits
imply Gaussian partial-sum level limits on a sorted grid. -/
theorem grid_levels_tendsto_of_blocks {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m k : ℕ} (e : VectorSeries Ω m)
    (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosSemidef)
    (r : Fin (k+1) → UnitTime) (hr : StrictMono r) (h0 : (r 0 : ℝ) = 0)
    (hBlock :
      let V : Matrix (Fin k × Fin m) (Fin k × Fin m) ℝ := fun ia jb =>
        if ia.1 = jb.1 then ((r ia.1.succ : ℝ) - (r ia.1.castSucc : ℝ)) * S ia.2 jb.2 else 0
      TendstoInDistribution (fun (n : ℕ) ω =>
      (WithLp.toLp 2 (fun ja : Fin k × Fin m => (Real.sqrt n)⁻¹ *
        ((vectorPartialSum e (seriesGridIndex n (r ja.1.succ)) ω).ofLp ja.2 -
         (vectorPartialSum e (seriesGridIndex n (r ja.1.castSucc)) ω).ofLp ja.2)) :
           EuclideanSpace ℝ (Fin k × Fin m)))
      atTop (id : EuclideanSpace ℝ (Fin k × Fin m) → _) (fun _ => P)
      (multivariateGaussian 0 V)) :
    let W : Matrix (Fin (k+1) × Fin m) (Fin (k+1) × Fin m) ℝ := fun ia jb =>
      min (r ia.1 : ℝ) (r jb.1 : ℝ) * S ia.2 jb.2
    TendstoInDistribution (fun n ω => (WithLp.toLp 2 (fun ia : Fin (k+1) × Fin m =>
        (normalizedPartialSumPath e n ω) (r ia.1, ia.2)) : EuclideanSpace ℝ (Fin (k+1) × Fin m)))
      atTop (id : EuclideanSpace ℝ (Fin (k+1) × Fin m) → _) (fun _ => P)
      (multivariateGaussian 0 W) := by
  classical
  intro W
  let ℓ (j : Fin k) := (r j.succ : ℝ) - (r j.castSucc : ℝ)
  let V : Matrix (Fin k × Fin m) (Fin k × Fin m) ℝ :=
    fun ia jb => if ia.1 = jb.1 then ℓ ia.1 * S ia.2 jb.2 else 0
  let L := (Matrix.toEuclideanLin (cumulativeMatrix k m)).toContinuousLinearMap
  let X (n : ℕ) (ω : Ω) := WithLp.toLp 2 (fun ja : Fin k × Fin m =>
    (Real.sqrt n)⁻¹ *
      ((vectorPartialSum e (seriesGridIndex n (r ja.1.succ)) ω).ofLp ja.2 -
       (vectorPartialSum e (seriesGridIndex n (r ja.1.castSucc)) ω).ofLp ja.2))
  let Z (n : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin (k+1) × Fin m) := WithLp.toLp 2 (fun ia =>
    (normalizedPartialSumPath e n ω) (r ia.1, ia.2))
  have hX : TendstoInDistribution X atTop id (fun _ => P) (multivariateGaussian 0 V) :=
    hBlock
  have hV : V.PosSemidef := weightedBlockCovariance_posSemidef ℓ S
    (fun j => sub_nonneg.mpr (hr.monotone j.castSucc_le_succ)) hS
  have hZ (n : ℕ) : L ∘ X n = Z n := by
    funext ω
    apply (WithLp.ofLp_injective 2)
    funext ia
    rcases ia with ⟨i,a⟩
    change (cumulativeMatrix k m *ᵥ (X n ω).ofLp) (i,a) = _
    rw [cumulativeMatrix_mulVec]
    let p (j : Fin (k+1)) := (vectorPartialSum e (seriesGridIndex n (r j)) ω).ofLp a
    have htel := finite_grid_telescope p i
    have hp0 : p 0 = 0 := by simp [p, seriesGridIndex_val, h0, vectorPartialSum]
    change (∑ j : Fin k, if j.val < i.val then (Real.sqrt n)⁻¹ * (p j.succ - p j.castSucc) else 0) =
      (Real.sqrt n)⁻¹ * p i
    rw [hp0, sub_zero] at htel
    rw [← htel, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j.val < i.val <;> simp [hj]
  have hMap : (multivariateGaussian 0 V).map L = multivariateGaussian 0 W := by
    rw [multivariateGaussian_zero_map_matrix hV, cumulative_covariance r hr.monotone h0 S]
  have hL := hX.continuous_comp L.continuous
  refine ⟨fun n => ?_, measurable_id.aemeasurable, ?_⟩
  · change AEMeasurable (Z n) P
    rw [← hZ n]
    exact hL.forall_aemeasurable n
  have hPr : IsProbabilityMeasure ((multivariateGaussian 0 V).map L) :=
    (Measure.isProbabilityMeasure_map_iff L.continuous.measurable.aemeasurable).2 inferInstance
  have hEq : (⟨(multivariateGaussian 0 V).map L, hPr⟩ :
      ProbabilityMeasure (EuclideanSpace ℝ (Fin (k+1) × Fin m))) =
      ⟨multivariateGaussian 0 W, inferInstance⟩ := Subtype.ext hMap
  have hLim := hL.tendsto
  simp only [Function.comp_id, hZ] at hLim
  rw [hEq] at hLim
  simpa only [Measure.map_id] using hLim

set_option maxHeartbeats 2200000 in
/-- The joint partial-sum levels on a sorted grid converge to the Gaussian Brownian marginals. -/
theorem stationaryMDS_grid_levels_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m k : ℕ} (e : VectorSeries Ω m)
    (F : Filtration ℤ ‹MeasurableSpace Ω›) (hM : StationaryErgodicMDS P e F)
    (r : Fin (k+1) → UnitTime) (hr : StrictMono r) (h0 : (r 0 : ℝ) = 0) :
    let W : Matrix (Fin (k+1) × Fin m) (Fin (k+1) × Fin m) ℝ := fun ia jb =>
      min (r ia.1 : ℝ) (r jb.1 : ℝ) * seriesLagCovariance P e 0 ia.2 jb.2
    TendstoInDistribution (fun n ω => (WithLp.toLp 2 (fun ia : Fin (k+1) × Fin m =>
        (normalizedPartialSumPath e n ω) (r ia.1, ia.2)) : EuclideanSpace ℝ (Fin (k+1) × Fin m)))
      atTop (id : EuclideanSpace ℝ (Fin (k+1) × Fin m) → _) (fun _ => P)
      (multivariateGaussian 0 W) := by
  exact grid_levels_tendsto_of_blocks e _ (stationaryMDS_lagZero_posSemidef hM) r hr h0
    (result_16_2_finite_dimensional_limit_distributions e F hM r hr)

set_option maxHeartbeats 2400000 in
/-- ECON Result (16.2 Functional Central Limit Theorem). Limits on sorted grids determine
all finite coordinate projections. -/
theorem path_fdd_of_sorted_grid {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} (e : VectorSeries Ω m)
    (S : Matrix (Fin m) (Fin m) ℝ) (he : ∀ t, Measurable (e t))
    {ν : Measure (UnitPath m)} (hν : IsVectorBrownianPathLaw S ν)
    (hGrid : ∀ {k : ℕ} (r : Fin (k+1) → UnitTime), StrictMono r → (r 0 : ℝ) = 0 →
      let W : Matrix (Fin (k+1) × Fin m) (Fin (k+1) × Fin m) ℝ := fun ia jb =>
        min (r ia.1 : ℝ) (r jb.1 : ℝ) * S ia.2 jb.2
      TendstoInDistribution (fun n ω => (WithLp.toLp 2 (fun ia : Fin (k+1) × Fin m =>
        (normalizedPartialSumPath e n ω) (r ia.1, ia.2)) :
          EuclideanSpace ℝ (Fin (k+1) × Fin m)))
        atTop (id : EuclideanSpace ℝ (Fin (k+1) × Fin m) → _) (fun _ => P)
        (multivariateGaussian 0 W)) :
    FDDConvergesOuter (fun _ => P) (normalizedPartialSumPath e) ν := by
  classical
  intro d θ
  let t₀ : UnitTime := ⟨0, by simp⟩
  let U : Finset UnitTime := insert t₀ (Finset.univ.image (fun i : Fin d => (θ i).1))
  have h₀ : t₀ ∈ U := Finset.mem_insert_self _ _
  have hU : 0 < U.card := Finset.card_pos.2 ⟨t₀,h₀⟩
  let k := U.card-1
  have hk : U.card = k+1 := by dsimp [k]; omega
  let o := U.orderIsoOfFin hk
  let r (i : Fin (k+1)) : UnitTime := (o i).val
  have hr : StrictMono r := o.strictMono
  have h0 : (r 0 : ℝ) = 0 := by
    let j := o.symm ⟨t₀,h₀⟩
    have hj : r j = t₀ := congrArg Subtype.val (o.apply_symm_apply ⟨t₀,h₀⟩)
    have hle := hr.monotone (Fin.zero_le j)
    rw [hj] at hle
    exact le_antisymm hle (r 0).property.1
  let idx (i : Fin d) : Fin (k+1) × Fin m :=
    (o.symm ⟨(θ i).1, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩,
     (θ i).2)
  have hIdx (i : Fin d) : (r (idx i).1, (idx i).2) = θ i := by
    have hfirst : r (idx i).1 = (θ i).1 := congrArg Subtype.val (o.apply_symm_apply _)
    exact Prod.ext hfirst rfl
  let J := EuclideanSpace ℝ (Fin (k+1) × Fin m)
  let A (p : UnitPath m) : J := WithLp.toLp 2 (fun ia => p (r ia.1,ia.2))
  let B (v : J) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i => v.ofLp (idx i))
  have hB : Continuous B := (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp
    (continuous_pi (fun i => PiLp.continuous_apply 2 (fun _ : Fin (k+1) × Fin m => ℝ) (idx i)))
  have hA : Measurable A := (MeasurableEquiv.toLp 2 _).measurable.comp
    (Measurable.of_eval fun ia =>
      (lp.evalCLM ℝ (fun _ : UnitTime × Fin m => ℝ) ∞ (r ia.1,ia.2)).continuous.measurable)
  have hBA (p : UnitPath m) : B (A p) = finiteCoordinateProjection θ p := by
    apply WithLp.ofLp_injective 2
    funext i
    change p (r (idx i).1, (idx i).2) = p (θ i)
    rw [hIdx]
  let W : Matrix (Fin (k+1) × Fin m) (Fin (k+1) × Fin m) ℝ := fun ia jb =>
    min (r ia.1 : ℝ) (r jb.1 : ℝ) * S ia.2 jb.2
  have hνA : ν.map A = multivariateGaussian 0 W := hν.gaussian_marginals r
  have hνBA : ν.map (finiteCoordinateProjection θ) = (multivariateGaussian 0 W).map B := by
    rw [← hνA, Measure.map_map hB.measurable hA]
    congr 1
    funext p
    exact (hBA p).symm
  have hBase : TendstoInDistribution (fun n ω => A (normalizedPartialSumPath e n ω))
      atTop (id : J → J) (fun _ => P) (multivariateGaussian 0 W) :=
    hGrid r hr h0
  have hL := hBase.continuous_comp hB
  have hMeas (n : ℕ) : Measurable (fun ω => finiteCoordinateProjection θ (normalizedPartialSumPath e n ω)) := by
    apply (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable.comp
    refine Measurable.of_eval fun i => ?_
    have hh : Measurable (vectorPartialSum e (seriesGridIndex n (θ i).1)) :=
      Finset.measurable_fun_sum _ fun j _ => he ((j.val : ℤ)+1)
    exact ((PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) (θ i).2).measurable.comp hh).const_mul _
  apply (weakConvergesOuter_of_measurable hMeas).2
  intro g
  have hT := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hL.tendsto) g
  change Tendsto (fun n => ∫ y, g y ∂P.map (fun ω => B (A (normalizedPartialSumPath e n ω))))
    atTop (𝓝 (∫ y, g y ∂(multivariateGaussian 0 W).map B)) at hT
  simpa only [hBA, hνBA] using hT

set_option maxHeartbeats 2400000 in
/-- Arbitrary finite coordinate projections converge to their Brownian path marginals. -/
theorem stationaryMDS_path_fdd {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} (e : VectorSeries Ω m)
    (F : Filtration ℤ ‹MeasurableSpace Ω›) (hM : StationaryErgodicMDS P e F)
    {ν : Measure (UnitPath m)} (hν : IsVectorBrownianPathLaw (seriesLagCovariance P e 0) ν) :
    FDDConvergesOuter (fun _ => P) (normalizedPartialSumPath e) ν := by
  exact path_fdd_of_sorted_grid e _ hM.measurable hν
    (fun r hr h0 => stationaryMDS_grid_levels_tendsto e F hM r hr h0)

end Hansen_METRICS.Ch16
