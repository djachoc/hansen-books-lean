import Hansen_METRICS.Ch16.UnitRootLevelMeans
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section

open Set Filter MeasureTheory
open AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped Topology NNReal ENNReal Matrix Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch16

private def trendWeight (j : Fin 2) (t : ℝ) : ℝ := if j = 0 then 1 else t

private theorem design_eq_weight (n t : ℕ) (j : Fin 2) :
    linearTrendDesign n t j = trendWeight j ((t : ℝ) / n) := by
  fin_cases j <;> simp [linearTrendDesign, trendWeight]

/-- ECON Theorem 16.5. The two-column sample design for intercept and scaled time. -/
def trendDesignMatrix (n : ℕ) : Matrix (Fin n) (Fin 2) ℝ :=
  fun i j => linearTrendDesign n (i.val+1) j

/-- ECON Theorem 16.5. The normalized Gram matrix of the linear trend design. -/
def trendGram (n : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (n : ℝ)⁻¹ • ((trendDesignMatrix n)ᵀ * trendDesignMatrix n)

/-- ECON Theorem 16.5. The limiting Gram matrix of the linear trend design. -/
def limitTrendGram : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1/2; 1/2, 1/3]

private theorem trendWeight_integral_eq_gram (i j : Fin 2) :
    (∫ t in (0 : ℝ)..1, trendWeight i t * trendWeight j t) = limitTrendGram i j := by
  have h1 : (∫ t in (0 : ℝ)..1, t) = 1/2 := by
    rw [← show (fun t : ℝ => t^1) = (fun t => t) from by simp, integral_pow]
    norm_num
  have h2 : (∫ t in (0 : ℝ)..1, t*t) = 1/3 := by
    simp only [← pow_two, integral_pow]
    norm_num
  fin_cases i <;> fin_cases j <;> norm_num [trendWeight, limitTrendGram, h1, h2]

/-- ECON Theorem 16.5. The normalized sample trend Gram converges to the continuous design Gram. -/
theorem tendsto_trendGram : Tendsto trendGram atTop (𝓝 limitTrendGram) := by
  apply tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  let f (t : ℝ) := trendWeight i t * trendWeight j t
  have hc : Continuous f := (by unfold trendWeight; split <;> fun_prop : Continuous (trendWeight i)).mul
    (by unfold trendWeight; split <;> fun_prop : Continuous (trendWeight j))
  have h0 : Tendsto (fun n : ℕ => ((0 : ℕ) : ℝ) / n) atTop (𝓝 0) := by simp
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) / n) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact (div_self (Nat.cast_ne_zero.mpr hn.ne')).symm
  have h := tendsto_right_grid_sum hc (fun _ => 0) id (by simp) h0 (by simpa using h1)
  change Tendsto _ atTop (𝓝 (∫ t in (0 : ℝ)..1, trendWeight i t * trendWeight j t)) at h
  rw [trendWeight_integral_eq_gram] at h
  refine h.congr fun n => ?_
  change (n : ℝ)⁻¹ * (∑ r ∈ Finset.range n, f (((0+r+1 : ℕ) : ℝ)/n)) = trendGram n i j
  rw [← Fin.sum_univ_eq_sum_range (fun r : ℕ => f (((0+r+1 : ℕ) : ℝ)/n))]
  simp only [f, trendGram, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
    trendDesignMatrix, design_eq_weight, zero_add]

/-- ECON Theorem 16.5. The limiting linear trend Gram has the stated explicit inverse. -/
theorem limitTrendGram_inv : limitTrendGram⁻¹ = !![4, -6; -6, 12] := by
  apply Matrix.inv_eq_left_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [limitTrendGram, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

/-- ECON Theorem 16.5. The inverse normalized sample trend Gram converges to the inverse continuous design Gram. -/
theorem tendsto_inverse_trendGram :
    Tendsto (fun n => (trendGram n)⁻¹) atTop (𝓝 limitTrendGram⁻¹) := by
  have hinv : ContinuousAt Ring.inverse limitTrendGram.det := by
    have hd : limitTrendGram.det ≠ 0 := by norm_num [limitTrendGram, Matrix.det_fin_two]
    rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ hd
  exact (continuousAt_matrix_inv _ hinv).tendsto.comp tendsto_trendGram

private def trendMomentRows {m : ℕ} (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) :
    Matrix (Fin 2) (Fin m) ℝ :=
  fun i j => if i = 0 then p.1.ofLp j else p.2.ofLp j

private theorem continuous_trendMomentRows {m : ℕ} : Continuous (trendMomentRows (m := m)) := by
  apply continuous_matrix
  intro i j
  unfold trendMomentRows
  split <;> fun_prop

private theorem limit_trend_product {m : ℕ} (p : UnitPath m) :
    limitTrendGram⁻¹ * trendMomentRows (unitPathIntegral (fun _ => 1) 0 1 p,
      unitPathIntegral id 0 1 p) = brownianTrendCoefficient p := by
  ext i j
  rw [limitTrendGram_inv]
  fin_cases i <;> simp [trendMomentRows, brownianTrendCoefficient, Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg]

/-- ECON Theorem 16.5. Rescaling the trend Gram rescales its total inverse, including singular designs. -/
theorem inverse_smul_trend {A : Matrix (Fin 2) (Fin 2) ℝ} {c : ℝ} (hc : c ≠ 0) :
    (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  by_cases hA : IsUnit A.det
  · exact Matrix.inv_smul' A (Units.mk0 c hc) hA
  · have hzero : A.det = 0 := by
      by_contra h
      exact hA (isUnit_iff_ne_zero.mpr h)
    have hAc : ¬ IsUnit (c • A).det := by simp [hzero]
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hAc, Matrix.nonsing_inv_apply_not_isUnit _ hA, smul_zero]

private theorem normalizedTrend_grid_relation {Ω : Type*} {m : ℕ} (Y : VectorSeries Ω m)
    (n : ℕ) (ω : Ω) :
    (trendGram n)⁻¹ * trendMomentRows
      (weightedLevelGridReadout (fun _ => 1) n 0 n n (normalizedLevelPath Y n ω),
      weightedLevelGridReadout id n 0 n n (normalizedLevelPath Y n ω)) =
      (Real.sqrt n)⁻¹ • linearTrendCoefficient n (fun t => Y t ω) := by
  let B : Matrix (Fin n) (Fin m) ℝ := fun i j => (Y (i.val+1) ω).ofLp j
  let r : ℝ := (Real.sqrt n)⁻¹
  let c : ℝ := (n : ℝ)⁻¹
  have hAt (i : Fin n) (j : Fin m) :
      normalizedLevelPath Y n ω (levelGridTime n (i.val+1),j) = r * B i j := by
    change (((Real.sqrt n)⁻¹ • Y (seriesGridIndex n (levelGridTime n (i.val+1))) ω) :
      EuclideanSpace ℝ (Fin m)).ofLp j = _
    rw [seriesGridIndex_levelGridTime, min_eq_right (Nat.succ_le_of_lt i.isLt)]
    rfl
  have hTime (i : Fin n) : (levelGridTime n (i.val+1)).val = (((i.val+1 : ℕ) : ℝ)/n) := by
    simp only [levelGridTime, min_eq_right (Nat.succ_le_of_lt i.isLt)]
  have hCross : trendMomentRows
      (weightedLevelGridReadout (fun _ => 1) n 0 n n (normalizedLevelPath Y n ω),
      weightedLevelGridReadout id n 0 n n (normalizedLevelPath Y n ω)) =
      (c*r) • ((trendDesignMatrix n)ᵀ * B) := by
    ext i j
    fin_cases i <;>
      simp only [trendMomentRows, zero_add, weightedLevelGridReadout, WithLp.ofLp_toLp,
        Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, trendDesignMatrix,
        design_eq_weight, trendWeight, Fin.zero_eta, Fin.mk_one, one_ne_zero, ite_false,
        ite_eq_left, id_eq, hAt, hTime, smul_eq_mul, one_mul, c]
    all_goals
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      ring
  rw [hCross]
  change (c • ((trendDesignMatrix n)ᵀ * trendDesignMatrix n))⁻¹ * ((c*r) • ((trendDesignMatrix n)ᵀ * B)) =
      r • (((trendDesignMatrix n)ᵀ * trendDesignMatrix n)⁻¹ * (trendDesignMatrix n)ᵀ * B)
  by_cases hn : n = 0
  · simp [r, c, hn]
  have hc : c ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hn)
  rw [inverse_smul_trend hc, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ← mul_assoc c⁻¹, inv_mul_cancel₀ hc, one_mul, Matrix.mul_assoc]

private theorem tight_map_of_continuous {D E : Type*}
    [PseudoMetricSpace D] [MeasurableSpace D] [BorelSpace D]
    [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {ν : Measure D} {f : D → E} (hf : Continuous f)
    (ht : IsTightMeasureSet ({ν} : Set (Measure D))) :
    IsTightMeasureSet ({ν.map f} : Set (Measure E)) := by
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  obtain ⟨K, hK, hν⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht ε hε
  have hK' := hK.image hf
  refine ⟨f '' K, hK', ?_⟩
  intro μ hμ
  have heq := Set.mem_singleton_iff.mp hμ
  subst μ
  rw [Measure.map_apply hf.measurable hK'.isClosed.measurableSet.compl]
  exact (measure_mono (show f ⁻¹' (f '' K)ᶜ ⊆ Kᶜ from
    fun x hx hKx => hx (Set.mem_image_of_mem f hKx))).trans (hν ν (Set.mem_singleton ν))

/-- ECON Result (16.6 sample mean and linear trend regression under a unit root).
The normalized linear-trend regression coefficients converge to projection
of the Brownian path on one and time. -/
private theorem unit_root_trend_joint {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} (Y : VectorSeries Ω m)
    (S : Matrix (Fin m) (Fin m) ℝ) (ν : Measure (UnitPath m))
    (hB : IsVectorBrownianPathLaw S ν)
    (hF : WeakConvergesOuter (fun _ => P) (normalizedLevelPath Y) ν) :
    let readLimit := fun p : UnitPath m =>
      (p, unitPathIntegral (fun _ => 1) 0 1 p, brownianTrendCoefficient p)
    WeakConvergesOuter (fun _ => P)
      (fun (n : ℕ) ω => (normalizedLevelPath Y n ω,
        (Real.sqrt n)⁻¹ • levelIntervalMean (fun t => Y t ω) 0 n,
        (Real.sqrt n)⁻¹ • linearTrendCoefficient n (fun t => Y t ω)))
      (ν.map readLimit) ∧ AEMeasurable readLimit ν ∧
      IsTightMeasureSet ({ν.map readLimit} : Set (Measure _)) := by
  intro readLimit
  have := hB.probability
  let C := {p : UnitPath m | ∀ j : Fin m, Continuous (fun t : UnitTime => p (t,j))}
  have hC : IsClosed C := isClosed_continuousUnitPaths m
  have hνC : ν Cᶜ = 0 := ae_iff.mp hB.continuous_paths
  have h0 : (0 : ℝ) ∈ UnitTime := by norm_num [UnitTime]
  have h1 : (1 : ℝ) ∈ UnitTime := by norm_num [UnitTime]
  have hzero : Tendsto (fun n : ℕ => ((0 : ℕ) : ℝ) / n) atTop (𝓝 0) := by simp
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact (div_self (Nat.cast_ne_zero.mpr hn.ne')).symm
  have hW0 : ∀ t ∈ UnitTime, ‖(1 : ℝ)‖ ≤ ((1 : ℝ≥0) : ℝ) := by simp
  have hW1 : ∀ t ∈ UnitTime, ‖id t‖ ≤ ((1 : ℝ≥0) : ℝ) := fun t ht => by
    change ‖t‖ ≤ (1 : ℝ)
    rw [Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact ht.2
  obtain ⟨f0,L0,h0L,hf0⟩ := exists_weighted_grid_limit_extension (m := m) continuous_const hW0
    (fun _ => 0) id id (by simp) h0 h1 (by norm_num) (γ := 1) one_ne_zero
    hzero (by simpa using hone) hone
  obtain ⟨f1,L1,h1L,hf1⟩ := exists_weighted_grid_limit_extension (m := m) continuous_id hW1
    (fun _ => 0) id id (by simp) h0 h1 (by norm_num) (γ := 1) one_ne_zero
    hzero (by simpa using hone) hone
  obtain ⟨M0,h0M⟩ := weightedLevelGridReadout_lipschitz (m := m) hW0
  obtain ⟨M1,h1M⟩ := weightedLevelGridReadout_lipschitz (m := m) hW1
  let f (p : UnitPath m) := (p, f0 p, f1 p)
  let F (n : ℕ) (p : UnitPath m) :=
    (p, weightedLevelGridReadout (fun _ => 1) n 0 n n p, weightedLevelGridReadout id n 0 n n p)
  have hLip : LipschitzWith (max 1 (max L0 L1)) f :=
    (LipschitzWith.id : LipschitzWith 1 (id : UnitPath m → UnitPath m)).prodMk (h0L.prodMk h1L)
  have hW := outer_weakConverges_lipschitz_readouts hF hB.tight hC hνC f F hLip
    (fun n => (LipschitzWith.id : LipschitzWith 1 (id : UnitPath m → UnitPath m)).prodMk
      ((h0M n 0 n n le_rfl).prodMk (h1M n 0 n n le_rfl)))
    (fun p hp => tendsto_const_nhds.prodMk_nhds ((hf0 p hp).2.prodMk_nhds (hf1 p hp).2))
  let X (n : ℕ) (ω : Ω) := F n (normalizedLevelPath Y n ω)
  let r := limitTrendGram⁻¹
  have hPair := hW.continuous_comp (show Continuous (fun v => (r,v)) from continuous_const.prodMk continuous_id)
  have hDet : ∀ ε > 0, Tendsto
      (fun n : ℕ => P.real {ω : Ω | ε ≤ dist (r, X n ω) ((trendGram n)⁻¹, X n ω)}) atTop (𝓝 0) := by
    intro ε hε
    apply tendsto_const_nhds.congr'
    have he := Metric.tendsto_nhds.mp tendsto_inverse_trendGram ε hε
    filter_upwards [he] with n hn
    have hEmpty : {ω : Ω | ε ≤ dist (r, X n ω) ((trendGram n)⁻¹, X n ω)} = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun ω hω => ?_
      have hω' : ε ≤ dist (r, X n ω) ((trendGram n)⁻¹, X n ω) := hω
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_comm] at hω'
      exact (not_le_of_gt hn) hω'
    rw [hEmpty]
    simp
  have hPair' : WeakConvergesOuter (fun _ => P)
      (fun n ω => ((trendGram n)⁻¹, X n ω)) ((ν.map f).map (fun v => (r,v))) :=
    hPair.slutsky_of_tendstoInOuterProbability_dist hDet
  let mapResult (v : Matrix (Fin 2) (Fin 2) ℝ × (UnitPath m ×
      EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m))) :=
    (v.2.1, v.2.2.1, v.1 * trendMomentRows v.2.2)
  have hMap : Continuous mapResult := continuous_snd.fst.prodMk
    (continuous_snd.snd.fst.prodMk
      (continuous_fst.matrix_mul (continuous_trendMomentRows.comp continuous_snd.snd)))
  have hR := hPair'.continuous_comp hMap
  have hcPair : Continuous ((fun v => (r,v)) ∘ f) :=
    continuous_const.prodMk hLip.continuous
  rw [Measure.map_map (by fun_prop : Measurable (fun v => (r,v))) hLip.continuous.measurable,
    Measure.map_map hMap.measurable hcPair.measurable] at hR
  have hLimitEq : mapResult ∘ (fun v => (r,v)) ∘ f =ᵐ[ν] readLimit := by
    filter_upwards [hB.continuous_paths] with p hp
    have h0Eq := (hf0 p hp).1
    have h1Eq := (hf1 p hp).1
    simp only [inv_one, one_smul] at h0Eq h1Eq
    change (p, f0 p, r * trendMomentRows (f0 p, f1 p)) =
      (p, unitPathIntegral (fun _ => 1) 0 1 p, brownianTrendCoefficient p)
    rw [h0Eq, h1Eq, limit_trend_product]
  have hRead :
      (fun n => mapResult ∘ (fun ω => ((trendGram n)⁻¹, X n ω))) = fun (n : ℕ) ω =>
        (normalizedLevelPath Y n ω, (Real.sqrt n)⁻¹ • levelIntervalMean (fun t => Y t ω) 0 n,
          (Real.sqrt n)⁻¹ • linearTrendCoefficient n (fun t => Y t ω)) := by
    funext n ω
    exact congrArg (Prod.mk (normalizedLevelPath Y n ω))
      (Prod.ext (weightedLevelGridReadout_one_eq_mean Y n 0 n (by simp) ω)
        (normalizedTrend_grid_relation Y n ω))
  rw [hRead, Measure.map_congr hLimitEq] at hR
  refine ⟨hR, (hMap.comp hcPair).measurable.aemeasurable.congr hLimitEq, ?_⟩
  rw [← Measure.map_congr hLimitEq]
  exact tight_map_of_continuous (hMap.comp hcPair) hB.tight

/-- ECON Result (16.6 sample mean and linear trend regression under a unit root).
The normalized linear-trend regression coefficients converge to projection
of the Brownian path on one and time. -/
theorem unit_root_linear_trend {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} (Y : VectorSeries Ω m)
    (S : Matrix (Fin m) (Fin m) ℝ) (ν : Measure (UnitPath m))
    (hB : IsVectorBrownianPathLaw S ν)
    (hF : WeakConvergesOuter (fun _ => P) (normalizedLevelPath Y) ν) :
    WeakConvergesOuter (fun _ => P)
      (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ • linearTrendCoefficient n (fun t => Y t ω))
      (ν.map brownianTrendCoefficient) := by
  obtain ⟨hJ, hm, _⟩ := unit_root_trend_joint Y S ν hB hF
  have := hB.probability
  have : IsProbabilityMeasure (ν.map (fun p : UnitPath m =>
      (p, unitPathIntegral (fun _ => 1) 0 1 p, brownianTrendCoefficient p))) :=
    ⟨(Measure.map_apply_of_aemeasurable hm MeasurableSet.univ).trans (by simp)⟩
  let π := fun z : UnitPath m × EuclideanSpace ℝ (Fin m) × Matrix (Fin 2) (Fin m) ℝ => z.2.2
  have hπ : Continuous π := continuous_snd.snd
  have h := hJ.continuous_comp hπ
  rw [AEMeasurable.map_map_of_aemeasurable hπ.measurable.aemeasurable hm] at h
  exact h


private def liftCoordinates (m : ℕ) : (Fin m → ℝ) →L[ℝ] UnitPath m := by
  let L (a : Fin m → ℝ) : UnitPath m :=
    ⟨fun z => a z.2, memℓp_infty (⟨‖a‖, by
      rintro _ ⟨⟨t, j⟩, rfl⟩
      exact norm_le_pi_norm a j⟩)⟩
  exact LinearMap.mkContinuous
    { toFun := L
      map_add' := fun a b => lp.ext (funext fun _ => rfl)
      map_smul' := fun c a => lp.ext (funext fun _ => rfl) }
    1 (fun a => by
      rw [one_mul]
      exact lp.norm_le_of_forall_le (norm_nonneg a) fun z => norm_le_pi_norm a z.2)

/-- ECON Theorem 16.5. The time coordinate as a bounded path. -/
def clockPath (m : ℕ) (g : UnitTime → UnitTime) : UnitPath m :=
  ⟨fun z => (g z.1 : ℝ), memℓp_infty (⟨1, by
    rintro _ ⟨⟨t, j⟩, rfl⟩
    change ‖(g t : ℝ)‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (g t).property.1]
    exact (g t).property.2⟩)⟩

/-- ECON Theorem 16.5. The step-function time coordinate. -/
def gridClock (m n : ℕ) : UnitPath m :=
  clockPath m (fun t => levelGridTime n (seriesGridIndex n t).val)

/-- ECON Theorem 16.5. The value of the time coordinate on the sample grid. -/
theorem gridClock_entry (m n : ℕ) (z : UnitTime × Fin m) :
    gridClock m n z = ((seriesGridIndex n z.1).val : ℝ) / n := by
  change ((min n (seriesGridIndex n z.1).val : ℕ) : ℝ) / n = _
  rw [min_eq_right (Nat.le_of_lt_succ (seriesGridIndex n z.1).isLt)]

/-- ECON Theorem 16.5. The step-function time coordinate converges uniformly. -/
theorem tendsto_gridClock (m : ℕ) :
    Tendsto (gridClock m) atTop (𝓝 (clockPath m id)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hinv
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [dist_eq_norm]
  apply lp.norm_le_of_forall_le (inv_nonneg.mpr hnR.le)
  intro z
  have ht := z.1.property
  have hx : 0 ≤ (n : ℝ) * (z.1 : ℝ) := mul_nonneg hnR.le ht.1
  have hle : (⌊(n : ℝ) * (z.1 : ℝ)⌋₊ : ℝ) ≤ (n : ℝ) * (z.1 : ℝ) := Nat.floor_le hx
  have hlt : (n : ℝ) * (z.1 : ℝ) < (⌊(n : ℝ) * (z.1 : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hle_n : (n : ℝ) * (z.1 : ℝ) ≤ (n : ℝ) :=
    (mul_le_mul_of_nonneg_left ht.2 hnR.le).trans_eq (mul_one _)
  have hfloor_n : (⌊(n : ℝ) * (z.1 : ℝ)⌋₊ : ℝ) ≤ (n : ℝ) := hle.trans hle_n
  have hcap : ⌊(n : ℝ) * (z.1 : ℝ)⌋₊ ≤ n := by exact_mod_cast hfloor_n
  have hindex : (seriesGridIndex n z.1).val = ⌊(n : ℝ) * (z.1 : ℝ)⌋₊ :=
    min_eq_right hcap
  change ‖gridClock m n z - (z.1 : ℝ)‖ ≤ _
  rw [gridClock_entry, hindex, Real.norm_eq_abs]
  have hleft : (⌊(n : ℝ) * (z.1 : ℝ)⌋₊ : ℝ) / n ≤ (z.1 : ℝ) :=
    (div_le_iff₀ hnR).2 (by simpa only [mul_comm] using hle)
  have hright : (z.1 : ℝ) ≤ ((⌊(n : ℝ) * (z.1 : ℝ)⌋₊ : ℝ) + 1) / n :=
    (le_div_iff₀ hnR).2 (by simpa only [mul_comm] using hlt.le)
  rw [add_div, one_div] at hright
  rw [abs_of_nonpos (sub_nonpos.mpr hleft)]
  linarith

private def affineResidual {m : ℕ}
    (g p : UnitPath m) (a b : Fin m → ℝ) : UnitPath m :=
  p - liftCoordinates m a - g * liftCoordinates m b

private theorem affineResidual_apply {m : ℕ}
    (g p : UnitPath m) (a b : Fin m → ℝ) (z : UnitTime × Fin m) :
    affineResidual g p a b z = p z - a z.2 - g z * b z.2 := rfl

private theorem affineResidual_limit {m : ℕ} (p : UnitPath m) (a b : Fin m → ℝ) :
    affineResidual (clockPath m id) p a b = removeAffinePath p a b :=
  lp.ext (funext fun _ => rfl)

private def endpointZero : UnitTime := ⟨0, by norm_num [UnitTime]⟩
private def endpointOne : UnitTime := ⟨1, by norm_num [UnitTime]⟩

private def pathAt {m : ℕ} (t : UnitTime) : UnitPath m →L[ℝ] (Fin m → ℝ) :=
  ContinuousLinearMap.pi (fun j => lp.evalCLM ℝ (fun _ : UnitTime × Fin m => ℝ) ∞ (t,j))

private def trendRow {m : ℕ} (i : Fin 2) :
    Matrix (Fin 2) (Fin m) ℝ →L[ℝ] (Fin m → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => A i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- ECON Theorem 16.5. The time coordinate has uniform norm at most one. -/
theorem clockPath_norm_le (m : ℕ) (g : UnitTime → UnitTime) :
    ‖clockPath m g‖ ≤ 1 := by
  apply lp.norm_le_of_forall_le zero_le_one
  intro z
  change ‖(g z.1 : ℝ)‖ ≤ 1
  rw [Real.norm_eq_abs, abs_of_nonneg (g z.1).property.1]
  exact (g z.1).property.2

private theorem residual_readout {Ω J : Type*}
    [MeasurableSpace Ω] [MeasurableSpace J] [PseudoMetricSpace J] [BorelSpace J]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure J} [IsProbabilityMeasure ν]
    {m : ℕ} {X : ℕ → Ω → J}
    (hx : WeakConvergesOuter (fun _ => P) X ν)
    (ht : IsTightMeasureSet ({ν} : Set (Measure J)))
    (p : J → UnitPath m) (a b : J → Fin m → ℝ)
    {L A B : ℝ≥0} (hp : LipschitzWith L p) (ha : LipschitzWith A a) (hb : LipschitzWith B b) :
    WeakConvergesOuter (fun _ => P)
      (fun n ω => affineResidual (gridClock m n) (p (X n ω)) (a (X n ω)) (b (X n ω)))
      (ν.map (fun x => affineResidual (clockPath m id) (p x) (a x) (b x))) ∧
    Continuous (fun x => affineResidual (clockPath m id) (p x) (a x) (b x)) := by
  let F (g : UnitPath m) (x : J) := affineResidual g (p x) (a x) (b x)
  have hL (g : UnitPath m) (hg : ‖g‖ ≤ 1) :
      LipschitzWith (L + ‖liftCoordinates m‖₊ * A + ‖liftCoordinates m‖₊ * B) (F g) := by
    apply (hp.sub ((liftCoordinates m).lipschitzWith.comp ha)).sub
    have h := (liftCoordinates m).lipschitzWith.comp hb
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, ← mul_sub]
    refine (norm_mul_le _ _).trans ?_
    have h' := h.dist_le_mul x y
    rw [dist_eq_norm] at h'
    exact (mul_le_mul_of_nonneg_right hg (norm_nonneg _)).trans
      (by simpa only [one_mul, Function.comp_apply] using h')
  have h0 := hL (clockPath m id) (clockPath_norm_le _ _)
  have hFn (n : ℕ) := hL (gridClock m n) (clockPath_norm_le _ _)
  have hPoint (x : J) (_ : x ∈ (Set.univ : Set J)) :
      Tendsto (fun n => F (gridClock m n) x) atTop (𝓝 (F (clockPath m id) x)) := by
    exact tendsto_const_nhds.sub ((tendsto_gridClock m).mul tendsto_const_nhds)
  exact ⟨outer_weakConverges_lipschitz_readouts hx ht isClosed_univ (by simp)
    (F (clockPath m id)) (fun n => F (gridClock m n)) h0 hFn hPoint, h0.continuous⟩

private theorem levelPathAt_zero {Ω : Type*} {m : ℕ} (Y : VectorSeries Ω m)
    (n : ℕ) (ω : Ω) (j : Fin m) :
    normalizedLevelPath Y n ω (endpointZero,j) = (Real.sqrt n)⁻¹ * (Y 0 ω).ofLp j := by
  have h : (seriesGridIndex n endpointZero).val = 0 := by simp [seriesGridIndex, endpointZero]
  change (Real.sqrt n)⁻¹ * (Y ((seriesGridIndex n endpointZero).val : ℤ) ω).ofLp j = _
  simp [h]

private theorem levelPathAt_one {Ω : Type*} {m : ℕ} (Y : VectorSeries Ω m)
    (n : ℕ) (ω : Ω) (j : Fin m) :
    normalizedLevelPath Y n ω (endpointOne,j) = (Real.sqrt n)⁻¹ * (Y n ω).ofLp j := by
  have h : (seriesGridIndex n endpointOne).val = n := by simp [seriesGridIndex, endpointOne]
  change (Real.sqrt n)⁻¹ * (Y ((seriesGridIndex n endpointOne).val : ℤ) ω).ofLp j = _
  simp [h]

private theorem normalized_demeaning {Ω : Type*} {m : ℕ} (Y : VectorSeries Ω m)
    (n : ℕ) (ω : Ω) :
    affineResidual (gridClock m n) (normalizedLevelPath Y n ω)
      (((Real.sqrt n)⁻¹ • levelIntervalMean (fun t => Y t ω) 0 n :
        EuclideanSpace ℝ (Fin m)).ofLp) 0 =
    normalizedGridResiduals n (demeanedLevels (fun t => Y t ω) n) := by
  apply lp.ext
  funext z
  rw [affineResidual_apply]
  change (Real.sqrt n)⁻¹ * (Y ((seriesGridIndex n z.1).val : ℤ) ω).ofLp z.2 -
    (Real.sqrt n)⁻¹ * (levelIntervalMean (fun t => Y t ω) 0 n).ofLp z.2 -
    gridClock m n z * 0 =
    (Real.sqrt n)⁻¹ * ((Y ((seriesGridIndex n z.1).val : ℤ) ω).ofLp z.2 -
      (levelIntervalMean (fun t => Y t ω) 0 n).ofLp z.2)
  ring

private theorem normalized_detrending {Ω : Type*} {m : ℕ} (Y : VectorSeries Ω m)
    (n : ℕ) (ω : Ω) :
    let C := (Real.sqrt n)⁻¹ • linearTrendCoefficient n (fun t => Y t ω)
    affineResidual (gridClock m n) (normalizedLevelPath Y n ω) (C 0) (C 1) =
      normalizedGridResiduals n (detrendedLevels (fun t => Y t ω) n) := by
  intro C
  apply lp.ext
  funext z
  rw [affineResidual_apply, gridClock_entry]
  let t := (seriesGridIndex n z.1).val
  let A := linearTrendCoefficient n (fun t => Y t ω)
  change (Real.sqrt n)⁻¹ * (Y (t : ℤ) ω).ofLp z.2 -
    (Real.sqrt n)⁻¹ * A 0 z.2 - (t : ℝ) / n * ((Real.sqrt n)⁻¹ * A 1 z.2) =
    (Real.sqrt n)⁻¹ * ((Y (t : ℤ) ω).ofLp z.2 -
      ∑ i : Fin 2, linearTrendDesign n t i * A i z.2)
  rw [Fin.sum_univ_two]
  simp only [linearTrendDesign, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private theorem normalized_bridge {Ω : Type*} {m : ℕ} (Y : VectorSeries Ω m)
    (n : ℕ) (ω : Ω) :
    let p := normalizedLevelPath Y n ω
    affineResidual (gridClock m n) p (fun j => p (endpointZero,j))
      (fun j => p (endpointOne,j) - p (endpointZero,j)) =
      normalizedGridResiduals n (differenceDetrendedLevels (fun t => Y t ω) n) := by
  intro p
  apply lp.ext
  funext z
  rw [affineResidual_apply, gridClock_entry]
  dsimp only [p]
  rw [levelPathAt_zero, levelPathAt_one]
  let t := (seriesGridIndex n z.1).val
  change (Real.sqrt n)⁻¹ * (Y (t : ℤ) ω).ofLp z.2 -
    (Real.sqrt n)⁻¹ * (Y 0 ω).ofLp z.2 - (t : ℝ) / n *
      ((Real.sqrt n)⁻¹ * (Y n ω).ofLp z.2 - (Real.sqrt n)⁻¹ * (Y 0 ω).ofLp z.2) =
    (Real.sqrt n)⁻¹ * ((Y (t : ℤ) ω).ofLp z.2 - (Y 0 ω).ofLp z.2 -
      (t : ℝ) / n * ((Y n ω).ofLp z.2 - (Y 0 ω).ofLp z.2))
  ring

private abbrev TrendInputs (m : ℕ) :=
  UnitPath m × EuclideanSpace ℝ (Fin m) × Matrix (Fin 2) (Fin m) ℝ

private def jointBrownianTrend {m : ℕ} (p : UnitPath m) : TrendInputs m :=
  (p, unitPathIntegral (fun _ => 1) 0 1 p, brownianTrendCoefficient p)

private def jointSampleTrend {Ω : Type*} {m : ℕ} (Y : VectorSeries Ω m)
    (n : ℕ) (ω : Ω) : TrendInputs m :=
  (normalizedLevelPath Y n ω, (Real.sqrt n)⁻¹ • levelIntervalMean (fun t => Y t ω) 0 n,
    (Real.sqrt n)⁻¹ • linearTrendCoefficient n (fun t => Y t ω))

private theorem meanProjection_lipschitz (m : ℕ) :
    LipschitzWith 1 (fun v : TrendInputs m => v.2.1) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul, Prod.dist_eq]
  exact (le_max_left _ _).trans (le_max_right _ _)

private theorem trendProjection_lipschitz (m : ℕ) :
    LipschitzWith 1 (fun v : TrendInputs m => v.2.2) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul, Prod.dist_eq]
  exact (le_max_right _ _).trans (le_max_right _ _)

private def residualMean {m : ℕ} (v : TrendInputs m) : Fin m → ℝ := v.2.1.ofLp
private def residualRow {m : ℕ} (i : Fin 2) (v : TrendInputs m) : Fin m → ℝ := trendRow i v.2.2
private def residualEndpoint {m : ℕ} (t : UnitTime) (v : TrendInputs m) : Fin m → ℝ := pathAt t v.1

private theorem residualMean_lipschitz (m : ℕ) :
    ∃ K : ℝ≥0, LipschitzWith K (residualMean (m := m)) := by
  let unpack := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).toContinuousLinearMap
  exact ⟨_, unpack.lipschitzWith.comp (meanProjection_lipschitz m)⟩

private theorem residualRow_lipschitz (m : ℕ) (i : Fin 2) :
    ∃ K : ℝ≥0, LipschitzWith K (residualRow (m := m) i) :=
  ⟨_, (trendRow i).lipschitzWith.comp (trendProjection_lipschitz m)⟩

private theorem residualEndpoint_lipschitz (m : ℕ) (t : UnitTime) :
    ∃ K : ℝ≥0, LipschitzWith K (residualEndpoint (m := m) t) :=
  ⟨_, (pathAt t).lipschitzWith.comp LipschitzWith.prod_fst⟩

set_option maxHeartbeats 700000 in
private theorem transfer_trend_residual {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} (Y : VectorSeries Ω m)
    (ν : Measure (UnitPath m)) [IsProbabilityMeasure ν]
    (hJ : WeakConvergesOuter (fun _ => P) (jointSampleTrend Y) (ν.map jointBrownianTrend))
    (hm : AEMeasurable (jointBrownianTrend (m := m)) ν)
    (ht : IsTightMeasureSet ({ν.map jointBrownianTrend} : Set (Measure (TrendInputs m))))
    (a b : TrendInputs m → Fin m → ℝ)
    {A B : ℝ≥0} (ha : LipschitzWith A a) (hb : LipschitzWith B b)
    (data : ℕ → Ω → UnitPath m) (limit : UnitPath m → UnitPath m)
    (hData : ∀ n ω,
      affineResidual (gridClock m n) (jointSampleTrend Y n ω).1
        (a (jointSampleTrend Y n ω)) (b (jointSampleTrend Y n ω)) = data n ω)
    (hLimit : ∀ p,
      affineResidual (clockPath m id) p (a (jointBrownianTrend p)) (b (jointBrownianTrend p)) =
        limit p) :
    WeakConvergesOuter (fun _ => P) data (ν.map limit) := by
  have : IsProbabilityMeasure (ν.map jointBrownianTrend) :=
    ⟨(Measure.map_apply_of_aemeasurable hm MeasurableSet.univ).trans (by simp)⟩
  have hp : LipschitzWith 1 (fun x : TrendInputs m => x.1) := LipschitzWith.prod_fst
  obtain ⟨h, hc⟩ := residual_readout hJ ht (fun x : TrendInputs m => x.1) a b hp ha hb
  rw [AEMeasurable.map_map_of_aemeasurable hc.measurable.aemeasurable hm] at h
  have hSeq : (fun n ω => affineResidual (gridClock m n) (jointSampleTrend Y n ω).1
      (a (jointSampleTrend Y n ω)) (b (jointSampleTrend Y n ω))) = data :=
    funext fun n => funext (hData n)
  have hLaw : (fun x : TrendInputs m => affineResidual (clockPath m id) x.1 (a x) (b x)) ∘
      jointBrownianTrend = limit := funext hLimit
  rwa [hSeq, hLaw] at h

set_option maxHeartbeats 700000 in
/-- ECON Theorem 16.5. Demeaning, ordinary linear detrending, and
first-difference detrending have the respective Brownian residual limits. -/
theorem theorem_16_5 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} (Y : VectorSeries Ω m)
    (S : Matrix (Fin m) (Fin m) ℝ) (ν : Measure (UnitPath m))
    (hB : IsVectorBrownianPathLaw S ν)
    (hF : WeakConvergesOuter (fun _ => P) (normalizedLevelPath Y) ν) :
    WeakConvergesOuter (fun _ => P)
      (fun (n : ℕ) ω => normalizedGridResiduals n (demeanedLevels (fun t => Y t ω) n))
      (ν.map demeanedBrownianPath) ∧
    WeakConvergesOuter (fun _ => P)
      (fun (n : ℕ) ω => normalizedGridResiduals n (detrendedLevels (fun t => Y t ω) n))
      (ν.map detrendedBrownianPath) ∧
    WeakConvergesOuter (fun _ => P)
      (fun (n : ℕ) ω => normalizedGridResiduals n (differenceDetrendedLevels (fun t => Y t ω) n))
      (ν.map brownianBridgePath) := by
  have := hB.probability
  have hJoint :
      WeakConvergesOuter (fun _ => P) (jointSampleTrend Y) (ν.map jointBrownianTrend) ∧
        AEMeasurable (jointBrownianTrend (m := m)) ν ∧
        IsTightMeasureSet ({ν.map jointBrownianTrend} : Set (Measure (TrendInputs m))) :=
    unit_root_trend_joint Y S ν hB hF
  obtain ⟨hJ, hm, ht⟩ := hJoint
  obtain ⟨_, hMean⟩ := residualMean_lipschitz m
  obtain ⟨_, hRow0⟩ := residualRow_lipschitz m 0
  obtain ⟨_, hRow1⟩ := residualRow_lipschitz m 1
  obtain ⟨_, hEnd0⟩ := residualEndpoint_lipschitz m endpointZero
  obtain ⟨_, hEnd1⟩ := residualEndpoint_lipschitz m endpointOne
  refine ⟨?_, ?_, ?_⟩
  · exact transfer_trend_residual Y ν hJ hm ht residualMean (fun _ => 0)
      hMean (LipschitzWith.const _) _ _ (normalized_demeaning Y)
      (fun p => affineResidual_limit p _ _)
  · exact transfer_trend_residual Y ν hJ hm ht (residualRow 0) (residualRow 1)
      hRow0 hRow1 _ _ (normalized_detrending Y) (fun p => affineResidual_limit p _ _)
  · exact transfer_trend_residual Y ν hJ hm ht (residualEndpoint endpointZero)
      (fun v => residualEndpoint endpointOne v - residualEndpoint endpointZero v)
      hEnd0 (hEnd1.sub hEnd0) _ _ (normalized_bridge Y)
      (fun p => affineResidual_limit p _ _)

end Hansen_METRICS.Ch16
