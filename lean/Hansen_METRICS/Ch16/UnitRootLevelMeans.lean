import Hansen_METRICS.Ch16.PathGridReadout

noncomputable section

open Set Filter MeasureTheory
open AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped Topology NNReal

namespace Hansen_METRICS.Ch16

/-- The sample block mean is the constant-weight readout of the normalized level path. -/
theorem weightedLevelGridReadout_one_eq_mean {Ω : Type*} {m : ℕ} (Y : VectorSeries Ω m)
    (n start count : ℕ) (h : start+count ≤ n) (ω : Ω) :
    weightedLevelGridReadout (fun _ => 1) n start count count (normalizedLevelPath Y n ω) =
      (Real.sqrt n)⁻¹ • levelIntervalMean (fun t => Y t ω) start count := by
  apply PiLp.ext
  intro j
  have hAt (i : Fin count) :
      (normalizedLevelPath Y n ω) (levelGridTime n (start+i.val+1),j) =
        (Real.sqrt n)⁻¹ * (Y (start+i.val+1) ω).ofLp j := by
    change (((Real.sqrt n)⁻¹ • Y (seriesGridIndex n (levelGridTime n (start+i.val+1))) ω) :
      EuclideanSpace ℝ (Fin m)).ofLp j = _
    rw [seriesGridIndex_levelGridTime, min_eq_right (show start+i.val+1 ≤ n by have := i.isLt; omega)]
    rfl
  change (count : ℝ)⁻¹ * ∑ i : Fin count,
      1 * (normalizedLevelPath Y n ω) (levelGridTime n (start+i.val+1),j) = _
  simp only [one_mul, hAt, levelIntervalMean, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, Nat.cast_add, Nat.cast_one, smul_eq_mul]
  rw [← Finset.mul_sum]
  ring

/-- A weighted grid statistic has a globally Lipschitz limit extension that
agrees with the corresponding integral on every continuous path. -/
theorem exists_weighted_grid_limit_extension {m : ℕ} {w : ℝ → ℝ} (hw : Continuous w) {W : ℝ≥0}
    (hW : ∀ t ∈ UnitTime, ‖w t‖ ≤ W)
    (start count divisor : ℕ → ℕ) (hgrid : ∀ n, start n + count n ≤ n)
    {a b γ : ℝ} (haI : a ∈ UnitTime) (hbI : b ∈ UnitTime) (hab : a ≤ b) (hγ : γ ≠ 0)
    (ha : Tendsto (fun n : ℕ => (start n : ℝ) / n) atTop (𝓝 a))
    (hb : Tendsto (fun n : ℕ => ((start n + count n : ℕ) : ℝ) / n) atTop (𝓝 b))
    (hD : Tendsto (fun n : ℕ => (divisor n : ℝ) / n) atTop (𝓝 γ)) :
    ∃ (f : UnitPath m → EuclideanSpace ℝ (Fin m)) (L : ℝ≥0), LipschitzWith L f ∧
      ∀ p : UnitPath m, (∀ j : Fin m, Continuous (fun t : UnitTime => p (t,j))) →
        f p = γ⁻¹ • unitPathIntegral w a b p ∧
        Tendsto (fun n => weightedLevelGridReadout w n (start n) (count n) (divisor n) p)
          atTop (𝓝 (f p)) := by
  obtain ⟨g, ⟨L,hL⟩, heq⟩ := exists_continuous_unitPathIntegral_extension (m := m)
    hw.measurable hab W.property (fun t ht => hW t ⟨haI.1.trans ht.1, ht.2.trans hbI.2⟩)
  refine ⟨fun p => γ⁻¹ • g p, ‖γ⁻¹‖₊ * L, (lipschitzWith_smul γ⁻¹).comp hL, fun p hp => ?_⟩
  have hg := heq (show p ∈ measurableUnitPaths m from fun j => (hp j).measurable)
  refine ⟨congrArg (fun x => γ⁻¹ • x) hg, ?_⟩
  change Tendsto _ atTop (𝓝 (γ⁻¹ • g p))
  rw [hg]
  exact weightedLevelGridReadout_tendsto hw start count divisor hgrid haI hbI hab hγ ha hb hD p hp

/-- The final grid endpoint tends to one. -/
theorem tendsto_whole_grid_ratio : Tendsto (fun n : ℕ => (n : ℝ) / n) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact (div_self (Nat.cast_ne_zero.mpr hn.ne')).symm

/-- The grid endpoint of the first half tends to one half. -/
theorem tendsto_first_half_grid_ratio :
    Tendsto (fun n : ℕ => ((n / 2 : ℕ) : ℝ) / n) atTop (𝓝 (1/2)) := by
  have hInv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hLower := (tendsto_const_nhds (x := (1/2 : ℝ))).sub hInv
  rw [sub_zero] at hLower
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hLower tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hfloor : (n : ℝ) ≤ 2 * ((n/2 : ℕ) : ℝ) + 1 := by exact_mod_cast (show n ≤ 2*(n/2)+1 by omega)
    apply (le_div_iff₀ hnR).2
    rw [sub_mul, inv_mul_cancel₀ hnR.ne']
    linarith
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hfloor : 2 * ((n/2 : ℕ) : ℝ) ≤ n := by exact_mod_cast (show 2*(n/2) ≤ n by omega)
    exact (div_le_iff₀ (Nat.cast_pos.mpr hn)).2 (by linarith)

/-- The fraction of observations in the second half tends to one half. -/
theorem tendsto_second_half_grid_ratio :
    Tendsto (fun n : ℕ => ((n - n / 2 : ℕ) : ℝ) / n) atTop (𝓝 (1/2)) := by
  have hh := tendsto_whole_grid_ratio.sub tendsto_first_half_grid_ratio
  rw [show (1 : ℝ) - 1/2 = 1/2 by norm_num] at hh
  refine hh.congr fun n => ?_
  rw [Nat.cast_sub (Nat.div_le_self n 2), sub_div]

/-- ECON Result (16.6 sample mean and linear trend regression under a unit root).
The normalized full and half-sample means converge to the corresponding
Brownian path integrals. -/
theorem unit_root_level_means {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} (Y : VectorSeries Ω m)
    (S : Matrix (Fin m) (Fin m) ℝ) (ν : Measure (UnitPath m))
    (hB : IsVectorBrownianPathLaw S ν)
    (hF : WeakConvergesOuter (fun _ => P) (normalizedLevelPath Y) ν) :
    WeakConvergesOuter (fun _ => P)
      (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ • levelIntervalMean (fun t => Y t ω) 0 n)
      (ν.map (unitPathIntegral (fun _ => 1) 0 1)) ∧
    WeakConvergesOuter (fun _ => P)
      (fun (n : ℕ) ω => ((Real.sqrt n)⁻¹ • levelIntervalMean (fun t => Y t ω) 0 (n/2),
        (Real.sqrt n)⁻¹ • levelIntervalMean (fun t => Y t ω) (n/2) (n-n/2)))
      (ν.map (fun p => ((2 : ℝ) • unitPathIntegral (fun _ => 1) 0 (1/2) p,
        (2 : ℝ) • unitPathIntegral (fun _ => 1) (1/2) 1 p))) := by
  have := hB.probability
  let C := {p : UnitPath m | ∀ j : Fin m, Continuous (fun t : UnitTime => p (t,j))}
  have hC : IsClosed C := isClosed_continuousUnitPaths m
  have hνC : ν Cᶜ = 0 := ae_iff.mp hB.continuous_paths
  let w : ℝ → ℝ := fun _ => 1
  have hw : Continuous w := continuous_const
  have hW : ∀ t ∈ UnitTime, ‖w t‖ ≤ ((1 : ℝ≥0) : ℝ) := by simp [w]
  have h0 : (0 : ℝ) ∈ UnitTime := by norm_num [UnitTime]
  have hhalf : (1/2 : ℝ) ∈ UnitTime := by norm_num [UnitTime]
  have h1 : (1 : ℝ) ∈ UnitTime := by norm_num [UnitTime]
  have hzero : Tendsto (fun n : ℕ => ((0 : ℕ) : ℝ) / n) atTop (𝓝 0) := by simp
  obtain ⟨M,hM⟩ := weightedLevelGridReadout_lipschitz (m := m) hW
  constructor
  · let G (n : ℕ) := weightedLevelGridReadout (m := m) w n 0 n n
    obtain ⟨g,L,hL,hg⟩ := exists_weighted_grid_limit_extension (m := m) hw hW
      (fun _ => 0) id id (by simp) h0 h1 (by norm_num) (γ := 1) one_ne_zero
      hzero (by simpa using tendsto_whole_grid_ratio) tendsto_whole_grid_ratio
    have hl := outer_weakConverges_lipschitz_readouts hF hB.tight hC hνC g G hL
      (fun n => hM n 0 n n le_rfl) (fun p hp => (hg p hp).2)
    have hLaw : ν.map g = ν.map (unitPathIntegral w 0 1) := by
      apply Measure.map_congr
      filter_upwards [hB.continuous_paths] with p hp
      simpa only [inv_one, one_smul] using (hg p hp).1
    rw [hLaw] at hl
    have hReadout : (fun n => G n ∘ normalizedLevelPath Y n) =
        (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ • levelIntervalMean (fun t => Y t ω) 0 n) := by
      funext n ω
      exact weightedLevelGridReadout_one_eq_mean Y n 0 n (Nat.zero_add _).le ω
    rwa [hReadout] at hl
  · let H (n : ℕ) (p : UnitPath m) :=
      (weightedLevelGridReadout w n 0 (n/2) (n/2) p,
       weightedLevelGridReadout w n (n/2) (n-n/2) (n-n/2) p)
    have hGridL (n : ℕ) : 0 + n/2 ≤ n := by simp only [zero_add, Nat.div_le_self]
    have hGridR (n : ℕ) : n/2 + (n-n/2) = n := Nat.add_sub_of_le (Nat.div_le_self n 2)
    obtain ⟨g,L,hL,hg⟩ := exists_weighted_grid_limit_extension (m := m) hw hW
      (fun _ => 0) (fun n => n/2) (fun n => n/2) hGridL h0 hhalf (by norm_num) (γ := 1/2)
      (by norm_num) hzero (by simpa using tendsto_first_half_grid_ratio) tendsto_first_half_grid_ratio
    obtain ⟨f,K,hK,hf⟩ := exists_weighted_grid_limit_extension (m := m) hw hW
      (fun n => n/2) (fun n => n-n/2) (fun n => n-n/2) (fun n => (hGridR n).le)
      hhalf h1 (by norm_num) (γ := 1/2) (by norm_num) tendsto_first_half_grid_ratio
      (by simpa only [hGridR] using tendsto_whole_grid_ratio) tendsto_second_half_grid_ratio
    have hh := outer_weakConverges_lipschitz_readouts hF hB.tight hC hνC (fun p => (g p,f p)) H
      (hL.prodMk hK) (fun n => (hM n 0 (n/2) (n/2) le_rfl).prodMk
        (hM n (n/2) (n-n/2) (n-n/2) le_rfl)) (fun p hp => (hg p hp).2.prodMk_nhds (hf p hp).2)
    have hLaw : ν.map (fun p => (g p,f p)) =
        ν.map (fun p => ((2 : ℝ) • unitPathIntegral w 0 (1/2) p,
          (2 : ℝ) • unitPathIntegral w (1/2) 1 p)) := by
      apply Measure.map_congr
      filter_upwards [hB.continuous_paths] with p hp
      have hInv : (1/2 : ℝ)⁻¹ = 2 := by norm_num
      simp only [(hg p hp).1, (hf p hp).1, hInv]
    rw [hLaw] at hh
    have hReadout : (fun n => H n ∘ normalizedLevelPath Y n) =
        (fun (n : ℕ) ω => ((Real.sqrt n)⁻¹ • levelIntervalMean (fun t => Y t ω) 0 (n/2),
          (Real.sqrt n)⁻¹ • levelIntervalMean (fun t => Y t ω) (n/2) (n-n/2))) := by
      funext n ω
      exact Prod.ext (weightedLevelGridReadout_one_eq_mean Y n 0 (n/2) (hGridL n) ω)
        (weightedLevelGridReadout_one_eq_mean Y n (n/2) (n-n/2) (hGridR n).le ω)
    rwa [hReadout] at hh

end Hansen_METRICS.Ch16

