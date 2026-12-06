import Hansen_METRICS.Ch14.StationaryMDS
import Hansen_METRICS.Ch16.TimeSeriesModels

/-! Predictable averages on stationary time-series histories and bounded time grids. -/

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Hansen_METRICS.Ch14 StatLean.TimeSeries
open scoped Topology

namespace Hansen_METRICS.Ch16

set_option maxHeartbeats 2200000 in
/-- A stationary ergodic process averages any integrable observable's conditional
means given the previous observations, starting at time one. -/
theorem stationary_predictable_observable_ae {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℤ → Ω → E}
    (hY : ∀ t, Measurable (Y t)) (hErg : ErgodicProcess P Y) {g : E → ℝ}
    (hg : Measurable g) (hI : Integrable (g ∘ Y 0) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
      ∑ i ∈ Finset.range n, P[g ∘ Y ((i : ℤ) + 1) | pastSigma Y i] ω)
      atTop (𝓝 (∫ ω, g (Y 0 ω) ∂P)) := by
  let Q := processLaw P Y
  let path := fun ω t => Y t ω
  have hPath : MeasurePreserving path P Q := ⟨measurable_pi_iff.mpr hY, rfl⟩
  let _ : IsProbabilityMeasure Q := ⟨by simp [Q, processLaw]⟩
  let D := fun t (y : ℤ → E) => y t
  let G := g ∘ D 0
  have hd (t : ℤ) : Measurable (D t) := measurable_pi_apply t
  have hG : Integrable G Q :=
    (integrable_map_measure (hg.comp (hd 0)).aestronglyMeasurable hPath.measurable.aemeasurable).2 hI
  let v := Q[G | pastSigma D (-1)]
  have hv : Integrable v Q := integrable_condExp
  have hShift (t : ℤ) : Q[g ∘ D (t + 1) | pastSigma D t] =ᵐ[Q] v ∘ timeShiftBy (t + 1) := by
    have h := condExp_comp_measurePreserving_history
      (strictlyStationary_shiftBy hErg.toMeasurePreserving (t + 1)) (pastSigma_le hd (-1)) hG
    rw [pastSigma_timeShiftBy, show (-1 : ℤ) + (t + 1) = t by ring] at h
    simpa only [G, D, Function.comp_def, timeShiftBy, zero_add, v] using h
  have hPull (t : ℤ) : P[g ∘ Y (t + 1) | pastSigma Y t] =ᵐ[P] (v ∘ timeShiftBy (t + 1)) ∘ path := by
    have hdt : Integrable (g ∘ D (t + 1)) Q := by
      have h := (strictlyStationary_shiftBy hErg.toMeasurePreserving (t + 1)).integrable_comp_of_integrable hG
      simpa only [G, D, Function.comp_def, timeShiftBy, zero_add] using h
    have h := condExp_comp_measurePreserving_history hPath (pastSigma_le hd t) hdt
    rw [pastSigma_comap] at h
    exact h.trans (hPath.quasiMeasurePreserving.ae_eq_comp (hShift t))
  have hMean : (∫ y, (v ∘ timeShift) y ∂Q) = ∫ ω, g (Y 0 ω) ∂P := by
    have hm := hErg.toMeasurePreserving
    have hvm : AEStronglyMeasurable v (Q.map timeShift) := by rw [hm.map_eq]; exact hv.aestronglyMeasurable
    change (∫ y, v (timeShift y) ∂Q) = _
    rw [← integral_map hm.measurable.aemeasurable hvm, hm.map_eq]
    change (∫ y, Q[G | pastSigma D (-1)] y ∂Q) = _
    rw [integral_condExp (pastSigma_le hd (-1))]
    exact integral_map hPath.measurable.aemeasurable hG.aestronglyMeasurable
  have hL := birkhoffAverage_ae_tendsto_integral hErg measurable_timeShift
    (hErg.toMeasurePreserving.integrable_comp_of_integrable hv)
  filter_upwards [hPath.quasiMeasurePreserving.ae hL, ae_all_iff.mpr hPull] with ω hω hω'
  rw [hMean] at hω
  refine hω.congr fun n => ?_
  simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  change v ((timeShiftBy 1) ((timeShiftBy 1)^[i] (path ω))) = _
  rw [iterate_timeShiftBy, mul_one, hω' (i : ℤ)]
  congr 1
  funext j
  change Y ((j + 1) + (i : ℤ)) ω = Y (j + ((i : ℤ) + 1)) ω
  rw [show (j + 1) + (i : ℤ) = j + ((i : ℤ) + 1) by ring]

/-- The bounded grid index agrees with the natural floor on the unit interval. -/
theorem seriesGridIndex_val (n : ℕ) (t : UnitTime) :
    (seriesGridIndex n t).val = ⌊(n : ℝ) * (t : ℝ)⌋₊ := by
  change min n ⌊(n : ℝ) * (t : ℝ)⌋₊ = _
  apply min_eq_right
  exact Nat.floor_le_of_le ((mul_le_mul_of_nonneg_left t.property.2 (Nat.cast_nonneg n)).trans_eq (mul_one _))

/-- Grid indices are increasing in time. -/
theorem seriesGridIndex_mono (n : ℕ) : Monotone (fun t => (seriesGridIndex n t).val) := by
  intro t s hts
  simp only [seriesGridIndex_val]
  exact Nat.floor_mono (mul_le_mul_of_nonneg_left hts (Nat.cast_nonneg n))

/-- Convergence of Cesàro averages implies convergence of the rescaled sums between two fixed grid times. -/
theorem grid_interval_average {x : ℕ → ℝ} {c : ℝ}
    (hx : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, x i) atTop (𝓝 c))
    {s t : UnitTime} (hst : s ≤ t) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
      ∑ i ∈ Finset.Ico (seriesGridIndex n s).val (seriesGridIndex n t).val, x i)
      atTop (𝓝 (((t : ℝ) - (s : ℝ)) * c)) := by
  have hAt (u : UnitTime) : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
      ∑ i ∈ Finset.range (seriesGridIndex n u).val, x i) atTop (𝓝 ((u : ℝ) * c)) := by
    rcases eq_or_lt_of_le u.property.1 with hu | hu
    · simp [seriesGridIndex_val, ← hu]
    have hCo : Tendsto (fun n : ℕ => (seriesGridIndex n u).val) atTop atTop := by
      simpa only [seriesGridIndex_val, Function.comp_def] using
        tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hu)
    have hRatio : Tendsto (fun n : ℕ => ((seriesGridIndex n u).val : ℝ) / n) atTop (𝓝 (u : ℝ)) := by
      simpa only [seriesGridIndex_val, Function.comp_def, mul_comm] using
        (tendsto_nat_floor_mul_div_atTop hu.le).comp tendsto_natCast_atTop_atTop
    apply (hRatio.mul (hx.comp hCo)).congr'
    filter_upwards [hCo.eventually (eventually_gt_atTop 0)] with n hn
    dsimp only [Function.comp_apply]
    field_simp [Nat.cast_ne_zero.mpr hn.ne']
  have h := (hAt t).sub (hAt s)
  rw [← sub_mul] at h
  convert h using 1
  funext n
  rw [← mul_sub, Finset.sum_range_sub_sum_range (seriesGridIndex_mono n hst)]
  congr 1
  apply Finset.sum_congr
  · ext i
    simp [and_comm]
  · simp

end Hansen_METRICS.Ch16
