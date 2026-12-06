import Hansen_METRICS.Ch16.DickeyFullerCoefficientLimit

noncomputable section

open Set Filter Function MeasureTheory ProbabilityTheory
open AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped Topology ENNReal NNReal Matrix

namespace Hansen_METRICS.Ch16

/-- Sample sum of squares of the lagged levels in the unaugmented DF regression. -/
def dfLevelEnergy (n : ℕ) (Y : ℤ → ℝ) : ℝ := ∑ i : Fin n, (Y i.val)^2

/-- Sample sum of squares of the first differences in the unaugmented DF regression. -/
def dfIncrementEnergy (n : ℕ) (Y : ℤ → ℝ) : ℝ :=
  ∑ i : Fin n, (Y (↑i.val+1) - Y i.val)^2

/-- Sample lagged-level score in the unaugmented DF regression. -/
def dfLevelScore (n : ℕ) (Y : ℤ → ℝ) : ℝ :=
  ∑ i : Fin n, Y i.val * (Y (↑i.val+1) - Y i.val)

/-- Endpoint decomposition of the sample lagged-level score. -/
theorem dfLevelScore_endpoints (n : ℕ) (Y : ℤ → ℝ) :
    2 * dfLevelScore n Y = (Y n)^2 - (Y 0)^2 - dfIncrementEnergy n Y := by
  have h := dickeyFuller_score_identity (fun i : ℕ => Y i) n
  simpa only [dfLevelScore, dfIncrementEnergy, ← Fin.sum_univ_eq_sum_range,
    Nat.cast_add, Nat.cast_one, Nat.cast_zero] using h

/-- The unaugmented t statistic expressed in the three scalar sample moments. -/
theorem dickeyFuller_statistic_sample_moments (n : ℕ) (Y : ℤ → ℝ) :
    adfStatistic 0 n .none Y =
      dfLevelScore n Y / Real.sqrt ((n : ℝ)⁻¹ *
        (dfIncrementEnergy n Y * dfLevelEnergy n Y - (dfLevelScore n Y)^2)) := by
  let A : Matrix (Fin n) (Fin 1) ℝ := adfDesign 0 n .none Y
  let C : Fin 1 → ℝ := adfCoefficient 0 n .none Y
  let G := dfLevelEnergy n Y
  let Q := dfIncrementEnergy n Y
  let H := dfLevelScore n Y
  have hA (i : Fin n) : A i 0 = Y i.val := by
    simp [A, adfDesign, DFDeterministic.columns]
  have hB (i : Fin n) : adfResponse 0 n Y i = Y (↑i.val+1) - Y i.val := by
    simp [adfResponse]
  have hG : (Aᵀ * A) 0 0 = G := by
    simp only [G, dfLevelEnergy, Matrix.mul_apply, Matrix.transpose_apply, hA, pow_two]
  have hInv : (Aᵀ * A)⁻¹ 0 0 = G⁻¹ := by
    rw [Matrix.inv_def, Matrix.adjugate_fin_one, Matrix.det_fin_one, hG]
    simp [Ring.inverse_eq_inv]
  have hC : C 0 = H / G := by
    calc
      C 0 = ((Y n)^2 - (Y 0)^2 - dfIncrementEnergy n Y) / (2*G) :=
        dickeyFuller_coefficient_endpoint_ratio n Y
      _ = _ := by
        rw [← dfLevelScore_endpoints]
        exact mul_div_mul_left H G (by norm_num : (2 : ℝ) ≠ 0)
  have hRes (i : Fin n) : (adfResponse 0 n Y - A *ᵥ C) i =
      Y (↑i.val+1) - Y i.val - Y i.val * (H / G) := by
    simp only [Pi.sub_apply, hB, Matrix.mulVec, dotProduct, Fin.sum_univ_one, hA]
    rw [hC]
  have hNN : 0 ≤ G := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hS (c : ℝ) :
      (∑ i : Fin n, (Y (↑i.val+1) - Y i.val - Y i.val * c)^2) = Q - 2*c*H + c^2*G := by
    have he (i : Fin n) :
        (Y (↑i.val+1) - Y i.val - Y i.val * c)^2 =
          (Y (↑i.val+1) - Y i.val)^2 - (2*c) * (Y i.val * (Y (↑i.val+1) - Y i.val)) +
            c^2 * (Y i.val)^2 := by ring
    simp only [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      H, G, Q, dfLevelScore, dfLevelEnergy, dfIncrementEnergy]
  change C 0 / Real.sqrt ((n : ℝ)⁻¹ *
    (∑ i : Fin n, ((adfResponse 0 n Y - A *ᵥ C) i)^2) * (Aᵀ * A)⁻¹ 0 0) = _
  rw [hC, hInv]
  simp_rw [hRes]
  rw [hS]
  change (H / G) / Real.sqrt ((n : ℝ)⁻¹ * (Q - 2*(H/G)*H + (H/G)^2*G) * G⁻¹) =
    H / Real.sqrt ((n : ℝ)⁻¹ * (Q*G-H^2))
  rcases hNN.eq_or_lt with hZero | hPos
  · have hX (i : Fin n) : Y i.val = 0 := by
      have hi : (Y i.val)^2 ≤ G :=
        Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => sq_nonneg (Y j.val)) (Finset.mem_univ i)
      rw [← hZero] at hi
      by_contra h
      exact (sq_pos_of_ne_zero h).not_ge hi
    have hH : H = 0 := by simp [H, dfLevelScore, hX]
    simp [← hZero, hH]
  · have hEq : (n : ℝ)⁻¹ * (Q - 2*(H/G)*H + (H/G)^2*G) * G⁻¹ =
        (G⁻¹)^2 * ((n : ℝ)⁻¹ * (Q*G-H^2)) := by
      field_simp [hPos.ne']
      ring
    rw [hEq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hNN)]
    rw [div_eq_mul_inv H, mul_comm H]
    exact mul_div_mul_left _ _ (inv_ne_zero hPos.ne')

private def dfTLowerTime : UnitTime := ⟨0, le_rfl, zero_le_one⟩

private def dfTUpperTime : UnitTime := ⟨1, zero_le_one, le_rfl⟩

private abbrev DFTInput := UnitPath 1 × (ℝ × ℝ)

private def dfTScaledScore (z : DFTInput) : ℝ :=
  ((z.1 (dfTUpperTime,0))^2 - (z.1 (dfTLowerTime,0))^2 - z.2.1) / 2

private def dfTReadout (g : UnitPath 1 → ℝ) (z : DFTInput) : ℝ :=
  dfTScaledScore z / Real.sqrt (z.2.1 * g z.1 - z.2.2 * (dfTScaledScore z)^2)

private theorem dfTScaledScore_continuous : Continuous dfTScaledScore := by
  let ev (t : UnitTime) := (lp.evalCLM ℝ (fun _ : UnitTime × Fin 1 => ℝ) ∞ (t,0)).continuous
  have h₁ (t : UnitTime) : Continuous (fun z : DFTInput => z.1 (t,0)) := (ev t).comp continuous_fst
  exact ((((h₁ dfTUpperTime).pow 2).sub ((h₁ dfTLowerTime).pow 2)).sub
    (continuous_fst.comp continuous_snd)).div_const 2

private theorem dfTRadicand_continuous (g : UnitPath 1 → ℝ) (hg : Continuous g) :
    Continuous (fun z : DFTInput => z.2.1 * g z.1 - z.2.2 * (dfTScaledScore z)^2) :=
  ((continuous_fst.comp continuous_snd).mul (hg.comp continuous_fst)).sub
    ((continuous_snd.comp continuous_snd).mul (dfTScaledScore_continuous.pow 2))

private theorem dfTReadout_measurable (g : UnitPath 1 → ℝ) (hg : Continuous g) : Measurable (dfTReadout g) :=
  dfTScaledScore_continuous.measurable.div
    (Real.continuous_sqrt.measurable.comp (dfTRadicand_continuous g hg).measurable)

private def dfTPath {Ω : Type*} (v : ℝ) (Y : ℤ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    UnitPath 1 := (Real.sqrt v)⁻¹ • normalizedLevelPath (scalarAsVector Y) n ω

private def dfTIncrementMean {Ω : Type*} (v : ℝ) (Y : ℤ → Ω → ℝ) (n : ℕ) (ω : Ω) :=
  (n : ℝ)⁻¹ * (dfIncrementEnergy n (fun t => Y t ω)) / v

private theorem dfTMeasured {Ω : Type*} [MeasurableSpace Ω] (Y : ℤ → Ω → ℝ)
    (hY : ∀ t, Measurable (Y t)) (n : ℕ) :
    Measurable (fun ω => adfStatistic 0 n .none (fun t => Y t ω)) := by
  simp_rw [dickeyFuller_statistic_sample_moments]
  have hG : Measurable (fun ω => dfLevelEnergy n (fun t => Y t ω)) :=
    Finset.measurable_fun_sum _ (fun i _ => (hY _).pow_const _)
  have hQ : Measurable (fun ω => dfIncrementEnergy n (fun t => Y t ω)) :=
    Finset.measurable_fun_sum _ (fun i _ => ((hY _).sub (hY _)).pow_const _)
  have hH : Measurable (fun ω => dfLevelScore n (fun t => Y t ω)) :=
    Finset.measurable_fun_sum _ (fun i _ => (hY _).mul ((hY _).sub (hY _)))
  exact hH.div (Real.continuous_sqrt.measurable.comp
    (((hQ.mul hG).sub (hH.pow_const 2)).const_mul _))

private theorem dfTExact {Ω : Type*} {v : ℝ} (hv : 0 < v) (Y : ℤ → Ω → ℝ)
    (g : UnitPath 1 → ℝ) (hg : EqOn g scalarPathSquareIntegral (measurableUnitPaths 1))
    (n : ℕ) (ω : Ω) :
    dfTReadout g (dfTPath v Y n ω,dfTIncrementMean v Y n ω,(n : ℝ)⁻¹) =
      adfStatistic 0 n .none (fun t => Y t ω) := by
  let scale := (Real.sqrt v)⁻¹ * (Real.sqrt n)⁻¹
  let p := dfTPath v Y n ω
  have hP : p = seriesStepPath n (fun i => WithLp.toLp 2 (fun _ : Fin 1 => scale * Y i ω)) := by
    apply lp.ext
    funext z
    change (Real.sqrt v)⁻¹ * ((Real.sqrt n)⁻¹ * Y (seriesGridIndex n z.1).val ω) =
      scale * Y (seriesGridIndex n z.1).val ω
    rw [mul_assoc]
  have hpMeas : p ∈ measurableUnitPaths 1 := by
    rw [hP]
    exact seriesStepPath_mem_measurableUnitPaths _ _
  have hStart : p (dfTLowerTime,0) = scale * Y 0 ω := by
    rw [hP]
    have h0 : (seriesGridIndex n dfTLowerTime).val = 0 := by simp [seriesGridIndex, dfTLowerTime]
    change scale * Y (seriesGridIndex n dfTLowerTime).val ω = _
    rw [h0, Nat.cast_zero]
  have hEnd : p (dfTUpperTime,0) = scale * Y n ω := by
    rw [hP]
    have h1 : (seriesGridIndex n dfTUpperTime).val = n := by simp [seriesGridIndex, dfTUpperTime]
    change scale * Y (seriesGridIndex n dfTUpperTime).val ω = _
    rw [h1]
  rw [dickeyFuller_statistic_sample_moments]
  by_cases hn : n = 0
  · subst n
    simp [dfTReadout, dfTScaledScore, p, hStart, hEnd, scale, dfTIncrementMean, dfLevelScore]
  let c := (n : ℝ)⁻¹ * v⁻¹
  let G := dfLevelEnergy n (fun t => Y t ω)
  let Q := dfIncrementEnergy n (fun t => Y t ω)
  let H := dfLevelScore n (fun t => Y t ω)
  have hc : 0 < c := mul_pos (inv_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn))) (inv_pos.2 hv)
  have hscale : scale^2 = c := by
    simp only [scale, c, mul_pow, inv_pow, Real.sq_sqrt hv.le, Real.sq_sqrt (Nat.cast_nonneg n),
      mul_comm]
  have hG : g p = (n : ℝ)⁻¹ * c * G := by
    rw [hg hpMeas, hP, scalarPathSquareIntegral_seriesStepPath n (Nat.pos_of_ne_zero hn)]
    simp only [G, dfLevelEnergy, mul_pow, hscale, Finset.mul_sum, mul_assoc]
    rw [← Fin.sum_univ_eq_sum_range]
  have hD : dfTIncrementMean v Y n ω = c * Q := by
    simp only [dfTIncrementMean, c, Q, div_eq_mul_inv]
    ring
  have hN : dfTScaledScore (p,dfTIncrementMean v Y n ω,(n : ℝ)⁻¹) = c * H := by
    dsimp only [dfTScaledScore]
    rw [hStart, hEnd, hD, mul_pow scale (Y n ω) 2, mul_pow scale (Y 0 ω) 2, hscale]
    have h := dfLevelScore_endpoints n (fun t => Y t ω)
    change 2 * H = (Y n ω)^2 - (Y 0 ω)^2 - Q at h
    calc
      _ = c * ((Y n ω)^2 - (Y 0 ω)^2 - Q) / 2 := by ring
      _ = _ := by rw [← h]; ring
  change dfTReadout g (p,dfTIncrementMean v Y n ω,(n : ℝ)⁻¹) =
    H / Real.sqrt ((n : ℝ)⁻¹ * (Q*G-H^2))
  dsimp only [dfTReadout]
  rw [hN, hD, hG]
  have hR : c * Q * ((n : ℝ)⁻¹ * c * G) - (n : ℝ)⁻¹ * (c*H)^2 =
      c^2 * ((n : ℝ)⁻¹ * (Q*G-H^2)) := by ring
  rw [hR, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc.le]
  exact mul_div_mul_left _ _ hc.ne'

set_option maxHeartbeats 500000 in
/-- ECON Theorem 16.10. The unaugmented no-intercept Dickey-Fuller t statistic
has the Brownian forward numerator divided by the path's quadratic norm. -/
theorem theorem_16_10 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Y e : ℤ → Ω → ℝ) (F : Filtration ℤ ‹MeasurableSpace Ω›)
    (hM : StationaryErgodicMDS P (scalarAsVector e) F)
    (hVar : 0 < ∫ ω, (e 0 ω)^2 ∂P) (hY : ∀ t, Measurable (Y t))
    (hD : ∀ t : ℤ, ∀ᵐ ω ∂P, Y t ω - Y (t-1) ω = e t ω) :
    ∃ ν : Measure (UnitPath 1), IsVectorBrownianPathLaw 1 ν ∧
      WeakConvergesOuter (fun _ => P)
        (fun (n : ℕ) ω => adfStatistic 0 n .none (fun t => Y t ω))
        (ν.map (fun p => dfLimitNumerator .none p / Real.sqrt (scalarPathSquareIntegral p))) := by
  let v := ∫ ω, (e 0 ω)^2 ∂P
  let X := dfTPath v Y
  let D := dfTIncrementMean v Y
  obtain ⟨ν₀, hB₀, hConv₀⟩ := theorem_16_1 (scalarAsVector e) F hM
  obtain ⟨ν, hB, hConv⟩ :=
    scalarUnitRoot_standardBrownian_from_partialSums Y e F hM hVar hY hD hB₀ hConv₀
  refine ⟨ν, hB, ?_⟩
  have hDmeas (n : ℕ) : Measurable (D n) :=
    ((Finset.measurable_fun_sum (Finset.univ : Finset (Fin n)) (fun i _ =>
      ((hY ((i.val : ℤ)+1)).sub (hY i.val)).pow_const 2)).const_mul ((n : ℝ)⁻¹)).div_const v
  have hMean : TendstoInMeasure P D atTop (fun _ => 1) := by
    apply tendstoInMeasure_of_tendsto_ae (fun n => (hDmeas n).aestronglyMeasurable)
    filter_upwards [ae_all_iff.mpr hD, dickeyFuller_squareMean_ae e F hM] with ω hω hAvg
    have h := hAvg.div_const v
    rw [div_self hVar.ne'] at h
    refine h.congr fun n => ?_
    simp only [D, dfTIncrementMean, dfIncrementEnergy, ← Fin.sum_univ_eq_sum_range]
    simp_rw [show ∀ i : ℕ, Y (↑i+1) ω - Y i ω = e (↑i+1) ω by
      intro i
      simpa only [add_sub_cancel_right] using hω (↑i+1)]
  let k (p : UnitPath 1) : DFTInput := (p,1,0)
  have hk : Continuous k := continuous_id.prodMk continuous_const
  have := hB.probability
  have : IsProbabilityMeasure (ν.map k) :=
    (Measure.isProbabilityMeasure_map_iff hk.measurable.aemeasurable).2 inferInstance
  let x (n : ℕ) (ω : Ω) : DFTInput := (X n ω,D n ω,(n : ℝ)⁻¹)
  have hx : WeakConvergesOuter (fun _ => P) x (ν.map k) := by
    refine (hConv.map k hk hk.measurable.aemeasurable).slutsky_of_tendstoInOuterProbability_dist ?_
    intro ε hε
    have hInv := (tendsto_inv_atTop_zero : Tendsto (fun s : ℝ => s⁻¹) atTop (𝓝 0)).comp
      tendsto_natCast_atTop_atTop
    have hE : ∀ᶠ n : ℕ in atTop, |(n : ℝ)⁻¹| < ε :=
      hInv.abs.eventually (Iio_mem_nhds (by simpa using hε))
    refine ((tendstoInMeasure_iff_measureReal_norm.mp hMean) ε hε).congr' ?_
    filter_upwards [hE] with n hn
    apply congrArg P.real
    ext ω
    change ε ≤ ‖D n ω - 1‖ ↔ ε ≤ dist (k (X n ω)) (x n ω)
    simp only [k, x, Prod.dist_eq, dist_self, Real.dist_eq, Real.norm_eq_abs,
      zero_sub, abs_neg, le_max_iff, hn.not_ge, or_false, not_le.mpr hε, false_or]
    rw [abs_sub_comm]
  obtain ⟨g, hgc, hgv⟩ := exists_scalarPathSquareIntegral_extension
  have hRead := dfTReadout_measurable g hgc
  have hExact (n : ℕ) : dfTReadout g ∘ x n = fun ω => adfStatistic 0 n .none (fun t => Y t ω) :=
    funext (dfTExact hVar Y g hgv n)
  have hMeas (n : ℕ) : Measurable (dfTReadout g ∘ x n) := hExact n ▸ dfTMeasured Y hY n
  have hPathMeas : ∀ᵐ p ∂ν, p ∈ measurableUnitPaths 1 :=
    hB.continuous_paths.mono (fun _ hp j => (hp j).measurable)
  have hPos : ∀ᵐ z ∂ν.map k, 0 < z.2.1 * g z.1 - z.2.2 * (dfTScaledScore z)^2 :=
    (ae_map_iff hk.measurable.aemeasurable
        (measurableSet_lt measurable_const (dfTRadicand_continuous g hgc).measurable)).2 (by
      filter_upwards [hPathMeas, scalarBrownian_squareIntegral_pos_ae hB] with p hp hpos
      simpa [k,hgv hp] using hpos)
  have hCont : ∀ᵐ z ∂ν.map k, ContinuousAt (dfTReadout g) z := by
    filter_upwards [hPos] with z hz
    exact dfTScaledScore_continuous.continuousAt.div
      (Real.continuous_sqrt.continuousAt.comp (dfTRadicand_continuous g hgc).continuousAt)
      (Real.sqrt_pos.2 hz).ne'
  have hMapped := outer_weakConverges_ae_continuous_readout hx hRead hMeas hCont
  simp_rw [hExact] at hMapped
  rw [Measure.map_map hRead hk.measurable] at hMapped
  have hLimit : ν.map (dfTReadout g ∘ k) =
      ν.map (fun p => dfLimitNumerator .none p / Real.sqrt (scalarPathSquareIntegral p)) := by
    apply Measure.map_congr
    filter_upwards [hPathMeas, scalarBrownian_start_eq_zero_ae hB dfTLowerTime rfl] with p hp h0
    have h1 : unitPathCoordinate p 0 1 = p (dfTUpperTime,0) := by
      unfold unitPathCoordinate
      have h : (1 : ℝ) ∈ UnitTime := ⟨zero_le_one,le_rfl⟩
      rw [dite_eq_left h]
      rfl
    simp [dfTReadout, dfTScaledScore, k, hgv hp, dfLimitNumerator, h0, h1]
  rwa [hLimit] at hMapped

end Hansen_METRICS.Ch16
