import Hansen_METRICS.Ch16.DickeyFullerLimitSupport
import Hansen_METRICS.Ch16.DickeyFullerStepIntegral
import Hansen_METRICS.Ch16.ScalarUnitRootTransfer
import Hansen_METRICS.Ch16.OuterContinuousReadout
import Hansen_METRICS.Ch16.MartingaleFunctionalLimit

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped Topology ENNReal NNReal Matrix

namespace Hansen_METRICS.Ch16

private def dfStart : UnitTime := ⟨0, le_rfl, zero_le_one⟩

private def dfEnd : UnitTime := ⟨1, zero_le_one, le_rfl⟩

def dfDataPath {Ω : Type*} (σ : ℝ) (Y : ℤ → Ω → ℝ)
    (n : ℕ) (ω : Ω) : UnitPath 1 :=
  σ⁻¹ • normalizedLevelPath (scalarAsVector Y) n ω

private def dfSampleScale (σ : ℝ) (n : ℕ) : ℝ := σ⁻¹ * (Real.sqrt n)⁻¹

private theorem dfDataPath_eq {Ω : Type*} (σ : ℝ) (Y : ℤ → Ω → ℝ)
    (n : ℕ) (ω : Ω) :
    dfDataPath σ Y n ω =
      seriesStepPath n (fun i => WithLp.toLp 2 (fun _ : Fin 1 => dfSampleScale σ n * Y i ω)) := by
  apply lp.ext
  funext z
  change σ⁻¹ * ((Real.sqrt n)⁻¹ * Y (seriesGridIndex n z.1).val ω) =
    dfSampleScale σ n * Y (seriesGridIndex n z.1).val ω
  rw [dfSampleScale, mul_assoc]

private theorem dfDataPath_edge {Ω : Type*} (σ : ℝ) (Y : ℤ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    dfDataPath σ Y n ω (dfStart,0) = dfSampleScale σ n * Y 0 ω ∧
    dfDataPath σ Y n ω (dfEnd,0) = dfSampleScale σ n * Y n ω := by
  rw [dfDataPath_eq]
  have h0 : (seriesGridIndex n dfStart).val = 0 := by
    simp [seriesGridIndex, dfStart]
  have h1 : (seriesGridIndex n dfEnd).val = n := by
    simp [seriesGridIndex, dfEnd]
  constructor
  · change dfSampleScale σ n * Y (seriesGridIndex n dfStart).val ω = _
    rw [h0, Nat.cast_zero]
  · change dfSampleScale σ n * Y (seriesGridIndex n dfEnd).val ω = _
    rw [h1]

private def dfDeltaSquareMean {Ω : Type*} (v : ℝ) (Y : ℤ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, (Y (↑i+1) ω - Y i ω)^2) / v

private theorem dfDeltaSquareMean_measurable {Ω : Type*} [MeasurableSpace Ω]
    (v : ℝ) (Y : ℤ → Ω → ℝ) (hY : ∀ t, Measurable (Y t)) (n : ℕ) :
    Measurable (dfDeltaSquareMean v Y n) := by
  unfold dfDeltaSquareMean
  exact (measurable_const.mul (Finset.measurable_fun_sum _ fun i _ =>
    ((hY _).sub (hY _)).pow_const _)).div_const _

private theorem dfDeltaSquareMean_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (Y e : ℤ → Ω → ℝ)
    (F : Filtration ℤ ‹MeasurableSpace Ω›)
    (hM : StationaryErgodicMDS P (scalarAsVector e) F)
    (hVar : 0 < ∫ ω, (e 0 ω)^2 ∂P) (hY : ∀ t, Measurable (Y t))
    (hD : ∀ t : ℤ, ∀ᵐ ω ∂P, Y t ω - Y (t-1) ω = e t ω) :
    TendstoInMeasure P (dfDeltaSquareMean (∫ ω, (e 0 ω)^2 ∂P) Y) atTop (fun _ => 1) := by
  apply tendstoInMeasure_of_tendsto_ae
  · intro n
    exact (dfDeltaSquareMean_measurable _ Y hY n).aestronglyMeasurable
  filter_upwards [ae_all_iff.mpr hD, dickeyFuller_squareMean_ae e F hM] with ω hω hL
  have hQ := hL.div_const (∫ ω, (e 0 ω)^2 ∂P)
  rw [div_self hVar.ne'] at hQ
  refine hQ.congr (fun n => ?_)
  unfold dfDeltaSquareMean
  simp_rw [show ∀ i : ℕ, Y (↑i+1) ω - Y i ω = e (↑i+1) ω by
    intro i
    simpa only [add_sub_cancel_right] using hω (↑i+1)]

private def dfNoDetReadout (g : UnitPath 1 → ℝ) (x : UnitPath 1 × ℝ) : ℝ :=
  ((x.1 (dfEnd,0))^2 - (x.1 (dfStart,0))^2 - x.2) / (2 * g x.1)

private theorem dfNoDetReadout_exact {Ω : Type*} (v : ℝ) (hVar : 0 < v) (Y : ℤ → Ω → ℝ)
    (g : UnitPath 1 → ℝ) (hg : EqOn g scalarPathSquareIntegral (measurableUnitPaths 1))
    (n : ℕ) (ω : Ω) :
    dfNoDetReadout g (dfDataPath (Real.sqrt v) Y n ω,dfDeltaSquareMean v Y n ω) =
      (n : ℝ) * adfCoefficient 0 n .none (fun t => Y t ω) 0 := by
  let σ := Real.sqrt v
  let p := dfDataPath σ Y n ω
  have hp : p ∈ measurableUnitPaths 1 := by
    dsimp [p]
    rw [dfDataPath_eq]
    apply seriesStepPath_mem_measurableUnitPaths
  obtain ⟨hZero,hEnd⟩ := dfDataPath_edge σ Y n ω
  change ((p (dfEnd,0))^2 - (p (dfStart,0))^2 - dfDeltaSquareMean v Y n ω) /
    (2 * g p) = _
  rw [show p (dfEnd,0) = _ from hEnd, show p (dfStart,0) = _ from hZero]
  by_cases hn : n = 0
  · simp [hn, dfSampleScale, dfDeltaSquareMean]
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hG : g p = (n : ℝ)⁻¹ *
      ∑ i ∈ Finset.range n, (dfSampleScale σ n * Y i ω)^2 := by
    rw [hg hp]
    dsimp [p]
    rw [dfDataPath_eq, scalarPathSquareIntegral_seriesStepPath n (Nat.pos_of_ne_zero hn)]
  have hA : (dfSampleScale σ n)^2 = (n : ℝ)⁻¹ * v⁻¹ := by
    rw [dfSampleScale, mul_pow, inv_pow, inv_pow, Real.sq_sqrt hVar.le,
      Real.sq_sqrt (Nat.cast_nonneg _), mul_comm]
  let den : ℝ := ∑ i : Fin n, (Y i.val ω)^2
  let num : ℝ := (Y n ω)^2 - (Y 0 ω)^2 -
    ∑ i : Fin n, (Y (↑i.val+1) ω - Y i.val ω)^2
  have hN : ((dfSampleScale σ n * Y n ω)^2 -
      (dfSampleScale σ n * Y 0 ω)^2 - dfDeltaSquareMean v Y n ω) =
      (dfSampleScale σ n)^2 * num := by
    simp only [dfDeltaSquareMean, num, ← Fin.sum_univ_eq_sum_range,
      div_eq_mul_inv, mul_pow, hA]
    ring
  have hG' : g p = (n : ℝ)⁻¹ * (dfSampleScale σ n)^2 * den := by
    have hden : den = ∑ i ∈ Finset.range n, (Y (↑i : ℤ) ω)^2 := by
      unfold den
      rw [← Fin.sum_univ_eq_sum_range]
    rw [hG, hden, mul_assoc]
    apply congrArg ((n : ℝ)⁻¹ * ·)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => mul_pow _ _ _)
  rw [dickeyFuller_coefficient_endpoint_ratio]
  change ((dfSampleScale σ n * Y n ω)^2 -
      (dfSampleScale σ n * Y 0 ω)^2 - dfDeltaSquareMean v Y n ω) /
        (2 * g p) = (n : ℝ) * (num / (2 * den))
  rw [hN, hG']
  have hc : dfSampleScale σ n ≠ 0 := mul_ne_zero
    (inv_ne_zero (Real.sqrt_ne_zero'.mpr hVar)) (inv_ne_zero (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))))
  by_cases hd : den = 0
  · simp [hd]
  · field_simp [hc]

private theorem dfNoDetReadout_measurable (g : UnitPath 1 → ℝ) (hg : Continuous g) :
    Measurable (dfNoDetReadout g) := by
  unfold dfNoDetReadout
  let eval (t : UnitTime) := lp.evalCLM ℝ (fun _ : UnitTime × Fin 1 => ℝ) ∞ (t,0)
  have he (t : UnitTime) : Continuous (fun x : UnitPath 1 × ℝ => x.1 (t,0)) :=
    (eval t).continuous.comp continuous_fst
  exact (((he dfEnd).measurable.pow_const _).sub ((he dfStart).measurable.pow_const _)
      |>.sub measurable_snd).div (measurable_const.mul (hg.measurable.comp measurable_fst))

private theorem dfNoDetReadout_continuousAt (g : UnitPath 1 → ℝ) (hg : Continuous g)
    {x : UnitPath 1 × ℝ} (hx : g x.1 ≠ 0) : ContinuousAt (dfNoDetReadout g) x := by
  unfold dfNoDetReadout
  let eval (t : UnitTime) := lp.evalCLM ℝ (fun _ : UnitTime × Fin 1 => ℝ) ∞ (t,0)
  have he (t : UnitTime) : Continuous (fun z : UnitPath 1 × ℝ => z.1 (t,0)) :=
    (eval t).continuous.comp continuous_fst
  exact (((he dfEnd).pow 2).sub ((he dfStart).pow 2) |>.sub continuous_snd).continuousAt.div
    (continuous_const.mul (hg.comp continuous_fst)).continuousAt (mul_ne_zero two_ne_zero hx)

private theorem dfNoDet_coefficient_measurable {Ω : Type*} [MeasurableSpace Ω]
    (Y : ℤ → Ω → ℝ) (hY : ∀ t, Measurable (Y t)) (n : ℕ) :
    Measurable (fun ω => (n : ℝ) * adfCoefficient 0 n .none (fun t => Y t ω) 0) := by
  simp_rw [dickeyFuller_coefficient_endpoint_ratio]
  exact measurable_const.mul (((((hY n).pow_const _).sub ((hY 0).pow_const _)).sub
    (Finset.measurable_fun_sum _ fun i _ => ((hY _).sub (hY _)).pow_const _)).div
      (measurable_const.mul (Finset.measurable_fun_sum _ fun i _ => (hY _).pow_const _)))

/-- Read the unaugmented Dickey-Fuller coefficient from the normalized
unit-root path and the ergodic mean squared increment. -/
theorem dickeyFuller_coefficient_from_standardBrownian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (Y e : ℤ → Ω → ℝ)
    (F : Filtration ℤ ‹MeasurableSpace Ω›)
    (hM : StationaryErgodicMDS P (scalarAsVector e) F)
    (hVar : 0 < ∫ ω, (e 0 ω)^2 ∂P) (hY : ∀ t, Measurable (Y t))
    (hD : ∀ t : ℤ, ∀ᵐ ω ∂P, Y t ω - Y (t-1) ω = e t ω)
    {ν : Measure (UnitPath 1)} (hB : IsVectorBrownianPathLaw 1 ν)
    (hConv : WeakConvergesOuter (fun _ => P)
      (dfDataPath (Real.sqrt (∫ ω, (e 0 ω)^2 ∂P)) Y) ν) :
    WeakConvergesOuter (fun _ => P)
      (fun (n : ℕ) ω => (n : ℝ) * adfCoefficient 0 n .none (fun t => Y t ω) 0)
      (ν.map (fun p => dfLimitNumerator .none p / scalarPathSquareIntegral p)) := by
  let v := ∫ ω, (e 0 ω)^2 ∂P
  let X := dfDataPath (Real.sqrt v) Y
  let V := dfDeltaSquareMean v Y
  let k (p : UnitPath 1) : UnitPath 1 × ℝ := (p,1)
  have hk : Continuous k := continuous_id.prodMk continuous_const
  have := hB.probability
  have hνk : IsProbabilityMeasure (ν.map k) :=
    (Measure.isProbabilityMeasure_map_iff hk.measurable.aemeasurable).2 inferInstance
  have hPair : WeakConvergesOuter (fun _ => P) (fun n ω => (X n ω,V n ω)) (ν.map k) := by
    refine (hConv.map k hk hk.measurable.aemeasurable).slutsky_of_tendstoInOuterProbability_dist ?_
    intro δ hδ
    have ht := (tendstoInMeasure_iff_measureReal_norm.mp
      (dfDeltaSquareMean_tendstoInMeasure Y e F hM hVar hY hD)) δ hδ
    simpa only [k, Prod.dist_eq, dist_self, Real.dist_eq, ← Real.norm_eq_abs, max_eq_right (norm_nonneg _),
      norm_sub_rev (1 : ℝ), V, X, v] using ht
  obtain ⟨g,hgc,hg⟩ := exists_scalarPathSquareIntegral_extension
  have hMeas := dfNoDetReadout_measurable g hgc
  have hExact (n : ℕ) : (dfNoDetReadout g ∘ (fun ω => (X n ω,V n ω))) =
      (fun ω => (n : ℝ) * adfCoefficient 0 n .none (fun t => Y t ω) 0) :=
    funext (dfNoDetReadout_exact v hVar Y g hg n)
  have hSampleMeas (n : ℕ) : Measurable (dfNoDetReadout g ∘ (fun ω => (X n ω,V n ω))) :=
    hExact n ▸ dfNoDet_coefficient_measurable Y hY n
  have hpG : ∀ᵐ p ∂ν, p ∈ measurableUnitPaths 1 :=
    hB.continuous_paths.mono (fun _ hp j => (hp j).measurable)
  have hDen : ∀ᵐ x ∂(ν.map k), g x.1 ≠ 0 := by
    exact (ae_map_iff hk.measurable.aemeasurable
      ((hgc.measurable.comp measurable_fst) (measurableSet_singleton 0)).compl).2 (by
        filter_upwards [hpG, scalarBrownian_squareIntegral_pos_ae hB] with p hp hpos
        change g p ≠ 0
        rw [hg hp]
        exact hpos.ne')
  have hZ := outer_weakConverges_ae_continuous_readout hPair hMeas hSampleMeas
    (hDen.mono (fun _ => dfNoDetReadout_continuousAt g hgc))
  simp_rw [hExact] at hZ
  have hzero := scalarBrownian_start_eq_zero_ae hB dfStart rfl
  rw [Measure.map_map hMeas hk.measurable] at hZ
  have hEq : ν.map (dfNoDetReadout g ∘ k) =
      ν.map (fun p => dfLimitNumerator .none p / scalarPathSquareIntegral p) := by
    apply Measure.map_congr
    filter_upwards [hpG, hzero] with p hp h0
    change ((p (dfEnd,0))^2 - (p (dfStart,0))^2 - 1) / (2 * g p) = _
    rw [h0, hg hp]
    have h1 : unitPathCoordinate p 0 1 = p (dfEnd,0) := by
      unfold unitPathCoordinate
      have h : (1 : ℝ) ∈ UnitTime := ⟨zero_le_one, le_rfl⟩
      rw [dite_eq_left h]
      rfl
    simp only [dfLimitNumerator, h1, zero_pow (by decide : 2 ≠ 0), sub_zero]
    rw [div_div]
  rwa [hEq] at hZ

/-- ECON Theorem 16.9. The scaled Dickey-Fuller coefficient limit for a
unit root regression without deterministic terms. -/
theorem theorem_16_9 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Y e : ℤ → Ω → ℝ) (F : Filtration ℤ ‹MeasurableSpace Ω›)
    (hM : StationaryErgodicMDS P (scalarAsVector e) F)
    (hVar : 0 < ∫ ω, (e 0 ω)^2 ∂P) (hY : ∀ t, Measurable (Y t)) (hD : ∀ t : ℤ, ∀ᵐ ω ∂P, Y t ω - Y (t-1) ω = e t ω) :
    ∃ ν : Measure (UnitPath 1), IsVectorBrownianPathLaw 1 ν ∧
      WeakConvergesOuter (fun _ => P)
        (fun (n : ℕ) ω => (n : ℝ) * adfCoefficient 0 n .none (fun t => Y t ω) 0)
        (ν.map (fun p => dfLimitNumerator .none p / scalarPathSquareIntegral p)) := by
  obtain ⟨ν, hB, hConv⟩ := theorem_16_1 (scalarAsVector e) F hM
  obtain ⟨ν₁, hB₁, hConv₁⟩ :=
    scalarUnitRoot_standardBrownian_from_partialSums Y e F hM hVar hY hD hB hConv
  exact ⟨ν₁, hB₁, dickeyFuller_coefficient_from_standardBrownian
    Y e F hM hVar hY hD hB₁ hConv₁⟩

end Hansen_METRICS.Ch16




