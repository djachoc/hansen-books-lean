import Hansen_METRICS.Ch16.KPSSSample
import Hansen_METRICS.Ch16.KPSSResidualPath
import Hansen_METRICS.Ch16.OuterContinuousReadout

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped Topology ENNReal NNReal Matrix Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch16

private theorem kpss_eventual_gram :
    ∀ᶠ n in atTop, 0 < n ∧ (trendGram n).det ≠ 0 := by
  have hc : Continuous (Matrix.det : Matrix (Fin 2) (Fin 2) ℝ → ℝ) := by fun_prop
  have ht := hc.continuousAt.tendsto.comp tendsto_trendGram
  have hd : limitTrendGram.det ≠ 0 := by norm_num [limitTrendGram, Matrix.det_fin_two]
  have hOpen : IsOpen ({0} : Set ℝ)ᶜ := isClosed_singleton.isOpen_compl
  exact (eventually_gt_atTop (0 : ℕ)).and (ht.eventually (hOpen.mem_nhds (by simpa using hd)))

private theorem kpss_scaled_path_eq (e : ℤ → ℝ) (c : ℝ) (n : ℕ) :
    (c • normalizedPartialSumPath (scalarAsVector fun t (_ : Unit) => e t) n ()) =
      seriesStepPath n (fun i => WithLp.toLp 2
        (fun _ : Fin 1 => c * ((Real.sqrt n)⁻¹ * kpssCumulative (fun j => e j) i))) := by
  apply lp.ext
  funext z
  dsimp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, normalizedPartialSumPath, seriesStepPath,
    PiLp.smul_apply, WithLp.ofLp_toLp]
  unfold vectorPartialSum kpssCumulative
  rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ => e ((j+1 : ℕ) : ℤ))]
  let L := EuclideanSpace.proj (𝕜 := ℝ) z.2
  change c * ((Real.sqrt n)⁻¹ * L (∑ i : Fin (seriesGridIndex n z.1).val,
    scalarAsVector (fun t (_ : Unit) => e t) ((i.val : ℤ)+1) ())) = _
  rw [map_sum L]
  push_cast
  rfl

set_option maxHeartbeats 1300000 in
private theorem kpss_sample_path_readout (d : Bool) (mu beta c : ℝ) (e : ℕ → ℝ)
    (mean : UnitPath 1 → ℝ)
    (hm : EqOn mean (fun p => (unitPathIntegral (fun _ => 1) 0 1 p).ofLp 0)
      (measurableUnitPaths 1))
    {n : ℕ} (hn : 0 < n) (hG : (trendGram n).det ≠ 0) :
    let x (i : ℕ) := c * ((Real.sqrt n)⁻¹ * kpssCumulative e i)
    let p := seriesStepPath n (fun i => WithLp.toLp 2 (fun _ : Fin 1 => x i))
    kpssPathResidual d (trendGram n)⁻¹ (gridClock 1 n) (kpssQuadraticClock n) mean p =
      seriesStepPath n (fun i => WithLp.toLp 2 (fun _ : Fin 1 =>
        c * ((Real.sqrt n)⁻¹ * kpssCumulative (kpssFittedResidual d n mu beta e) i))) := by
  intro x p
  have hz : (seriesGridIndex n ⟨1, by norm_num [UnitTime]⟩).val = n := by
    simp [seriesGridIndex_val]
  have hEnd : kpssEndpoint p = x n := by
    change x _ = x n
    rw [hz]
  have hMean : mean p = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, x i := by
    rw [hm (seriesStepPath_mem_measurableUnitPaths _ _)]
    simpa only [unitPathIntegral, WithLp.ofLp_toLp, one_mul, id_eq] using
      scalarStepPath_integral n hn x id
  have hScore (i : Fin 2) :
      (trendGram n)⁻¹ i 0 * kpssEndpoint p +
        (trendGram n)⁻¹ i 1 * (kpssEndpoint p - mean p) = c * kpssScaledFit n e i 0 := by
    rw [hEnd, hMean, kpssScaledFit, Matrix.mul_apply, Fin.sum_univ_two, kpssScaledScore_eq e hn]
    simp only [Fin.isValue, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
    dsimp [x]
    rw [show (∑ i ∈ Finset.range n, c * ((Real.sqrt n)⁻¹ * kpssCumulative e i)) =
      c * ∑ i ∈ Finset.range n, (Real.sqrt n)⁻¹ * kpssCumulative e i by rw [Finset.mul_sum]]
    ring
  apply lp.ext
  funext z
  let k := (seriesGridIndex n z.1).val
  have hGrid : gridClock 1 n z = (k : ℝ)/n := gridClock_entry _ _ _
  have hQuad : kpssQuadraticClock n z = (k : ℝ)*((k : ℝ)+1)/(2*(n : ℝ)^2) := by
    change (1/2 : ℝ) * (gridClock 1 n z * gridClock 1 n z +
      (n : ℝ)⁻¹ * gridClock 1 n z) = _
    rw [hGrid]
    field_simp [Nat.cast_ne_zero.mpr hn.ne']
  change (kpssPathResidual d (trendGram n)⁻¹ (gridClock 1 n) (kpssQuadraticClock n) mean p) z =
    c * ((Real.sqrt n)⁻¹ * kpssCumulative (kpssFittedResidual d n mu beta e) k)
  rw [kpss_cumulative_residual d mu beta e hn hG]
  cases d
  · change x k - kpssEndpoint p * gridClock 1 n z = _
    rw [hGrid, hEnd]
    dsimp [x]
    ring
  · let B := (trendGram n)⁻¹
    change x k -
      (B 0 0 * kpssEndpoint p + B 0 1 * (kpssEndpoint p - mean p)) * gridClock 1 n z -
      (B 1 0 * kpssEndpoint p + B 1 1 * (kpssEndpoint p - mean p)) * kpssQuadraticClock n z =
      c * ((Real.sqrt n)⁻¹ * kpssCumulative e k -
        ((k : ℝ)/n * kpssScaledFit n e 0 0 +
          ((k : ℝ)*((k : ℝ)+1)/(2*(n : ℝ)^2)) * kpssScaledFit n e 1 0))
    dsimp only [B]
    rw [hScore 0, hScore 1, hGrid, hQuad]
    dsimp [x]
    ring

/-- ECON Theorem 16.15. Brownian energy after the corresponding null
regression has removed its deterministic regressors. -/
def kpssBrownianLimit (d : Bool) (p : UnitPath 1) : ℝ :=
  if d then
    ∫ t in (0 : ℝ)..1,
      (unitPathCoordinate p 0 t + (2*t-3*t^2)*unitPathCoordinate p 0 1 +
        (-6*t+6*t^2)*(unitPathIntegral (fun _ => 1) 0 1 p).ofLp 0)^2
  else scalarPathSquareIntegral (brownianBridgePath p)

private theorem kpss_limit_readout (d : Bool) (q mean : UnitPath 1 → ℝ)
    (hq : EqOn q scalarPathSquareIntegral (measurableUnitPaths 1))
    (hm : EqOn mean (fun p => (unitPathIntegral (fun _ => 1) 0 1 p).ofLp 0)
      (measurableUnitPaths 1)) {ν : Measure (UnitPath 1)}
    (hB : IsVectorBrownianPathLaw 1 ν) :
    (fun p => q (kpssPathResidual d limitTrendGram⁻¹ (clockPath 1 id)
      kpssLimitQuadraticClock mean p)) =ᵐ[ν] kpssBrownianLimit d := by
  let start : UnitTime := ⟨0, by norm_num [UnitTime]⟩
  have h0 := scalarBrownian_start_eq_zero_ae hB start rfl
  filter_upwards [hB.continuous_paths, h0] with p hp hp0
  let R := kpssPathResidual d limitTrendGram⁻¹ (clockPath 1 id)
    kpssLimitQuadraticClock mean p
  have hpMeas : p ∈ measurableUnitPaths 1 := fun j => (hp j).measurable
  have hT (t : UnitTime) (j : Fin 1) : clockPath 1 id (t,j) = (t : ℝ) := rfl
  have hQ (t : UnitTime) (j : Fin 1) : kpssLimitQuadraticClock (t,j) = (t : ℝ)^2/2 := by
    change (1/2 : ℝ) * ((t : ℝ) * t) = _
    ring
  have hEnd : kpssEndpoint p = unitPathCoordinate p 0 1 := by
    unfold unitPathCoordinate
    rw [dite_eq_left (show (1 : ℝ) ∈ UnitTime from ⟨zero_le_one, le_rfl⟩)]
    rfl
  have hRm : R ∈ measurableUnitPaths 1 := by
    intro j
    apply Continuous.measurable
    cases d
    · change Continuous (fun t : UnitTime => p (t,j) - kpssEndpoint p * clockPath 1 id (t,j))
      simp only [hT]
      exact (hp j).sub (continuous_const.mul continuous_subtype_val)
    · simp only [R, kpssPathResidual, ite_true, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul,
        Pi.smul_apply, smul_eq_mul, hT, hQ]
      exact ((hp j).sub (continuous_const.mul continuous_subtype_val)).sub
        (continuous_const.mul ((continuous_subtype_val.pow _).div_const _))
  change q R = _
  rw [hq hRm]
  cases d
  · change scalarPathSquareIntegral R = scalarPathSquareIntegral (brownianBridgePath p)
    congr 1
    apply lp.ext
    funext z
    obtain ⟨t,j⟩ := z
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    change p (t,0) - kpssEndpoint p * clockPath 1 id (t,0) =
      p (t,0) - p (start,0) - (t : ℝ)*(kpssEndpoint p-p (start,0))
    rw [hT, hp0]
    ring
  · unfold scalarPathSquareIntegral kpssBrownianLimit
    rw [ite_eq_left rfl]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have h' : t ∈ UnitTime := ht
    rw [← hEnd]
    simp only [unitPathCoordinate, dite_eq_left h']
    let B := limitTrendGram⁻¹
    let z : UnitTime × Fin 1 := (⟨t,h'⟩,0)
    change (p z -
      (B 0 0 * kpssEndpoint p + B 0 1 * (kpssEndpoint p - mean p)) * clockPath 1 id z -
      (B 1 0 * kpssEndpoint p + B 1 1 * (kpssEndpoint p - mean p)) * kpssLimitQuadraticClock z)^2 = _
    dsimp only [B,z]
    rw [hT, hQ, hm hpMeas, limitTrendGram_inv]
    change (p (⟨t,h'⟩,0) -
       (4 * kpssEndpoint p + (-6) * (kpssEndpoint p - (unitPathIntegral (fun _ => 1) 0 1 p).ofLp 0)) * t -
       ((-6) * kpssEndpoint p + 12 * (kpssEndpoint p - (unitPathIntegral (fun _ => 1) 0 1 p).ofLp 0)) *
       (t^2/2))^2 = _
    congr 1
    ring

private theorem kpss_fitted_measurable {Ω : Type*} [MeasurableSpace Ω]
    (e : ℤ → Ω → ℝ) (he : ∀ t, Measurable (e t))
    (d : Bool) (n : ℕ) (mu beta : ℝ) (t : ℕ) :
    Measurable (fun ω => kpssFittedResidual d n mu beta (fun j => e j ω) t) := by
  have hY (j : ℕ) : Measurable (fun ω => mu + (if d then beta*j else 0) + e j ω) :=
    measurable_const.add (he j)
  cases d
  · change Measurable (fun ω =>
      (mu + (if false then beta*t else 0) + e t ω) -
      (n : ℝ)⁻¹ * (∑ j : Fin n, kpssLevels false mu beta (fun s => e s ω) (0+j.val+1)).ofLp 0)
    apply (hY t).sub
    apply Measurable.const_mul
    have hEq (ω : Ω) :
        (∑ j : Fin n, kpssLevels false mu beta (fun s => e s ω) (0+j.val+1)).ofLp 0 =
        ∑ j : Fin n, (mu + (if false then beta*(0+j.val+1) else 0) + e (0+j.val+1 : ℕ) ω) :=
      map_sum (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) _ _
    simp_rw [hEq]
    exact Finset.measurable_fun_sum _ fun j _ => hY _
  · let A := trendDesignMatrix n
    let C := (Aᵀ*A)⁻¹ * Aᵀ
    have hF (l : Fin 2) : Measurable (fun ω =>
        linearTrendCoefficient n (kpssLevels true mu beta (fun j => e j ω)) l 0) := by
      change Measurable (fun ω => (C * (show Matrix (Fin n) (Fin 1) ℝ from fun i _ => mu +
        (if true then beta*(i.val+1 : ℕ) else 0) + e (i.val+1 : ℕ) ω)) l 0)
      change Measurable (fun ω => ∑ i : Fin n, C l i * (mu +
        (if true then beta*(i.val+1 : ℕ) else 0) + e (i.val+1 : ℕ) ω))
      exact Finset.measurable_fun_sum _ fun i _ => (hY (i.val+1)).const_mul (C l i)
    change Measurable (fun ω => mu + (if true then beta*t else 0) + e t ω -
      ∑ j : Fin 2, linearTrendDesign n t j * linearTrendCoefficient n
        (kpssLevels true mu beta (fun s => e s ω)) j 0)
    exact (hY t).sub (Finset.measurable_fun_sum _ fun j _ =>
      (hF j).const_mul (linearTrendDesign n t j))

set_option maxHeartbeats 1600000 in
/-- ECON Theorem 16.15. For either deterministic specification, the
standardized fitted energy divided by the consistent variance estimate has
the corresponding Brownian limit. -/
theorem kpss_statistic_convergence {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (e : ℤ → Ω → ℝ) (he : ∀ t, Measurable (e t))
    (mu beta : ℝ) (M : ℕ → ℕ) (v : ℝ) (hv : 0 < v)
    {ν : Measure (UnitPath 1)} (hB : IsVectorBrownianPathLaw 1 ν)
    (hF : WeakConvergesOuter (fun _ => P)
      (fun n ω => (Real.sqrt v)⁻¹ • normalizedPartialSumPath (scalarAsVector e) n ω) ν)
    (d : Bool)
    (hHAC : TendstoInMeasure P (fun (n : ℕ) ω =>
      kpssBartlett n (M n) (kpssFittedResidual d n mu beta (fun j => e j ω)))
      atTop (fun _ => v)) :
    WeakConvergesOuter (fun _ => P)
      (fun (n : ℕ) ω => kpssNumerator n (kpssFittedResidual d n mu beta (fun j => e j ω)) /
        kpssBartlett n (M n) (kpssFittedResidual d n mu beta (fun j => e j ω)))
      (ν.map (kpssBrownianLimit d)) := by
  let _ : IsProbabilityMeasure ν := hB.probability
  obtain ⟨g,⟨Lg,hgL⟩,hgE⟩ := exists_continuous_unitPathIntegral_extension (m := 1)
    (w := fun _ => 1) (a := 0) (b := 1) (W := 1) measurable_const zero_le_one zero_le_one (by simp)
  obtain ⟨q,hq,hqE⟩ := exists_scalarPathSquareIntegral_extension
  let mean (p : UnitPath 1) := (g p).ofLp 0
  have hm : EqOn mean (fun p => (unitPathIntegral (fun _ => 1) 0 1 p).ofLp 0)
      (measurableUnitPaths 1) := fun p hp => congrArg (fun x => x.ofLp 0) (hgE hp)
  have hmL : LipschitzWith (‖EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)‖₊ * Lg) mean :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).lipschitzWith.comp hgL
  let c := (Real.sqrt v)⁻¹
  let R := kpssPathResidual d limitTrendGram⁻¹ (clockPath 1 id) kpssLimitQuadraticClock mean
  let X (n : ℕ) (ω : Ω) := kpssPathResidual d (trendGram n)⁻¹ (gridClock 1 n)
      (kpssQuadraticClock n) mean (c • normalizedPartialSumPath (scalarAsVector e) n ω)
  have ⟨hX,hR⟩ := kpss_fittedPaths_converge hF hB.tight hmL d
  let _ : IsProbabilityMeasure (ν.map R) :=
    (Measure.isProbabilityMeasure_map_iff hR.measurable.aemeasurable).mpr inferInstance
  have hNu := hX.continuous_comp hq
  have hMap : (ν.map R).map q = ν.map (kpssBrownianLimit d) := by
    rw [Measure.map_map hq.measurable hR.measurable]
    exact Measure.map_congr (kpss_limit_readout d q mean hqE hm hB)
  let D (n : ℕ) (ω : Ω) := kpssBartlett n (M n) (kpssFittedResidual d n mu beta (fun j => e j ω))
  let N (n : ℕ) (ω : Ω) := c^2 * kpssNumerator n (kpssFittedResidual d n mu beta (fun j => e j ω))
  have heq : ∀ᶠ n in atTop, (fun ω => q (X n ω)) = N n := by
    filter_upwards [kpss_eventual_gram] with n hn
    funext ω
    let f (j : ℕ) := e j ω
    change q (X n ω) = c^2 * kpssNumerator n (kpssFittedResidual d n mu beta f)
    have hx := kpss_scaled_path_eq (fun t => e t ω) c n
    change (c • normalizedPartialSumPath (scalarAsVector e) n ω) = _ at hx
    unfold X
    rw [hx, kpss_sample_path_readout d mu beta c f mean hm hn.1 hn.2]
    rw [hqE (seriesStepPath_mem_measurableUnitPaths _ _)]
    exact kpss_step_squareIntegral _ hn.1 (kpss_terminal_zero d mu beta f hn.1 hn.2) c
  have hN : WeakConvergesOuter (fun _ => P) N ((ν.map R).map q) := by
    apply hNu.slutsky_of_tendstoInOuterProbability_dist
    intro ε hε
    apply tendsto_const_nhds.congr'
    filter_upwards [heq] with n hn
    change 0 = P.real {ω | ε ≤ dist (q (X n ω)) (N n ω)}
    have hs : {ω | ε ≤ dist (q (X n ω)) (N n ω)} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro ω hω
      change ε ≤ dist (q (X n ω)) (N n ω) at hω
      rw [congrFun hn ω, dist_self] at hω
      exact (not_le_of_gt hε) hω
    rw [hs, measureReal_empty]
  let law := (ν.map R).map q
  let _ : IsProbabilityMeasure law :=
    (Measure.isProbabilityMeasure_map_iff hq.measurable.aemeasurable).mpr inferInstance
  let embed (x : ℝ) : ℝ × ℝ := (x,v)
  have hEmbed : Continuous embed := continuous_id.prodMk continuous_const
  let _ : IsProbabilityMeasure (law.map embed) :=
    (Measure.isProbabilityMeasure_map_iff hEmbed.measurable.aemeasurable).mpr inferInstance
  have hPair : WeakConvergesOuter (fun _ => P) (fun n ω => (N n ω,D n ω)) (law.map embed) := by
    apply (hN.continuous_comp hEmbed).slutsky_of_tendstoInOuterProbability_dist
    intro ε hε
    have hd := (tendstoInMeasure_iff_measureReal_norm.mp hHAC) ε hε
    change Tendsto (fun n => P.real {ω | ε ≤ dist (N n ω,v) (N n ω,D n ω)})
      atTop (𝓝 0)
    have hDist (n : ℕ) (ω : Ω) : dist (N n ω,v) (N n ω,D n ω) = ‖D n ω - v‖ := by
      change max (dist (N n ω) (N n ω)) (dist v (D n ω)) = _
      rw [dist_self, max_eq_right dist_nonneg, dist_comm v, dist_eq_norm]
    simp_rw [hDist]
    exact hd
  let Q (z : ℝ × ℝ) := z.1 * (v/z.2)
  have hQ : Measurable Q := measurable_fst.mul (measurable_const.div measurable_snd)
  have hNm (n : ℕ) : Measurable (N n) := by
    unfold N kpssNumerator
    exact ((Finset.measurable_fun_sum _ fun i _ =>
      (Finset.measurable_fun_sum _ fun j _ => kpss_fitted_measurable e he d n mu beta _).pow_const (2 : ℕ)).const_mul _).const_mul _
  have hDm (n : ℕ) : Measurable (D n) := by
    unfold D kpssBartlett
    have H (j : ℕ) := kpss_fitted_measurable e he d n mu beta j
    exact ((Finset.measurable_fun_sum _ fun t _ => (H _).pow_const (2 : ℕ)).add
      ((Finset.measurable_fun_sum _ fun l _ => (Finset.measurable_fun_sum _ fun t _ =>
       (H _).mul (H _)).const_mul _).const_mul _)).const_mul _
  have hV : ∀ᵐ z ∂(law.map embed), z.2 ≠ 0 := by
    apply (ae_map_iff hEmbed.measurable.aemeasurable
      (measurable_snd (measurableSet_singleton (0 : ℝ))).compl).mpr
    exact Eventually.of_forall fun _ => hv.ne'
  have hOut := outer_weakConverges_ae_continuous_readout hPair hQ
    (fun n => hQ.comp ((hNm n).prodMk (hDm n)))
    (hV.mono fun z hz => continuousAt_fst.mul (continuousAt_const.div continuousAt_snd hz))
  rw [Measure.map_map hQ hEmbed.measurable] at hOut
  have hId : Q ∘ embed = id := by
    funext x
    change x * (v/v) = x
    rw [div_self hv.ne',mul_one]
  rw [hId, Measure.map_id] at hOut
  have hC : c^2 = v⁻¹ := by
    unfold c
    rw [inv_pow, Real.sq_sqrt hv.le]
  have hSample (n : ℕ) (ω : Ω) : Q (N n ω,D n ω) =
      kpssNumerator n (kpssFittedResidual d n mu beta (fun j => e j ω)) / D n ω := by
    let a := kpssNumerator n (kpssFittedResidual d n mu beta (fun j => e j ω))
    change (c^2 * a) * (v/D n ω) = a/D n ω
    rw [hC]
    simp only [div_eq_mul_inv]
    calc
      _ = (v⁻¹ * v) * (a * (D n ω)⁻¹) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hv.ne',one_mul]
  have hS : (fun n => Q ∘ fun ω => (N n ω,D n ω)) =
      (fun n ω => kpssNumerator n (kpssFittedResidual d n mu beta (fun j => e j ω)) / D n ω) := by
    funext n ω
    exact hSample n ω
  rw [hS] at hOut
  rw [← hMap]
  exact hOut

end Hansen_METRICS.Ch16
