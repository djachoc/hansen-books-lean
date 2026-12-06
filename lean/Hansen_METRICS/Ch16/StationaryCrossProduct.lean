import Hansen_METRICS.Ch16.ContinuousLimitModulus
import Hansen_METRICS.Ch16.ForwardMesh
import Hansen_METRICS.Ch16.MartingalePathAverages
import Hansen_PSE.Common.TendstoInMeasure

/-! ECON Chapter 16: Sample Cross Products with Stationary Processes. -/

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess Hansen_PSE.Common StatLean.TimeSeries
open scoped Topology ENNReal Matrix Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch16

private theorem probability_outer_weak_limit {Ω D : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    [PseudoMetricSpace D] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → D} {ν : Measure D} (h : WeakConvergesOuter (fun _ => P) X ν) :
    IsProbabilityMeasure ν := by
  let f : BoundedContinuousFunction D ℝ := BoundedContinuousFunction.const D 1
  have hF (n : ℕ) :
      (outerExpectation P (fun ω => ENNReal.ofReal (f (X n ω) + ‖f‖))).toReal -
        ‖f‖ * (P Set.univ).toReal = 1 := by
    have hFun : (fun ω => ENNReal.ofReal (f (X n ω) + ‖f‖)) =
        (fun _ => ENNReal.ofReal (1 + ‖f‖)) := rfl
    rw [hFun, outerExpectation_const, measure_univ, mul_one, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_one, mul_one, add_sub_cancel_right]
  have hLim : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 (∫ t, f t ∂ν)) :=
    (h f).congr hF
  have hMass : (ν Set.univ).toReal = 1 := by
    have hm := tendsto_nhds_unique hLim (tendsto_const_nhds (x := (1 : ℝ)))
    simpa only [f, BoundedContinuousFunction.const_apply, integral_const, measureReal_def,
      smul_eq_mul, mul_one] using hm
  exact ⟨(ENNReal.toReal_eq_one_iff _).mp hMass⟩

private theorem outer_weak_norm_bounded {Ω D : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    [NormedAddCommGroup D] [BorelSpace D] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → D} {ν : Measure D} [IsProbabilityMeasure ν]
    (h : WeakConvergesOuter (fun _ => P) X ν)
    (hTight : IsTightMeasureSet ({ν} : Set (Measure D))) {η : ℝ} (hη : 0 < η) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop, P.real {ω | M ≤ ‖X n ω‖} < η := by
  obtain ⟨K,hK,hνK⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hTight
    (ENNReal.ofReal (η/2)) (by positivity)
  obtain ⟨C,hC⟩ := hK.isBounded.exists_norm_le
  let M := |C| + 1
  have hM : 0 < M := by dsimp [M]; positivity
  let F := {p : D | M ≤ ‖p‖}
  have hF : IsClosed F := isClosed_le continuous_const continuous_norm
  have hsub : F ⊆ Kᶜ := by
    intro p hp hp'
    exact (show ¬ M ≤ ‖p‖ by
      have hpC := hC p hp'
      dsimp [M]
      linarith [le_abs_self C]).elim hp
  have hUpper : ν F < ENNReal.ofReal η :=
    ((measure_mono hsub).trans (hνK ν (mem_singleton ν))).trans_lt
      (ENNReal.ofReal_lt_ofReal_iff hη |>.2 (by linarith))
  have hl := limsup_outerMeasureStar_preimage_isClosed_le h hF
  refine ⟨M, hM, ?_⟩
  filter_upwards [eventually_lt_of_limsup_lt (hl.trans_lt hUpper)] with n hn
  exact ENNReal.toReal_lt_of_lt_ofReal ((measure_le_outerMeasureStar P (X n ⁻¹' F)).trans_lt hn)

set_option maxHeartbeats 1200000 in
private theorem ergodic_observable_from_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {b : ℕ} (u : VectorSeries Ω b)
    (hE : Ergodic seriesTimeShift (timeSeriesLaw P u)) (hu : ∀ t, Measurable (u t))
    {g : EuclideanSpace ℝ (Fin b) → ℝ} (hg : Measurable g) (hI : Integrable (g ∘ u 1) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ s ∈ Finset.range n, g (u ((s : ℤ)+1) ω))
      atTop (𝓝 (∫ ω, g (u 1 ω) ∂P)) := by
  let Q := timeSeriesLaw P u
  let path (ω : Ω) (t : ℤ) := (u t ω).ofLp
  have hPath : MeasurePreserving path P Q := ⟨measurable_pi_iff.mpr fun t =>
    (PiLp.continuous_ofLp 2 _).measurable.comp (hu t), rfl⟩
  let : IsProbabilityMeasure Q := by
    rw [← hPath.map_eq]
    exact (Measure.isProbabilityMeasure_map_iff hPath.measurable.aemeasurable).2 inferInstance
  let G (p : ℤ → Fin b → ℝ) := g (WithLp.toLp 2 (p 1))
  have hGm : Measurable G := hg.comp ((PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_apply 1))
  have hGI : Integrable G Q :=
    (integrable_map_measure hGm.aestronglyMeasurable hPath.measurable.aemeasurable).2 hI
  have hMean : (∫ p, G p ∂Q) = ∫ ω, g (u 1 ω) ∂P :=
    integral_map hPath.measurable.aemeasurable hGm.aestronglyMeasurable
  have hL := birkhoffAverage_ae_tendsto_integral hE hE.toMeasurePreserving.measurable hGI
  filter_upwards [hPath.quasiMeasurePreserving.ae hL] with ω hω
  rw [hMean] at hω
  refine hω.congr fun n => ?_
  simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  have hIter (i : ℕ) (p : ℤ → Fin b → ℝ) (t : ℤ) :
      (seriesTimeShift^[i] p) t = p (t + i) := by
    induction i generalizing p t with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      change ((seriesTimeShift^[i]) p) (t + 1) = p (t + (↑(i+1) : ℤ))
      rw [ih, Nat.cast_succ, add_right_comm, ← add_assoc]
  change g (WithLp.toLp 2 ((seriesTimeShift^[s] (path ω)) 1)) = _
  rw [hIter, add_comm (1 : ℤ)]


private theorem unit_time_grid_mono (n : ℕ) : Monotone (unitTimeGrid n) := by
  intro i j hij
  change (i.val : ℝ) / n ≤ (j.val : ℝ) / n
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (Nat.cast_nonneg n)

private def stationaryGridSum {Ω : Type*} {b : ℕ}
    (u : VectorSeries Ω b) (n : ℕ) (ω : Ω) (j : Fin b) (s t : UnitTime) : ℝ :=
  (n : ℝ)⁻¹ * ∑ q ∈ Finset.Ico (seriesGridIndex n s).val (seriesGridIndex n t).val,
    (u ((q : ℤ) + 1) ω).ofLp j

private theorem inverse_sqrt_sq (n : ℕ) :
    (Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (n : ℝ))⁻¹ = (n : ℝ)⁻¹ := by
  rw [← pow_two, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]

private theorem stationaryGridSum_eq_path_difference {Ω : Type*} {b : ℕ}
    (u : VectorSeries Ω b) (n : ℕ) (ω : Ω) (j : Fin b) {s t : UnitTime} (hst : s ≤ t) :
    (Real.sqrt (n : ℝ))⁻¹ *
      (normalizedPartialSumPath u n ω (t,j) - normalizedPartialSumPath u n ω (s,j)) =
        stationaryGridSum u n ω j s t := by
  let f (q : ℕ) := (u ((q : ℤ) + 1) ω).ofLp j
  have hPrefix (q : ℕ) : (vectorPartialSum u q ω).ofLp j =
      ∑ r ∈ Finset.range q, f r := by
    change (EuclideanSpace.proj (𝕜 := ℝ) j) (∑ i : Fin q, u ((i.val : ℤ)+1) ω) = _
    rw [map_sum]
    exact Fin.sum_univ_eq_sum_range f q
  change (Real.sqrt (n : ℝ))⁻¹ *
      ((Real.sqrt (n : ℝ))⁻¹ * (vectorPartialSum u (seriesGridIndex n t).val ω).ofLp j -
        (Real.sqrt (n : ℝ))⁻¹ * (vectorPartialSum u (seriesGridIndex n s).val ω).ofLp j) = _
  rw [← mul_sub, ← mul_assoc, inverse_sqrt_sq, hPrefix, hPrefix, stationaryGridSum,
    ← Finset.sum_Ico_eq_sub f (seriesGridIndex_mono n hst)]

private def right_grid_readout {Ω : Type*} {a : ℕ} (X : ℕ → Ω → UnitPath a) (n : ℕ) :
    VectorSeries Ω a := fun t ω =>
  WithLp.toLp 2 (fun j => X n ω (unitTimeGrid n ⟨min n (t.toNat + 1),
    Nat.lt_succ_of_le (min_le_left _ _)⟩, j))

private theorem right_grid_readout_nat {Ω : Type*} {a : ℕ} (X : ℕ → Ω → UnitPath a)
    {n t : ℕ} (ht : t < n) (ω : Ω) (i : Fin a) :
    (right_grid_readout X n t ω).ofLp i =
      X n ω (unitTimeGrid n ⟨t+1, by omega⟩, i) := by
  have ht' : t+1 ≤ n := by omega
  simp only [right_grid_readout, WithLp.ofLp_toLp, Int.toNat_natCast, min_eq_right ht']

private def coarse_stationary_cross {Ω : Type*} {a b : ℕ}
    (X : ℕ → Ω → UnitPath a) (u : VectorSeries Ω b) (k n : ℕ) (ω : Ω)
    (i : Fin a) (j : Fin b) : ℝ :=
  (n : ℝ)⁻¹ * ∑ t : Fin n,
    (right_grid_readout X n (forwardMeshLeft n k t.val) ω).ofLp i *
      (u ((t.val : ℤ)+1) ω).ofLp j

set_option maxHeartbeats 1200000 in
private theorem coarse_stationary_cross_bound {Ω : Type*} {a b : ℕ}
    (X : ℕ → Ω → UnitPath a) (u : VectorSeries Ω b) {k : ℕ} (hk : 0 < k)
    (n : ℕ) (ω : Ω) (i : Fin a) (j : Fin b) :
    |coarse_stationary_cross X u k n ω i j| ≤ ‖X n ω‖ *
      ∑ q : Fin k, |stationaryGridSum u n ω j (unitTimeGrid k q.castSucc) (unitTimeGrid k q.succ)| := by
  let Y := right_grid_readout X n
  let A := seriesStepPath n (fun t => Y t ω)
  let B := normalizedPartialSumPath u n ω
  let r := (Real.sqrt (n : ℝ))⁻¹
  let w (t : ℕ) := (Y (forwardMeshLeft n k t) ω).ofLp i * (u ((t : ℤ)+1) ω).ofLp j
  have h := congrFun (congrFun (unitForwardSum_coarse_sample Y u n hk ω) i) j
  change unitForwardSum k A B i j = r * ∑ t ∈ Finset.range n, w t at h
  have hC : coarse_stationary_cross X u k n ω i j = r * unitForwardSum k A B i j := by
    change (n : ℝ)⁻¹ * ∑ t : Fin n, w t = _
    rw [h, ← mul_assoc, show r*r = (n : ℝ)⁻¹ from inverse_sqrt_sq n, Fin.sum_univ_eq_sum_range]
  have hSum : coarse_stationary_cross X u k n ω i j =
      ∑ q : Fin k, A (unitTimeGrid k q.castSucc, i) *
        stationaryGridSum u n ω j (unitTimeGrid k q.castSucc) (unitTimeGrid k q.succ) := by
    rw [hC]
    change r * (∑ q : Fin k, A (unitTimeGrid k q.castSucc,i) *
      (B (unitTimeGrid k q.succ,j) - B (unitTimeGrid k q.castSucc,j))) = _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← stationaryGridSum_eq_path_difference u n ω j
      (unit_time_grid_mono k (Fin.castSucc_le_succ q))]
    ring
  have hA (s : UnitTime) : |A (s,i)| ≤ ‖X n ω‖ := by
    let l : Fin (n+1) := ⟨min n ((((seriesGridIndex n s).val : ℕ) : ℤ).toNat + 1),
      Nat.lt_succ_of_le (min_le_left _ _)⟩
    change |X n ω (unitTimeGrid n l, i)| ≤ ‖X n ω‖
    exact Real.norm_eq_abs _ ▸ lp.norm_apply_le_norm ENNReal.top_ne_zero (X n ω) (unitTimeGrid n l, i)
  rw [hSum]
  calc
    _ ≤ ∑ q : Fin k, |A (unitTimeGrid k q.castSucc, i) *
        stationaryGridSum u n ω j (unitTimeGrid k q.castSucc) (unitTimeGrid k q.succ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ q : Fin k, ‖X n ω‖ *
        |stationaryGridSum u n ω j (unitTimeGrid k q.castSucc) (unitTimeGrid k q.succ)| := by
      refine Finset.sum_le_sum fun q _ => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hA _) (abs_nonneg _)
    _ = _ := by rw [Finset.mul_sum]

private def stationary_cross {Ω : Type*} {a b : ℕ}
    (X : ℕ → Ω → UnitPath a) (u : VectorSeries Ω b) (n : ℕ) (ω : Ω)
    (i : Fin a) (j : Fin b) : ℝ :=
  (n : ℝ)⁻¹ * ∑ t : Fin n, X n ω (unitTimeGrid n t.succ, i) * (u ((t.val : ℤ)+1) ω).ofLp j

private def stationary_norm_average {Ω : Type*} {b : ℕ}
    (u : VectorSeries Ω b) (n : ℕ) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ t : Fin n, ‖u ((t.val : ℤ)+1) ω‖

set_option maxHeartbeats 1300000 in
private theorem coarse_stationary_cross_error {Ω : Type*} {a b : ℕ}
    (X : ℕ → Ω → UnitPath a) (u : VectorSeries Ω b) {k n : ℕ} (hk : 0 < k)
    (ω : Ω) (i : Fin a) (j : Fin b) {δ τ : ℝ} (hτ : 0 ≤ τ)
    (hMesh : 1/(k : ℝ)+1/(n : ℝ) < δ)
    (hOsc : ¬ ∃ s t : UnitTime, dist s t < δ ∧ ∃ l : Fin a,
      τ < |X n ω (s,l) - X n ω (t,l)|) :
    |stationary_cross X u n ω i j - coarse_stationary_cross X u k n ω i j| ≤
      τ * stationary_norm_average u n ω := by
  let Y := right_grid_readout X n
  let aTerm (t : Fin n) := X n ω (unitTimeGrid n t.succ,i)
  let bTerm (t : Fin n) := (Y (forwardMeshLeft n k t.val) ω).ofLp i
  let vTerm (t : Fin n) := (u ((t.val : ℤ)+1) ω).ofLp j
  let q := (n : ℝ)⁻¹
  have hErr (t : Fin n) : |aTerm t - bTerm t| ≤ τ := by
    have hl := forwardMeshLeft_le n k t.val
    have hs : forwardMeshLeft n k t.val < n := lt_of_le_of_lt hl t.isLt
    let tL : Fin (n+1) := ⟨forwardMeshLeft n k t.val + 1, by omega⟩
    have hb : bTerm t = X n ω (unitTimeGrid n tL,i) := right_grid_readout_nat X hs ω i
    have hDist : dist (unitTimeGrid n t.succ) (unitTimeGrid n tL) < δ := by
      let l := forwardMeshLeft n k t.val
      change |((t.val+1 : ℕ) : ℝ)/n - ((l+1 : ℕ) : ℝ)/n| < δ
      have hLe : ((l+1 : ℕ) : ℝ)/n ≤ ((t.val+1 : ℕ) : ℝ)/n :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.add_le_add_right hl 1)) (Nat.cast_nonneg n)
      rw [abs_of_nonneg (sub_nonneg.mpr hLe)]
      have heq : ((t.val+1 : ℕ) : ℝ)/n - ((l+1 : ℕ) : ℝ)/n =
          (t.val : ℝ)/n - (l : ℝ)/n := by push_cast; ring
      rw [heq]
      exact (forwardMeshLeft_time_gap (n := n) hk t.isLt).trans hMesh
    rw [show aTerm t = X n ω (unitTimeGrid n t.succ,i) from rfl, hb]
    exact le_of_not_gt (fun h => hOsc ⟨_,_,hDist,i,h⟩)
  have hq : 0 ≤ q := inv_nonneg.mpr (Nat.cast_nonneg n)
  change |q * (∑ t : Fin n, aTerm t * vTerm t) - q * (∑ t : Fin n, bTerm t * vTerm t)| ≤
    τ * (q * (∑ t : Fin n, ‖u ((t.val : ℤ)+1) ω‖))
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg hq]
  simp_rw [← sub_mul]
  calc
    _ ≤ q * ∑ t : Fin n, |(aTerm t - bTerm t) * vTerm t| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hq
    _ ≤ q * ∑ t : Fin n, τ * ‖u ((t.val : ℤ)+1) ω‖ := by
      apply mul_le_mul_of_nonneg_left _ hq
      refine Finset.sum_le_sum fun t _ => ?_
      rw [abs_mul]
      exact mul_le_mul (hErr t)
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u ((t.val : ℤ)+1) ω) j)
        (abs_nonneg _) hτ
    _ = _ := by rw [← Finset.mul_sum]; ring


set_option maxHeartbeats 1900000 in
private theorem stationary_cross_coord_limit {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {a b : ℕ} (X : ℕ → Ω → UnitPath a)
    (u : VectorSeries Ω b) {ν : Measure (UnitPath a)} [IsProbabilityMeasure ν]
    (hν : IsTightMeasureSet ({ν} : Set (Measure (UnitPath a))))
    (hCont : ∀ᵐ p ∂ν, ∀ j : Fin a, Continuous (fun t : UnitTime => p (t,j)))
    (hF : WeakConvergesOuter (fun _ => P) X ν)
    (hErg : Ergodic seriesTimeShift (timeSeriesLaw P u))
    (hMeas : ∀ t, Measurable (u t)) (hI : ∀ t, Integrable (u t) P)
    (hMean : ∀ t, ∫ ω, u t ω ∂P = 0) (i : Fin a) (j : Fin b) :
    TendstoInMeasure P (fun n ω => stationary_cross X u n ω i j) atTop (fun _ => 0) := by
  let U := stationary_norm_average u
  let m := ∫ ω, ‖u 1 ω‖ ∂P
  let H := m + 1
  have hH : 0 < H := by
    have hm : 0 ≤ m := integral_nonneg fun _ => norm_nonneg _
    dsimp [H]
    linarith
  have hU : TendstoInMeasure P U atTop (fun _ => m) := by
    have hA := ergodic_observable_from_one u hErg hMeas continuous_norm.measurable (hI 1).norm
    have hA' : ∀ᵐ ω ∂P, Tendsto (fun n => U n ω) atTop (𝓝 m) := hA.mono fun ω hω =>
      hω.congr fun n => by
        change _ = (n : ℝ)⁻¹ * ∑ t : Fin n, ‖u ((t.val : ℤ)+1) ω‖
        exact congrArg ((n : ℝ)⁻¹ * ·)
          (Fin.sum_univ_eq_sum_range (fun s : ℕ => ‖u ((s : ℤ)+1) ω‖) n).symm
    exact tendstoInMeasure_of_tendsto_ae (fun n =>
      ((Finset.measurable_sum Finset.univ fun (t : Fin n) _ =>
        (hMeas ((t.val : ℤ)+1)).norm).const_mul (n : ℝ)⁻¹).aestronglyMeasurable) hA'
  let g : EuclideanSpace ℝ (Fin b) →L[ℝ] ℝ := EuclideanSpace.proj j
  have hMeanG : (∫ ω, g (u 1 ω) ∂P) = 0 := by
    rw [g.integral_comp_comm (hI 1), hMean, map_zero]
  have hS := ergodic_observable_from_one u hErg hMeas g.continuous.measurable (g.integrable_comp (hI 1))
  rw [hMeanG] at hS
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  apply Metric.tendsto_nhds.2
  intro η hη
  have hη' : 0 < η/4 := by positivity
  obtain ⟨M,hM,hBoundX⟩ := outer_weak_norm_bounded hF hν hη'
  let τ := ε / (4*H)
  let T := ε / (4*M)
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hT : 0 < T := by dsimp [T]; positivity
  have hτH : τ * H = ε/4 := by dsimp [τ]; field_simp [hH.ne']
  have hTM : M * T = ε/4 := by dsimp [T]; field_simp [hM.ne']
  obtain ⟨δ,hδ,hOscBound⟩ := outer_path_limit_equicontinuous hF hCont hτ hη'
  obtain ⟨k,hk⟩ := exists_nat_gt ((δ/2)⁻¹)
  have hkR : 0 < (k : ℝ) := (inv_pos.mpr (half_pos hδ)).trans hk
  have hkNat : 0 < k := Nat.cast_pos.mp hkR
  have hGridK : 1/(k : ℝ) < δ/2 := by
    have h₁ : (1 : ℝ)/(δ/2) < (k : ℝ) := by simpa only [one_div] using hk
    exact (div_lt_iff₀ hkR).2 (by linarith only [(div_lt_iff₀ (half_pos hδ)).1 h₁])
  have hGridN : ∀ᶠ n : ℕ in atTop, 1/(n : ℝ) < δ/2 := by
    have hL : Tendsto (fun (n : ℕ) => (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa only [one_div] using hL.eventually (Iio_mem_nhds (half_pos hδ))
  let B (n : ℕ) (ω : Ω) := ∑ q : Fin k,
    |stationaryGridSum u n ω j (unitTimeGrid k q.castSucc) (unitTimeGrid k q.succ)|
  have hB : TendstoInMeasure P B atTop (fun _ => 0) := by
    have hMeasB (n : ℕ) : Measurable (B n) := by
      refine Finset.measurable_sum Finset.univ fun (q : Fin k) _ => ?_
      change Measurable (fun ω => |(n : ℝ)⁻¹ *
        ∑ s ∈ Finset.Ico (seriesGridIndex n (unitTimeGrid k q.castSucc)).val
            (seriesGridIndex n (unitTimeGrid k q.succ)).val,
          (u ((s : ℤ)+1) ω).ofLp j|)
      have hEach (s : ℕ) : Measurable (fun ω => (u ((s : ℤ)+1) ω).ofLp j) :=
        g.continuous.measurable.comp (hMeas ((s : ℤ)+1))
      exact ((Finset.measurable_sum _ fun s _ => hEach s).const_mul (n : ℝ)⁻¹).abs
    refine tendstoInMeasure_of_tendsto_ae (fun n => (hMeasB n).aestronglyMeasurable) ?_
    filter_upwards [hS] with ω hω
    have hBlock (q : Fin k) :
        Tendsto (fun n => stationaryGridSum u n ω j (unitTimeGrid k q.castSucc) (unitTimeGrid k q.succ))
          atTop (𝓝 0) := by
      have hω' : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ s ∈ Finset.range n,
          (u ((s : ℤ)+1) ω).ofLp j) atTop (𝓝 0) := hω
      have h := grid_interval_average hω' (unit_time_grid_mono k (Fin.castSucc_le_succ q))
      simpa only [mul_zero, stationaryGridSum] using h
    simpa only [B, abs_zero, Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun (q : Fin k) _ => (hBlock q).abs)
  let badU (n : ℕ) := {ω | H < U n ω}
  let badX (n : ℕ) := {ω | M ≤ ‖X n ω‖}
  let badB (n : ℕ) := {ω | T ≤ B n ω}
  let badOsc (n : ℕ) := {ω | ∃ s t : UnitTime, dist s t < δ ∧ ∃ l : Fin a,
    τ < |X n ω (s,l) - X n ω (t,l)|}
  have hBadU : ∀ᶠ n in atTop, P.real (badU n) < η/4 := by
    have ht := (tendstoInMeasure_iff_measureReal_norm.mp hU) (1 : ℝ) zero_lt_one
    filter_upwards [ht.eventually (Iio_mem_nhds hη')] with n hn
    have hs : badU n ⊆ {ω | (1 : ℝ) ≤ ‖U n ω - m‖} := by
      intro ω hw
      change H < U n ω at hw
      change (1 : ℝ) ≤ ‖U n ω - m‖
      rw [Real.norm_eq_abs]
      exact (show (1 : ℝ) ≤ U n ω - m by dsimp [H] at hw; linarith).trans (le_abs_self _)
    exact (measureReal_mono hs).trans_lt hn
  have hBadB : ∀ᶠ n in atTop, P.real (badB n) < η/4 := by
    have ht := (tendstoInMeasure_iff_measureReal_norm.mp hB) T hT
    filter_upwards [ht.eventually (Iio_mem_nhds hη')] with n hn
    have hs : badB n ⊆ {ω | T ≤ ‖B n ω - 0‖} := by
      intro ω hw
      change T ≤ ‖B n ω - 0‖
      rw [sub_zero, Real.norm_of_nonneg (by dsimp [B]; positivity)]
      exact hw
    exact (measureReal_mono hs).trans_lt hn
  filter_upwards [hBadU,hBoundX,hBadB,hOscBound,hGridN] with n hUn hXn hBn hOn hNn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hOn' : P.real (badOsc n) ≤ η/4 := by
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hOn).trans_eq (ENNReal.toReal_ofReal hη'.le)
  have hSub : {ω | ε ≤ ‖stationary_cross X u n ω i j - 0‖} ⊆
      (badX n ∪ badU n) ∪ (badOsc n ∪ badB n) := by
    intro ω hw
    by_contra hOutside
    have hx : ‖X n ω‖ ≤ M := le_of_lt (lt_of_not_ge (fun hb => hOutside (Or.inl (Or.inl hb))))
    have hu : U n ω ≤ H := le_of_not_gt (fun hb => hOutside (Or.inl (Or.inr hb)))
    have ho : ω ∉ badOsc n := fun hb => hOutside (Or.inr (Or.inl hb))
    have hb : B n ω ≤ T := le_of_lt (lt_of_not_ge (fun hb => hOutside (Or.inr (Or.inr hb))))
    have hMesh : 1/(k : ℝ)+1/(n : ℝ) < δ := by linarith
    have hError := coarse_stationary_cross_error X u hkNat ω i j hτ.le hMesh ho
    have hCore := coarse_stationary_cross_bound X u hkNat n ω i j
    have hBU : 0 ≤ B n ω := by dsimp [B]; positivity
    have hNorm : |stationary_cross X u n ω i j| ≤ ε/2 := by
      calc
        _ ≤ |stationary_cross X u n ω i j - coarse_stationary_cross X u k n ω i j| +
            |coarse_stationary_cross X u k n ω i j| := by
          simpa only [sub_add_cancel] using abs_add_le
            (stationary_cross X u n ω i j - coarse_stationary_cross X u k n ω i j)
            (coarse_stationary_cross X u k n ω i j)
        _ ≤ τ*H + M*T := by
          exact add_le_add (hError.trans (mul_le_mul_of_nonneg_left hu hτ.le))
            (hCore.trans (mul_le_mul hx hb hBU hM.le))
        _ = _ := by rw [hτH, hTM]; ring
    change ε ≤ ‖stationary_cross X u n ω i j - 0‖ at hw
    rw [sub_zero, Real.norm_eq_abs] at hw
    linarith
  have hTotal : P.real ((badX n ∪ badU n) ∪ (badOsc n ∪ badB n)) < η := by
    have hLe := (measureReal_union_le (μ := P) (badX n ∪ badU n) (badOsc n ∪ badB n)).trans
      (add_le_add (measureReal_union_le (μ := P) (badX n) (badU n))
        (measureReal_union_le (μ := P) (badOsc n) (badB n)))
    linarith only [hLe,hXn,hUn,hOn',hBn,hη]
  exact (measureReal_mono hSub).trans_lt hTotal

set_option maxHeartbeats 850000 in
/-- ECON Theorem 16.12. Integrated-regressor scaling against a centered
stationary ergodic process makes the normalized cross product
vanish in probability. -/
theorem theorem_16_12 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {a b : ℕ} (X : ℕ → Ω → UnitPath a)
    (u : VectorSeries Ω b) (ν : Measure (UnitPath a))
    (hν : IsTightMeasureSet ({ν} : Set (Measure (UnitPath a))))
    (hCont : ∀ᵐ p ∂ν, ∀ j : Fin a, Continuous (fun t : UnitTime => p (t,j)))
    (hF : WeakConvergesOuter (fun _ => P) X ν)
    (hErg : Ergodic seriesTimeShift (timeSeriesLaw P u))
    (hMeas : ∀ t, Measurable (u t)) (hI : ∀ t, Integrable (u t) P)
    (hMean : ∀ t, ∫ ω, u t ω ∂P = 0) :
    TendstoInMeasure P (fun (n : ℕ) ω => (fun i j => (n : ℝ)⁻¹ * ∑ t : Fin n,
      X n ω (unitTimeGrid n t.succ,i) * (u ((t.val : ℤ)+1) ω).ofLp j :
        Matrix (Fin a) (Fin b) ℝ)) atTop (fun _ => 0) := by
  let : IsProbabilityMeasure ν := probability_outer_weak_limit hF
  let v (n : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin a × Fin b) :=
    WithLp.toLp 2 fun p => stationary_cross X u n ω p.1 p.2
  have hV : TendstoInMeasure P v atTop (fun _ => 0) := by
    rw [tendstoInMeasure_euclideanSpace_iff_coord]
    intro p
    change TendstoInMeasure P (fun n ω => stationary_cross X u n ω p.1 p.2) atTop (fun _ => 0)
    exact stationary_cross_coord_limit X u hν hCont hF hErg hMeas hI hMean p.1 p.2
  let unpack (v : EuclideanSpace ℝ (Fin a × Fin b)) : Fin a → Fin b → ℝ :=
    fun i j => v (i,j)
  have hUnpack : Continuous unpack :=
    continuous_pi fun i => continuous_pi fun j => PiLp.continuous_apply 2 _ (i,j)
  have h := tendstoInMeasure_comp_continuousAt_const (h := unpack) (Z := v) (c := 0)
    hUnpack.continuousAt hV
  exact h.congr (fun _ => Eventually.of_forall fun _ => rfl)
    (Eventually.of_forall fun _ => rfl)


end Hansen_METRICS.Ch16
