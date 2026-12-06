import Hansen_METRICS.Ch16.EngleGrangerFittedLagResponseL1
import Hansen_METRICS.Ch16.EngleGrangerIntegratedScoreColumn
import Hansen_METRICS.Ch16.EngleGrangerScoreEndpointsGrid

noncomputable section

open Filter MeasureTheory Matrix Set
open AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped Topology ENNReal Matrix

namespace Hansen_METRICS.Ch16

private theorem eg_lag_score_guard_domination {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : ℕ → Ω → ℝ} {A : ℕ → Set Ω}
    (hX : TendstoInMeasure P X atTop (fun _ => 0))
    (hA : Tendsto (fun n => P (A n)) atTop (𝓝 0))
    (hBd : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, ω ∉ A n → |Y n ω| ≤ |X n ω|) :
    TendstoInMeasure P Y atTop (fun _ => 0) := by
  rw [adf_tendstoInMeasure_zero_iff] at hX ⊢
  intro ε hε η hη
  have hη' : 0 < η/2 := by positivity
  have hAb := ENNReal.tendsto_nhds_zero.1 hA (ENNReal.ofReal (η/2)) (ENNReal.ofReal_pos.mpr hη')
  filter_upwards [hX ε hε (η/2) hη',hAb,hBd] with n hXn hAn hBn
  have hsub : {ω | ε ≤ |Y n ω|} ≤ᵐ[P] {ω | ε ≤ |X n ω|} ∪ A n := by
    filter_upwards [hBn] with ω hω hw
    by_cases ha : ω ∈ A n
    · exact Or.inr ha
    · exact Or.inl (show ε ≤ |X n ω| from hw.trans (hω ha))
  calc
    _ ≤ P ({ω | ε ≤ |X n ω|} ∪ A n) := measure_mono_ae hsub
    _ ≤ P {ω | ε ≤ |X n ω|} + P (A n) := measure_union_le _ _
    _ ≤ ENNReal.ofReal (η/2) + ENNReal.ofReal (η/2) := add_le_add hXn hAn
    _ = _ := by rw [← ENNReal.ofReal_add hη'.le hη'.le,add_halves]

private def egScoreLeft : UnitTime := ⟨0,by constructor <;> norm_num⟩
private def egScoreRight : UnitTime := ⟨1,by constructor <;> norm_num⟩

private theorem eg_lag_score_grid_ends (q : ℕ → ℕ)
    (hOrder : Tendsto (fun n : ℕ => (q n:ℝ)/n) atTop (𝓝 0)) :
    (∀ ε > 0, ∀ᶠ n in atTop, ∀ j : Fin (q n+1),
      dist (levelGridTime n (q n-j.val)) egScoreLeft < ε) ∧
    (∀ ε > 0, ∀ᶠ n in atTop, ∀ j : Fin (q n+1),
      dist (levelGridTime n (n-j.val)) egScoreRight < ε) := by
  have hLe : ∀ᶠ n in atTop, q n ≤ n := by
    filter_upwards [eventually_gt_atTop (0:ℕ),hOrder.eventually (Iio_mem_nhds zero_lt_one)] with n hn h
    exact (Nat.cast_lt.mp ((div_lt_one (Nat.cast_pos.mpr hn)).mp (show (q n:ℝ)/n < 1 from h))).le
  constructor
  · intro ε hε
    filter_upwards [hLe,hOrder.eventually (Iio_mem_nhds hε)] with n hqn h j
    change dist (((min n (q n-j.val):ℕ):ℝ)/n) (0:ℝ) < ε
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity),min_eq_right (by omega : q n-j.val ≤ n)]
    exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (Nat.cast_nonneg _)).trans_lt h
  · intro ε hε
    filter_upwards [hLe,eventually_gt_atTop (0:ℕ),hOrder.eventually (Iio_mem_nhds hε)] with n hqn hn h j
    have hj : j.val ≤ n := by omega
    change dist (((min n (n-j.val):ℕ):ℝ)/n) (1:ℝ) < ε
    rw [Real.dist_eq,min_eq_right (Nat.sub_le _ _),Nat.cast_sub hj]
    rw [show ((n:ℝ)-j.val)/n-1 = -((j.val:ℝ)/n) by
      field_simp [Nat.cast_ne_zero.mpr hn.ne']; ring]
    rw [abs_neg,abs_of_nonneg (by positivity)]
    exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega : j.val ≤ q n)) (Nat.cast_nonneg _)).trans_lt h

set_option maxHeartbeats 1400000 in
/-- ECON Theorem 16.20. The actual response score and every integrated lag
score have a uniform expansion in the fitted path endpoint change and
the directional population autocovariances, under the original moments. -/
theorem engleGranger_fitted_integrated_score_uniform {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ}
    (Y u : VectorSeries Ω (m+1)) (trend : Bool)
    (drift : EuclideanSpace ℝ (Fin (m+1))) {r : ℝ}
    (hM : StationaryMixingIncrements P u r) (hY : ∀ t, Measurable (Y t))
    (hDrift : trend = false → drift = 0)
    (hInc : ∀ t, ∀ᵐ ω ∂P, Y t ω-Y (t-1) ω = drift+u t ω)
    (hΩ : (seriesLongRunCovariance P u).PosDef)
    (q : ℕ → ℕ) (hq : Tendsto q atTop atTop)
    (hRate : Tendsto (fun n : ℕ => (q n:ℝ)^3/n) atTop (𝓝 0)) :
    let Z (t : ℤ) (ω : Ω) := Y t ω-(t:ℝ) • drift
    let β (n : ℕ) (ω : Ω) := engleGrangerFitSolve (engleGrangerFitMoments Z trend n ω)
    let c (n : ℕ) (ω : Ω) := engleGrangerFitResidualDirection (β n ω)
    TendstoInMeasure P (fun n ω =>
      let R := cointegratingResidual n trend (fun t => Y t ω)
      let γ := engleGrangerDirectionAutocovariance P u (c n ω)
      let s := ((n+1:ℕ):ℝ)⁻¹
      Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (q n+1) =>
        |engleGrangerIntegratedScore (q n) (n-q n) s R j.val -
          ((s*(R n ^ 2-R 0 ^ 2)-γ 0)/2+∑ k ∈ Finset.range j.val, γ k)|))
      atTop (fun _ => 0) := by
  intro Z β c
  let R (n : ℕ) (ω : Ω) := cointegratingResidual n trend (fun t => Y t ω)
  let γ (n : ℕ) (ω : Ω) := engleGrangerDirectionAutocovariance P u (c n ω)
  let s (n : ℕ) := ((n+1:ℕ):ℝ)⁻¹
  let q' (n : ℕ) := q n+1
  have hq' : Tendsto q' atTop atTop := (tendsto_add_atTop_nat 1).comp hq
  have hR' : Tendsto (fun n : ℕ => (q' n:ℝ)^3/n) atTop (𝓝 0) := by
    have H := hRate.const_mul 8
    rw [mul_zero] at H
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H
      (Eventually.of_forall fun _ => by positivity) ?_
    filter_upwards [hq.eventually_ge_atTop 1] with n hn
    have hq₁ : (1:ℝ) ≤ q n := by exact_mod_cast hn
    have hq₂ : (q' n:ℝ) ≤ 2*(q n:ℝ) := by dsimp [q']; push_cast; linarith
    calc
      _ ≤ (2*(q n:ℝ))^3/n := div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hq₂ 3) (Nat.cast_nonneg _)
      _ = _ := by ring
  have hGram := engleGranger_fitted_residual_augmented_lag_gram_l1_consistent
    Y u trend drift hM hY hDrift hInc hΩ q' hq' hR'
  let A (n : ℕ) (ω : Ω) := adfLagMatrix (q n+1) (n-q n) (R n ω)
  let G (n : ℕ) (ω : Ω) : Matrix (Fin (q n+1)) (Fin (q n+1)) ℝ :=
    fun i j => γ n ω ((i.val:ℤ)-j.val).natAbs
  let E (n : ℕ) (ω : Ω) := engleGrangerLagColumnNorm (s n • ((A n ω)ᵀ*(A n ω))-G n ω)
  have hE : TendstoInMeasure P E atTop (fun _ => 0) := by
    refine TendstoInMeasure.congr (fun n => ae_of_all _ fun ω => ?_) EventuallyEq.rfl hGram
    dsimp only [E,A,s,G,R,γ,q']
    rw [show n+1-(q n+1) = n-q n by omega]; rfl
  have hZ (t : ℤ) : Measurable (Z t) := (hY t).sub measurable_const
  obtain ⟨ν,hν,hPath⟩ := engleGranger_drift_free_path_FCLT Y u drift hM hY hInc
  let _ : IsProbabilityMeasure ν := hν.probability
  let X := engleGrangerSampleResidualPath Z trend
  let B := engleGrangerBrownianResidualPath (m := m) trend
  have hW := engleGranger_sample_residual_path_weak Z trend hZ hν hΩ hPath
  let _ : IsProbabilityMeasure (ν.map B) := (Measure.isProbabilityMeasure_map_iff hW.1).2 inferInstance
  have hOrder := engleGranger_order_div_tendsto q hq hRate
  have hWait := eg_lag_score_grid_ends q hOrder
  let L (n : ℕ) (j : Fin (q n+1)) := levelGridTime n (q n-j.val)
  let U (n : ℕ) (j : Fin (q n+1)) := levelGridTime n (n-j.val)
  let J (n : ℕ) (ω : Ω) := engleGrangerEndpointSquareError (L n) (U n) egScoreLeft egScoreRight (X n ω)
  have hJ : TendstoInMeasure P J atTop (fun _ => 0) :=
    engleGranger_endpoint_square_error_tendstoInMeasure hW.2.1
      (engleGranger_sample_residual_path_measurable Z trend hZ) hW.2.2 q L U
      egScoreLeft egScoreRight hWait.1 hWait.2
  have hBad := (engleGranger_fit_guard_and_tightness Z trend hZ hν hΩ hPath).1
  apply eg_lag_score_guard_domination (adf_tendstoInMeasure_zero_add hE hJ) hBad
  filter_upwards [eventually_gt_atTop (0:ℕ),hOrder.eventually (Iio_mem_nhds zero_lt_one)] with n hn hqn
  refine ae_of_all _ fun ω hω => ?_
  have hqle : q n ≤ n :=
    (Nat.cast_lt.mp ((div_lt_one (Nat.cast_pos.mpr hn)).mp (show (q n:ℝ)/n < 1 from hqn))).le
  have hRank : IsUnit (engleGrangerFitMoments Z trend n ω).1.det := not_not.mp hω
  have hYin := engleGranger_residual_remove_drift (n := n) trend (fun t => Y t ω) drift hDrift
    (engleGranger_fit_sample_scaling hn Z trend ω hRank).1
  have hEval (t : ℕ) (ht : t ≤ n) : X n ω (levelGridTime n t,0) = (Real.sqrt n)⁻¹*R n ω t := by
    rw [show R n ω = cointegratingResidual n trend (fun t => Z t ω) from hYin]
    exact engleGranger_fit_residual_path_grid hn Z trend ω hRank t ht
  have h0 : levelGridTime n 0 = egScoreLeft := by
    apply Subtype.ext
    simp only [levelGridTime,Nat.min_zero,Nat.cast_zero,zero_div,egScoreLeft]
  have h1 : levelGridTime n n = egScoreRight := by
    apply Subtype.ext
    simp only [levelGridTime,min_self,egScoreRight,div_self (show (n:ℝ) ≠ 0 from Nat.cast_ne_zero.mpr hn.ne')]
  have hMul (t : ℕ) (ht : t ≤ n) : s n*(R n ω t)^2 = (s n*n)*(X n ω (levelGridTime n t,0))^2 := by
    rw [hEval t ht,mul_pow,inv_pow,Real.sq_sqrt (Nat.cast_nonneg n)]
    rw [mul_assoc (s n),← mul_assoc (n:ℝ),(mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')),one_mul]
  have hs₀ : 0 ≤ s n*n := by dsimp [s]; positivity
  have hs₁ : s n*n ≤ 1 := by
    have hh : (n:ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast Nat.le_succ n
    unfold s
    exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq
      (inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)))
  let e (j : Fin (q n+1)) :=
    |engleGrangerIntegratedScore (q n) (n-q n) (s n) (R n ω) j.val -
      ((s n*(R n ω n ^ 2-R n ω 0 ^ 2)-γ n ω 0)/2+∑ k ∈ Finset.range j.val, γ n ω k)|
  change |Finset.univ.sup' Finset.univ_nonempty e| ≤ |E n ω + J n ω|
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty e
  rw [hj,abs_of_nonneg (abs_nonneg _)]
  refine le_trans ?_ (le_abs_self _)
  let a := (s n*(R n ω ((q n:ℤ)-j.val+(n-q n:ℕ))^2-R n ω ((q n:ℤ)-j.val)^2)-γ n ω 0)/2
  let b := (s n*(R n ω n^2-R n ω 0^2)-γ n ω 0)/2
  let C := ∑ k ∈ Finset.range j.val, γ n ω k
  let T := engleGrangerIntegratedScore (q n) (n-q n) (s n) (R n ω) j.val
  have hDeg : j.val ≤ q n := by omega
  have hLeft : (q n:ℤ)-j.val = ((q n-j.val:ℕ):ℤ) := by omega
  have hRight : (q n:ℤ)-j.val+(n-q n:ℕ) = ((n-j.val:ℕ):ℤ) := by omega
  have hD : |a-b| ≤ J n ω := by
    have hAB : a-b = (s n*n)/2 *
        (((X n ω (U n j,0))^2-(X n ω (L n j,0))^2)-
          ((X n ω (egScoreRight,0))^2-(X n ω (egScoreLeft,0))^2)) := by
      dsimp only [a,b,L,U]
      rw [hRight,hLeft]
      have hMul0 := hMul 0 (Nat.zero_le n)
      simp only [Nat.cast_zero] at hMul0
      rw [mul_sub,mul_sub,
        hMul (n-j.val) (Nat.sub_le _ _),hMul (q n-j.val) (by omega),hMul n le_rfl,hMul0,h0,h1]
      ring
    rw [hAB,abs_mul,abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans
      (engleGranger_endpoint_square_error_ge (L n) (U n) _ _ _ j)
  have hBase : |T-(a+C)| ≤ E n ω :=
    engleGranger_integrated_score_endpoints_bound hDeg (s n) (R n ω) (γ n ω)
  have hTriangle := abs_sub_le T (a+C) (b+C)
  rw [show a+C-(b+C) = a-b by ring] at hTriangle
  exact hTriangle.trans (add_le_add hBase hD)

end Hansen_METRICS.Ch16
