import Hansen_METRICS.Ch16.CointegrationStatistics
import Hansen_METRICS.Ch16.UnitRootLevelMeans
import Hansen_METRICS.Ch16.OuterContinuousReadout
import StatLean.AsymptoticStatistics.ForMathlib.WeakConvergence.OuterFiniteProduct

/-! Joint first and second moment readouts for spurious regression. -/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped Topology ENNReal NNReal Matrix
namespace Hansen_METRICS.Ch16

private theorem continuous_selectPathCoordinates {m k : ℕ} (f : Fin k → Fin m) :
    Continuous (selectPathCoordinates f) := by
  apply (show LipschitzWith 1 (selectPathCoordinates f) from ?_).continuous
  apply LipschitzWith.of_dist_le_mul
  intro p q
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  apply lp.norm_le_of_forall_le (norm_nonneg _)
  rintro ⟨t,j⟩
  change ‖p (t,f j)-q (t,f j)‖ ≤ ‖p-q‖
  exact lp.norm_apply_le_norm ENNReal.top_ne_zero (p-q) (t,f j)

private def spuriousMomentMask : UnitPath 5 :=
  ⟨fun z => if (z.2.val < 2) then 1 else 0,
    memℓp_infty ⟨1, by rintro _ ⟨z,rfl⟩; change ‖(if z.2.val < 2 then (1:ℝ) else 0)‖ ≤ 1; split <;> norm_num⟩⟩

/-- The joint path of first moments, squares and the cross product. -/
def spuriousMomentFeature (p : UnitPath 2) : UnitPath 5 :=
  selectPathCoordinates ![0,1,0,1,0] p *
    (spuriousMomentMask + (1-spuriousMomentMask) * selectPathCoordinates ![0,1,0,1,1] p)

theorem continuous_spuriousMomentFeature : Continuous spuriousMomentFeature :=
  (continuous_selectPathCoordinates _).mul
    (continuous_const.add (continuous_const.mul (continuous_selectPathCoordinates _)))

private def spuriousFeatureValue (x y : ℝ) : Fin 5 → ℝ := ![x,y,x^2,y^2,x*y]

private theorem feature_zero (x y : ℝ) : spuriousFeatureValue x y 0 = x := rfl
private theorem feature_one (x y : ℝ) : spuriousFeatureValue x y 1 = y := rfl
private theorem feature_two (x y : ℝ) : spuriousFeatureValue x y 2 = x^2 := rfl
private theorem feature_three (x y : ℝ) : spuriousFeatureValue x y 3 = y^2 := rfl
private theorem feature_four (x y : ℝ) : spuriousFeatureValue x y 4 = x*y := rfl
private theorem spuriousMomentFeature_apply (p : UnitPath 2) (t : UnitTime) (j : Fin 5) :
    spuriousMomentFeature p (t,j) = spuriousFeatureValue (p (t,0)) (p (t,1)) j := by
  change p (t, (![0,1,0,1,0] : Fin 5 → Fin 2) j) *
    ((if j.val < 2 then 1 else 0) +
      (1-(if j.val < 2 then 1 else 0)) * p (t, (![0,1,0,1,1] : Fin 5 → Fin 2) j)) = _
  fin_cases j <;> norm_num [spuriousFeatureValue, pow_two] <;> rfl

theorem spuriousMomentFeature_continuous_time {p : UnitPath 2}
    (hp : ∀ j : Fin 2, Continuous (fun t : UnitTime => p (t,j))) :
    ∀ j : Fin 5, Continuous (fun t : UnitTime => spuriousMomentFeature p (t,j)) := by
  intro j
  simp_rw [spuriousMomentFeature_apply]
  fin_cases j
  · simpa [spuriousFeatureValue] using hp 0
  · simpa [spuriousFeatureValue] using hp 1
  · change Continuous ((fun t : UnitTime => p (t,0)) ^ (2:ℕ))
    exact (hp 0).pow 2
  · change Continuous ((fun t : UnitTime => p (t,1)) ^ (2:ℕ))
    exact (hp 1).pow 2
  · change Continuous ((fun t : UnitTime => p (t,0)) * (fun t => p (t,1)))
    exact (hp 0).mul (hp 1)

private theorem pathCoordinate_feature (p : UnitPath 2) (j : Fin 5) (t : ℝ) :
    unitPathCoordinate (spuriousMomentFeature p) j t =
      spuriousFeatureValue (unitPathCoordinate p 0 t) (unitPathCoordinate p 1 t) j := by
  by_cases ht : t ∈ UnitTime
  · simp only [unitPathCoordinate, dite_eq_left ht, spuriousMomentFeature_apply]
  · simp only [unitPathCoordinate, dite_eq_right ht]
    fin_cases j <;> norm_num [spuriousFeatureValue]

/-- The finite-dimensional raw moment output centered into a cross moment and two variances. -/
def spuriousCenterMoments (m : EuclideanSpace ℝ (Fin 5)) : ℝ × ℝ × ℝ :=
  (m.ofLp 4 - m.ofLp 0 * m.ofLp 1, m.ofLp 2 - (m.ofLp 0)^2, m.ofLp 3 - (m.ofLp 1)^2)

/-- Centering raw first and second moments is a continuous polynomial readout. -/
theorem continuous_spuriousCenterMoments : Continuous spuriousCenterMoments := by
  unfold spuriousCenterMoments
  have h (i : Fin 5) : Continuous (fun m : EuclideanSpace ℝ (Fin 5) => m.ofLp i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  exact ((h 4).sub ((h 0).mul (h 1))).prodMk
    (((h 2).sub ((h 0).pow 2)).prodMk ((h 3).sub ((h 1).pow 2)))

/-- The regressors and their squares/products at all right-endpoint sample times. -/
def spuriousGridMoments (n : ℕ) (p : UnitPath 2) : EuclideanSpace ℝ (Fin 5) :=
  weightedLevelGridReadout (fun _ => 1) n 0 n n (spuriousMomentFeature p)

/-- The corresponding raw moments on a continuous limit trajectory. -/
def spuriousPathMoments (p : UnitPath 2) : EuclideanSpace ℝ (Fin 5) :=
  unitPathIntegral (fun _ => 1) 0 1 (spuriousMomentFeature p)

set_option maxHeartbeats 650000 in
/-- Weak convergence of a vector path implies joint weak convergence of all five
right-endpoint empirical first and second moments. -/
theorem spurious_grid_moments_weak {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S : Matrix (Fin 2) (Fin 2) ℝ}
    {ν : Measure (UnitPath 2)} (hB : IsVectorBrownianPathLaw S ν)
    {U : ℕ → Ω → UnitPath 2} (hU : WeakConvergesOuter (fun _ => P) U ν) :
    WeakConvergesOuter (fun _ => P) (fun n w => spuriousGridMoments n (U n w))
      (ν.map spuriousPathMoments) := by
  let _ : IsProbabilityMeasure ν := hB.probability
  let ν₅ := ν.map spuriousMomentFeature
  let _ : IsProbabilityMeasure ν₅ :=
    (Measure.isProbabilityMeasure_map_iff continuous_spuriousMomentFeature.measurable.aemeasurable).2 inferInstance
  have hFin : WeakConvergesOuter (fun _ => P) (fun n w => spuriousMomentFeature (U n w)) ν₅ :=
    hU.map spuriousMomentFeature continuous_spuriousMomentFeature continuous_spuriousMomentFeature.measurable.aemeasurable
  have hTight : IsTightMeasureSet ({ν₅} : Set (Measure (UnitPath 5))) := by
    simpa only [Set.image_singleton] using hB.tight.map continuous_spuriousMomentFeature
  let C : Set (UnitPath 5) := {p | ∀ j, Continuous (fun t : UnitTime => p (t,j))}
  have hC : IsClosed C := isClosed_continuousUnitPaths 5
  have hνC : ν₅ Cᶜ = 0 := by
    rw [Measure.map_apply continuous_spuriousMomentFeature.measurable hC.measurableSet.compl]
    apply ae_iff.mp
    filter_upwards [hB.continuous_paths] with p hp
    exact spuriousMomentFeature_continuous_time hp
  let w : ℝ → ℝ := fun _ => 1
  have hW : ∀ t ∈ UnitTime, ‖w t‖ ≤ ((1 : ℝ≥0) : ℝ) := by simp [w]
  let G (n : ℕ) := weightedLevelGridReadout (m := 5) w n 0 n n
  obtain ⟨M,hM⟩ := weightedLevelGridReadout_lipschitz (m := 5) hW
  obtain ⟨g,L,hL,hg⟩ := exists_weighted_grid_limit_extension (m := 5) (a := 0) (b := 1) (show Continuous w from continuous_const) hW
    (fun _ => 0) id id (by simp) (by norm_num [UnitTime]) (by norm_num [UnitTime])
    (by norm_num) (γ := 1) one_ne_zero (by simp)
    (by simpa using tendsto_whole_grid_ratio) tendsto_whole_grid_ratio
  have hl := outer_weakConverges_lipschitz_readouts hFin hTight hC hνC g G hL
    (fun n => hM n 0 n n le_rfl) (fun p hp => (hg p hp).2)
  have hLaw : ν₅.map g = ν.map spuriousPathMoments := by
    rw [Measure.map_map hL.continuous.measurable continuous_spuriousMomentFeature.measurable]
    apply Measure.map_congr
    filter_upwards [hB.continuous_paths] with p hp
    simpa only [Function.comp_apply,spuriousPathMoments,w,inv_one,one_smul] using
      (hg (spuriousMomentFeature p) (spuriousMomentFeature_continuous_time hp)).1
  rwa [hLaw] at hl


/-- A continuous bounded path coordinate is continuous on the integration interval. -/
theorem interval_unitPathCoordinate_continuousOn {m : ℕ} {p : UnitPath m}
    (hp : ∀ j, Continuous (fun t : UnitTime => p (t,j))) (j : Fin m) :
    ContinuousOn (unitPathCoordinate p j) (Icc (0:ℝ) 1) := by
  apply continuousOn_iff_continuous_domRestrict.2
  have h : (Icc (0:ℝ) 1).domRestrict (unitPathCoordinate p j) = fun t : UnitTime => p (t,j) := by
    funext t
    exact dite_eq_left t.property
  rw [h]
  exact hp j

/-- Centering the Brownian paths is equivalent to subtracting the product of the raw means. -/
theorem unitPathCrossMoment_demeaned {m : ℕ} {p : UnitPath m}
    (hp : ∀ j, Continuous (fun t : UnitTime => p (t,j))) (i j : Fin m) :
    unitPathCrossMoment (demeanedBrownianPath p) (demeanedBrownianPath p) i j =
      (∫ t in (0:ℝ)..1, unitPathCoordinate p i t * unitPathCoordinate p j t) -
        (∫ t in (0:ℝ)..1, unitPathCoordinate p i t) * (∫ t in (0:ℝ)..1, unitPathCoordinate p j t) := by
  let f := unitPathCoordinate p i
  let g := unitPathCoordinate p j
  let a := ∫ t in (0:ℝ)..1, f t
  let b := ∫ t in (0:ℝ)..1, g t
  have hf : ContinuousOn f (Icc (0:ℝ) 1) := interval_unitPathCoordinate_continuousOn hp i
  have hg : ContinuousOn g (Icc (0:ℝ) 1) := interval_unitPathCoordinate_continuousOn hp j
  have hfi := hf.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hgi := hg.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hfg : IntervalIntegrable (fun t => f t*g t) volume 0 1 :=
    (hf.mul hg).intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hsub : IntervalIntegrable (fun t => f t*g t - f t*b) volume 0 1 := hfg.sub (hfi.mul_const b)
  have hsub2 : IntervalIntegrable (fun t => f t*g t - f t*b - a*g t) volume 0 1 := hsub.sub (hgi.const_mul a)
  change _ = (∫ t in (0:ℝ)..1, f t*g t) - a*b
  calc
    _ = ∫ t in (0:ℝ)..1, (f t-a)*(g t-b) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      simp only [unitPathCoordinate, dite_eq_left ht, demeanedBrownianPath, removeAffinePath,
        Pi.zero_apply, mul_zero, sub_zero, f, g, a, b, unitPathIntegral, WithLp.ofLp_toLp, one_mul]
    _ = ∫ t in (0:ℝ)..1, (f t*g t - f t*b - a*g t) + a*b := by
      apply intervalIntegral.integral_congr
      intro t _
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add hsub2
        (intervalIntegrable_const),
        intervalIntegral.integral_sub hsub (hgi.const_mul a),
        intervalIntegral.integral_sub hfg (hfi.mul_const b),
        intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const]
      change (∫ t in (0:ℝ)..1, f t*g t) - a*b - a*b + (1-(0:ℝ)) * (a*b) = _
      ring

/-- The centered path moment readout agrees with the book's three Brownian moments. -/
theorem spuriousPathMoments_centered {p : UnitPath 2}
    (hp : ∀ j, Continuous (fun t : UnitTime => p (t,j))) :
    spuriousCenterMoments (spuriousPathMoments p) =
      let w := demeanedBrownianPath p
      (unitPathCrossMoment w w 0 1, unitPathCrossMoment w w 0 0, unitPathCrossMoment w w 1 1) := by
  simp only [spuriousCenterMoments, unitPathCrossMoment_demeaned hp, spuriousPathMoments, unitPathIntegral,
    WithLp.ofLp_toLp, one_mul, pathCoordinate_feature]
  simp only [feature_zero,feature_one,feature_two,feature_three,feature_four,pow_two]

/-- The correlation, slope and scaled t-ratio as a readout of three centered moments. -/
def spuriousStatisticFromMoments (z : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let ρ := z.1 / (Real.sqrt z.2.2 * Real.sqrt z.2.1)
  (ρ, z.1 / z.2.2, ρ / Real.sqrt (1-ρ^2))

theorem measurable_spuriousStatisticFromMoments : Measurable spuriousStatisticFromMoments := by
  unfold spuriousStatisticFromMoments
  fun_prop

theorem continuousAt_spuriousStatisticFromMoments {z : ℝ × ℝ × ℝ}
    (hV : 0 < z.2.1) (hX : 0 < z.2.2) (hD : z.1^2 < z.2.1*z.2.2) :
    ContinuousAt spuriousStatisticFromMoments z := by
  let r (v : ℝ × ℝ × ℝ) := v.1 / (Real.sqrt v.2.2 * Real.sqrt v.2.1)
  have hden : 0 < Real.sqrt z.2.2 * Real.sqrt z.2.1 := by positivity
  have hr : ContinuousAt r z := continuousAt_fst.div (Real.continuous_sqrt.continuousAt.comp
    continuous_snd.snd.continuousAt |>.mul
      (Real.continuous_sqrt.continuousAt.comp continuous_snd.fst.continuousAt)) hden.ne'
  have hρ : (r z)^2 < 1 := by
    dsimp [r]
    rw [div_pow, mul_pow, Real.sq_sqrt hX.le, Real.sq_sqrt hV.le]
    exact (div_lt_one (mul_pos hX hV)).2 (by rwa [mul_comm])
  have ht : 0 < Real.sqrt (1-(r z)^2) := Real.sqrt_pos.mpr (sub_pos.mpr hρ)
  exact hr.prodMk ( (continuousAt_fst.div continuous_snd.snd.continuousAt hX.ne').prodMk
    (hr.div (Real.continuous_sqrt.continuousAt.comp (continuousAt_const.sub (hr.pow 2))) ht.ne') )

theorem spuriousBrownianStatistics_eq_readout {p : UnitPath 2}
    (hp : ∀ j, Continuous (fun t : UnitTime => p (t,j))) :
    spuriousBrownianStatistics p =
      spuriousStatisticFromMoments (spuriousCenterMoments (spuriousPathMoments p)) := by
  rw [spuriousPathMoments_centered hp]
  simp only [spuriousBrownianStatistics, spuriousStatisticFromMoments, mul_comm]


private theorem centered_finite_product {n : ℕ} (hn : 0 < n) (r : ℝ)
    (u v : Fin n → ℝ) :
    (n:ℝ)⁻¹ * (∑ i, (r*u i)*(r*v i)) -
      ((n:ℝ)⁻¹ * ∑ i, r*u i) * ((n:ℝ)⁻¹ * ∑ i, r*v i) =
      ((n:ℝ)⁻¹*r^2) * ∑ i, (u i-(n:ℝ)⁻¹*∑ j, u j) *
        (v i-(n:ℝ)⁻¹*∑ j, v j) := by
  let a := (n:ℝ)⁻¹ * ∑ i, u i
  let b := (n:ℝ)⁻¹ * ∑ i, v i
  have hsum : (∑ i, (u i-a)*(v i-b)) = (∑ i, u i*v i) - (∑ i, u i)*b -
      a*(∑ i, v i) + (n:ℝ)*(a*b) := calc
    _ = ∑ i, (u i*v i-u i*b-a*v i+a*b) := Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
        ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  have hmult (i : Fin n) : (r*u i)*(r*v i) = r^2*(u i*v i) := by ring
  simp_rw [hmult, ← Finset.mul_sum]
  change _ = _ * ∑ i, (u i-a)*(v i-b)
  rw [hsum]
  dsimp only [a,b]
  field_simp [Nat.cast_ne_zero.mpr hn.ne']; ring

private theorem spuriousGridMoments_sample_apply (Y : ℤ → EuclideanSpace ℝ (Fin 2))
    (n : ℕ) (j : Fin 5) :
    (spuriousGridMoments n (normalizedLevelPath (Ω := Unit) (fun t _ => Y t) n ())).ofLp j =
      (n:ℝ)⁻¹ * ∑ i : Fin n, spuriousFeatureValue
        ((Real.sqrt n)⁻¹ * (Y ((i.val:ℤ)+1)).ofLp 0)
        ((Real.sqrt n)⁻¹ * (Y ((i.val:ℤ)+1)).ofLp 1) j := by
  have hGrid (i : Fin n) (k : Fin 2) :
      (normalizedLevelPath (Ω := Unit) (fun t _ => Y t) n ()) (levelGridTime n (i.val+1),k) =
        (Real.sqrt n)⁻¹ * (Y ((i.val:ℤ)+1)).ofLp k := by
    have hi : i.val+1 ≤ n := i.isLt
    change (((Real.sqrt n)⁻¹ • Y (seriesGridIndex n (levelGridTime n (i.val+1)))) :
      EuclideanSpace ℝ (Fin 2)).ofLp k = _
    rw [seriesGridIndex_levelGridTime, min_eq_right hi, Nat.cast_add, Nat.cast_one]
    rfl
  simp only [spuriousGridMoments, weightedLevelGridReadout, WithLp.ofLp_toLp, zero_add, one_mul,
    spuriousMomentFeature_apply, hGrid]

private theorem spurious_fromMoments_common_scale (W V X c : ℝ) (hc : 0 < c) :
    spuriousStatisticFromMoments (c*W,c*V,c*X) = spuriousStatisticFromMoments (W,V,X) := by
  have hden : Real.sqrt (c*X)*Real.sqrt (c*V) = c*(Real.sqrt X*Real.sqrt V) := by
    rw [Real.sqrt_mul hc.le, Real.sqrt_mul hc.le]
    calc
      _ = (Real.sqrt c)^2*(Real.sqrt X*Real.sqrt V) := by ring
      _ = _ := by rw [Real.sq_sqrt hc.le]
  have hρ : c*W/(Real.sqrt (c*X)*Real.sqrt (c*V)) = W/(Real.sqrt X*Real.sqrt V) := by
    rw [hden, mul_div_mul_left _ _ hc.ne']
  have hβ : c*W/(c*X) = W/X := mul_div_mul_left _ _ hc.ne'
  simp only [spuriousStatisticFromMoments,hρ,hβ]

set_option maxHeartbeats 1000000 in
/-- The right-endpoint grid moment readout exactly recovers the three sample statistics. -/
theorem spuriousSampleStatistics_eq_readout {Ω : Type*} (Y : VectorSeries Ω 2)
    {n : ℕ} (hn : 0 < n) (w : Ω) :
    spuriousSampleStatistics n (fun t => Y t w) = spuriousStatisticFromMoments
      (spuriousCenterMoments (spuriousGridMoments n (normalizedLevelPath Y n w))) := by
  let r : ℝ := (Real.sqrt n)⁻¹
  let u (i : Fin n) := (Y ((i.val:ℤ)+1) w).ofLp 0
  let v (i : Fin n) := (Y ((i.val:ℤ)+1) w).ofLp 1
  let yc (i : Fin n) := (demeanedLevels (fun t : ℕ => Y t w) n (i.val+1)).ofLp 0
  let xc (i : Fin n) := (demeanedLevels (fun t : ℕ => Y t w) n (i.val+1)).ofLp 1
  have hY (i : Fin n) : yc i = u i - (n:ℝ)⁻¹ * ∑ j, u j := by
    simp only [yc, u, demeanedLevels, levelIntervalMean, PiLp.sub_apply, zero_add,
      PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, Nat.cast_add, Nat.cast_one, smul_eq_mul]
  have hX (i : Fin n) : xc i = v i - (n:ℝ)⁻¹ * ∑ j, v j := by
    simp only [xc, v, demeanedLevels, levelIntervalMean, PiLp.sub_apply, zero_add,
      PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, Nat.cast_add, Nat.cast_one, smul_eq_mul]
  have heval (j : Fin 5) : (spuriousGridMoments n (normalizedLevelPath Y n w)).ofLp j =
      (n:ℝ)⁻¹ * ∑ i : Fin n, spuriousFeatureValue (r*u i) (r*v i) j :=
    spuriousGridMoments_sample_apply (fun t => Y t w) n j
  let c : ℝ := (n:ℝ)⁻¹*r^2
  have hc : 0 < c := by dsimp [c,r]; positivity
  have hCenter : spuriousCenterMoments (spuriousGridMoments n (normalizedLevelPath Y n w)) =
      (c*(∑ i, xc i*yc i), c*(∑ i, (yc i)^2), c*(∑ i, (xc i)^2)) := by
    simp only [spuriousCenterMoments, heval]
    have hW := centered_finite_product hn r u v
    have hV := centered_finite_product hn r u u
    have hX' := centered_finite_product hn r v v
    simp only [feature_zero,feature_one,feature_two,feature_three,feature_four,pow_two]
    simp only [← hY, ← hX, ← pow_two] at hW hV hX'
    have hcomm : (∑ i, yc i*xc i) = ∑ i, xc i*yc i :=
      Finset.sum_congr rfl (fun i _ => mul_comm _ _)
    rw [hcomm] at hW
    exact Prod.ext hW (Prod.ext (by simpa only [c,pow_two] using hV) (by simpa only [c,pow_two] using hX'))
  rw [hCenter, spurious_fromMoments_common_scale _ _ _ _ hc]
  rfl



/-- Positive coordinate scales leave the correlation and t-ratio unchanged
and multiply the fitted slope by the outcome scale over the regressor scale. -/
theorem spuriousStatisticFromMoments_scale (W V X a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    let t := spuriousStatisticFromMoments (W,V,X)
    spuriousStatisticFromMoments (a*b*W,a^2*V,b^2*X) =
      (t.1,(a/b)*t.2.1,t.2.2) := by
  have hden : Real.sqrt (b^2*X)*Real.sqrt (a^2*V) = a*b*(Real.sqrt X*Real.sqrt V) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hb.le, Real.sqrt_sq ha.le]
    ring
  have hρ : a*b*W/(Real.sqrt (b^2*X)*Real.sqrt (a^2*V)) = W/(Real.sqrt X*Real.sqrt V) := by
    rw [hden, mul_div_mul_left _ _ (mul_ne_zero ha.ne' hb.ne')]
  have hβ : a*b*W/(b^2*X) = (a/b)*(W/X) := by
    calc
      _ = (a*W)/(b*X) := by
        rw [show a*b*W = b*(a*W) by ring, show b^2*X = b*(b*X) by ring,
          mul_div_mul_left _ _ hb.ne']
      _ = _ := by simp only [div_mul_div_comm]
  simp only [spuriousStatisticFromMoments,hρ,hβ]

/-- With an intercept and one regressor, replacing RSS/n by RSS/(n-2)
multiplies the scaled t-ratio by the usual degrees-of-freedom factor. -/
theorem spurious_scaled_t_degrees_of_freedom (n : ℕ) (hn : 2 < n)
    (β rss xx : ℝ) (hRSS : 0 < rss) (hXX : 0 < xx) :
    (Real.sqrt n)⁻¹ * (β / Real.sqrt ((rss / ((n : ℝ) - 2)) / xx)) =
      Real.sqrt (((n : ℝ) - 2) / n) *
        ((Real.sqrt n)⁻¹ * (β / Real.sqrt ((rss / n) / xx))) := by
  have hN : (2 : ℝ) < n := by exact_mod_cast hn
  have hPos : 0 < (n : ℝ) - 2 := sub_pos.mpr hN
  have hN₀ : 0 < (n : ℝ) := by linarith
  have hRatio : rss / (n : ℝ) / xx =
      (((n : ℝ) - 2) / n) * (rss / ((n : ℝ) - 2) / xx) := by
    field_simp [hN₀.ne', hPos.ne', hXX.ne']
  have hf : 0 < Real.sqrt (((n : ℝ) - 2) / n) := Real.sqrt_pos.mpr (div_pos hPos hN₀)
  have hr : 0 < Real.sqrt ((rss / ((n : ℝ) - 2)) / xx) :=
    Real.sqrt_pos.mpr (div_pos (div_pos hRSS hPos) hXX)
  rw [hRatio, Real.sqrt_mul (div_nonneg hPos.le hN₀.le)]
  field_simp [hf.ne', hr.ne']

end Hansen_METRICS.Ch16
