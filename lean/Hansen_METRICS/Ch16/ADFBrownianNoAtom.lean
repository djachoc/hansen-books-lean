import Hansen_METRICS.Ch16.BrownianEndpoint
import Hansen_METRICS.Ch16.DickeyFullerAffineLimitAlgebra
import Hansen_METRICS.Ch16.DickeyFullerLimitSupport

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! ECON Theorem 16.14: Dickey-Fuller Brownian ratios have no atoms.

Conditioning on the Brownian value at time 1/4 makes the level-set equation of
each Dickey-Fuller Brownian t-ratio a nonzero quartic in an independent
Gaussian. The file also shows that the law of each ratio is the same for every
standard scalar Brownian path law. -/

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

namespace Hansen_METRICS.Ch16

/-- ECON Theorem 16.14. The interior time on which the no-atom argument conditions. -/
def adfConditionTime : UnitTime := ⟨1/4, by norm_num [UnitTime]⟩

/-- ECON Theorem 16.14. Regression weight of a Brownian value on its value at time 1/4. -/
def adfConditionWeight (t : ℝ) : ℝ := 4 * min t (1/4)

theorem continuous_adfConditionWeight : Continuous adfConditionWeight :=
  continuous_const.mul (continuous_id.min continuous_const)

private theorem measurable_adfEval (t : UnitTime) :
    Measurable (brownianEval (m := 1) t 0) :=
  (lp.evalCLM ℝ (fun _ : UnitTime × Fin 1 => ℝ) ∞ (t,0)).continuous.measurable

private theorem adf_eval_memLp {ν : Measure (UnitPath 1)}
    (hB : IsVectorBrownianPathLaw 1 ν) (t : UnitTime) :
    MemLp (brownianEval (m := 1) t 0) 2 ν :=
  (((vectorBrownian_isGaussianProcess hB).hasGaussianLaw_eval t).map
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))).memLp_two

/-- ECON Theorem 16.14. A Brownian value minus its regression on the value at time 1/4. -/
def adfRemoveEval (t : UnitTime) (p : UnitPath 1) : ℝ :=
  brownianEval t 0 p - adfConditionWeight t * brownianEval adfConditionTime 0 p

private theorem measurable_adfRemoveEval (t : UnitTime) : Measurable (adfRemoveEval t) :=
  (measurable_adfEval t).sub ((measurable_adfEval _).const_mul _)

private theorem adf_condition_gaussian {ν : Measure (UnitPath 1)}
    (hB : IsVectorBrownianPathLaw 1 ν) :
    IsGaussianProcess (Sum.elim (fun _ : Unit => brownianEval (m := 1) adfConditionTime 0)
      adfRemoveEval) ν := by
  classical
  apply (vectorBrownian_isGaussianProcess hB).of_isGaussianProcess
  intro t
  cases t with
  | inl k =>
    let I : Finset UnitTime := {adfConditionTime}
    let T : (I → EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp
        (ContinuousLinearMap.proj ⟨adfConditionTime, by simp [I]⟩)
    exact ⟨I,T,fun _ => rfl⟩
  | inr t =>
    let I : Finset UnitTime := {t,adfConditionTime}
    let T : (I → EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp
        (ContinuousLinearMap.proj ⟨t, by simp [I]⟩) -
      adfConditionWeight t •
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp
          (ContinuousLinearMap.proj ⟨adfConditionTime, by simp [I]⟩))
    exact ⟨I,T,fun _ => rfl⟩

/-- ECON Theorem 16.14. The continuous path with its regression on the value at
time 1/4 removed. Outside the continuous-path set it is set equal to zero. -/
def adfConditionRemainder (p : UnitPath 1) : C(UnitTime, ℝ) := by
  classical
  exact if h : ∀ j : Fin 1, Continuous (fun t : UnitTime => p (t,j)) then
    ⟨fun t => adfRemoveEval t p, (h 0).sub
      ((continuous_adfConditionWeight.comp continuous_subtype_val).mul continuous_const)⟩
  else 0

theorem adfConditionRemainder_apply {p : UnitPath 1}
    (hp : ∀ j : Fin 1, Continuous (fun t : UnitTime => p (t,j))) (t : UnitTime) :
    adfConditionRemainder p t = adfRemoveEval t p := by
  simp only [adfConditionRemainder, dite_eq_left hp]
  rfl

theorem measurable_adfConditionRemainder : Measurable adfConditionRemainder := by
  classical
  apply ContinuousMap.measurable_iff_eval.2
  intro t
  have he : (fun p : UnitPath 1 => adfConditionRemainder p t) =
      {p : UnitPath 1 | ∀ j, Continuous (fun r : UnitTime => p (r,j))}.piecewise
        (adfRemoveEval t) 0 := by
    funext p
    by_cases hp : ∀ j : Fin 1, Continuous (fun r : UnitTime => p (r,j))
    · simp [Set.piecewise, hp, adfConditionRemainder_apply hp]
    · have h1 : adfConditionRemainder p = 0 := by simp only [adfConditionRemainder, dite_eq_right hp]
      simp only [Set.piecewise, Set.mem_ofPred_eq]
      rw [ite_eq_right hp, h1]
      rfl
  rw [he]
  exact (measurable_adfRemoveEval t).piecewise (isClosed_continuousUnitPaths 1).measurableSet
    measurable_const

private theorem adf_eval_comap {Ω : Type*} (X : Ω → C(UnitTime, ℝ)) :
    MeasurableSpace.comap X inferInstance =
      MeasurableSpace.comap (fun w (s : UnitTime) => X w s) inferInstance := by
  simp_rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.comap_iSup,
    MeasurableSpace.comap_comp, Function.comp_def]
  simp_rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp,
    Function.comp_def]

set_option maxHeartbeats 1000000 in
/-- ECON Theorem 16.14. The Brownian value at time 1/4 is independent of the
continuous path after removing its regression on that value. -/
theorem adfCondition_indep {ν : Measure (UnitPath 1)} (hB : IsVectorBrownianPathLaw 1 ν) :
    IndepFun (brownianEval (m := 1) adfConditionTime 0) adfConditionRemainder ν := by
  let _ : IsProbabilityMeasure ν := hB.probability
  have hG := adf_condition_gaussian hB
  have hcov (_ : Unit) (t : UnitTime) :
      cov[brownianEval (m := 1) adfConditionTime 0, adfRemoveEval t; ν] = 0 := by
    have hL := adf_eval_memLp hB adfConditionTime
    have hR := adf_eval_memLp hB t
    unfold adfRemoveEval
    rw [covariance_fun_sub_right hL hR (hL.const_mul _), covariance_const_mul_right,
      vectorBrownian_covariance_eval hB, vectorBrownian_covariance_eval hB]
    simp only [adfConditionTime, adfConditionWeight, Matrix.one_apply_eq, mul_one, min_self]
    rw [min_comm]
    ring
  have hI := hG.indepFun_of_covariance_eq_zero
    (fun _ => (measurable_adfEval _).aemeasurable)
    (fun t => (measurable_adfRemoveEval t).aemeasurable) hcov
  have hJ : IndepFun (brownianEval (m := 1) adfConditionTime 0)
      (fun p t => adfRemoveEval t p) ν :=
    hI.comp (measurable_pi_apply ()) measurable_id
  have hÆ : (fun p (t : UnitTime) => adfRemoveEval t p) =ᵐ[ν]
      (fun p (t : UnitTime) => adfConditionRemainder p t) := by
    filter_upwards [hB.continuous_paths] with p hp
    funext t
    rw [adfConditionRemainder_apply hp]
  have hK := hJ.congr (Filter.EventuallyEq.rfl) hÆ
  change Indep (MeasurableSpace.comap (brownianEval (m := 1) adfConditionTime 0) inferInstance)
    (MeasurableSpace.comap adfConditionRemainder inferInstance) ν
  rw [adf_eval_comap]
  exact hK

/-- ECON Theorem 16.14. The Brownian value at time 1/4 has a non-atomic law. -/
theorem adfCondition_nullSingletonClass {ν : Measure (UnitPath 1)}
    (hB : IsVectorBrownianPathLaw 1 ν) :
    NullSingletonClass (ν.map (brownianEval (m := 1) adfConditionTime 0)) := by
  have hG := ((vectorBrownian_isGaussianProcess hB).hasGaussianLaw_eval adfConditionTime).map
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))
  have hV : Var[brownianEval (m := 1) adfConditionTime 0;ν] = 1/4 := by
    rw [← covariance_self (measurable_adfEval _).aemeasurable]
    simpa [adfConditionTime, Matrix.one_apply] using
      vectorBrownian_covariance_eval hB adfConditionTime adfConditionTime 0 0
  change HasGaussianLaw (brownianEval (m := 1) adfConditionTime 0) ν at hG
  rw [hG.map_eq_gaussianReal, hV]
  exact nullSingletonClass_gaussianReal (by norm_num)

/-- ECON Theorem 16.14. A jointly measurable readout with countably many zeros in an
independent non-atomic coordinate is almost surely nonzero. -/
theorem indep_countable_zeros_ne_zero_ae {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {Y : Ω → E}
    (hX : Measurable X) (hY : Measurable Y) (hI : IndepFun X Y P)
    [NullSingletonClass (P.map X)] {F : E × ℝ → ℝ} (hF : Measurable F)
    (hZ : ∀ y, {x | F (y,x) = 0}.Countable) :
    ∀ᵐ w ∂P, F (Y w, X w) ≠ 0 := by
  have hm : MeasurableSet {p : E × ℝ | F p ≠ 0} :=
    (measurableSet_eq_fun hF measurable_const).compl
  let _ : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  let _ : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).2 inferInstance
  have hPair : ∀ᵐ p ∂(P.map Y).prod (P.map X), F p ≠ 0 := by
    refine (Measure.ae_prod_iff_ae_ae hm).2 (Eventually.of_forall fun y => ?_)
    filter_upwards [(hZ y).ae_notMem (P.map X)] with x hx
    exact hx
  rw [← hI.symm.map_prod_eq_prod_map_map hY.aemeasurable hX.aemeasurable] at hPair
  exact (ae_map_iff (hY.prodMk hX).aemeasurable hm).1 hPair

private theorem quartic_zeros_finite {a4 a3 a2 a1 a0 : ℝ} (h4 : a4 ≠ 0) :
    {z : ℝ | a4*z^4 + a3*z^3 + a2*z^2 + a1*z + a0 = 0}.Finite := by
  let P : Polynomial ℝ := Polynomial.C a4 * Polynomial.X^4 + Polynomial.C a3 * Polynomial.X^3 +
    Polynomial.C a2 * Polynomial.X^2 + Polynomial.C a1 * Polynomial.X + Polynomial.C a0
  have hP : P ≠ 0 := by
    intro h
    have h' := congrArg (fun Q : Polynomial ℝ => Q.coeff 4) h
    simp [P] at h'
    exact h4 h'
  refine (Polynomial.finite_setOfPred_isRoot hP).subset fun z hz => ?_
  change Polynomial.IsRoot P z
  simp only [Polynomial.IsRoot.def, P, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  exact hz

/-- ECON Theorem 16.14. The square of a genuine quadratic minus a multiple of a
quadratic has finitely many real zeros. -/
theorem adf_quadratic_square_zeros_finite {n2 : ℝ} (hn : n2 ≠ 0) (n1 n0 s2 s1 s0 k : ℝ) :
    {z : ℝ | (n2*z^2 + n1*z + n0)^2 - k*(s2*z^2 + s1*z + s0) = 0}.Finite := by
  refine (quartic_zeros_finite (a3 := 2*n2*n1) (a2 := n1^2 + 2*n2*n0 - k*s2)
    (a1 := 2*n1*n0 - k*s1) (a0 := n0^2 - k*s0) (pow_ne_zero 2 hn)).subset fun z hz => ?_
  simp only [Set.mem_ofPred_eq] at hz ⊢
  linear_combination hz

/-- ECON Theorem 16.14. Extension of a continuous unit-time path to the real line. -/
def adfExtend (r : C(UnitTime, ℝ)) (t : ℝ) : ℝ :=
  Set.IccExtend (zero_le_one : (0:ℝ) ≤ 1) r t

theorem continuous_adfExtend_uncurry :
    Continuous (fun x : C(UnitTime, ℝ) × ℝ => adfExtend x.1 x.2) := by
  unfold adfExtend
  exact Continuous.IccExtend (f := fun x : C(UnitTime, ℝ) × ℝ => (x.1 : UnitTime → ℝ))
    (continuous_eval.comp (continuous_fst.fst.prodMk continuous_snd)) continuous_snd

theorem continuous_adfExtend (r : C(UnitTime, ℝ)) : Continuous (adfExtend r) :=
  continuous_adfExtend_uncurry.comp (continuous_const.prodMk continuous_id)

private theorem measurable_adfIntegral {g : C(UnitTime, ℝ) × ℝ → ℝ} (hg : Continuous g) :
    Measurable (fun r : C(UnitTime, ℝ) => ∫ t in (0:ℝ)..1, g (r,t)) := by
  simp_rw [intervalIntegral.integral_of_le (zero_le_one : (0:ℝ) ≤ 1)]
  exact (hg.measurable.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioc (0:ℝ) 1))).measurable

/-- ECON Theorem 16.14. Terminal value of the conditioned remainder. -/
def adfRemEnd (r : C(UnitTime, ℝ)) : ℝ := r brownianEnd
/-- ECON Theorem 16.14. Mean of the conditioned remainder. -/
def adfRemMean (r : C(UnitTime, ℝ)) : ℝ := ∫ t in (0:ℝ)..1, adfExtend r t
/-- ECON Theorem 16.14. Time-weighted mean of the conditioned remainder. -/
def adfRemTrend (r : C(UnitTime, ℝ)) : ℝ := ∫ t in (0:ℝ)..1, t * adfExtend r t
/-- ECON Theorem 16.14. Quadratic integral of the conditioned remainder. -/
def adfRemSquare (r : C(UnitTime, ℝ)) : ℝ := ∫ t in (0:ℝ)..1, (adfExtend r t)^2
/-- ECON Theorem 16.14. Cross integral of the remainder with the conditioning weight. -/
def adfRemCross (r : C(UnitTime, ℝ)) : ℝ :=
  ∫ t in (0:ℝ)..1, adfConditionWeight t * adfExtend r t
/-- ECON Theorem 16.14. Quadratic integral of the conditioning weight. -/
def adfWeightSquare : ℝ := ∫ t in (0:ℝ)..1, (adfConditionWeight t)^2

theorem measurable_adfRemEnd : Measurable adfRemEnd :=
  (continuous_eval_const brownianEnd).measurable

theorem measurable_adfRemMean : Measurable adfRemMean :=
  measurable_adfIntegral (g := fun x => adfExtend x.1 x.2) continuous_adfExtend_uncurry

theorem measurable_adfRemTrend : Measurable adfRemTrend :=
  measurable_adfIntegral (g := fun x => x.2 * adfExtend x.1 x.2)
    (continuous_snd.mul continuous_adfExtend_uncurry)

theorem measurable_adfRemSquare : Measurable adfRemSquare :=
  measurable_adfIntegral (g := fun x => (adfExtend x.1 x.2)^2)
    (continuous_adfExtend_uncurry.pow 2)

theorem measurable_adfRemCross : Measurable adfRemCross :=
  measurable_adfIntegral (g := fun x => adfConditionWeight x.2 * adfExtend x.1 x.2)
    ((continuous_adfConditionWeight.comp continuous_snd).mul continuous_adfExtend_uncurry)

theorem adfConditionWeight_integral : ∫ t in (0:ℝ)..1, adfConditionWeight t = 7/8 := by
  have hc := continuous_adfConditionWeight
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1/4)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have h1 : ∫ t in (0:ℝ)..(1/4), adfConditionWeight t = ∫ t in (0:ℝ)..(1/4), 4 * t := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (by norm_num)] at ht
    simp only [adfConditionWeight, min_eq_left ht.2]
  have h2 : ∫ t in (1/4:ℝ)..1, adfConditionWeight t = ∫ t in (1/4:ℝ)..1, (1:ℝ) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (by norm_num)] at ht
    simp only [adfConditionWeight, min_eq_right ht.1]
    norm_num
  rw [h1, h2, intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const]
  norm_num

theorem adfConditionWeight_trend_integral :
    ∫ t in (0:ℝ)..1, t * adfConditionWeight t = 47/96 := by
  have hc : Continuous (fun t : ℝ => t * adfConditionWeight t) :=
    continuous_id.mul continuous_adfConditionWeight
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1/4)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have h1 : ∫ t in (0:ℝ)..(1/4), t * adfConditionWeight t = ∫ t in (0:ℝ)..(1/4), 4 * t^2 := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (by norm_num)] at ht
    simp only [adfConditionWeight, min_eq_left ht.2]
    ring
  have h2 : ∫ t in (1/4:ℝ)..1, t * adfConditionWeight t = ∫ t in (1/4:ℝ)..1, t := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (by norm_num)] at ht
    simp only [adfConditionWeight, min_eq_right ht.1]
    ring
  rw [h1, h2, intervalIntegral.integral_const_mul, integral_pow, integral_id]
  norm_num

/-- ECON Theorem 16.14. On a continuous path, the level is the conditioned
remainder plus the regression on the value at time 1/4. -/
theorem adf_coordinate_decomposition {p : UnitPath 1}
    (hp : ∀ j : Fin 1, Continuous (fun t : UnitTime => p (t,j))) :
    EqOn (unitPathCoordinate p 0) (fun t => adfExtend (adfConditionRemainder p) t +
      adfConditionWeight t * brownianEval (m := 1) adfConditionTime 0 p) (uIcc 0 1) := by
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  simp only [unitPathCoordinate, adfExtend, dite_eq_left ht, Set.IccExtend_of_mem _ _ ht,
    adfConditionRemainder_apply hp, adfRemoveEval, brownianEval]
  ring

private theorem adf_integral_split {w a : ℝ → ℝ} (hw : Continuous w) (ha : Continuous a)
    (z : ℝ) :
    ∫ t in (0:ℝ)..1, w t * (a t + adfConditionWeight t * z) =
      (∫ t in (0:ℝ)..1, w t * a t) + (∫ t in (0:ℝ)..1, w t * adfConditionWeight t) * z := by
  have h1 : Continuous (fun t => w t * a t) := hw.mul ha
  have h2 : Continuous (fun t => w t * adfConditionWeight t * z) :=
    (hw.mul continuous_adfConditionWeight).mul continuous_const
  rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_add
    (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _)]
  congr 1
  funext t
  ring

private theorem adf_square_split {a : ℝ → ℝ} (ha : Continuous a) (z : ℝ) :
    ∫ t in (0:ℝ)..1, (a t + adfConditionWeight t * z)^2 =
      (∫ t in (0:ℝ)..1, (a t)^2) + 2 * (∫ t in (0:ℝ)..1, adfConditionWeight t * a t) * z +
        (∫ t in (0:ℝ)..1, (adfConditionWeight t)^2) * z^2 := by
  have hw := continuous_adfConditionWeight
  have h1 : Continuous (fun t => (a t)^2) := ha.pow 2
  have h2 : Continuous (fun t => 2 * (adfConditionWeight t * a t) * z) :=
    (continuous_const.mul (hw.mul ha)).mul continuous_const
  have h3 : Continuous (fun t => (adfConditionWeight t)^2 * z^2) :=
    (hw.pow 2).mul continuous_const
  have hsplit : ∫ t in (0:ℝ)..1, (a t + adfConditionWeight t * z)^2 =
      ∫ t in (0:ℝ)..1, ((a t)^2 + 2 * (adfConditionWeight t * a t) * z) +
        (adfConditionWeight t)^2 * z^2 := by
    congr 1
    funext t
    ring
  rw [hsplit, intervalIntegral.integral_add (f := fun t => (a t)^2 + 2 * (adfConditionWeight t * a t) * z)
    (g := fun t => (adfConditionWeight t)^2 * z^2) ((h1.add h2).intervalIntegrable _ _)
    (h3.intervalIntegrable _ _), intervalIntegral.integral_add (f := fun t => (a t)^2)
    (g := fun t => 2 * (adfConditionWeight t * a t) * z) (h1.intervalIntegrable _ _)
    (h2.intervalIntegrable _ _), intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]

/-- ECON Theorem 16.14. The path readouts of a continuous path in terms of the
conditioned remainder and the value at time 1/4. -/
theorem adf_path_readouts {p : UnitPath 1}
    (hp : ∀ j : Fin 1, Continuous (fun t : UnitTime => p (t,j))) :
    unitPathCoordinate p 0 1 = adfRemEnd (adfConditionRemainder p) +
        brownianEval (m := 1) adfConditionTime 0 p ∧
    (unitPathIntegral (fun _ => 1) 0 1 p).ofLp 0 = adfRemMean (adfConditionRemainder p) +
        7/8 * brownianEval (m := 1) adfConditionTime 0 p ∧
    (unitPathIntegral id 0 1 p).ofLp 0 = adfRemTrend (adfConditionRemainder p) +
        47/96 * brownianEval (m := 1) adfConditionTime 0 p ∧
    scalarPathSquareIntegral p = adfRemSquare (adfConditionRemainder p) +
        2 * adfRemCross (adfConditionRemainder p) * brownianEval (m := 1) adfConditionTime 0 p +
        adfWeightSquare * (brownianEval (m := 1) adfConditionTime 0 p)^2 := by
  set r := adfConditionRemainder p with hr
  set z := brownianEval (m := 1) adfConditionTime 0 p with hz
  have hD := adf_coordinate_decomposition hp
  have ha := continuous_adfExtend r
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : (1:ℝ) ∈ uIcc (0:ℝ) 1 := by simp
    rw [hD h1]
    dsimp only
    have hw : adfConditionWeight 1 = 1 := by norm_num [adfConditionWeight]
    have he : adfExtend r 1 = adfRemEnd r := by
      simp only [adfExtend, adfRemEnd, brownianEnd]
      exact Set.IccExtend_of_mem _ _ _
    rw [hw, he, one_mul]
  · change (∫ t in (0:ℝ)..1, (1:ℝ) * unitPathCoordinate p 0 t) = _
    rw [intervalIntegral.integral_congr (fun t ht => by rw [hD ht]),
      adf_integral_split continuous_const ha z]
    simp only [one_mul, adfRemMean, adfConditionWeight_integral]
  · change (∫ t in (0:ℝ)..1, id t * unitPathCoordinate p 0 t) = _
    rw [intervalIntegral.integral_congr (fun t ht => by rw [hD ht]),
      adf_integral_split continuous_id ha z]
    simp only [id, adfRemTrend, adfConditionWeight_trend_integral]
  · change (∫ t in (0:ℝ)..1, (unitPathCoordinate p 0 t)^2) = _
    rw [intervalIntegral.integral_congr (fun t ht => by rw [hD ht]), adf_square_split ha z]
    rfl



/-- ECON Theorem 16.14. The Brownian numerator written through the conditioned
remainder and the value at time 1/4. -/
def adfNumReadout (d : DFDeterministic) (x : C(UnitTime, ℝ) × ℝ) : ℝ :=
  dickeyFullerAffineScoreLimit d (adfRemMean x.1 + 7/8 * x.2) (adfRemTrend x.1 + 47/96 * x.2)
    (adfRemEnd x.1 + x.2)

/-- ECON Theorem 16.14. The Brownian residual energy written through the
conditioned remainder and the value at time 1/4. -/
def adfSchurReadout (d : DFDeterministic) (x : C(UnitTime, ℝ) × ℝ) : ℝ :=
  dickeyFullerAffineSchur d (adfRemSquare x.1 + 2 * adfRemCross x.1 * x.2 +
    adfWeightSquare * x.2^2) (adfRemMean x.1 + 7/8 * x.2) (adfRemTrend x.1 + 47/96 * x.2)

/-- ECON Theorem 16.14. The squared Brownian numerator minus c² times the
residual energy. -/
def adfNoAtomPoly (d : DFDeterministic) (c : ℝ) (x : C(UnitTime, ℝ) × ℝ) : ℝ :=
  (adfNumReadout d x)^2 - c^2 * adfSchurReadout d x

private theorem measurable_adfReadouts (d : DFDeterministic) :
    Measurable (adfNumReadout d) ∧ Measurable (adfSchurReadout d) := by
  have hE : Measurable fun x : C(UnitTime, ℝ) × ℝ => adfRemEnd x.1 :=
    measurable_adfRemEnd.comp measurable_fst
  have hM : Measurable fun x : C(UnitTime, ℝ) × ℝ => adfRemMean x.1 :=
    measurable_adfRemMean.comp measurable_fst
  have hT : Measurable fun x : C(UnitTime, ℝ) × ℝ => adfRemTrend x.1 :=
    measurable_adfRemTrend.comp measurable_fst
  have hS : Measurable fun x : C(UnitTime, ℝ) × ℝ => adfRemSquare x.1 :=
    measurable_adfRemSquare.comp measurable_fst
  have hC : Measurable fun x : C(UnitTime, ℝ) × ℝ => adfRemCross x.1 :=
    measurable_adfRemCross.comp measurable_fst
  have hz : Measurable fun x : C(UnitTime, ℝ) × ℝ => x.2 := measurable_snd
  unfold adfNumReadout adfSchurReadout
  constructor <;> cases d <;> simp only [dickeyFullerAffineScoreLimit, dickeyFullerAffineSchur] <;>
    fun_prop

theorem measurable_adfNumReadout (d : DFDeterministic) : Measurable (adfNumReadout d) :=
  (measurable_adfReadouts d).1

theorem measurable_adfSchurReadout (d : DFDeterministic) : Measurable (adfSchurReadout d) :=
  (measurable_adfReadouts d).2

theorem measurable_adfNoAtomPoly (d : DFDeterministic) (c : ℝ) :
    Measurable (adfNoAtomPoly d c) :=
  ((measurable_adfNumReadout d).pow_const 2).sub
    ((measurable_adfSchurReadout d).const_mul _)
private theorem adf_score_schur_zeros_finite (d : DFDeterministic) (c E0 m0 h0 q0 q1 Q : ℝ) :
    {z : ℝ | (dickeyFullerAffineScoreLimit d (m0 + 7/8*z) (h0 + 47/96*z) (E0 + z))^2 -
      c^2 * dickeyFullerAffineSchur d (q0 + q1*z + Q*z^2) (m0 + 7/8*z) (h0 + 47/96*z) = 0}.Finite := by
  cases d with
  | none =>
    refine (adf_quadratic_square_zeros_finite (n2 := 1/2) (by norm_num) E0 ((E0^2-1)/2)
      Q q1 q0 (c^2)).subset fun z hz => ?_
    simp only [Set.mem_ofPred_eq, dickeyFullerAffineScoreLimit, dickeyFullerAffineSchur] at hz ⊢
    linear_combination hz
  | intercept =>
    refine (adf_quadratic_square_zeros_finite (n2 := 1/2 - 7/8) (by norm_num)
      (E0 - 7/8*E0 - m0) ((E0^2-1)/2 - m0*E0) (Q - (7/8)^2) (q1 - 2*m0*(7/8)) (q0 - m0^2)
      (c^2)).subset fun z hz => ?_
    simp only [Set.mem_ofPred_eq, dickeyFullerAffineScoreLimit, dickeyFullerAffineSchur] at hz ⊢
    linear_combination hz
  | trend =>
    refine (adf_quadratic_square_zeros_finite
      (n2 := 1/2 - (4*(7/8) - 6*(47/96)) - (-6*(7/8) + 12*(47/96))*(1-7/8)) (by norm_num)
      (E0 - (4*m0 - 6*h0) - (4*(7/8) - 6*(47/96))*E0 - (-6*m0 + 12*h0)*(1-7/8) -
        (-6*(7/8) + 12*(47/96))*(E0-m0))
      (E0^2/2 - 1/2 - (4*m0 - 6*h0)*E0 - (-6*m0 + 12*h0)*(E0-m0))
      (Q - (4*(7/8) - 6*(47/96))*(7/8) - (-6*(7/8) + 12*(47/96))*(47/96))
      (q1 - (4*m0 - 6*h0)*(7/8) - (4*(7/8) - 6*(47/96))*m0 - (-6*m0 + 12*h0)*(47/96) -
        (-6*(7/8) + 12*(47/96))*h0)
      (q0 - (4*m0 - 6*h0)*m0 - (-6*m0 + 12*h0)*h0) (c^2)).subset fun z hz => ?_
    simp only [Set.mem_ofPred_eq, dickeyFullerAffineScoreLimit, dickeyFullerAffineSchur] at hz ⊢
    linear_combination hz

/-- ECON Theorem 16.14. The squared residual integral of each transformed
standard Brownian path is almost surely positive. -/
theorem adf_limitSquare_pos_ae {ν : Measure (UnitPath 1)} (hB : IsVectorBrownianPathLaw 1 ν)
    (d : DFDeterministic) : ∀ᵐ p ∂ν, 0 < scalarPathSquareIntegral (dfLimitPath d p) := by
  cases d with
  | none => exact scalarBrownian_squareIntegral_pos_ae hB
  | intercept =>
    filter_upwards [scalarBrownian_affineResidual_squareIntegral_pos_ae hB] with p hp
    have h : dfLimitPath .intercept p = removeAffinePath p
        (fun _ => (unitPathIntegral (fun _ => 1) 0 1 p).ofLp 0) (fun _ => 0) := by
      simp only [dfLimitPath, demeanedBrownianPath]
      congr 1 ; funext j ; fin_cases j ; rfl
    rw [h]
    exact hp _ _
  | trend =>
    filter_upwards [scalarBrownian_affineResidual_squareIntegral_pos_ae hB] with p hp
    have h : dfLimitPath .trend p = removeAffinePath p
        (fun _ => brownianTrendCoefficient p 0 0) (fun _ => brownianTrendCoefficient p 1 0) := by
      simp only [dfLimitPath, detrendedBrownianPath]
      congr 1 <;> funext j <;> fin_cases j <;> rfl
    rw [h]
    exact hp _ _

private theorem adf_numerator_eq (d : DFDeterministic) (p : UnitPath 1) :
    dfLimitNumerator d p = dickeyFullerAffineScoreLimit d
      ((unitPathIntegral (fun _ => 1) 0 1 p).ofLp 0) ((unitPathIntegral id 0 1 p).ofLp 0)
      (unitPathCoordinate p 0 1) := by
  cases d <;> simp [dfLimitNumerator, dickeyFullerAffineScoreLimit, brownianTrendCoefficient]

private theorem adf_schur_eq (d : DFDeterministic) {p : UnitPath 1}
    (hp : ∀ j : Fin 1, Continuous (fun t : UnitTime => p (t,j))) :
    scalarPathSquareIntegral (dfLimitPath d p) = dickeyFullerAffineSchur d
      (scalarPathSquareIntegral p) ((unitPathIntegral (fun _ => 1) 0 1 p).ofLp 0)
      ((unitPathIntegral id 0 1 p).ofLp 0) := by
  cases d with
  | none => rfl
  | intercept => exact (dickeyFuller_affineSchur_eq (Or.inl rfl) p (hp 0)).symm
  | trend => exact (dickeyFuller_affineSchur_eq (Or.inr rfl) p (hp 0)).symm

/-- ECON Theorem 16.14. On a continuous path the readouts recover the Brownian
numerator and residual energy. -/
theorem adf_readouts_eq (d : DFDeterministic) {p : UnitPath 1}
    (hp : ∀ j : Fin 1, Continuous (fun t : UnitTime => p (t,j))) :
    adfNumReadout d (adfConditionRemainder p, brownianEval (m := 1) adfConditionTime 0 p) =
      dfLimitNumerator d p ∧
    adfSchurReadout d (adfConditionRemainder p, brownianEval (m := 1) adfConditionTime 0 p) =
      scalarPathSquareIntegral (dfLimitPath d p) := by
  obtain ⟨hE, hM, hT, hS⟩ := adf_path_readouts hp
  rw [adf_numerator_eq, adf_schur_eq d hp, hE, hM, hT, hS]
  exact ⟨rfl, rfl⟩

private theorem adf_noAtomPoly_eq (d : DFDeterministic) (c : ℝ) {p : UnitPath 1}
    (hp : ∀ j : Fin 1, Continuous (fun t : UnitTime => p (t,j))) :
    adfNoAtomPoly d c (adfConditionRemainder p, brownianEval (m := 1) adfConditionTime 0 p) =
      (dfLimitNumerator d p)^2 - c^2 * scalarPathSquareIntegral (dfLimitPath d p) := by
  obtain ⟨h1, h2⟩ := adf_readouts_eq d hp
  rw [adfNoAtomPoly, h1, h2]

/-- ECON Theorem 16.14. Each Dickey-Fuller Brownian t-ratio has no atom: its
level sets have probability zero. Conditioning on the Brownian value at time 1/4
turns the level-set equation into a nonzero quartic in an independent Gaussian. -/
theorem adf_brownianRatio_noAtom {ν : Measure (UnitPath 1)} (hB : IsVectorBrownianPathLaw 1 ν)
    (d : DFDeterministic) (c : ℝ) :
    ν {p | dfLimitNumerator d p / Real.sqrt (scalarPathSquareIntegral (dfLimitPath d p)) = c} =
      0 := by
  let _ : IsProbabilityMeasure ν := hB.probability
  let _ : NullSingletonClass (ν.map (brownianEval (m := 1) adfConditionTime 0)) :=
    adfCondition_nullSingletonClass hB
  have hPoly : ∀ᵐ p ∂ν, adfNoAtomPoly d c
      (adfConditionRemainder p, brownianEval (m := 1) adfConditionTime 0 p) ≠ 0 :=
    indep_countable_zeros_ne_zero_ae (measurable_adfEval _) measurable_adfConditionRemainder
      (adfCondition_indep hB) (measurable_adfNoAtomPoly d c)
      (fun r => (adf_score_schur_zeros_finite d c (adfRemEnd r) (adfRemMean r) (adfRemTrend r)
        (adfRemSquare r) (2 * adfRemCross r) adfWeightSquare).countable)
  have hAe : ∀ᵐ p ∂ν, ¬ (dfLimitNumerator d p /
      Real.sqrt (scalarPathSquareIntegral (dfLimitPath d p)) = c) := by
    filter_upwards [hB.continuous_paths, adf_limitSquare_pos_ae hB d, hPoly] with p hp hD hF hL
    apply hF
    rw [adf_noAtomPoly_eq d c hp]
    have hs : 0 < Real.sqrt (scalarPathSquareIntegral (dfLimitPath d p)) := Real.sqrt_pos.2 hD
    rw [div_eq_iff hs.ne'] at hL
    rw [hL, mul_pow, Real.sq_sqrt hD.le]
    ring
  simpa only [not_not] using ae_iff.1 hAe

/-- ECON Theorem 16.14. Each Dickey-Fuller Brownian t-ratio agrees almost surely
with a measurable readout of the conditioned remainder and the value at time 1/4. -/
theorem adf_brownianRatio_ae_eq {ν : Measure (UnitPath 1)} (hB : IsVectorBrownianPathLaw 1 ν)
    (d : DFDeterministic) :
    (fun p => dfLimitNumerator d p / Real.sqrt (scalarPathSquareIntegral (dfLimitPath d p))) =ᵐ[ν]
      fun p => adfNumReadout d (adfConditionRemainder p, brownianEval (m := 1) adfConditionTime 0 p) /
        Real.sqrt (adfSchurReadout d
          (adfConditionRemainder p, brownianEval (m := 1) adfConditionTime 0 p)) := by
  filter_upwards [hB.continuous_paths] with p hp
  obtain ⟨h1, h2⟩ := adf_readouts_eq d hp
  rw [h1, h2]

/-- ECON Theorem 16.14. Each Dickey-Fuller Brownian t-ratio is almost surely measurable. -/
theorem adf_brownianRatio_aemeasurable {ν : Measure (UnitPath 1)}
    (hB : IsVectorBrownianPathLaw 1 ν) (d : DFDeterministic) :
    AEMeasurable (fun p => dfLimitNumerator d p /
      Real.sqrt (scalarPathSquareIntegral (dfLimitPath d p))) ν := by
  have hpair : Measurable (fun p : UnitPath 1 =>
      (adfConditionRemainder p, brownianEval (m := 1) adfConditionTime 0 p)) :=
    measurable_adfConditionRemainder.prodMk (measurable_adfEval _)
  exact ⟨_, ((measurable_adfNumReadout d).comp hpair).div
    (Real.continuous_sqrt.measurable.comp ((measurable_adfSchurReadout d).comp hpair)),
    adf_brownianRatio_ae_eq hB d⟩

/-- ECON Theorem 16.14. The continuous version of a scalar path, set equal to
zero off the continuous-path set. -/
def adfContinuousVersion (p : UnitPath 1) : C(UnitTime, ℝ) := by
  classical
  exact if h : ∀ j : Fin 1, Continuous (fun t : UnitTime => p (t,j)) then
    ⟨fun t => p (t,0), h 0⟩ else 0

theorem adfContinuousVersion_apply {p : UnitPath 1}
    (hp : ∀ j : Fin 1, Continuous (fun t : UnitTime => p (t,j))) (t : UnitTime) :
    adfContinuousVersion p t = p (t,0) := by
  simp only [adfContinuousVersion, dite_eq_left hp]
  rfl

theorem measurable_adfContinuousVersion : Measurable adfContinuousVersion := by
  classical
  apply ContinuousMap.measurable_iff_eval.2
  intro t
  have he : (fun p : UnitPath 1 => adfContinuousVersion p t) =
      {p : UnitPath 1 | ∀ j, Continuous (fun r : UnitTime => p (r,j))}.piecewise
        (brownianEval t 0) 0 := by
    funext p
    by_cases hp : ∀ j : Fin 1, Continuous (fun r : UnitTime => p (r,j))
    · simp [Set.piecewise, hp, adfContinuousVersion_apply hp, brownianEval]
    · have h1 : adfContinuousVersion p = 0 := by simp only [adfContinuousVersion, dite_eq_right hp]
      simp only [Set.piecewise, Set.mem_ofPred_eq]
      rw [ite_eq_right hp, h1]
      rfl
  rw [he]
  exact (measurable_adfEval t).piecewise (isClosed_continuousUnitPaths 1).measurableSet
    measurable_const

/-- ECON Theorem 16.14. A finite measure on continuous unit-time paths is
determined by its finite-dimensional laws. -/
theorem continuousUnitPath_measure_ext {μ μ' : Measure C(UnitTime, ℝ)}
    [IsFiniteMeasure μ] [IsFiniteMeasure μ']
    (h : ∀ s : Finset UnitTime,
      μ.map (fun f (t : s) => f t) = μ'.map (fun f (t : s) => f t)) : μ = μ' := by
  let ι : C(UnitTime, ℝ) → (UnitTime → ℝ) := fun f t => f t
  have hgen : (inferInstance : MeasurableSpace C(UnitTime, ℝ)) =
      MeasurableSpace.generateFrom (Set.preimage ι '' measurableCylinders (fun _ : UnitTime => ℝ)) := by
    rw [← MeasurableSpace.comap_generateFrom, generateFrom_measurableCylinders,
      ContinuousMap.measurableSpace_eq_iSup_comap_eval]
    simp_rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    rfl
  have hr (s : Finset UnitTime) : Measurable (fun (f : C(UnitTime, ℝ)) (t : s) => f t) :=
    measurable_pi_iff.mpr fun t => (continuous_eval_const (t : UnitTime)).measurable
  refine ext_of_generate_finite _ hgen (isPiSystem_measurableCylinders.comap ι) ?_ ?_
  · rintro _ ⟨C, hC, rfl⟩
    obtain ⟨s, S, hS, rfl⟩ := (mem_measurableCylinders C).1 hC
    have h' := congrArg (fun m : Measure (s → ℝ) => m S) (h s)
    simp only [Measure.map_apply (hr s) hS] at h'
    exact h'
  · have h' := congrArg (fun m : Measure ((∅ : Finset UnitTime) → ℝ) => m univ) (h ∅)
    simp only [Measure.map_apply (hr ∅) MeasurableSet.univ, preimage_univ] at h'
    exact h'

private theorem adf_brownian_fdd_eq {ν ν' : Measure (UnitPath 1)}
    (hB : IsVectorBrownianPathLaw 1 ν) (hB' : IsVectorBrownianPathLaw 1 ν')
    (s : Finset UnitTime) :
    ν.map (fun p (t : s) => p (t.1,0)) = ν'.map (fun p (t : s) => p (t.1,0)) := by
  let e := s.equivFin
  let tt : Fin s.card → UnitTime := fun i => (e.symm i).1
  let F : UnitPath 1 → EuclideanSpace ℝ (Fin s.card × Fin 1) :=
    fun p => WithLp.toLp 2 (fun ij => p (tt ij.1, ij.2))
  let Λ : EuclideanSpace ℝ (Fin s.card × Fin 1) → (s → ℝ) := fun x u => x.ofLp (e u, 0)
  have hF : Measurable F :=
    (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun ij =>
      (lp.evalCLM ℝ (fun _ : UnitTime × Fin 1 => ℝ) ∞ (tt ij.1, ij.2)).continuous.measurable)
  have hΛ : Measurable Λ := measurable_pi_iff.mpr fun u =>
    (EuclideanSpace.proj (𝕜 := ℝ) (e u, (0 : Fin 1))).continuous.measurable
  have hEq : (fun p : UnitPath 1 => fun t : s => p (t.1,0)) = Λ ∘ F := by
    funext p u
    simp [Λ, F, tt]
  rw [hEq, ← Measure.map_map hΛ hF, ← Measure.map_map hΛ hF,
    show ν.map F = _ from hB.gaussian_marginals tt, show ν'.map F = _ from hB'.gaussian_marginals tt]

/-- ECON Theorem 16.14. Two standard scalar Brownian path laws have the same
law of continuous versions. -/
theorem adf_brownian_continuousVersion_law_eq {ν ν' : Measure (UnitPath 1)}
    (hB : IsVectorBrownianPathLaw 1 ν) (hB' : IsVectorBrownianPathLaw 1 ν') :
    ν.map adfContinuousVersion = ν'.map adfContinuousVersion := by
  let _ : IsProbabilityMeasure ν := hB.probability
  let _ : IsProbabilityMeasure ν' := hB'.probability
  have hr (s : Finset UnitTime) : Measurable (fun (f : C(UnitTime, ℝ)) (t : s) => f t) :=
    measurable_pi_iff.mpr fun t => (continuous_eval_const (t : UnitTime)).measurable
  apply continuousUnitPath_measure_ext
  intro s
  have hae (μ : Measure (UnitPath 1)) (hμ : IsVectorBrownianPathLaw 1 μ) :
      (fun (f : C(UnitTime, ℝ)) (t : s) => f t) ∘ adfContinuousVersion =ᵐ[μ]
        fun p (t : s) => p (t.1,0) := by
    filter_upwards [hμ.continuous_paths] with p hp
    funext t
    exact adfContinuousVersion_apply hp t
  rw [Measure.map_map (hr s) measurable_adfContinuousVersion,
    Measure.map_map (hr s) measurable_adfContinuousVersion,
    Measure.map_congr (hae ν hB), Measure.map_congr (hae ν' hB')]
  exact adf_brownian_fdd_eq hB hB' s

/-- ECON Theorem 16.14. The conditioning map on continuous paths. -/
def adfConditionSplit (f : C(UnitTime, ℝ)) : C(UnitTime, ℝ) × ℝ :=
  (⟨fun t => f t - adfConditionWeight t * f adfConditionTime,
    f.continuous.sub ((continuous_adfConditionWeight.comp continuous_subtype_val).mul
      continuous_const)⟩, f adfConditionTime)

theorem measurable_adfConditionSplit : Measurable adfConditionSplit := by
  refine Measurable.prodMk ?_ (continuous_eval_const adfConditionTime).measurable
  apply ContinuousMap.measurable_iff_eval.2
  intro t
  exact ((continuous_eval_const t).sub ((continuous_eval_const adfConditionTime).const_mul
    (adfConditionWeight t))).measurable

/-- ECON Theorem 16.14. The law of each Dickey-Fuller Brownian t-ratio does not
depend on which standard scalar Brownian path law is used. -/
theorem adf_brownianRatio_law_eq {ν ν' : Measure (UnitPath 1)}
    (hB : IsVectorBrownianPathLaw 1 ν) (hB' : IsVectorBrownianPathLaw 1 ν') (d : DFDeterministic) :
    ν.map (fun p => dfLimitNumerator d p / Real.sqrt (scalarPathSquareIntegral (dfLimitPath d p))) =
      ν'.map (fun p => dfLimitNumerator d p /
        Real.sqrt (scalarPathSquareIntegral (dfLimitPath d p))) := by
  let G : C(UnitTime, ℝ) × ℝ → ℝ := fun x => adfNumReadout d x / Real.sqrt (adfSchurReadout d x)
  have hG : Measurable G := (measurable_adfNumReadout d).div
    (Real.continuous_sqrt.measurable.comp (measurable_adfSchurReadout d))
  have hGS : Measurable (G ∘ adfConditionSplit) := hG.comp measurable_adfConditionSplit
  have hae (μ : Measure (UnitPath 1)) (hμ : IsVectorBrownianPathLaw 1 μ) :
      (fun p => dfLimitNumerator d p / Real.sqrt (scalarPathSquareIntegral (dfLimitPath d p))) =ᵐ[μ]
        (G ∘ adfConditionSplit) ∘ adfContinuousVersion := by
    filter_upwards [hμ.continuous_paths] with p hp
    obtain ⟨h1, h2⟩ := adf_readouts_eq d hp
    have hsplit : adfConditionSplit (adfContinuousVersion p) =
        (adfConditionRemainder p, brownianEval (m := 1) adfConditionTime 0 p) := by
      refine Prod.ext ?_ ?_
      · ext t
        simp only [adfConditionSplit, ContinuousMap.coe_mk, adfContinuousVersion_apply hp,
          adfConditionRemainder_apply hp, adfRemoveEval, brownianEval]
      · simp only [adfConditionSplit, adfContinuousVersion_apply hp, brownianEval]
    simp only [Function.comp_apply, hsplit, G, h1, h2]
  rw [Measure.map_congr (hae ν hB), Measure.map_congr (hae ν' hB'),
    ← Measure.map_map hGS measurable_adfContinuousVersion,
    ← Measure.map_map hGS measurable_adfContinuousVersion,
    adf_brownian_continuousVersion_law_eq hB hB']

end Hansen_METRICS.Ch16
