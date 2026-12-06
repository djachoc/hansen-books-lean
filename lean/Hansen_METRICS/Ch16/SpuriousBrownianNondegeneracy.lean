import Hansen_METRICS.Ch16.BrownianEndpoint
import Hansen_METRICS.Ch16.SpuriousMoments
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Almost sure nondegeneracy of the Brownian cross product and residual variance. -/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Matrix
namespace Hansen_METRICS.Ch16

private theorem volume_unitTime_integral (f : ℝ → ℝ) :
    (∫ t : UnitTime, f (t:ℝ)) = ∫ t in (0:ℝ)..1, f t := by
  rw [intervalIntegral.integral_of_le zero_le_one, restrict_Ioc_eq_restrict_Icc]
  exact integral_subtype measurableSet_Icc f

private theorem unitTime_linear_integral : (∫ t : UnitTime, (t:ℝ)) = 1/2 := by
  rw [volume_unitTime_integral (fun x : ℝ => x), integral_id]
  norm_num

private theorem unitTime_square_integral : (∫ t : UnitTime, (t:ℝ)^2) = 1/3 := by
  rw [volume_unitTime_integral (fun x : ℝ => x^2), integral_pow]
  norm_num

private theorem unitTime_integrable {f : UnitTime → ℝ} (hf : Continuous f) :
    Integrable f volume := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private abbrev ContLevels := C(UnitTime, Fin 2 → ℝ)

private def contMean (p : ContLevels) (j : Fin 2) : ℝ := ∫ t : UnitTime, p t j

private def contWeighted (p : ContLevels) (j : Fin 2) : ℝ :=
  (∫ t : UnitTime, (t:ℝ)*p t j) - (1/2:ℝ)*contMean p j

private def contCross (p : ContLevels) : ℝ :=
  (∫ t : UnitTime, p t 0*p t 1) - contMean p 0*contMean p 1

private theorem continuous_contCoord (p : ContLevels) (j : Fin 2) :
    Continuous (fun t : UnitTime => p t j) :=
  (continuous_apply j).comp p.continuous

private theorem measurable_contEval (j : Fin 2) :
    Measurable (fun z : ContLevels × UnitTime => z.1 z.2 j) :=
  ((continuous_apply j).comp (show Continuous (fun z : ContLevels × UnitTime => z.1 z.2) from continuous_eval)).measurable

private theorem measurable_contMean (j : Fin 2) : Measurable (fun p => contMean p j) :=
  (measurable_contEval j).stronglyMeasurable.integral_prod_right'.measurable

private theorem measurable_contWeighted (j : Fin 2) : Measurable (fun p => contWeighted p j) := by
  apply Measurable.sub _ ((measurable_contMean j).const_mul _)
  exact ((measurable_subtype_coe.comp measurable_snd).mul (measurable_contEval j)).stronglyMeasurable.integral_prod_right'.measurable

private theorem measurable_contCross : Measurable contCross := by
  apply Measurable.sub _ ((measurable_contMean 0).mul (measurable_contMean 1))
  exact ((measurable_contEval 0).mul (measurable_contEval 1)).stronglyMeasurable.integral_prod_right'.measurable

private theorem contMean_shift (p q : ContLevels) (j : Fin 2) (z : ℝ)
    (h : ∀ t, p t j = q t j + (t:ℝ)*z) :
    contMean p j = contMean q j + (1/2:ℝ)*z := by
  unfold contMean
  simp_rw [h]
  rw [integral_add (unitTime_integrable (continuous_contCoord q j))
    (unitTime_integrable (continuous_subtype_val.mul_const z)), integral_mul_const,
    unitTime_linear_integral]

private theorem contWeighted_shift (p q : ContLevels) (j : Fin 2) (z : ℝ)
    (h : ∀ t, p t j = q t j + (t:ℝ)*z) :
    contWeighted p j = (1/12:ℝ)*z + contWeighted q j := by
  unfold contWeighted
  rw [contMean_shift p q j z h]
  have he : (fun t : UnitTime => (t:ℝ)*p t j) =
      fun t : UnitTime => (t:ℝ)*q t j + (t:ℝ)^2*z := by
    funext t
    rw [h t]
    ring
  have hL : Integrable (fun t : UnitTime => (t:ℝ)*q t j) volume :=
    unitTime_integrable (continuous_subtype_val.mul (continuous_contCoord q j))
  have hR : Integrable (fun t : UnitTime => (t:ℝ)^2*z) volume :=
    unitTime_integrable ((continuous_subtype_val.pow 2).mul_const z)
  rw [he, integral_add hL hR,
    integral_mul_const, unitTime_square_integral]
  ring

private theorem contCross_shift_first (p q : ContLevels) (z : ℝ)
    (h₀ : ∀ t, p t 0 = q t 0 + (t:ℝ)*z) (h₁ : ∀ t, p t 1 = q t 1) :
    contCross p = contWeighted q 1*z + contCross q := by
  unfold contCross contWeighted
  have hMean : contMean p 1 = contMean q 1 := congrArg (fun f : UnitTime → ℝ => ∫ t, f t) (funext h₁)
  rw [contMean_shift p q 0 z h₀, hMean]
  have he : (fun t : UnitTime => p t 0*p t 1) =
      fun t => q t 0*q t 1 + ((t:ℝ)*q t 1)*z := by
    funext t
    rw [h₀ t,h₁ t]
    ring
  have hL : Integrable (fun t : UnitTime => q t 0*q t 1) volume :=
    unitTime_integrable ((continuous_contCoord q 0).mul (continuous_contCoord q 1))
  have hR : Integrable (fun t : UnitTime => ((t:ℝ)*q t 1)*z) volume :=
    unitTime_integrable ((continuous_subtype_val.mul (continuous_contCoord q 1)).mul_const z)
  rw [he, integral_add hL hR,
    integral_mul_const]
  ring

private theorem asContinuous_from_terminal {p : UnitPath 2}
    (hp : ∀ j, Continuous (fun t : UnitTime => p (t,j))) (a j : Fin 2) (t : UnitTime) :
    asContinuousBrownianPath p t j = removeBrownianTerminal a p t j +
      (if j=a then (t:ℝ) else 0)*brownianTerminal a p := by
  rw [asContinuousBrownianPath_apply hp, removeBrownianTerminal_apply hp]
  ring

private theorem brownianWeighted_ne_zero {ν : Measure (UnitPath 2)}
    (hB : IsVectorBrownianPathLaw 1 ν) (j : Fin 2) :
    ∀ᵐ p ∂ν, contWeighted (asContinuousBrownianPath p) j ≠ 0 := by
  let _ : IsProbabilityMeasure ν := hB.probability
  let _ : NullSingletonClass (ν.map (brownianTerminal j)) := brownianTerminal_nullSingletonClass hB j
  have h := indep_affine_ne_zero_ae (measurable_brownianTerminal j) (measurable_removeBrownianTerminal j)
    (brownianTerminal_indep_removeBrownianTerminal hB j) (a := fun _ => 1/12)
    measurable_const (measurable_contWeighted j) (Eventually.of_forall fun _ => by norm_num)
  filter_upwards [h, hB.continuous_paths] with p hp hpC
  rw [contWeighted_shift (asContinuousBrownianPath p) (removeBrownianTerminal j p)
    j (brownianTerminal j p) (fun t => by simpa using asContinuous_from_terminal hpC j j t)]
  exact hp

/-- The Brownian cross product of the two demeaned coordinates is nonzero almost surely. -/
theorem spuriousBrownian_cross_ne_zero {ν : Measure (UnitPath 2)}
    (hB : IsVectorBrownianPathLaw 1 ν) :
    ∀ᵐ p ∂ν, unitPathCrossMoment (demeanedBrownianPath p) (demeanedBrownianPath p) 0 1 ≠ 0 := by
  let _ : IsProbabilityMeasure ν := hB.probability
  let _ : NullSingletonClass (ν.map (brownianTerminal (0:Fin 2))) :=
    brownianTerminal_nullSingletonClass hB 0
  have hA : ∀ᵐ p ∂ν, contWeighted (removeBrownianTerminal 0 p) 1 ≠ 0 := by
    filter_upwards [brownianWeighted_ne_zero hB 1,hB.continuous_paths] with p hp hpC
    have he (t : UnitTime) : asContinuousBrownianPath p t (1:Fin 2) = removeBrownianTerminal 0 p t 1 := by
      simpa using asContinuous_from_terminal hpC 0 1 t
    simpa only [contWeighted,contMean,he] using hp
  have h := indep_affine_ne_zero_ae (measurable_brownianTerminal (0:Fin 2)) (measurable_removeBrownianTerminal 0)
    (brownianTerminal_indep_removeBrownianTerminal hB 0) (measurable_contWeighted 1) measurable_contCross hA
  filter_upwards [h, hB.continuous_paths] with p hp hpC
  have hCross := contCross_shift_first (asContinuousBrownianPath p) (removeBrownianTerminal 0 p)
    (brownianTerminal 0 p) (fun t => by simpa using asContinuous_from_terminal hpC 0 0 t)
    (fun t => by simpa using asContinuous_from_terminal hpC 0 1 t)
  rw [← hCross] at hp
  have he (j : Fin 2) (t : UnitTime) : asContinuousBrownianPath p t j = unitPathCoordinate p j t := by
    rw [asContinuousBrownianPath_apply hpC]
    rw [unitPathCoordinate, dite_eq_left t.property]
  have hm (j : Fin 2) : contMean (asContinuousBrownianPath p) j = ∫ t in (0:ℝ)..1, unitPathCoordinate p j t := by
    simp_rw [contMean, he, volume_unitTime_integral]
  rw [unitPathCrossMoment_demeaned hpC]
  simpa only [contCross, hm, he, volume_unitTime_integral (fun t => unitPathCoordinate p 0 t*unitPathCoordinate p 1 t)] using hp


private def spuriousPathRankContrast (p : UnitPath 2) : ℝ :=
  (p (brownianEnd,0)-p (brownianStart,0))*(p (brownianMid,1)-p (brownianStart,1)) -
  (p (brownianMid,0)-p (brownianStart,0))*(p (brownianEnd,1)-p (brownianStart,1))

private def contRankCoefficient (q : ContLevels) : ℝ :=
  q brownianMid 1 - (1/2:ℝ)*q brownianEnd 1

private def contRankOffset (q : ContLevels) : ℝ :=
  -(q brownianMid 0)*(q brownianEnd 1)

private theorem spuriousBrownian_rankContrast_ne_zero {ν : Measure (UnitPath 2)}
    (hB : IsVectorBrownianPathLaw 1 ν) : ∀ᵐ p ∂ν, spuriousPathRankContrast p ≠ 0 := by
  let _ : IsProbabilityMeasure ν := hB.probability
  let _ : NullSingletonClass (ν.map (brownianTerminal (0:Fin 2))) :=
    brownianTerminal_nullSingletonClass hB 0
  have hm (t : UnitTime) (j : Fin 2) : Measurable (fun q : ContLevels => q t j) :=
    (measurable_pi_apply j).comp (ContinuousMap.measurable_eval t)
  have hAm : Measurable contRankCoefficient := (hm _ _).sub ((hm _ _).const_mul _)
  have hBm : Measurable contRankOffset := (hm _ _).neg.mul (hm _ _)
  have hA : ∀ᵐ p ∂ν, contRankCoefficient (removeBrownianTerminal 0 p) ≠ 0 := by
    filter_upwards [hB.continuous_paths,brownianMid_bridge_ne_zero_ae hB (1:Fin 2)] with p hp hn
    unfold contRankCoefficient
    rw [removeBrownianTerminal_apply hp, removeBrownianTerminal_apply hp]
    simpa [brownianTerminal,brownianEval] using hn
  have h := indep_affine_ne_zero_ae (measurable_brownianTerminal (0:Fin 2)) (measurable_removeBrownianTerminal 0)
    (brownianTerminal_indep_removeBrownianTerminal hB 0) hAm hBm hA
  filter_upwards [h, hB.continuous_paths, brownianStart_ae_zero hB 0,brownianStart_ae_zero hB 1]
    with p hp hc h₀ h₁
  have he : spuriousPathRankContrast p =
      contRankCoefficient (removeBrownianTerminal 0 p)*brownianTerminal 0 p +
        contRankOffset (removeBrownianTerminal 0 p) := by
    unfold spuriousPathRankContrast contRankCoefficient contRankOffset
    simp only [h₀,h₁,removeBrownianTerminal_apply hc]
    simp [brownianTerminal, brownianEval, brownianMid, brownianEnd]
    ring
  exact he ▸ hp

private theorem continuous_time_demeaned {p : UnitPath 2}
    (hp : ∀ j, Continuous (fun t : UnitTime => p (t,j))) (j : Fin 2) :
    Continuous (fun t : UnitTime => demeanedBrownianPath p (t,j)) := by
  convert (hp j).sub (continuous_const (y := (unitPathIntegral (fun _ => 1) 0 1 p).ofLp j)) using 1
  funext t
  change _ - _ - (t:ℝ)*((0:Fin 2→ℝ) j) = _
  simp only [Pi.zero_apply,mul_zero,sub_zero,Pi.sub_apply]

private theorem integral_sq_eq_zero_continuousOn {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0:ℝ) 1))
    (h : (∫ t in (0:ℝ)..1, (f t)^2) = 0) : EqOn f 0 (Icc (0:ℝ) 1) := by
  rw [intervalIntegral.integral_of_le zero_le_one, restrict_Ioc_eq_restrict_Icc] at h
  have hf₂ : IntegrableOn (fun t => (f t)^2) (Icc (0:ℝ) 1) := (hf.pow 2).integrableOn_Icc
  have hAe := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hf₂).1 h
  have he := Measure.eqOn_Icc_of_ae_eq (μ := volume) (zero_ne_one : (0:ℝ)≠1)
    hAe (hf.pow 2) continuousOn_const
  intro t ht
  exact sq_eq_zero_iff.1 (he ht)

private theorem demeaned_diff_eq {p : UnitPath 2} (j : Fin 2) (s t : UnitTime) :
    unitPathCoordinate (demeanedBrownianPath p) j s -
      unitPathCoordinate (demeanedBrownianPath p) j t = p (s,j)-p (t,j) := by
  have h (u : UnitTime) : unitPathCoordinate (demeanedBrownianPath p) j u =
      p (u,j) - (unitPathIntegral (fun _ => 1) 0 1 p).ofLp j := by
    rw [unitPathCoordinate, dite_eq_left u.property]
    change _ - _ - (u:ℝ)*((0:Fin 2→ℝ) j) = _
    simp only [Pi.zero_apply,mul_zero,sub_zero]
  rw [h s,h t]
  ring

private theorem spuriousBrownian_gram_pos_of_rankContrast {p : UnitPath 2}
    (hp : ∀ j, Continuous (fun t : UnitTime => p (t,j))) (hRank : spuriousPathRankContrast p ≠ 0) :
    let w := demeanedBrownianPath p
    let C := unitPathCrossMoment w w
    0 < C 0 0 ∧ 0 < C 1 1 ∧ (C 0 1)^2 < C 0 0*C 1 1 := by
  let w := demeanedBrownianPath p
  let f := unitPathCoordinate w 0
  let g := unitPathCoordinate w 1
  let V := ∫ t in (0:ℝ)..1, (f t)^2
  let X := ∫ t in (0:ℝ)..1, (g t)^2
  let C := ∫ t in (0:ℝ)..1, f t*g t
  have hf : ContinuousOn f (Icc (0:ℝ) 1) := interval_unitPathCoordinate_continuousOn (continuous_time_demeaned hp) 0
  have hg : ContinuousOn g (Icc (0:ℝ) 1) := interval_unitPathCoordinate_continuousOn (continuous_time_demeaned hp) 1
  have hRank' (c : ℝ) (h : EqOn f (fun t => c*g t) (Icc (0:ℝ) 1)) : False := by
    apply hRank
    have hEnd : p (brownianEnd,0)-p (brownianStart,0) =
        c*(p (brownianEnd,1)-p (brownianStart,1)) := by
      rw [← demeaned_diff_eq 0, ← demeaned_diff_eq 1]
      change f brownianEnd-f brownianStart = c*(g brownianEnd-g brownianStart)
      rw [h brownianEnd.property,h brownianStart.property]
      ring
    have hMid : p (brownianMid,0)-p (brownianStart,0) =
        c*(p (brownianMid,1)-p (brownianStart,1)) := by
      rw [← demeaned_diff_eq 0, ← demeaned_diff_eq 1]
      change f brownianMid-f brownianStart = c*(g brownianMid-g brownianStart)
      rw [h brownianMid.property,h brownianStart.property]
      ring
    rw [spuriousPathRankContrast,hEnd,hMid]
    ring
  have hX : 0 < X := by
    have hn : 0 ≤ X := intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
    by_contra! hc
    have hzero := integral_sq_eq_zero_continuousOn hg (le_antisymm hc hn)
    have hd (t : UnitTime) : p (t,1)-p (brownianStart,1) = 0 := by
      rw [← demeaned_diff_eq 1]
      change g t-g brownianStart = 0
      rw [hzero t.property,hzero brownianStart.property]
      simp
    apply hRank
    rw [spuriousPathRankContrast,hd brownianMid,hd brownianEnd]
    simp
  let b := C/X
  let r := fun t : ℝ => f t-b*g t
  have hr : ContinuousOn r (Icc (0:ℝ) 1) := hf.sub (continuousOn_const.mul hg)
  have hrpos : 0 < ∫ t in (0:ℝ)..1, (r t)^2 := by
    have hn := intervalIntegral.integral_nonneg (μ := volume) (f := fun t => (r t)^2) zero_le_one fun _ _ => sq_nonneg _
    by_contra! hc
    have hzero := integral_sq_eq_zero_continuousOn hr (le_antisymm hc hn)
    exact hRank' b (fun t ht => sub_eq_zero.mp (hzero ht))
  have hExp : (∫ t in (0:ℝ)..1, (r t)^2) = V - 2*b*C + b^2*X := by
    have hF : IntervalIntegrable (fun t => (f t)^2) volume 0 1 := (hf.pow 2).intervalIntegrable_of_Icc zero_le_one
    have hG : IntervalIntegrable (fun t => (g t)^2) volume 0 1 := (hg.pow 2).intervalIntegrable_of_Icc zero_le_one
    have hC : IntervalIntegrable (fun t => f t*g t) volume 0 1 := (hf.mul hg).intervalIntegrable_of_Icc zero_le_one
    have hsub : IntervalIntegrable (fun t => (f t)^2 - (2*b)*(f t*g t)) volume 0 1 := hF.sub (hC.const_mul _)
    have he : (fun t => (r t)^2) = fun t => (f t)^2 - (2*b)*(f t*g t) + b^2*(g t)^2 := by
      funext t
      dsimp only [r]
      ring
    rw [he, intervalIntegral.integral_add hsub (hG.const_mul _),
      intervalIntegral.integral_sub hF (hC.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hd : C^2 < V*X := by
    have h := mul_pos hrpos hX
    rw [hExp,show (V-2*b*C+b^2*X)*X = V*X-C^2 by dsimp [b]; field_simp [hX.ne']; ring] at h
    exact sub_pos.mp h
  have hV : 0 < V := by
    by_contra! h
    nlinarith only [hd, mul_nonpos_of_nonpos_of_nonneg h hX.le, sq_nonneg C]
  simpa only [V,X,C,w,pow_two,unitPathCrossMoment] using And.intro hV (And.intro hX hd)

/-- The demeaned Brownian Gram matrix has positive diagonal and determinant almost surely. -/
theorem spuriousBrownian_gram_pos {ν : Measure (UnitPath 2)} (hB : IsVectorBrownianPathLaw 1 ν) :
    ∀ᵐ p ∂ν, let w := demeanedBrownianPath p; let C := unitPathCrossMoment w w
      0 < C 0 0 ∧ 0 < C 1 1 ∧ (C 0 1)^2 < C 0 0*C 1 1 := by
  filter_upwards [hB.continuous_paths,spuriousBrownian_rankContrast_ne_zero hB] with p hp hRank
  exact spuriousBrownian_gram_pos_of_rankContrast hp hRank


end Hansen_METRICS.Ch16
