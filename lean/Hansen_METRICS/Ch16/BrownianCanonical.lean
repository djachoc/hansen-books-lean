import Hansen_METRICS.Ch16.BrownianSpatialTransform
import StatLean.AsymptoticStatistics.EmpiricalProcess.EmpiricalDistribution
import StatLean.AsymptoticStatistics.EmpiricalProcess.HalfLineBridgeTransport

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open AsymptoticStatistics AsymptoticStatistics.EmpiricalProcess
open scoped Topology NNReal ENNReal Matrix Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Hansen_METRICS.Ch16

private abbrev HalfLineBridge := LinfF halfLineIndicatorClass

private def bridgeTime (t : ℝ) : ℝ := t / (1 + t)

private theorem bridgeTime_mem {t : ℝ} (ht : 0 ≤ t) : bridgeTime t ∈ UnitTime := by
  refine ⟨div_nonneg ht (by positivity), ?_⟩
  exact (div_le_one (by positivity : 0 < 1+t)).2 (by linarith)

private theorem bridgeTime_monotone {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    bridgeTime s ≤ bridgeTime t := by
  have ht := hs.trans hst
  apply (div_le_div_iff₀ (by positivity : 0 < 1+s) (by positivity : 0 < 1+t)).2
  nlinarith only [hst]

private theorem uniformCDF_on_unit (t : UnitTime) : cdf uniform01 t = t := by
  rw [cdf_eq_real, measureReal_def, uniform01, Measure.restrict_apply measurableSet_Iic]
  have he : Iic (t : ℝ) ∩ Icc 0 1 = Icc (0 : ℝ) (t : ℝ) := by
    ext x
    simp only [mem_inter_iff, mem_Iic, mem_Icc]
    constructor
    · rintro ⟨hxt, hx0, _⟩
      exact ⟨hx0, hxt⟩
    · rintro ⟨hx0, hxt⟩
      exact ⟨hxt, hx0, hxt.trans t.2.2⟩
  rw [he, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal t.2.1]

private def recoverWiener (z : HalfLineBridge) (t : ℝ) : ℝ :=
  (1 + t) * z (halfLineIndex (bridgeTime t))

private theorem recoverWiener_mean {ν : Measure HalfLineBridge}
    (hν : IsPBrownianBridge halfLineIndicatorClass uniform01 ν) (t : ℝ) :
    ∫ z, recoverWiener z t ∂ν = 0 := by
  change (∫ z, (1+t) * z (halfLineIndex (bridgeTime t)) ∂ν) = 0
  rw [integral_const_mul, hν.mean, mul_zero]

private theorem recoverWiener_memLp {ν : Measure HalfLineBridge}
    (hν : IsPBrownianBridge halfLineIndicatorClass uniform01 ν) (t : ℝ) :
    MemLp (fun z => recoverWiener z t) 2 ν := by
  exact ((hν.isGaussian_fdd 1 (fun _ => halfLineIndex (bridgeTime t))).map
    (ContinuousLinearMap.proj 0)).memLp_two.const_mul (1+t)

private theorem recoverWiener_cov {ν : Measure HalfLineBridge}
    (hν : IsPBrownianBridge halfLineIndicatorClass uniform01 ν)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ∫ z, recoverWiener z s * recoverWiener z t ∂ν = min s t := by
  have := hν.isProbabilityMeasure
  wlog hst : s ≤ t generalizing s t
  · rw [min_comm s t]
    convert this ht hs (le_of_not_ge hst) using 1
    apply integral_congr_ae
    exact ae_of_all ν (fun z => mul_comm _ _)
  have hFactor : (fun z : HalfLineBridge => recoverWiener z s * recoverWiener z t) =
      fun z => ((1+s)*(1+t)) * (z (halfLineIndex (bridgeTime s)) * z (halfLineIndex (bridgeTime t))) := by
    funext z
    simp only [recoverWiener]
    ring
  rw [hFactor, integral_const_mul, halfLine_bridge_covariance uniform01 hν]
  rw [min_eq_left hst, min_eq_left (bridgeTime_monotone hs hst),
    uniformCDF_on_unit ⟨bridgeTime s, bridgeTime_mem hs⟩,
    uniformCDF_on_unit ⟨bridgeTime t, bridgeTime_mem ht⟩]
  unfold bridgeTime
  have hps : (1+s : ℝ) ≠ 0 := by positivity
  have hpt : (1+t : ℝ) ≠ 0 := by positivity
  field_simp
  ring

private theorem uniform_halfLine_dist_sq (s t : UnitTime) :
    (distL2 uniform01 (halfLineIndicator s) (halfLineIndicator t)) ^ 2 = |(s : ℝ) - t| := by
  wlog hst : s ≤ t generalizing s t
  · rw [distL2_comm (halfLineIndicator s), abs_sub_comm]
    exact this t s (le_of_not_ge hst)
  have hst' : (s : ℝ) ≤ t := hst
  have hDiff : halfLineIndicator s - halfLineIndicator t =
      (Set.Ioc (s : ℝ) t).indicator (fun _ => (-1 : ℝ)) := by
    funext z
    by_cases hs : z ≤ (s : ℝ)
    · have ht := hs.trans hst'
      simp [halfLineIndicator, hs, ht]
    · by_cases ht : z ≤ (t : ℝ) <;>
      simp [halfLineIndicator, hs, ht, not_le.mp hs]
  have hMass : uniform01 (Set.Ioc (s : ℝ) t) = ENNReal.ofReal ((t : ℝ) - s) := by
    calc
      _ = (cdf uniform01).measure (Set.Ioc (s : ℝ) t) := by rw [measure_cdf uniform01]
      _ = _ := by rw [StieltjesFunction.measure_Ioc, uniformCDF_on_unit t, uniformCDF_on_unit s]
  rw [distL2_eq_eLpNorm ((measurable_halfLineIndicator _).sub
      (measurable_halfLineIndicator _)).aestronglyMeasurable, hDiff,
    eLpNorm_indicator_const measurableSet_Ioc.nullMeasurableSet (by norm_num) (by norm_num), hMass]
  have hnonneg := sub_nonneg.mpr hst'
  rw [show ‖(-1 : ℝ)‖ₑ = 1 by simp, one_mul, ← ENNReal.toReal_rpow]
  norm_num [ENNReal.toReal_ofReal hnonneg, abs_of_nonpos (sub_nonpos.mpr hst')]
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hnonneg]

private theorem bridge_restrict_continuous (z : HalfLineBridge)
    (hz : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ f g : ↥halfLineIndicatorClass,
      distL2 uniform01 (f : ℝ → ℝ) (g : ℝ → ℝ) < δ → |z f - z g| < ε) :
    Continuous (fun t : UnitTime => z (halfLineIndex t.val)) := by
  apply Metric.continuous_iff.mpr
  intro t ε hε
  obtain ⟨δ, hδ, hmod⟩ := hz ε hε
  refine ⟨δ^2, sq_pos_of_pos hδ, fun s hs => ?_⟩
  rw [Real.dist_eq]
  apply hmod
  have hh := uniform_halfLine_dist_sq s t
  have hs' : |(s : ℝ)-t| < δ^2 := hs
  change distL2 uniform01 (halfLineIndicator s) (halfLineIndicator t) < δ
  by_contra! h
  linarith only [hh, hs', pow_le_pow_left₀ hδ.le h 2]

private theorem recoverWiener_shift_continuous (z : HalfLineBridge) {a : ℝ} (ha : 0 ≤ a)
    (hz : Continuous (fun t : UnitTime => z (halfLineIndex t.val))) :
    Continuous (fun t : UnitTime => recoverWiener z (a + t)) := by
  let g (t : UnitTime) : UnitTime := ⟨bridgeTime (a+t), bridgeTime_mem (add_nonneg ha t.2.1)⟩
  have h : Continuous g := by
    have hϕ : Continuous (fun t : UnitTime => bridgeTime (a + t)) := by
      unfold bridgeTime
      exact (continuous_const.add continuous_subtype_val).div
        (continuous_const.add (continuous_const.add continuous_subtype_val))
        (fun t => by have := t.2.1; positivity)
    exact hϕ.subtype_mk _
  exact (continuous_const.add (continuous_const.add continuous_subtype_val)).mul (hz.comp h)

private def recoveredIncrement {m : ℕ} (z : HalfLineBridge) (v : UnitTime × Fin m) : ℝ :=
  recoverWiener z ((v.2.val : ℝ) + v.1) - recoverWiener z v.2.val

private theorem recoveredIncrement_mean {m : ℕ} {ν : Measure HalfLineBridge}
    (hν : IsPBrownianBridge halfLineIndicatorClass uniform01 ν) (v : UnitTime × Fin m) :
    ∫ z, recoveredIncrement z v ∂ν = 0 := by
  have := hν.isProbabilityMeasure
  unfold recoveredIncrement
  rw [integral_sub ((recoverWiener_memLp hν _).integrable (by norm_num))
    ((recoverWiener_memLp hν _).integrable (by norm_num)),
    recoverWiener_mean hν, recoverWiener_mean hν, sub_zero]

private theorem recoveredIncrement_cov {m : ℕ} {ν : Measure HalfLineBridge}
    (hν : IsPBrownianBridge halfLineIndicatorClass uniform01 ν) (v w : UnitTime × Fin m) :
    ∫ z, recoveredIncrement z v * recoveredIncrement z w ∂ν =
      min (v.1 : ℝ) (w.1 : ℝ) * (1 : Matrix (Fin m) (Fin m) ℝ) v.2 w.2 := by
  have hInt (s t : ℝ) : Integrable (fun z => recoverWiener z s * recoverWiener z t) ν := by
    change Integrable ((fun z => recoverWiener z s) * fun z => recoverWiener z t) ν
    exact (recoverWiener_memLp hν s).integrable_mul (recoverWiener_memLp hν t)
  let a : ℝ := v.2.val
  let b : ℝ := w.2.val
  have h0a : 0 ≤ a := by positivity
  have h0b : 0 ≤ b := by positivity
  have hv := v.1.property
  have hw := w.1.property
  have h0av : 0 ≤ a + v.1 := add_nonneg h0a hv.1
  have h0bw : 0 ≤ b + w.1 := add_nonneg h0b hw.1
  have hExpand : (fun z => recoveredIncrement z v * recoveredIncrement z w) =
      fun z => (recoverWiener z (a+v.1) * recoverWiener z (b+w.1) -
        recoverWiener z a * recoverWiener z (b+w.1)) -
        (recoverWiener z (a+v.1) * recoverWiener z b - recoverWiener z a * recoverWiener z b) := by
    funext z
    simp only [recoveredIncrement, a, b]
    ring
  have hA : Integrable (fun z => recoverWiener z (a+v.1) * recoverWiener z (b+w.1) -
        recoverWiener z a * recoverWiener z (b+w.1)) ν :=
    (hInt (a+v.1) (b+w.1)).sub (hInt a (b+w.1))
  have hB : Integrable (fun z => recoverWiener z (a+v.1) * recoverWiener z b -
        recoverWiener z a * recoverWiener z b) ν :=
    (hInt (a+v.1) b).sub (hInt a b)
  rw [hExpand, integral_sub hA hB,
    integral_sub (hInt (a+v.1) (b+w.1)) (hInt a (b+w.1)),
    integral_sub (hInt (a+v.1) b) (hInt a b),
    recoverWiener_cov hν h0av h0bw, recoverWiener_cov hν h0a h0bw,
    recoverWiener_cov hν h0av h0b, recoverWiener_cov hν h0a h0b]
  rcases lt_trichotomy v.2 w.2 with hvw | hEq | hwv
  · have hstep : a + 1 ≤ b := by
      change (v.2.val : ℝ) + 1 ≤ (w.2.val : ℝ)
      exact_mod_cast (show v.2.val + 1 ≤ w.2.val from hvw)
    have hvb : a + (v.1 : ℝ) ≤ b := by linarith [hv.2]
    rw [Matrix.one_apply, ite_eq_right hvw.ne, mul_zero, min_eq_left (hvb.trans (le_add_of_nonneg_right hw.1)),
      min_eq_left (by linarith [hw.1] : a ≤ b + (w.1 : ℝ)), min_eq_left hvb, min_eq_left (by linarith : a ≤ b)]
    ring
  · have hab : a = b := congrArg (fun i : Fin m => (i.val : ℝ)) hEq
    rw [← hab, Matrix.one_apply, ite_eq_left hEq, mul_one, ← add_min,
      min_eq_left (le_add_of_nonneg_right hw.1), min_eq_right (le_add_of_nonneg_right hv.1), min_self]
    ring
  · have hstep : b + 1 ≤ a := by
      change (w.2.val : ℝ) + 1 ≤ (v.2.val : ℝ)
      exact_mod_cast (show w.2.val + 1 ≤ v.2.val from hwv)
    have hwa : b + (w.1 : ℝ) ≤ a := by linarith [hw.2]
    rw [Matrix.one_apply, ite_eq_right hwv.ne', mul_zero,
      min_eq_right (hwa.trans (le_add_of_nonneg_right hv.1)), min_eq_right hwa,
      min_eq_right (by linarith [hv.1] : b ≤ a + (v.1 : ℝ)), min_eq_right (by linarith : b ≤ a)]
    ring


private theorem recoverWiener_bound {m : ℕ} (z : HalfLineBridge) {t : ℝ}
    (h₀ : 0 ≤ t) (h₁ : t ≤ (m : ℝ)) :
    ‖recoverWiener z t‖ ≤ (1 + (m : ℝ)) * ‖z‖ := by
  rw [recoverWiener, norm_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (1+t : ℝ))]
  exact mul_le_mul (by linarith) (lp.norm_apply_le_norm ENNReal.top_ne_zero z _) (norm_nonneg _) (by positivity)

private theorem recoveredIncrement_bound {m : ℕ} (z : HalfLineBridge) (v : UnitTime × Fin m) :
    ‖recoveredIncrement z v‖ ≤ (2 * (1+(m : ℝ))) * ‖z‖ := by
  have h0 : 0 ≤ (v.2.val : ℝ) := by positivity
  have h1 : (v.2.val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt v.2.isLt
  unfold recoveredIncrement
  have hm := recoverWiener_bound (m := m) z (add_nonneg h0 v.1.2.1)
    (show (v.2.val : ℝ) + (v.1 : ℝ) ≤ m from by linarith [v.1.2.2])
  have hn := recoverWiener_bound (m := m) z h0 (by linarith : (v.2.val : ℝ) ≤ m)
  exact (norm_sub_le _ _).trans (by linarith)

private def recoveredPath (m : ℕ) : HalfLineBridge →L[ℝ] UnitPath m := by
  let b : ℝ := 2*(1+(m : ℝ))
  let F (z : HalfLineBridge) : UnitPath m :=
    ⟨recoveredIncrement z, memℓp_infty ⟨b * ‖z‖, by
      rintro _ ⟨v,rfl⟩
      exact recoveredIncrement_bound z v⟩⟩
  refine LinearMap.mkContinuous
    { toFun := F
      map_add' := ?_
      map_smul' := ?_ } b ?_
  · intro z w
    apply lp.ext
    funext v
    change (1+((v.2.val : ℝ)+v.1)) * (z (halfLineIndex (bridgeTime ((v.2.val : ℝ)+v.1))) +
      w (halfLineIndex (bridgeTime ((v.2.val : ℝ)+v.1)))) -
      (1+(v.2.val : ℝ)) * (z (halfLineIndex (bridgeTime v.2.val)) +
        w (halfLineIndex (bridgeTime v.2.val))) = recoveredIncrement z v + recoveredIncrement w v
    simp only [recoveredIncrement, recoverWiener]
    ring
  · intro c z
    apply lp.ext
    funext v
    change (1+((v.2.val : ℝ)+v.1)) * (c * z (halfLineIndex (bridgeTime ((v.2.val : ℝ)+v.1)))) -
      (1+(v.2.val : ℝ)) * (c * z (halfLineIndex (bridgeTime v.2.val))) = c * recoveredIncrement z v
    simp only [recoveredIncrement, recoverWiener]
    ring
  · intro z
    apply lp.norm_le_of_forall_le (by positivity)
    exact recoveredIncrement_bound z

private theorem recoveredPath_apply {m : ℕ} (z : HalfLineBridge) (v : UnitTime × Fin m) :
    recoveredPath m z v = recoveredIncrement z v := rfl

private theorem gaussian_recovered_fdd {m k : ℕ} {ν : Measure HalfLineBridge}
    (hν : IsPBrownianBridge halfLineIndicatorClass uniform01 ν) (t : Fin k → UnitTime) :
    HasGaussianLaw (fun z : HalfLineBridge => WithLp.toLp 2
      (fun ij : Fin k × Fin m => recoveredIncrement z (t ij.1,ij.2))) ν := by
  let I := Fin k × Fin m
  let J := I × Bool
  let e : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  let v (q : J) : ℝ := (q.1.2.val : ℝ) + if q.2 then (t q.1.1 : ℝ) else 0
  let L : (Fin (Fintype.card J) → ℝ) →L[ℝ] EuclideanSpace ℝ I :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x => WithLp.toLp 2 (fun i : I =>
          (1 + v (i,true)) * x (e (i,true)) - (1 + v (i,false)) * x (e (i,false)))
        map_add' := fun x y => by apply PiLp.ext; intro i; dsimp; ring
        map_smul' := fun c x => by apply PiLp.ext; intro i; dsimp; ring }
  have hl := (hν.isGaussian_fdd _ (fun j => halfLineIndex (bridgeTime (v (e.symm j))))).map L
  convert hl using 1
  funext z
  apply PiLp.ext
  intro i
  change recoveredIncrement z (t i.1, i.2) =
    (1 + v (i,true)) * z (halfLineIndex (bridgeTime (v (e.symm (e (i,true)))))) -
      (1 + v (i,false)) * z (halfLineIndex (bridgeTime (v (e.symm (e (i,false))))))
  simp [recoveredIncrement, recoverWiener, v]

set_option maxHeartbeats 1000000 in
private theorem gaussian_euclidean_eq_of_moments {Ω I : Type*} [MeasurableSpace Ω]
    [Fintype I] [DecidableEq I] {ν : Measure Ω} {f : Ω → EuclideanSpace ℝ I}
    (hG : HasGaussianLaw f ν) {V : Matrix I I ℝ} (hV : V.PosSemidef)
    (hMean : ∀ i, ∫ z, (f z).ofLp i ∂ν = 0)
    (hCross : ∀ i j, ∫ z, (f z).ofLp i * (f z).ofLp j ∂ν = V i j) :
    ν.map f = multivariateGaussian 0 V := by
  have := hG.isProbabilityMeasure
  have := hG.isGaussian_map
  have hME (i : I) : AEStronglyMeasurable (fun x : EuclideanSpace ℝ I => x.ofLp i) (ν.map f) :=
    (EuclideanSpace.proj i).continuous.aestronglyMeasurable
  have hMeanMap (i : I) : ∫ x : EuclideanSpace ℝ I, x.ofLp i ∂ν.map f = 0 := by
    rw [integral_map hG.aemeasurable (hME i)]
    exact hMean i
  have hPI (i : I) : MemLp (fun x : EuclideanSpace ℝ I => x.ofLp i) 2 (ν.map f) :=
    (IsGaussian.hasGaussianLaw_id.map (EuclideanSpace.proj i)).memLp_two
  apply IsGaussian.ext
  · change (∫ x : EuclideanSpace ℝ I, x ∂ν.map f) =
      ∫ x : EuclideanSpace ℝ I, x ∂multivariateGaussian 0 V
    rw [integral_id_multivariateGaussian]
    apply PiLp.ext
    intro i
    change (EuclideanSpace.proj i) (∫ x : EuclideanSpace ℝ I, x ∂ν.map f) = 0
    have hi : Integrable (id : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (ν.map f) :=
      IsGaussian.integrable_id
    exact (ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj i) hi).symm.trans (hMeanMap i)
  · rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun I ℝ).toBasis fun i j => ?_
    have hInner (k : I) (x : EuclideanSpace ℝ I) :
        inner ℝ ((EuclideanSpace.basisFun I ℝ).toBasis k) x = x.ofLp k := by
      rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
        EuclideanSpace.inner_single_left]
      simp
    rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
      covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
      covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id]
    simp_rw [hInner]
    rw [covariance_eval_multivariateGaussian hV, covariance_eq_sub (hPI i) (hPI j),
      hMeanMap i, hMeanMap j, zero_mul, sub_zero]
    rw [integral_map hG.aemeasurable ((hME i).mul (hME j))]
    exact hCross i j

set_option maxHeartbeats 1000000 in
/-- ECON Theorem 16.1. A continuous vector Wiener law with identity
innovation covariance exists in the uniform path space. -/
theorem exists_standard_vectorBrownianPathLaw (m : ℕ) :
    ∃ μ : Measure (UnitPath m), IsVectorBrownianPathLaw (1 : Matrix (Fin m) (Fin m) ℝ) μ := by
  obtain ⟨ν, hν, _⟩ := halfLine_isPDonskerWithBridge uniform01
  have := hν.isProbabilityMeasure
  let F := recoveredPath m
  have hF : Continuous F := F.continuous
  have hf := hF.measurable
  refine ⟨ν.map F, ⟨by simp⟩, ?_, ?_, ?_⟩
  · apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
    intro ε hε
    obtain ⟨K, hK, hk⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hν.tight ε hε
    let K' := F '' K
    have hc : IsCompact K' := hK.image hF
    refine ⟨K', hc, fun Q hQ => ?_⟩
    have he := Set.mem_singleton_iff.mp hQ
    subst Q
    rw [Measure.map_apply hf hc.isClosed.measurableSet.compl]
    exact (measure_mono (show F ⁻¹' K'ᶜ ⊆ Kᶜ from
      fun z hz hzK => hz ⟨z,hzK,rfl⟩)).trans (hk ν (Set.mem_singleton ν))
  · have hMeas : MeasurableSet {p : UnitPath m |
        ∀ j : Fin m, Continuous (fun t : UnitTime => p (t,j))} :=
      (isClosed_continuousUnitPaths m).measurableSet
    apply (ae_map_iff hf.aemeasurable hMeas).2
    filter_upwards [hν.ucPaths] with z hz i
    simp only [F, recoveredPath_apply, recoveredIncrement]
    exact (recoverWiener_shift_continuous z (Nat.cast_nonneg i.val)
      (bridge_restrict_continuous z hz)).sub continuous_const
  · intro k t
    let project (p : UnitPath m) : EuclideanSpace ℝ (Fin k × Fin m) :=
      WithLp.toLp 2 (fun ij => p (t ij.1,ij.2))
    have hproj : Continuous project :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k × Fin m => ℝ)).symm.continuous.comp
        (continuous_pi fun ij => (lp.evalCLM ℝ (fun _ : UnitTime × Fin m => ℝ) ∞
          (t ij.1,ij.2)).continuous)
    let V := brownianTimeCovariance t ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)
    change (ν.map F).map project = multivariateGaussian 0 V
    let read (z : HalfLineBridge) : EuclideanSpace ℝ (Fin k × Fin m) :=
      WithLp.toLp 2 (fun ij => recoveredIncrement z (t ij.1,ij.2))
    have hRead : project ∘ F = read := by
      funext z
      apply PiLp.ext
      intro i
      exact recoveredPath_apply z (t i.1,i.2)
    rw [Measure.map_map hproj.measurable hf, hRead]
    have hG : HasGaussianLaw read ν := gaussian_recovered_fdd hν t
    have hV : V.PosSemidef :=
      (brownianTimeCovariance_posSemidef t).kronecker Matrix.PosSemidef.one
    have hMean (i : Fin k × Fin m) : (∫ z, (read z).ofLp i ∂ν) = 0 :=
      recoveredIncrement_mean hν (t i.1,i.2)
    have hCross (i j : Fin k × Fin m) :
        (∫ z, (read z).ofLp i * (read z).ofLp j ∂ν) = V i j :=
      recoveredIncrement_cov hν (t i.1,i.2) (t j.1,j.2)
    exact gaussian_euclidean_eq_of_moments hG hV hMean hCross

/-- ECON Theorem 16.1. Every positive semidefinite innovation covariance
gives a tight continuous vector Brownian path law, including singular laws. -/
theorem exists_vectorBrownianPathLaw {m : ℕ} {S : Matrix (Fin m) (Fin m) ℝ}
    (hS : S.PosSemidef) : ∃ ν : Measure (UnitPath m), IsVectorBrownianPathLaw S ν := by
  obtain ⟨ν, hν⟩ := exists_standard_vectorBrownianPathLaw m
  let A := CFC.sqrt S
  have hS' : 0 ≤ S := Matrix.nonneg_iff_posSemidef.mpr hS
  have hA : IsSelfAdjoint A := (CFC.sqrt_nonneg S).isSelfAdjoint
  have hA' : Aᵀ = A := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hA.star_eq
  have h := vectorBrownianPathLaw_map_matrix Matrix.PosSemidef.one hν A
  refine ⟨ν.map (brownianSpatialMap A), ?_⟩
  rw [Matrix.mul_one, hA', CFC.sqrt_mul_sqrt_self S hS'] at h
  exact h

end Hansen_METRICS.Ch16
