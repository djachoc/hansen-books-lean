import Hansen_METRICS.Ch16.BrownianSpatialTransform
import Hansen_METRICS.Ch16.VaryingPathReadout
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Measure.Prod

/-! Gaussian finite-dimensional properties of standard vector Brownian paths. -/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Matrix Kronecker
namespace Hansen_METRICS.Ch16

def brownianEval {m : ℕ} (t : UnitTime) (j : Fin m) (p : UnitPath m) : ℝ :=
  p (t,j)

private theorem measurable_brownianEval {m : ℕ} (t : UnitTime) (j : Fin m) :
    Measurable (brownianEval t j) :=
  (lp.evalCLM ℝ (fun _ : UnitTime × Fin m => ℝ) ∞ (t,j)).continuous.measurable

private def finBrownianEval {m k : ℕ} (t : Fin k → UnitTime) (p : UnitPath m) :
    EuclideanSpace ℝ (Fin k × Fin m) :=
  WithLp.toLp 2 (fun ij => p (t ij.1,ij.2))

private theorem measurable_finBrownianEval {m k : ℕ} (t : Fin k → UnitTime) :
    Measurable (finBrownianEval (m := m) t) :=
  (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun i =>
    measurable_brownianEval (t i.1) i.2)

def brownianVectorEval {m : ℕ} (t : UnitTime) (p : UnitPath m) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun j => brownianEval t j p)

/-- ECON Theorem 16.1. Brownian coordinates with an arbitrary covariance matrix form a Gaussian process. -/
theorem vectorBrownian_isGaussianProcess_of_covariance {m : ℕ} {ν : Measure (UnitPath m)} {S : Matrix (Fin m) (Fin m) ℝ}
    (hB : IsVectorBrownianPathLaw S ν) :
    IsGaussianProcess (brownianVectorEval (m := m)) ν := by
  classical
  constructor
  intro I
  let e := Fintype.equivFin (↥I)
  let t : Fin (Fintype.card (↥I)) → UnitTime := fun k => (e.symm k).val
  let F := finBrownianEval (m := m) t
  let L : EuclideanSpace ℝ (Fin (Fintype.card (↥I)) × Fin m) →L[ℝ]
      ↥I → EuclideanSpace ℝ (Fin m) :=
    ContinuousLinearMap.pi fun s => (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin m => ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun j => EuclideanSpace.proj (𝕜 := ℝ) (e s,j))
  have hGF : HasGaussianLaw F ν := by
    refine ⟨(measurable_finBrownianEval t).aemeasurable, ?_⟩
    change IsGaussian (ν.map (finBrownianEval t))
    rw [show ν.map (finBrownianEval t) = _ from hB.gaussian_marginals t]
    exact ProbabilityTheory.isGaussian_multivariateGaussian
  have hEq : L ∘ F = fun p => I.restrict (brownianVectorEval · p) := by
    funext p s
    apply PiLp.ext
    intro j
    change p (t (e s), j) = p (s.val,j)
    simp [t]
  simpa only [hEq] using hGF.map L

/-- ECON Theorem 16.1. The covariance of two Brownian coordinates is their
shared time multiplied by the corresponding entry of the covariance matrix. -/
theorem vectorBrownian_covariance_eval_of_covariance {m : ℕ} {ν : Measure (UnitPath m)} {S : Matrix (Fin m) (Fin m) ℝ}
    (hB : IsVectorBrownianPathLaw S ν) (hPS : S.PosSemidef) (s t : UnitTime) (i j : Fin m) :
    cov[brownianEval s i, brownianEval t j; ν] = min (s:ℝ) (t:ℝ) * S i j := by
  let u : Fin 2 → UnitTime := ![s,t]
  let Q := finBrownianEval (m := m) u
  let V := brownianTimeCovariance u ⊗ₖ S
  have hV : V.PosSemidef := (brownianTimeCovariance_posSemidef u).kronecker hPS
  let L (k : Fin 2) (a : Fin m) := EuclideanSpace.proj (𝕜 := ℝ) (k,a)
  have hQ : ν.map Q = multivariateGaussian 0 V := hB.gaussian_marginals u
  calc
    _ = cov[L 0 i, L 1 j; ν.map Q] := by
      exact (covariance_map_fun (L 0 i).continuous.measurable.aestronglyMeasurable
        (L 1 j).continuous.measurable.aestronglyMeasurable (measurable_finBrownianEval u).aemeasurable).symm
    _ = V (0,i) (1,j) := by
      rw [hQ]
      exact covariance_eval_multivariateGaussian hV (0,i) (1,j)
    _ = _ := rfl

/-- ECON Theorem 16.1. Standard vector Brownian coordinates constitute a Gaussian process. -/
theorem vectorBrownian_isGaussianProcess {m : ℕ} {ν : Measure (UnitPath m)}
    (hB : IsVectorBrownianPathLaw 1 ν) :
    IsGaussianProcess (brownianVectorEval (m := m)) ν :=
  vectorBrownian_isGaussianProcess_of_covariance hB

/-- ECON Theorem 16.1. The coordinate covariance formula for standard vector Brownian motion. -/
theorem vectorBrownian_covariance_eval {m : ℕ} {ν : Measure (UnitPath m)}
    (hB : IsVectorBrownianPathLaw 1 ν) (s t : UnitTime) (i j : Fin m) :
    cov[brownianEval s i, brownianEval t j; ν] = min (s:ℝ) (t:ℝ) * (1 : Matrix (Fin m) (Fin m) ℝ) i j :=
  vectorBrownian_covariance_eval_of_covariance hB Matrix.PosSemidef.one s t i j

private theorem brownianEval_memLp {m : ℕ} {ν : Measure (UnitPath m)}
    (hB : IsVectorBrownianPathLaw 1 ν) (t : UnitTime) (j : Fin m) :
    MemLp (brownianEval t j) 2 ν :=
  (((vectorBrownian_isGaussianProcess hB).hasGaussianLaw_eval t).map
    (EuclideanSpace.proj (𝕜 := ℝ) j)).memLp_two

def brownianEnd : UnitTime := ⟨1, by norm_num [UnitTime]⟩

/-- The terminal value of one Brownian coordinate. -/
def brownianTerminal {m : ℕ} (j : Fin m) : UnitPath m → ℝ := brownianEval brownianEnd j

theorem measurable_brownianTerminal {m : ℕ} (j : Fin m) :
    Measurable (brownianTerminal j) := measurable_brownianEval _ _

/-- A terminal coordinate is a non-atomic standard Gaussian variable. -/
theorem brownianTerminal_nullSingletonClass {m : ℕ} {ν : Measure (UnitPath m)}
    (hB : IsVectorBrownianPathLaw 1 ν) (j : Fin m) :
    NullSingletonClass (ν.map (brownianTerminal j)) := by
  have hG := ((vectorBrownian_isGaussianProcess hB).hasGaussianLaw_eval brownianEnd).map
    (EuclideanSpace.proj (𝕜 := ℝ) j)
  have hV : Var[brownianTerminal j;ν] = 1 := by
    rw [← covariance_self (measurable_brownianTerminal j).aemeasurable]
    simpa [brownianTerminal, brownianEnd, Matrix.one_apply] using
      vectorBrownian_covariance_eval hB brownianEnd brownianEnd j j
  change HasGaussianLaw (brownianTerminal j) ν at hG
  rw [hG.map_eq_gaussianReal, hV, Real.toNNReal_one]
  exact nullSingletonClass_gaussianReal one_ne_zero


private def removeBrownianTerminalEval {m : ℕ} (a : Fin m)
    (t : UnitTime × Fin m) (p : UnitPath m) : ℝ :=
  brownianEval t.1 t.2 p - (if t.2 = a then (t.1:ℝ) else 0) * brownianTerminal a p

private theorem measurable_removeBrownianTerminalEval {m : ℕ} (a : Fin m)
    (t : UnitTime × Fin m) : Measurable (removeBrownianTerminalEval a t) :=
  (measurable_brownianEval t.1 t.2).sub ((measurable_brownianTerminal a).const_mul _)

private theorem brownianTerminal_and_remainder_gaussian {m : ℕ} {ν : Measure (UnitPath m)}
    (hB : IsVectorBrownianPathLaw 1 ν) (a : Fin m) :
    IsGaussianProcess (Sum.elim (fun _ : Unit => brownianTerminal a)
      (removeBrownianTerminalEval a)) ν := by
  classical
  apply (vectorBrownian_isGaussianProcess hB).of_isGaussianProcess
  intro t
  cases t with
  | inl k =>
    let I : Finset UnitTime := {brownianEnd}
    let T : (I → EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) a).comp
        (ContinuousLinearMap.proj ⟨brownianEnd, by simp [I]⟩)
    exact ⟨I,T,fun _ => rfl⟩
  | inr t =>
    let I : Finset UnitTime := {t.1,brownianEnd}
    let T : (I → EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) t.2).comp
        (ContinuousLinearMap.proj ⟨t.1, by simp [I]⟩) -
      (if t.2 = a then (t.1:ℝ) else 0) •
        ((EuclideanSpace.proj (𝕜 := ℝ) a).comp
          (ContinuousLinearMap.proj ⟨brownianEnd, by simp [I]⟩))
    exact ⟨I,T,fun _ => rfl⟩

/-- A continuous version of a bounded vector path. Outside the continuous-path
set the version is set equal to zero. -/
def asContinuousBrownianPath {m : ℕ} (p : UnitPath m) : C(UnitTime, Fin m → ℝ) := by
  classical
  exact if h : ∀ j, Continuous (fun t : UnitTime => p (t,j)) then
    ⟨fun t j => p (t,j), continuous_pi h⟩ else 0

/-- A version with the linear contribution of one terminal coordinate removed. -/
def removeBrownianTerminal {m : ℕ} (a : Fin m) (p : UnitPath m) :
    C(UnitTime, Fin m → ℝ) := by
  classical
  exact if h : ∀ j, Continuous (fun t : UnitTime => p (t,j)) then
    ⟨fun t j => removeBrownianTerminalEval a (t,j) p, continuous_pi fun j =>
      (h j).sub (by
        by_cases hj : j = a
        · simpa [hj] using
            (continuous_subtype_val.mul_const (brownianTerminal a p))
        · simpa [hj] using (continuous_const : Continuous (fun _ : UnitTime => (0:ℝ))))⟩ else 0

theorem measurable_asContinuousBrownianPath {m : ℕ} :
    Measurable (asContinuousBrownianPath (m := m)) := by
  classical
  apply ContinuousMap.measurable_iff_eval.2
  intro t
  apply Measurable.of_eval
  intro j
  have he : (fun (p : UnitPath m) => asContinuousBrownianPath p t j) =
      {p : UnitPath m | ∀ j, Continuous (fun r : UnitTime => p (r,j))}.piecewise
        (brownianEval t j) 0 := by
    funext p
    by_cases hp : ∀ j, Continuous (fun r : UnitTime => p (r,j)) <;>
      simp [asContinuousBrownianPath, hp, Set.piecewise, brownianEval]
  rw [he]
  exact (measurable_brownianEval t j).piecewise (isClosed_continuousUnitPaths m).measurableSet measurable_const

theorem measurable_removeBrownianTerminal {m : ℕ} (a : Fin m) :
    Measurable (removeBrownianTerminal a) := by
  classical
  apply ContinuousMap.measurable_iff_eval.2
  intro t
  apply Measurable.of_eval
  intro j
  have he : (fun p => removeBrownianTerminal a p t j) =
      {p : UnitPath m | ∀ j, Continuous (fun r : UnitTime => p (r,j))}.piecewise
        (removeBrownianTerminalEval a (t,j)) 0 := by
    funext p
    by_cases hp : ∀ j, Continuous (fun r : UnitTime => p (r,j)) <;>
      simp [removeBrownianTerminal, hp, Set.piecewise]
  rw [he]
  exact (measurable_removeBrownianTerminalEval a (t,j)).piecewise
    (isClosed_continuousUnitPaths m).measurableSet measurable_const

private theorem brownian_eval_comap {Ω : Type*} {m : ℕ}
    (X : Ω → C(UnitTime, Fin m → ℝ)) :
    MeasurableSpace.comap X inferInstance =
      MeasurableSpace.comap (fun w (s : UnitTime × Fin m) => X w s.1 s.2) inferInstance := by
  simp_rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.comap_iSup,
    MeasurableSpace.comap_comp, Function.comp_def]
  change (⨆ s : UnitTime, MeasurableSpace.comap (fun w => X w s) MeasurableSpace.pi) =
    MeasurableSpace.comap (fun w (s : UnitTime × Fin m) => X w s.1 s.2) MeasurableSpace.pi
  simp_rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp,
    Function.comp_def, iSup_prod]

set_option maxHeartbeats 1000000 in
/-- A standard Brownian terminal coordinate is independent of the continuous
vector path after subtracting its linear terminal contribution. -/
theorem brownianTerminal_indep_removeBrownianTerminal {m : ℕ} {ν : Measure (UnitPath m)}
    (hB : IsVectorBrownianPathLaw 1 ν) (a : Fin m) :
    IndepFun (brownianTerminal a) (removeBrownianTerminal a) ν := by
  let _ : IsProbabilityMeasure ν := hB.probability
  have hG := brownianTerminal_and_remainder_gaussian hB a
  have hcov (s : Unit) (t : UnitTime × Fin m) :
      cov[brownianTerminal a, removeBrownianTerminalEval a t; ν] = 0 := by
    have hL := brownianEval_memLp hB brownianEnd a
    have hR := brownianEval_memLp hB t.1 t.2
    unfold removeBrownianTerminalEval brownianTerminal
    rw [covariance_fun_sub_right hL hR (hL.const_mul _), covariance_const_mul_right,
      vectorBrownian_covariance_eval hB, vectorBrownian_covariance_eval hB]
    have hma : min ((brownianEnd:UnitTime):ℝ) (t.1:ℝ) = (t.1:ℝ) :=
      min_eq_right t.1.property.2
    rw [hma]
    by_cases ht : t.2 = a
    · simp [brownianEnd, Matrix.one_apply, ht]
    · simp [brownianEnd, ht, Ne.symm ht]
  have hI := hG.indepFun_of_covariance_eq_zero
    (fun _ => (measurable_brownianTerminal a).aemeasurable)
    (fun t => (measurable_removeBrownianTerminalEval a t).aemeasurable) hcov
  have hJ : IndepFun (brownianTerminal a)
      (fun p t => removeBrownianTerminalEval a t p) ν :=
    hI.comp (measurable_pi_apply ()) measurable_id
  have hÆ : (fun p (t : UnitTime × Fin m) => removeBrownianTerminalEval a t p) =ᵐ[ν]
      (fun p (t : UnitTime × Fin m) => removeBrownianTerminal a p t.1 t.2) := by
    filter_upwards [hB.continuous_paths] with p hp
    funext t
    simp only [removeBrownianTerminal, dite_eq_left hp]
    rfl
  have hK := hJ.congr (Filter.EventuallyEq.rfl) hÆ
  change Indep (MeasurableSpace.comap (brownianTerminal a) inferInstance)
    (MeasurableSpace.comap (removeBrownianTerminal a) inferInstance) ν
  rw [brownian_eval_comap]
  exact hK


/-- An affine readout with an almost surely nonzero coefficient of an independent
non-atomic variable is almost surely different from zero. -/
theorem indep_affine_ne_zero_ae {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {Y : Ω → E}
    (hX : Measurable X) (hY : Measurable Y) (hI : IndepFun X Y P)
    [NullSingletonClass (P.map X)] {a b : E → ℝ}
    (ha : Measurable a) (hb : Measurable b) (hA : ∀ᵐ w ∂P, a (Y w) ≠ 0) :
    ∀ᵐ w ∂P, a (Y w)*X w + b (Y w) ≠ 0 := by
  let R (p : E × ℝ) := a p.1 * p.2 + b p.1
  have hm : MeasurableSet {p | R p ≠ 0} :=
    (measurableSet_eq_fun (((ha.comp measurable_fst).mul measurable_snd).add
      (hb.comp measurable_fst)) measurable_const).compl
  have hA' : ∀ᵐ y ∂P.map Y, a y ≠ 0 :=
    (ae_map_iff hY.aemeasurable (measurableSet_eq_fun ha measurable_const).compl).2 hA
  let _ : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  let _ : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).2 inferInstance
  have hPair : ∀ᵐ p ∂(P.map Y).prod (P.map X), R p ≠ 0 := by
    refine (Measure.ae_prod_iff_ae_ae hm).2 ?_
    filter_upwards [hA'] with y hy
    have hn : ∀ᵐ x ∂P.map X, x ≠ -(b y)/a y := by
      apply ae_iff.2
      simpa only [not_not, Set.ofPred_eq_eq_singleton] using (measure_singleton (μ := P.map X) (-(b y)/a y))
    filter_upwards [hn] with x hx hzero
    apply hx
    apply (eq_div_iff hy).2
    change a y*x+b y=0 at hzero
    linarith only [hzero]
  rw [← hI.symm.map_prod_eq_prod_map_map hY.aemeasurable hX.aemeasurable] at hPair
  exact (ae_map_iff (hY.prodMk hX).aemeasurable hm).1 hPair



def brownianStart : UnitTime := ⟨0, by norm_num [UnitTime]⟩
def brownianMid : UnitTime := ⟨1/2, by norm_num [UnitTime]⟩

theorem asContinuousBrownianPath_apply {m : ℕ} {p : UnitPath m}
    (hp : ∀ j, Continuous (fun t : UnitTime => p (t,j))) (t : UnitTime) (j : Fin m) :
    asContinuousBrownianPath p t j = p (t,j) := by
  simp only [asContinuousBrownianPath, dite_eq_left hp]
  rfl

theorem removeBrownianTerminal_apply {m : ℕ} {p : UnitPath m}
    (hp : ∀ j, Continuous (fun t : UnitTime => p (t,j))) (a j : Fin m) (t : UnitTime) :
    removeBrownianTerminal a p t j =
      p (t,j) - (if j=a then (t:ℝ) else 0)*brownianTerminal a p := by
  simp only [removeBrownianTerminal, dite_eq_left hp]
  rfl

theorem brownianStart_ae_zero {m : ℕ} {ν : Measure (UnitPath m)}
    (hB : IsVectorBrownianPathLaw 1 ν) (a : Fin m) :
    ∀ᵐ p ∂ν, p (brownianStart,a)=0 := by
  let t : Fin 1 → UnitTime := fun _ => brownianStart
  let F := finBrownianEval (m := m) t
  let L (x : EuclideanSpace ℝ (Fin 1 × Fin m)) := x.ofLp (0,a)
  let V := brownianTimeCovariance t ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)
  have hV : V.PosSemidef := (brownianTimeCovariance_posSemidef t).kronecker Matrix.PosSemidef.one
  have hF := hB.gaussian_marginals t
  have hL : Measurable L := (EuclideanSpace.proj (𝕜 := ℝ) (0,a)).continuous.measurable
  have hMap : ν.map (brownianEval (m := m) brownianStart a) = Measure.dirac (0:ℝ) := by
    change ν.map (L ∘ F) = _
    rw [← Measure.map_map hL (measurable_finBrownianEval t)]
    change (ν.map F).map L = _
    rw [show ν.map F = multivariateGaussian 0 V from hF]
    have h := (measurePreserving_eval_multivariateGaussian hV (μ := 0) (i := (0,a))).map_eq
    have hv : V (0,a) (0,a) = 0 := by
      simp [V, t, brownianTimeCovariance, brownianStart, Matrix.kroneckerMap_apply]
    simpa [L,hv,gaussianReal_zero_var] using h
  have h := (ae_map_iff (measurable_brownianEval brownianStart a).aemeasurable
    (measurableSet_singleton (0:ℝ))).1 (show ∀ᵐ p ∂ν.map (brownianEval brownianStart a), p = 0 by
      rw [hMap]
      simp)
  exact h

theorem brownianMid_bridge_ne_zero_ae {m : ℕ} {ν : Measure (UnitPath m)}
    (hB : IsVectorBrownianPathLaw 1 ν) (a : Fin m) :
    ∀ᵐ p ∂ν, p (brownianMid,a) - (1/2:ℝ)*brownianTerminal a p ≠ 0 := by
  let _ : IsProbabilityMeasure ν := hB.probability
  let f := removeBrownianTerminalEval a (brownianMid,a)
  have hG : HasGaussianLaw f ν :=
    (brownianTerminal_and_remainder_gaussian hB a).hasGaussianLaw_eval (Sum.inr (brownianMid,a))
  have hL := brownianEval_memLp hB brownianMid a
  have hR := brownianEval_memLp hB brownianEnd a
  have hVar : Var[f;ν] = 1/4 := by
    rw [← covariance_self hG.aemeasurable]
    have hf : f = fun p => brownianEval brownianMid a p - (1/2:ℝ)*brownianEval brownianEnd a p := by
      funext p
      simp [f,removeBrownianTerminalEval,brownianTerminal,brownianMid]
    rw [hf, covariance_fun_sub_fun_sub hL (hR.const_mul _) hL (hR.const_mul _)]
    simp only [covariance_const_mul_left, covariance_const_mul_right, vectorBrownian_covariance_eval hB]
    norm_num [brownianMid,brownianEnd, Matrix.one_apply, min_def]
  let _ : NullSingletonClass (ν.map f) := by
    rw [hG.map_eq_gaussianReal, hVar]
    exact nullSingletonClass_gaussianReal ((Real.toNNReal_pos.2 (by norm_num : (0:ℝ)<1/4)).ne')
  have hne : ∀ᵐ p ∂ν, f p ≠ 0 := by
    apply (ae_map_iff hG.aemeasurable (measurableSet_singleton (0:ℝ)).compl).1
    apply ae_iff.2
    simp
  simpa [f,removeBrownianTerminalEval,brownianEval,brownianMid] using hne


end Hansen_METRICS.Ch16
