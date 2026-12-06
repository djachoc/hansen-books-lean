import Hansen_METRICS.Ch29.PartialLinearCore
import Hansen_PSE.Common.StochasticOrder
import Mathlib.Probability.StrongLaw

/-! The Gaussian ratio transfer shared by the same-sample and cross-fitted estimators. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open Hansen_PSE.Common
open scoped Topology NNReal

namespace Hansen_METRICS.Ch29

/-- The oracle treatment quadratic norm converges along both full and equal-fold sample sizes. -/
theorem partialLinear_oracle_jacobian {Ω Ζ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ζ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p N : ℕ → ℕ} {Z : ℕ → Ω → Ζ}
    {e V : Ζ → ℝ} {x : ∀ n, Ζ → EuclideanSpace ℝ (Fin (p n))}
    {β γ : ∀ n, EuclideanSpace ℝ (Fin (p n))} {θ c : ℝ} {σ2 : ℝ≥0}
    (hModel : PartialLinearSample μ p Z e V x β γ θ c σ2) (hN : Tendsto N atTop atTop) :
    TendstoInMeasure μ
      (fun n ω => (N n : ℝ)⁻¹ * ∑ i ∈ Finset.range (N n), (V (Z i ω))^2)
      atTop (fun _ => ∫ ω, (V (Z 0 ω))^2 ∂μ) := by
  let g : Ζ → ℝ := fun z => (V z)^2
  let W : ℕ → Ω → ℝ := fun i => g ∘ Z i
  have hg : Measurable g := hModel.treatment_error_measurable.pow_const 2
  have hW (i : ℕ) : Measurable (W i) := hg.comp (hModel.sample_measurable i)
  have hInd : iIndepFun W μ := hModel.independent.comp (fun _ => g) (fun _ => hg)
  have hLaw (i : ℕ) : IdentDistrib (W i) (W 0) μ μ := (hModel.identical i).comp hg
  have hStrong := strong_law_ae W hModel.treatment_square.integrable_sq
    (fun _ _ hij => hInd.indepFun hij) hLaw
  refine tendstoInMeasure_of_tendsto_ae (fun n => ?_) ?_
  · exact ((Finset.measurable_sum _ fun i _ => hW i).const_mul _).aestronglyMeasurable
  · filter_upwards [hStrong] with ω hω
    simpa only [W, g, Function.comp_def, smul_eq_mul] using hω.comp hN

/-- A Gaussian numerator and an asymptotically positive denominator give the scaled Gaussian law. -/
theorem gaussian_ratio_limit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U D : ℕ → Ω → ℝ} {V : ℝ≥0} {b : ℝ} (hb : 0 < b)
    (hU : TendstoInDistribution U atTop id (fun _ => P) (gaussianReal 0 V))
    (hD : TendstoInMeasure P D atTop (fun _ => b)) (hDm : ∀ n, AEMeasurable (D n) P) :
    TendstoInDistribution (fun n ω => U n ω / D n ω) atTop id (fun _ => P)
      (gaussianReal 0 (V / NNReal.mk (b^2) (sq_nonneg b))) := by
  let f : ℝ × ℝ → ℝ := fun u => u.1 / u.2
  have hf : Measurable f := measurable_fst.div measurable_snd
  have hfc (u : ℝ) : ContinuousAt f (u, b) :=
    continuous_fst.continuousAt.div continuous_snd.continuousAt hb.ne'
  have hJoint := hU.prodMk_of_tendstoInMeasure_const U D id hD hDm
  have hQ := tendstoInDistribution_comp_of_ae_continuousAt hJoint hf (Eventually.of_forall hfc)
  have hMap : (gaussianReal 0 V).map (fun z => f (z, b)) =
      gaussianReal 0 (V / NNReal.mk (b^2) (sq_nonneg b)) := by
    simpa only [f, zero_div] using (gaussianReal_map_div_const (μ := 0) (v := V) b)
  refine ⟨hQ.forall_aemeasurable, aemeasurable_id, ?_⟩
  have hPr : IsProbabilityMeasure ((gaussianReal 0 V).map (fun z => f (z, b))) :=
    (Measure.isProbabilityMeasure_map_iff hQ.aemeasurable_limit).2 inferInstance
  have hEq : (⟨(gaussianReal 0 V).map (fun z => f (z, b)), hPr⟩ : ProbabilityMeasure ℝ) =
      ⟨(gaussianReal 0 (V / NNReal.mk (b^2) (sq_nonneg b))).map id, inferInstance⟩ :=
    Subtype.ext (by simpa only [Measure.map_id] using hMap)
  rw [← hEq]
  exact hQ.tendsto

/-- An estimated score asymptotically equivalent to the oracle score yields the partially linear ratio limit. -/
theorem partialLinear_ratio_of_oracle {Ω Ζ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ζ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p N : ℕ → ℕ} {Z : ℕ → Ω → Ζ}
    {e V : Ζ → ℝ} {x : ∀ n, Ζ → EuclideanSpace ℝ (Fin (p n))}
    {β γ : ∀ n, EuclideanSpace ℝ (Fin (p n))} {θ c : ℝ} {σ2 : ℝ≥0}
    (hModel : PartialLinearSample μ p Z e V x β γ θ c σ2) (hN : Tendsto N atTop atTop)
    {U D : ℕ → Ω → ℝ} (hUm : ∀ n, AEMeasurable (U n) μ)
    (hDm : ∀ n, AEMeasurable (D n) μ)
    (hDiff : TendstoInMeasure μ
      (U - fun n ω => (Real.sqrt (N n))⁻¹ * ∑ i ∈ Finset.range (N n), V (Z i ω) * e (Z i ω))
      atTop 0)
    (hD : TendstoInMeasure μ D atTop (fun _ => ∫ ω, V (Z 0 ω)^2 ∂μ)) :
    TendstoInDistribution (fun n ω => U n ω / D n ω) atTop id (fun _ => μ)
      (gaussianReal 0 (partialLinearLimitVariance μ Z e V)) := by
  let O (n : ℕ) (ω : Ω) :=
    (Real.sqrt (N n))⁻¹ * ∑ i ∈ Finset.range (N n), V (Z i ω) * e (Z i ω)
  let v := (∫ ω, (V (Z 0 ω) * e (Z 0 ω))^2 ∂μ).toNNReal
  let b := ∫ ω, V (Z 0 ω)^2 ∂μ
  let bd := NNReal.mk (b^2) (sq_nonneg b)
  have hCLT := partialLinearIdealScoreCLT hModel
  have hO : TendstoInDistribution O atTop id (fun _ => μ) (gaussianReal 0 v) :=
    ⟨fun n => hCLT.forall_aemeasurable (N n), hCLT.aemeasurable_limit, hCLT.tendsto.comp hN⟩
  have hU := tendstoInDistribution_of_tendstoInMeasure_sub U id hO hDiff hUm
  have hQ := gaussian_ratio_limit hModel.treatment_nonzero hU hD hDm
  have hv : v / bd = partialLinearLimitVariance μ Z e V := by
    apply NNReal.eq
    simp only [NNReal.coe_div, bd, NNReal.coe_mk, v,
      Real.coe_toNNReal _ (integral_nonneg fun _ => sq_nonneg _)]
    rfl
  rw [← hv]
  exact hQ

end Hansen_METRICS.Ch29
