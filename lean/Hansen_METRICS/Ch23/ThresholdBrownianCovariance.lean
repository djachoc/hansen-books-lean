import Hansen_METRICS.Ch23.ThresholdBrownianCarrier
import Mathlib.LinearAlgebra.SesquilinearForm.Star

/-!
Gaussian finite-dimensional laws of the compact Brownian score.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set AsymptoticStatistics.EmpiricalProcess
open scoped ENNReal NNReal Matrix

namespace Hansen_METRICS.Ch23

set_option maxHeartbeats 600000 in
private theorem threshold_gaussian_marginal_of_crossMoments {Ω I : Type*}
    [MeasurableSpace Ω] [Fintype I] [DecidableEq I]
    {μ : Measure Ω} {Z : Ω → EuclideanSpace ℝ I} (hZ : HasGaussianLaw Z μ)
    {V : Matrix I I ℝ}
    (hMean : ∀ i, ∫ ω, (Z ω).ofLp i ∂μ = 0)
    (hCross : ∀ i j, ∫ ω, (Z ω).ofLp i * (Z ω).ofLp j ∂μ = V i j) :
    μ.map Z = multivariateGaussian 0 V := by
  have := hZ.isProbabilityMeasure
  have := hZ.isGaussian_map
  let b := (EuclideanSpace.basisFun I ℝ).toBasis
  have hInner (i : I) (x : EuclideanSpace ℝ I) : inner ℝ (b i) x = x.ofLp i := by
    simp [b, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
      EuclideanSpace.inner_single_left]
  have hME (i : I) : AEStronglyMeasurable (fun x : EuclideanSpace ℝ I => x.ofLp i) (μ.map Z) :=
    (EuclideanSpace.proj i).continuous.aestronglyMeasurable
  have hm (i : I) : ∫ x : EuclideanSpace ℝ I, x.ofLp i ∂μ.map Z = 0 := by
    rw [integral_map hZ.aemeasurable (hME i)]
    exact hMean i
  have hmem (i : I) : MemLp (fun x : EuclideanSpace ℝ I => x.ofLp i) 2 (μ.map Z) :=
    (IsGaussian.hasGaussianLaw_id.map (EuclideanSpace.proj i)).memLp_two
  have hc (i j : I) : covariance (fun x : EuclideanSpace ℝ I => x.ofLp i)
      (fun x : EuclideanSpace ℝ I => x.ofLp j) (μ.map Z) = V i j := by
    rw [covariance_eq_sub (hmem i) (hmem j), hm i, hm j, zero_mul, sub_zero,
      integral_map hZ.aemeasurable ((hME i).mul (hME j))]
    exact hCross i j
  have hV : V.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    constructor
    · ext i j
      rw [Matrix.conjTranspose_apply, star_trivial, ← hCross j i, ← hCross i j]
      simp only [mul_comm]
    · intro x
      let v (i : I) (ω : Ω) := x i * (Z ω).ofLp i
      have hi (i : I) : MemLp (v i) 2 μ :=
        ((hZ.map (EuclideanSpace.proj i)).memLp_two).const_mul _
      have hint (i j : I) : Integrable (fun ω => v i ω * v j ω) μ :=
        (hi i).integrable_mul (hi j)
      have hsingle (i j : I) : x i * (V i j * x j) = ∫ ω, v i ω * v j ω ∂μ := by
        have hfun (ω : Ω) : v i ω * v j ω = (x i*x j) * ((Z ω).ofLp i * (Z ω).ofLp j) := by
          dsimp only [v]
          ring
        simp_rw [hfun]
        rw [integral_const_mul, hCross]
        ring
      have hsum : (∑ i, ∑ j, ∫ ω, v i ω * v j ω ∂μ) =
          ∫ ω, ∑ i, ∑ j, v i ω * v j ω ∂μ := by
        rw [integral_finsetSum]
        · exact Finset.sum_congr rfl fun i _ =>
            (integral_finsetSum _ (fun j _ => hint i j)).symm
        · exact fun i _ => integrable_finsetSum _ (fun j _ => hint i j)
      have hQuad : star x ⬝ᵥ (V *ᵥ x) = ∫ ω, (∑ i, v i ω)^2 ∂μ := by
        simp only [star_trivial, Matrix.mulVec, dotProduct, Finset.mul_sum]
        simp_rw [hsingle, hsum, pow_two, Finset.sum_mul, Finset.mul_sum]
      rw [hQuad]
      exact integral_nonneg (fun _ => sq_nonneg _)
  apply IsGaussian.ext
  · change (∫ x : EuclideanSpace ℝ I, x ∂μ.map Z) = ∫ x : EuclideanSpace ℝ I, x ∂multivariateGaussian 0 V
    rw [integral_id_multivariateGaussian]
    apply PiLp.ext
    intro i
    change (EuclideanSpace.proj i) (∫ x : EuclideanSpace ℝ I, x ∂μ.map Z) = 0
    have hi : Integrable (id : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (μ.map Z) :=
      IsGaussian.integrable_id
    exact (ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj i) hi).symm.trans (hm i)
  · rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_basis b fun i j => ?_
    rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
      covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
      covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id]
    simp_rw [hInner]
    rw [covariance_eval_multivariateGaussian hV]
    exact hc i j

set_option backward.isDefEq.respectTransparency.types false in
/-- ECON Result (23.7 asymptotic distribution of threshold F statistic). A scaled Brownian motion started at the left endpoint gives the compact
marked-score Gaussian limit law and has uniformly continuous sample paths. -/
theorem threshold_brownian_covariance_law {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W μ) (lo hi σ : ℝ) :
    ∃ Y : Ω → LinfT (Icc lo hi), AEMeasurable Y μ ∧
      (∀ᵐ ω ∂μ, ∀ t : Icc lo hi, Y ω t = σ * W (Real.toNNReal (t.val-lo)) ω) ∧
      (∀ᵐ z ∂μ.map Y, UniformContinuous (fun t : Icc lo hi => z t)) ∧
      ∀ {k : ℕ} (t : Fin k → Icc lo hi),
        (μ.map Y).map (finiteCoordinateProjection t) =
          multivariateGaussian 0 (finiteCovariance
            (fun s u : Icc lo hi => (min s.val u.val - lo) * σ^2) t) := by
  classical
  obtain ⟨Y, hYm, hAgree, hUC⟩ := threshold_brownian_carrier hW lo hi σ
  refine ⟨Y, hYm, hAgree, hUC, ?_⟩
  intro k t
  let p := finiteCoordinateProjection t
  let time (i : Fin k) := Real.toNNReal ((t i).val-lo)
  let I := Finset.univ.image time
  let L : (I → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x => WithLp.toLp 2 (fun i => σ * x ⟨time i, by simp [I]⟩)
        map_add' := fun x y => by apply PiLp.ext; intro i; dsimp; ring
        map_smul' := fun c x => by apply PiLp.ext; intro i; dsimp; ring }
  let w (i : Fin k) (ω : Ω) := σ * W (time i) ω
  have hAgree' : ∀ᵐ ω ∂μ, ∀ i : Fin k, (p (Y ω)).ofLp i = w i ω := by
    filter_upwards [hAgree] with ω hω i
    change Y ω (t i) = _
    exact hω (t i)
  have hG : HasGaussianLaw (p ∘ Y) μ := by
    apply ((hW.toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw I).map L).congr
    filter_upwards [hAgree'] with ω hω
    apply PiLp.ext
    intro i
    exact (hω i).symm
  rw [AEMeasurable.map_map_of_aemeasurable p.continuous.measurable.aemeasurable hYm]
  apply threshold_gaussian_marginal_of_crossMoments hG
  · intro i
    trans ∫ ω, w i ω ∂μ
    · exact integral_congr_ae (hAgree'.mono fun ω h => h i)
    · rw [show w i = (fun ω => σ * W (time i) ω) from rfl,
        integral_const_mul, hW.toIsPreBrownianReal.integral_eval, mul_zero]
  · intro i j
    trans ∫ ω, w i ω * w j ω ∂μ
    · exact integral_congr_ae (hAgree'.mono fun ω h => congrArg₂ HMul.hMul (h i) (h j))
    have hw (i : Fin k) : MemLp (W (time i)) 2 μ :=
      (hW.toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw_eval _).memLp_two
    have hm (i : Fin k) : ∫ ω, w i ω ∂μ = 0 := by
      simp only [w, integral_const_mul, hW.toIsPreBrownianReal.integral_eval, mul_zero]
    rw [← show covariance (w i) (w j) μ = (∫ ω, w i ω * w j ω ∂μ) by
      rw [covariance_eq_sub ((hw i).const_mul σ) ((hw j).const_mul σ), hm, hm, zero_mul, sub_zero]
      rfl]
    simp only [w, covariance_const_mul_left, covariance_const_mul_right,
      hW.toIsPreBrownianReal.covariance_fun_eval, finiteCovariance, time]
    push_cast
    rw [Real.coe_toNNReal _ (sub_nonneg.mpr (t i).property.1),
      Real.coe_toNNReal _ (sub_nonneg.mpr (t j).property.1), min_sub_sub_right]
    ring

end Hansen_METRICS.Ch23
