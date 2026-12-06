import Hansen_METRICS.Ch16.TimeSeriesModels
import Mathlib.MeasureTheory.Measure.LevyConvergence

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix RealInnerProductSpace

namespace Hansen_METRICS.Ch16

/-- A linear image of a centered multivariate normal has the transformed covariance. -/
theorem multivariateGaussian_zero_map_matrix {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (A : Matrix κ ι ℝ) :
    (multivariateGaussian 0 S).map (Matrix.toEuclideanLin A).toContinuousLinearMap =
      multivariateGaussian 0 (A*S*Aᵀ) := by
  let L := (Matrix.toEuclideanLin A).toContinuousLinearMap
  change (multivariateGaussian 0 S).map L = _
  have hC : (A*S*Aᵀ).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hS.mul_mul_conjTranspose_same A
  apply Measure.ext_of_charFun
  funext t
  have hChar : charFun ((multivariateGaussian 0 S).map L) t =
      charFun (multivariateGaussian 0 S) (L.adjoint t) := by
    rw [charFun_apply, charFun_apply, integral_map L.continuous.measurable.aemeasurable (by fun_prop)]
    apply integral_congr_ae
    filter_upwards with x
    simp only [ContinuousLinearMap.adjoint_inner_right]
  rw [hChar, charFun_multivariateGaussian hS, charFun_multivariateGaussian hC]
  have hAdj : L.adjoint = (Matrix.toEuclideanLin Aᵀ).toContinuousLinearMap := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      LinearMap.adjoint_toContinuousLinearMap]
  have hv : (L.adjoint t).ofLp = Aᵀ *ᵥ t.ofLp := by
    rw [hAdj]
    rfl
  have hId : (Aᵀ *ᵥ t.ofLp) ⬝ᵥ S *ᵥ (Aᵀ *ᵥ t.ofLp) =
      t.ofLp ⬝ᵥ (A*S*Aᵀ) *ᵥ t.ofLp := by
    calc
      _ = (t.ofLp ᵥ* A) ⬝ᵥ S *ᵥ (Aᵀ *ᵥ t.ofLp) :=
        congrArg (fun v => v ⬝ᵥ S *ᵥ (Aᵀ *ᵥ t.ofLp)) (Matrix.mulVec_transpose A t.ofLp)
      _ = t.ofLp ⬝ᵥ A *ᵥ S *ᵥ (Aᵀ *ᵥ t.ofLp) :=
        (Matrix.dotProduct_mulVec t.ofLp A (S *ᵥ (Aᵀ *ᵥ t.ofLp))).symm
      _ = _ := by rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, hv, hId]

/-- Centered multivariate Gaussian laws converge weakly as their covariance
matrices converge within the positive semidefinite cone. -/
theorem tendsto_multivariateGaussian_zero_covariance {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : ℕ → Matrix ι ι ℝ} {T : Matrix ι ι ℝ}
    (hS : ∀ n, (S n).PosSemidef) (hT : T.PosSemidef)
    (h : Tendsto S atTop (𝓝 T)) :
    Tendsto (fun n => (⟨multivariateGaussian 0 (S n), inferInstance⟩ :
        ProbabilityMeasure (EuclideanSpace ℝ ι))) atTop
      (@nhds (ProbabilityMeasure (EuclideanSpace ℝ ι)) inferInstance ⟨multivariateGaussian 0 T, inferInstance⟩) := by
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro t
  have hcont : Continuous (fun A : Matrix ι ι ℝ => Complex.exp (-(((t.ofLp ⬝ᵥ A *ᵥ t.ofLp : ℝ) : ℂ) / 2))) := by
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  have hlim := hcont.continuousAt.tendsto.comp h
  change Tendsto (fun n => Complex.exp (-(((t.ofLp ⬝ᵥ S n *ᵥ t.ofLp : ℝ) : ℂ) / 2))) atTop
    (𝓝 (Complex.exp (-(((t.ofLp ⬝ᵥ T *ᵥ t.ofLp : ℝ) : ℂ) / 2)))) at hlim
  simpa only [ProbabilityMeasure.coe_mk, charFun_multivariateGaussian (hS _), charFun_multivariateGaussian hT,
    inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub] using hlim

end Hansen_METRICS.Ch16

