import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! # ECON Chapter 28: Focused Information Criterion -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open ProbabilityTheory MeasureTheory
open scoped Matrix ProbabilityTheory InnerProductSpace

noncomputable section

namespace Hansen_METRICS.Ch28

/-- ECON Result (28.14 heuristic asymptotic motivation of FIC).
In the Gaussian limit experiment, the expected squared focused error with the
twice-variance correction is the squared local bias minus the variance. -/
theorem result_28_14_heuristic_asymptotic_motivation_fic {K q : ℕ}
    (V : Matrix (Fin K) (Fin K) ℝ) (hV : V.PosDef)
    (R : Matrix (Fin K) (Fin q) ℝ) (hR : (Rᵀ * V * R).PosDef)
    (G : Fin K → ℝ) (ω δ : Fin q → ℝ) :
    let P := V * R * (Rᵀ * V * R)⁻¹ * Rᵀ
    let τSq := G ⬝ᵥ (P * V) *ᵥ G
    (∫ z : EuclideanSpace ℝ (Fin K), (G ⬝ᵥ P *ᵥ z + ω ⬝ᵥ δ) ^ 2
      ∂multivariateGaussian 0 V) - 2 * τSq = (ω ⬝ᵥ δ) ^ 2 - τSq := by
  let S := Rᵀ * V * R
  let T := V * R * S⁻¹
  let P := T * Rᵀ
  let ν := multivariateGaussian (0 : EuclideanSpace ℝ (Fin K)) V
  let τSq := G ⬝ᵥ (P * V) *ᵥ G
  let b := ω ⬝ᵥ δ
  have hS : S.PosDef := hR
  have hSd : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit
  have hVt : Vᵀ = V := hV.isHermitian.isSymm.eq
  have hSt : (S⁻¹)ᵀ = S⁻¹ := hS.inv.isHermitian.isSymm.eq
  have hTt : Tᵀ = S⁻¹ * Rᵀ * V := by
    simp only [T, Matrix.transpose_mul, hVt, hSt, Matrix.mul_assoc]
  have hPV : P * V * Pᵀ = P * V := by
    calc
      P * V * Pᵀ = T * S * Tᵀ := by
        simp only [P, S, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = V * R * Tᵀ := by
        unfold T
        rw [Matrix.mul_assoc (V * R), Matrix.nonsing_inv_mul _ hSd, Matrix.mul_one]
      _ = P * V := by rw [hTt]; simp only [P, T, Matrix.mul_assoc]
  let u : EuclideanSpace ℝ (Fin K) := WithLp.toLp 2 (Pᵀ *ᵥ G)
  let C := innerSL ℝ u
  have hPoint (z : EuclideanSpace ℝ (Fin K)) : C z = G ⬝ᵥ P *ᵥ z := by
    change ⟪u, z⟫_ℝ = _
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, u, Matrix.mulVec_transpose,
      Matrix.dotProduct_mulVec]
    exact dotProduct_comm _ _
  have hMean : (∫ z, C z ∂ν) = 0 := by
    rw [C.integral_comp_id_comm IsGaussian.integrable_id, integral_id_multivariateGaussian, map_zero]
  have hC2 : MemLp C 2 ν := C.comp_memLp' IsGaussian.memLp_two_id
  have hVar : Var[C; ν] = τSq := by
    rw [← covariance_self hC2.aemeasurable]
    change cov[fun z => ⟪u, z⟫_ℝ, fun z => ⟪u, z⟫_ℝ; ν] = τSq
    rw [← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
      covarianceBilin_multivariateGaussian hV.posSemidef]
    change (Pᵀ *ᵥ G) ⬝ᵥ V *ᵥ (Pᵀ *ᵥ G) = _
    calc
      _ = G ⬝ᵥ P *ᵥ (V *ᵥ (Pᵀ *ᵥ G)) := by
        rw [Matrix.dotProduct_mulVec G P, Matrix.mulVec_transpose]
      _ = τSq := by rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hPV]
  have hSecond : (∫ z, (C z) ^ 2 ∂ν) = τSq :=
    (variance_of_integral_eq_zero hC2.aemeasurable hMean).symm.trans hVar
  have hLin : Integrable (fun z => 2 * b * C z) ν :=
    (hC2.integrable (by norm_num)).const_mul _
  have hSum := integral_add (hC2.integrable_sq.add hLin) (integrable_const (b ^ 2))
  simp only [Pi.add_apply] at hSum
  have hShift : (∫ z, (C z + b) ^ 2 ∂ν) = τSq + b ^ 2 := by
    simp_rw [show ∀ x : ℝ, (x + b) ^ 2 = x ^ 2 + 2 * b * x + b ^ 2 by
      intro x; ring]
    rw [hSum, integral_add hC2.integrable_sq hLin, integral_const_mul, hMean,
      mul_zero, add_zero, hSecond, integral_const, probReal_univ, one_smul]
  change (∫ z : EuclideanSpace ℝ (Fin K), (G ⬝ᵥ P *ᵥ z + b) ^ 2 ∂ν) -
    2 * τSq = b ^ 2 - τSq
  simp_rw [← hPoint, hShift]
  ring

end Hansen_METRICS.Ch28
