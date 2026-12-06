import Hansen_METRICS.Ch20.SeriesGaussianCouplingReadout

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix MatrixOrder ENNReal InnerProductSpace

namespace Hansen_METRICS.Ch20

/-- ECON Result (20.21 Gaussian strong approximation for series process).
The squared coupling rate is precisely the square of the Lindeberg
third-moment rate times dimension and the cube of the required precision. -/
theorem series_third_moment_coupling_rate {k : ℕ → ℕ} (ζ : ℕ → ℝ) (hζ : ∀ n, 0 ≤ ζ n)
    (hRate : Tendsto (fun n =>
      (ζ n)^2 * (k n : ℝ)^4 * (Real.log (k n : ℝ))^3 / n) atTop (𝓝 0)) :
    Tendsto (fun n => ζ n * (k n : ℝ)^2 * (Real.sqrt (Real.log (k n : ℝ)))^3 /
      Real.sqrt n) atTop (𝓝 0) := by
  have hS := Real.continuous_sqrt.continuousAt (x := 0) |>.tendsto.comp hRate
  rw [Real.sqrt_zero] at hS
  refine hS.congr fun n => ?_
  have hlog : 0 ≤ Real.log (k n : ℝ) := by
    by_cases h : k n = 0
    · simp [h]
    exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)
  have hp : Real.sqrt (Real.log (k n : ℝ) ^ 3) =
      (Real.sqrt (Real.log (k n : ℝ))) ^ 3 := by
    apply (Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)).mpr
    rw [← mul_pow, Real.mul_self_sqrt hlog]
  simp only [Function.comp_apply]
  rw [Real.sqrt_div (show 0 ≤ (ζ n)^2 * (k n : ℝ)^4 * Real.log (k n : ℝ)^3 by positivity),
    Real.sqrt_mul (show 0 ≤ (ζ n)^2 * (k n : ℝ)^4 by positivity), Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (hζ n), show (k n : ℝ)^4 = ((k n : ℝ)^2)^2 by ring, Real.sqrt_sq (sq_nonneg _), hp]

/-- ECON Result (20.21 Gaussian strong approximation for series process).
A linear image of the identity-covariance Gaussian has covariance A Aᵀ. -/
theorem series_map_standardGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) :
    (multivariateGaussian (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ)).map
      (Matrix.toEuclideanCLM (𝕜 := ℝ) A) =
      multivariateGaussian 0 (A * Aᵀ) := by
  rw [multivariateGaussian_zero_one]
  have hA : (A * Aᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose A
  apply IsGaussian.ext
  · simp only [id_eq, integral_id_multivariateGaussian]
    rw [ContinuousLinearMap.integral_id_map]
    · simp
    · exact IsGaussian.integrable_id
  ext x y
  rw [covarianceBilin_map, covarianceBilin_stdGaussian, innerSL_apply_apply,
    covarianceBilin_multivariateGaussian hA, ← Matrix.inner_toEuclideanCLM]
  have hstar : ContinuousLinearMap.adjoint (Matrix.toEuclideanCLM (𝕜 := ℝ) A) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) Aᵀ := by
    change star (Matrix.toEuclideanCLM (𝕜 := ℝ) A) = _
    rw [← map_star, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.mul_def, hstar, ← map_mul]
  exact IsGaussian.memLp_two_id

end Hansen_METRICS.Ch20
