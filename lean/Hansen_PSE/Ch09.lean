import Hansen_PSE.Ch09.EdgeworthSmoothFunction
import Hansen_PSE.Ch09.LindebergAndMultivariate
import Hansen_PSE.Ch09.UniformIntegrabilityAndMoments
import Hansen_PSE.Ch09.HermiteAndCornishFisher
import Hansen_PSE.Ch09.EdgeworthSampleMean
import Hansen_PSE.Ch09.EdgeworthStudentized

/-!
PSE Chapter 9: Advanced Asymptotic Theory.

Re-exports the Lean 4 formalizations of the proved results from Chapter 9 of
Bruce E. Hansen (2022), *Probability and Statistics for Economists*:

* `Hansen_PSE.Ch09.LindebergAndMultivariate`: `theorem_9_1`,
  `result_9_2_lyapunov_condition_implies_clt`, `result_9_2_moment_variance_bounds_imply`,
  `theorem_9_2`, `theorem_9_3`, `theorem_9_4`, `theorem_9_5`.
* `Hansen_PSE.Ch09.UniformIntegrabilityAndMoments`:
  `result_9_5_weak_law_uniform_integrability`, `theorem_9_6`,
  `result_9_5_uniform_square_integrability`, `theorem_9_7`, `theorem_9_8`, `theorem_9_9`,
  `theorem_9_10`, `result_9_11_expectation_equality`.
* `Hansen_PSE.Ch09.HermiteAndCornishFisher`: `result_9_8_gaussian_hermite_transform`,
  `result_9_9_normal_approximation_errors_t`, `theorem_9_13`, `theorem_9_14`.
* `Hansen_PSE.Ch09.EdgeworthSampleMean`: `result_9_8_edgeworth_expansion_sample_mean`
  (two-term `o(n⁻¹)` uniform Edgeworth expansion of the sample mean).

* `Hansen_PSE.Ch09.EdgeworthSmoothFunction`: `theorem_9_11`, the uniform two-term expansion
  for a smooth function of an iid sample mean.
* `Hansen_PSE.Ch09.EdgeworthStudentized`: `theorem_9_12`, the studentized expansion with
  the sample covariance divisor `n - 1`.
-/
