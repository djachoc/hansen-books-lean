import Hansen_METRICS.Ch08.FiniteSampleCLSAndMD
import Hansen_METRICS.Ch08.AsymptoticMDAndNonlinear

/-!
ECON Chapter 8: Restricted Estimation.

Barrel module exporting all 26 formalized declarations of Chapter 8 of Bruce E. Hansen (2022),
*Econometrics*, in `namespace Hansen_METRICS.Ch08`.
(1) `Hansen_METRICS.Ch08.FiniteSampleCLSAndMD`, Sections 8.1-8.5 (`result_8_2_closed_form_cls_estimator`,
  `result_8_3_cls_exclusion_restriction`, `theorem_8_1`..`theorem_8_5`,
  `result_8_4_finite_sample_hausman_equality`, `result_8_5_cls_minimum_distance`,
  `result_8_5_minimum_distance_solution`).
(2) `Hansen_METRICS.Ch08.AsymptoticMDAndNonlinear`, Sections 8.6-8.15 (`Assumption8_1`, `Assumption8_2`,
  `theorem_8_6`..`theorem_8_9`, `result_8_9_exclusion_restriction_variances`,
  `result_8_9_cls_variance_homoskedastic_exclusion`,
  `result_8_9_variance_reversal_heteroskedasticity`, `result_8_11_asymptotic_hausman_equality`,
  `result_8_13_probability_limit_misspecified_restriction`,
  `result_8_13_asymptotic_normality_fixed_misspecification`,
  `result_8_13_minimum_distance_local_misspecification`, `Assumption8_3`, `theorem_8_10`,
  `result_8_15_inequality_constraint_boundary`).
-/
