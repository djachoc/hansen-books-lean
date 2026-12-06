import Hansen_PSE.Ch10.BasicAndScore
import Hansen_PSE.Ch10.KullbackLeibler
import Hansen_PSE.Ch10.HessianAndCramerRao
import Hansen_PSE.Ch10.ConsistencyAndClassical
import Hansen_PSE.Ch10.AsymptoticNormalityAndVariance

/-!
Chapter 10: Maximum Likelihood Estimation.

Re-exports all 23 theorems and results of Chapter 10 of Hansen (2022),
*Probability and Statistics for Economists*:
* `Hansen_PSE.Ch10.BasicAndScore`: `theorem_10_1`, `theorem_10_2`,
  `result_10_4_likelihood_analog_principle`, `theorem_10_3`,
  `result_10_7_score_at_interior_maximum`, `theorem_10_4`.
* `Hansen_PSE.Ch10.KullbackLeibler`: `theorem_10_12`, `theorem_10_13`, `theorem_10_14`.
* `Hansen_PSE.Ch10.HessianAndCramerRao`: `result_10_7_expected_single_observation`,
  `theorem_10_15`, `theorem_10_5`, `theorem_10_6`, `theorem_10_7`.
* `Hansen_PSE.Ch10.ConsistencyAndClassical`:
  `result_10_18_consistency_pseudo_true_parameter`, `theorem_10_8`,
  `result_10_13_first_order_likelihood_expansion`,
  `result_10_13_classical_mle_normal_approximation`.
* `Hansen_PSE.Ch10.AsymptoticNormalityAndVariance`: `theorem_10_16`, `theorem_10_9`,
  `theorem_10_10`, `theorem_10_17`, `theorem_10_11`.
-/
