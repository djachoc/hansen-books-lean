import Hansen_PSE.Ch15.DefsAndFixedWeight
import Hansen_PSE.Ch15.ChiSqIdentities
import Hansen_PSE.Ch15.SteinAndJamesStein
import Hansen_PSE.Ch15.PositivePartDominance
import Hansen_PSE.Ch15.PositivePartExactRisk

/-!
PSE Chapter 15: Shrinkage Estimation.

Re-exports all formalized results for Chapter 15 of Hansen (2022), *Probability and Statistics
for Economists*:
(1) `Hansen_PSE.Ch15.DefsAndFixedWeight`: `Assumption15_1`, `result_15_2_weighted_bias_variance`,
  `theorem_15_1`, `result_15_3_fixed_weight_shrinkage_risk`, `theorem_15_2`.
(2) `Hansen_PSE.Ch15.ChiSqIdentities`: `result_15_9_inverse_central_chi_square_moment`,
  `theorem_15_5`, `result_15_9_noncentral_chi_square_density`.
(3) `Hansen_PSE.Ch15.SteinAndJamesStein`: `theorem_15_4`, `theorem_15_3`.
(4) `Hansen_PSE.Ch15.PositivePartDominance`: `theorem_15_6`.
(5) `Hansen_PSE.Ch15.PositivePartExactRisk`: `theorem_15_7`.
-/
