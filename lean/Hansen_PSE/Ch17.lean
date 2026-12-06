import Hansen_PSE.Ch17.KernelBasicsAndBiasVariance
import Hansen_PSE.Ch17.IMSEAndEpanechnikov
import Hansen_PSE.Ch17.NormalReferenceAndRoughness
import Hansen_PSE.Ch17.PilotBandwidthOffDiag
import Hansen_PSE.Ch17.PilotBandwidthAsymptotics
import Hansen_PSE.Ch17.ConsistencyAndAsymptoticNormality

/-!
PSE Chapter 17: Nonparametric Density Estimation.

Re-exports all 17 Chapter 17 results and theorems in `namespace Hansen_PSE.Ch17`:
1. `result_17_3_histogram_at_bin_midpoints`
2. `result_17_3_rescaling_kernels_observations`
3. `result_17_3_kernel_estimator_integrates_one`
4. `result_17_4_expected_kernel_density_estimate`
5. `theorem_17_1` (`theorem_17_1_part1`, `theorem_17_1_part2`)
6. `theorem_17_2` (`theorem_17_2_part1`, `theorem_17_2_part2`)
7. `result_17_7_optimal_bandwidth_convergence`
8. `theorem_17_3`
9. `theorem_17_4`
10. `result_17_9_normal_reference_bandwidth`
11. `theorem_17_5`
12. `result_17_10_roughness_derivative_expectation`
13. `result_17_10_mse_optimal_pilot_bandwidth`
14. `result_17_10_normal_reference_pilot_bandwidths`
15. `theorem_17_6`
16. `theorem_17_7`
17. `theorem_17_8`
-/
