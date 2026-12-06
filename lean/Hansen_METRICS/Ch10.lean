import Hansen_METRICS.Ch10.BootstrapModes
import Hansen_METRICS.Ch10.JackknifeAndBootstrapCore
import Hansen_METRICS.Ch10.BootstrapConvergence
import Hansen_METRICS.Ch10.BootstrapCLTAndVariance
import Hansen_METRICS.Ch10.CoverageAndRefinements
import Hansen_METRICS.Ch10.BootstrapTestsAndRegression
import Hansen_METRICS.Ch10.SmoothBootstrapVariance
import Hansen_METRICS.Ch10.TrimmedBootstrapVariance
import Hansen_METRICS.Ch10.PairsBootstrapRegression
import Hansen_METRICS.Ch10.TrimmedRegressionBootstrap

/-!
ECON Chapter 10: Resampling Methods.

Re-exports the formalized results of Bruce E. Hansen (2022), *Econometrics*,
Chapter 10.
(1) `Hansen_METRICS.Ch10.BootstrapModes`: the bootstrap convergence modes (Definitions 10.1, 10.2).
(2) `Hansen_METRICS.Ch10.JackknifeAndBootstrapCore`: Results 10.3, 10.5, 10.6, 10.8 and Theorem 10.20.
(3) `Hansen_METRICS.Ch10.BootstrapConvergence`: Results 10.9-10.11 and Theorems 10.1-10.3, 10.5.
(4) `Hansen_METRICS.Ch10.BootstrapCLTAndVariance`: Theorems 10.4, 10.6-10.9, 10.11 and Result 10.13.
(5) `Hansen_METRICS.Ch10.CoverageAndRefinements`: Theorems 10.13-10.15 and Results 10.16-10.20.
(6) `Hansen_METRICS.Ch10.BootstrapTestsAndRegression`: Theorems 10.16, 10.17 and Results 10.20,
  10.22, 10.27, 10.29.
(7) `Hansen_METRICS.Ch10.SmoothBootstrapVariance`, `Hansen_METRICS.Ch10.TrimmedBootstrapVariance`,
  `Hansen_METRICS.Ch10.PairsBootstrapRegression`, `Hansen_METRICS.Ch10.TrimmedRegressionBootstrap`:
  Theorems 10.10, 10.12, 10.18, 10.19.
-/
