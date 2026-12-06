/-
Hansen (2022), *Probability and Statistics for Economists*, Chapter 16: Bayesian Methods.

Re-exports the five Chapter 16 sub-modules:
- `DecisionAndNormalGamma`: Result 16.4 (quadratic-loss Bayes optimality) and Result 16.6 (normal-gamma means and scaled Student-t marginal).
- `ConjugacyAndNormalSampling`: Result 16.7 (sufficient conditions for conjugacy), Result 16.8 (Beta-Bernoulli posterior), and Result 16.9 (normal likelihood and conjugate/marginal posteriors).
- `HPDModelSelectionAndSampling`: Result 16.10 (minimum length of HPD sets/intervals), Result 16.11 (posterior odds decision rule), and Theorem 16.1 (Bayesian vs. frequentist normal sample-mean law).
- `BernsteinVonMisesCore`: Deterministic Laplace local-rescaling engine, affine Jacobian identities, Rayleigh-quotient bounds, and Gaussian precision integral.
- `BernsteinVonMises`: Theorem 16.2 (pointwise Bernstein-von Mises posterior density asymptotics) and Theorem 16.3 (asymptotic equivalence and normality of the posterior mean).
-/
import Hansen_PSE.Ch16.DecisionAndNormalGamma
import Hansen_PSE.Ch16.ConjugacyAndNormalSampling
import Hansen_PSE.Ch16.HPDModelSelectionAndSampling
import Hansen_PSE.Ch16.BernsteinVonMisesCore
import Hansen_PSE.Ch16.BernsteinVonMises
