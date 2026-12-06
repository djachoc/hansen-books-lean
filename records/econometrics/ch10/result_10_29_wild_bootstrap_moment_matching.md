[Econometrics: records](../README.md) / [`ch10`](README.md)

### Result (10.29 wild bootstrap moment matching)

**Depends on:** Definition (10.29 Rademacher and Mammen multipliers), Result (10.29 wild bootstrap mean and variance)

**Regime.** Independent two-point multipliers, symmetric regression errors for matching four moments with Rademacher weights.

**Delivers.** Third- or fourth-moment matching and the indicated test refinements.

**Statement.**
Since the wild bootstrap matches the first three moments, the percentile-t interval and one-sided t-tests can be shown to achieve asymptotic refinements.

In this case the wild bootstrap should have even better performance, and additionally two-sided t-tests can be shown to achieve an asymptotic refinement. When the regression error is not symmetrically distributed these asymptotic refinements are not achieved. Limited simulation evidence for one-sided t-tests presented in Davidson and Flachaire (2008) suggests that the Rademacher distribution (used with the restricted wild bootstrap) has better performance and is their recommendation.

**Proof.**
The reasoning behind the Mammen distribution is that this choice implies $𝔼\left[\xi^{\ast 3}\right]=1$, which implies that the third central moment of $\widehat{\beta}^{\ast}$ matches the natural nonparametric estimator of the third central moment of $\widehat{\beta}$.

The reasoning behind the Rademacher distribution is that this choice implies $𝔼\left[\xi^{\ast 4}\right]=1$, which implies that the fourth central moment of $\widehat{\beta}^{\ast}$ matches the natural nonparametric estimator of the fourth central moment of $\widehat{\beta}$. If the regression errors $e$ are symmetrically distributed (so the third moment is zero) then the first four moments are matched.

**Note (addendum).** Mathematical completion (valid proof of `Result (10.29 wild bootstrap moment matching)`): For $e _ i^\ast = \widehat{e} _ i \xi _ i^\ast$ conditional on $𝒳 _ n$, $𝔼^\ast[e _ i^{\ast r} \mid 𝒳 _ n] = \widehat{e} _ i^r 𝔼[\xi _ 1^{\ast r}]$ for every $r \in ℕ$: hence Mammen (1993) ($𝔼[\xi^{\ast3}] = 1$) gives $𝔼^\ast[e _ i^{\ast3} \mid 𝒳 _ n] = \widehat{e} _ i^3$, matching the empirical third moment $\frac{1}{n}\sum _ {i=1}^n X _ i^{\otimes 3} \widehat{e} _ i^3 \xrightarrow{p} 𝔼[X _ 1^{\otimes 3} e _ 1^3]$ that governs the $O(n^{-1/2})$ skewness polynomial $p _ 1(x)$ of asymmetric/one-sided studentized $t$-ratios (Liu (1988)), whereas Rademacher ($𝔼[\xi^{\ast3}] = 0$, $𝔼[\xi^{\ast4}] = 1$) gives $𝔼^\ast[e _ i^{\ast3} \mid 𝒳 _ n] = 0$ and $𝔼^\ast[e _ i^{\ast4} \mid 𝒳 _ n] = \widehat{e} _ i^4$, matching all four conditional moments whenever the true errors are conditionally symmetric ($𝔼[e _ i^3 \mid X _ i] = 0$, under which Davidson and Flachaire (2008, Theorem 1) show restricted Rademacher wild bootstrap achieves $O(n^{-3/2})$ error for symmetric tests, and exact randomization level when $X _ i$ is orthogonal to nuisance regressors!). One technical subtlety for Lean 4 (Kline and Santos (2012, Remark 3.2); Djogbenou, MacKinnon, and Nielsen (2019, Section 5)): because any two-point distribution places $(\xi^\ast, \xi^{\ast2})$ on a 2-atom curve, $(\xi _ i^\ast, \xi _ i^{\ast2})$ **violates Cramér's condition** conditional on $𝒳 _ n$ (in particular, for Rademacher $\xi _ i^{\ast2} \equiv 1$ is non-random, so $\sum _ {i=1}^n X _ i X _ i' e _ i^{\ast2} \equiv \sum _ {i=1}^n X _ i X _ i' \widehat{e} _ i^2$ varies only through $\widehat{\beta}^\ast - \widehat{\beta}$!), meaning rigorous Edgeworth expansions beyond formal cumulant matching require either continuous auxiliary perturbations (Liu (1988)'s shifted Gamma multipliers) or non-Cramér randomized/empirical-process smoothing arguments (Mammen (1993)).

**Note.** The argument is in the running text on working-copy lines 1570–1573. Section 10.29 Wild Bootstrap. Source passage: Ch_10/Ch_10.md, lines 1571-1571, 1574-1574; proof lines 1570-1570, 1573-1573; manuscript p. 296.

**Note (references).** (1) Davidson, Russell and Emmanuel Flachaire (2008): “The wild bootstrap, tamed at last,” *Journal of Econometrics*, 146, 162-169. · [DOI 10.1016/j.jeconom.2008.08.003](https://doi.org/10.1016/j.jeconom.2008.08.003) (2) Djogbenou, A.A., MacKinnon, J.G. and Nielsen, M.Ø. (2019). "Asymptotic theory and wild bootstrap inference with clustered errors." Journal of Econometrics, 212(2), 393-412. · [DOI 10.1016/j.jeconom.2019.04.035](https://doi.org/10.1016/j.jeconom.2019.04.035) (3) Kline, Patrick and Andres Santos (2012): “A score based approach to wild bootstrap inference,” *Journal of Econometric Methods*, 1, 23-41. · [DOI 10.1515/2156-6674.1006](https://doi.org/10.1515/2156-6674.1006) (4) Liu, Regina Y. (1988): “Bootstrap procedures under some non-I.I.D. models,” *Annals of Statistics*, 16, 1696-1708. · [DOI 10.1214/aos/1176351062](https://doi.org/10.1214/aos/1176351062) (5) Mammen, Enno (1993): “Bootstrap and wild bootstrap for high dimensional linear models,” *Annals of Statistics*, 21, 255-285. · [DOI 10.1214/aos/1176349025](https://doi.org/10.1214/aos/1176349025)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/BootstrapTestsAndRegression.lean#L304-L339)
