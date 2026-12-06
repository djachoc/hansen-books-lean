[Econometrics: records](../README.md) / [`ch17`](../ch17.md) / part 7 of 12

### Result (17.23 unbiasedness of unbalanced-panel bias-corrected variance estimator)

**Depends on:** Definition (17.7 strict mean independence in fixed effect model), Definition (17.23 unbalanced-panel bias-corrected heteroskedasticity-robust variance estimator), Exercise 17.12

**Regime.** unbalanced fixed effects panel with T_i >= 2 under strict mean independence (17.18), serial uncorrelation (17.26), and heteroskedasticity (17.55), evaluated at idealized residuals with true beta

**Delivers.** finite-sample conditional unbiasedness of the unbalanced-panel bias-corrected variance estimator (17.60) for V_fe

**Statement.**
To justify this estimator, as in the previous section make the simplifying assumption that the residuals are constructed with the true $\beta$. We calculate that

$$
    \begin{aligned}
    & 𝔼\left[\widehat{\varepsilon} _ {i t}^{2} \mid 𝑿 _ {i}\right]=\left(\frac{T _ {i}-2}{T _ {i}}\right) \sigma _ {i t}^{2}+\frac{\bar{\sigma} _ {i}^{2}}{T _ {i}}  \qquad (17.61)
    \end{aligned}
$$

$$
    \begin{aligned}
    & 𝔼\left[\widehat{\sigma} _ {i}^{2} \mid 𝑿 _ {i}\right]=\bar{\sigma} _ {i}^{2} . \qquad (17.62)
    \end{aligned}
$$

You can show that under these assumptions, $𝔼\left[\widetilde{𝑽} _ {\mathrm{fe}} \mid 𝑿\right]=𝑽 _ {\mathrm{fe}}$ and thus $\widetilde{𝑽} _ {\mathrm{fe}}$ is unbiased for $𝑽 _ {\mathrm{fe}}$. (See Exercise 17.12.)

**Referenced equations:**

$$
    \begin{aligned}
    & \widetilde{𝑽} _ {\mathrm{fe}}=\left(\dot{𝑿}^{\prime} \dot{𝑿}\right)^{-1} \widetilde{\Omega} _ {\mathrm{fe}}\left(\dot{𝑿}^{\prime} \dot{𝑿}\right)^{-1}  \qquad (17.60)\cr
    & \widetilde{\Omega} _ {\mathrm{fe}}=\sum _ {i=1}^{N} \sum _ {t \in S _ {i}} \dot{X} _ {i t} \dot{X} _ {i t}^{\prime}\left[\left(\frac{T _ {i} \widehat{\varepsilon} _ {i t}^{2}-\widehat{\sigma} _ {i}^{2}}{T _ {i}-2}\right) \mathbb{1}\left\lbrace T _ {i}\gt2\right\rbrace+\left(\frac{T _ {i} \widehat{\varepsilon} _ {i t}^{2}}{T _ {i}-1}\right) \mathbb{1}\left\lbrace T _ {i}=2\right\rbrace\right]
    \end{aligned}
$$

**Proof.** Not proved in source. The book says: "(See Exercise 17.12.)"

**Note (addendum).** Mathematical completion (complete proof of (17.61), (17.62), and $𝔼[\widetilde{𝑽} _ {\mathrm{fe}} \mid 𝑿] = 𝑽 _ {\mathrm{fe}}$): Assume an unbalanced panel with deterministic $S _ {i}$ (or condition throughout on $(𝑿, 𝑺)$ under `Assumption 17.3` with conditional serial uncorrelation $𝔼[\varepsilon _ {is}\varepsilon _ {it} \mid 𝑿, 𝑺] = 0$ for $s \ne t$ and $𝔼[\varepsilon _ {it}^{2} \mid 𝑿, 𝑺] = \sigma _ {it}^{2} \lt \infty$), cross-unit conditional uncorrelatedness, $\dot{𝑿}^{\prime}\dot{𝑿} \gt 𝟎$, and idealized residuals $\widehat{\varepsilon} _ {it} = \dot{\varepsilon} _ {it} = \varepsilon _ {it} - T _ {i}^{-1}\sum _ {j \in S _ {i}}\varepsilon _ {ij}$ for $t \in S _ {i}$ ($T _ {i} \ge 2$, with $\bar{\sigma} _ {i}^{2} := T _ {i}^{-1}\sum _ {j \in S _ {i}}\sigma _ {ij}^{2}$; singleton $T _ {i} = 1$ units contribute $𝟎$ to both $\widetilde{𝑽} _ {\mathrm{fe}}$ and $𝑽 _ {\mathrm{fe}}$). (1) *Proof of (17.61) and (17.62)*: For each $i$ with $T _ {i} \ge 2$ and $t \in S _ {i}$, $𝔼[\dot{\varepsilon} _ {it}^{2} \mid 𝑿] = 𝔼[\varepsilon _ {it}^{2} \mid 𝑿] - 2T _ {i}^{-1}\sum _ {j \in S _ {i}}𝔼[\varepsilon _ {it}\varepsilon _ {ij} \mid 𝑿] + T _ {i}^{-2}\sum _ {j \in S _ {i}}\sum _ {\ell \in S _ {i}}𝔼[\varepsilon _ {ij}\varepsilon _ {i\ell} \mid 𝑿] = \sigma _ {it}^{2} - \frac{2}{T _ {i}}\sigma _ {it}^{2} + \frac{1}{T _ {i}^{2}}\sum _ {j \in S _ {i}}\sigma _ {ij}^{2} = \frac{T _ {i} - 2}{T _ {i}}\sigma _ {it}^{2} + \frac{\bar{\sigma} _ {i}^{2}}{T _ {i}}$, establishing (17.61). Summing (17.61) over $t \in S _ {i}$ gives $\sum _ {t \in S _ {i}}𝔼[\dot{\varepsilon} _ {it}^{2} \mid 𝑿] = \frac{T _ {i} - 2}{T _ {i}}(T _ {i}\bar{\sigma} _ {i}^{2}) + \frac{T _ {i}\bar{\sigma} _ {i}^{2}}{T _ {i}} = (T _ {i} - 1)\bar{\sigma} _ {i}^{2}$, so dividing by $T _ {i} - 1 \ge 1$ yields (17.62) $𝔼[\widehat{\sigma} _ {i}^{2} \mid 𝑿] = \bar{\sigma} _ {i}^{2}$. (2) *Proof of* $𝔼[\widetilde{𝑽} _ {\mathrm{fe}} \mid 𝑿] = 𝑽 _ {\mathrm{fe}}$: Split units into $T _ {i} \gt 2$ and $T _ {i} = 2$. If $T _ {i} \gt 2$, (17.61) and (17.62) give $𝔼\bigl[\frac{T _ {i}\dot{\varepsilon} _ {it}^{2} - \widehat{\sigma} _ {i}^{2}}{T _ {i} - 2} \mkern5mu \big\vert\mkern5mu 𝑿\bigr] = \frac{(T _ {i} - 2)\sigma _ {it}^{2} + \bar{\sigma} _ {i}^{2} - \bar{\sigma} _ {i}^{2}}{T _ {i} - 2} = \sigma _ {it}^{2}$ pointwise for every $t \in S _ {i}$, so $𝔼[\sum _ {t \in S _ {i}}\dot{X} _ {it}\dot{X} _ {it}^{\prime}\frac{T _ {i}\dot{\varepsilon} _ {it}^{2} - \widehat{\sigma} _ {i}^{2}}{T _ {i} - 2} \mid 𝑿] = \sum _ {t \in S _ {i}}\dot{X} _ {it}\dot{X} _ {it}^{\prime}\sigma _ {it}^{2}$. If $T _ {i} = 2$ with $S _ {i} = \lbrace t _ {1}, t _ {2}\rbrace$, (17.61) gives $𝔼\bigl[\frac{T _ {i}\dot{\varepsilon} _ {it}^{2}}{T _ {i} - 1} \mkern5mu \big\vert\mkern5mu 𝑿\bigr] = 2(\frac{0}{2}\sigma _ {it}^{2} + \frac{\bar{\sigma} _ {i}^{2}}{2}) = \bar{\sigma} _ {i}^{2} = \frac{1}{2}(\sigma _ {it _ {1}}^{2} + \sigma _ {it _ {2}}^{2})$; because $\dot{X} _ {it _ {1}} = -\frac{1}{2}(X _ {it _ {2}} - X _ {it _ {1}}) = -\dot{X} _ {it _ {2}}$, we have $\dot{X} _ {it _ {1}}\dot{X} _ {it _ {1}}^{\prime} = \dot{X} _ {it _ {2}}\dot{X} _ {it _ {2}}^{\prime}$, hence $\sum _ {t \in S _ {i}}\dot{X} _ {it}\dot{X} _ {it}^{\prime}\bar{\sigma} _ {i}^{2} = 2\dot{X} _ {it _ {2}}\dot{X} _ {it _ {2}}^{\prime}\cdot\frac{1}{2}(\sigma _ {it _ {1}}^{2} + \sigma _ {it _ {2}}^{2}) = \sum _ {t \in S _ {i}}\dot{X} _ {it}\dot{X} _ {it}^{\prime}\sigma _ {it}^{2}$! Summing over $i = 1, \dots, N$ gives $𝔼[\widetilde{\boldsymbol{\Omega}} _ {\mathrm{fe}} \mid 𝑿] = \sum _ {i=1}^{N}\sum _ {t \in S _ {i}}\dot{X} _ {it}\dot{X} _ {it}^{\prime}\sigma _ {it}^{2}$, and pre-/post-multiplying by the $\sigma(𝑿)$-measurable matrix $(\dot{𝑿}^{\prime}\dot{𝑿})^{-1}$ establishes $𝔼[\widetilde{𝑽} _ {\mathrm{fe}} \mid 𝑿] = 𝑽 _ {\mathrm{fe}}$.

**Note.** The book defers the proof to Exercise 17.12, which is marked UNVERIFIED (an exercise posed without a solution). Section 17.23 Heteroskedasticity-Robust Estimation - Unbalanced Case. Source passage: Ch_17/Ch_17.md, lines 1262-1276; manuscript p. 627-628.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch17/RobustVariance.lean#L352-L406)

---

### Definition (17.24 Hausman test for random versus fixed effects and pretest estimator)

**Depends on:** Assumption 17.1, Definition (17.9 fixed effects estimator), Definition (17.12 classical and cluster-robust covariance estimators for fixed effects), Definition (17.15 feasible random effects GLS estimator)

**Statement.**
The random effects model is a special case of the fixed effects model. Thus we can test the null hypothesis of random effects against the alternative of fixed effects. The Hausman test is typically used for this purpose. The statistic is a quadratic in the difference between the fixed effects and random effects estimators. The statistic is

$$
    \begin{aligned}
    H & =\left(\widehat{\beta} _ {\mathrm{fe}}-\widehat{\beta} _ {\mathrm{re}}\right)^{\prime} \widehat{\mathop{\mathrm{var}}\nolimits}\left[\widehat{\beta} _ {\mathrm{fe}}-\widehat{\beta} _ {\mathrm{re}}\right]^{-1}\left(\widehat{\beta} _ {\mathrm{fe}}-\widehat{\beta} _ {\mathrm{re}}\right) \cr
    & =\left(\widehat{\beta} _ {\mathrm{fe}}-\widehat{\beta} _ {\mathrm{re}}\right)^{\prime}\left(\widehat{𝑽} _ {\mathrm{fe}}-\widehat{𝑽} _ {\mathrm{re}}\right)^{-1}\left(\widehat{\beta} _ {\mathrm{fe}}-\widehat{\beta} _ {\mathrm{re}}\right)
    \end{aligned}
$$

where both $\widehat{𝑽} _ {\text {fe }}$ and $\widehat{𝑽} _ {\text {re }}$ take the classical (non-robust) form.

The test can be implemented on a subset of the coefficients $\beta$. In particular this needs to be done if the regressors $X _ {i t}$ contain time-invariant elements so that the random effects estimator contains more coefficients than the fixed effects estimator. In this case the test should be implemented only on the coefficients on the time-varying regressors.

An asymptotic $100 \alpha {\char"25}$ test rejects if $H$ exceeds the $1-\alpha^{\text {th }}$ quantile of the $\chi _ {k}^{2}$ distribution where $k=$ $\mathop{\mathrm{dim}}\nolimits(\beta)$. If the test rejects this is evidence that the individual effect $u _ {i}$ is correlated with the regressors so the random effects model is not appropriate. On the other hand if the test fails to reject this evidence says that the random effects hypothesis cannot be rejected.

It is tempting to use the Hausman test to select whether to use the fixed effects or random effects estimator. One could imagine using the random effects estimator if the Hausman test fails to reject the random effects hypothesis and using the fixed effects estimator otherwise. This is not, however, a wise approach. This procedure - selecting an estimator based on a test - is known as a **pretest estimator** and is biased. The bias arises because the result of the test is random and correlated with the estimators.

Instead, the Hausman test can be used as a specification test. If you are planning to use the random effects estimator (and believe that the random effects assumptions are appropriate in your context) the Hausman test can be used to check this assumption and provide evidence to support your approach.

**Note (addendum).** Mathematical completion (Hausman covariance proof, non-PSD breakdown, and complete Mundlak–Wooldridge CRE FWL equivalence): (1) *Why* $\mathop{\mathrm{avar}}\nolimits(\widehat{\beta} _ {\mathrm{fe}} - \widehat{\beta} _ {\mathrm{re}}) = 𝑽 _ {\mathrm{fe}}^{0} - 𝑽 _ {\mathrm{re}}^{0}$ *under `Assumption 17.1` and why it fails outside spherical errors*: Under `Assumption 17.1` (for the $k _ {1}$ time-varying regressors after partialling out constants/time-invariant regressors), $\widehat{\beta} _ {\mathrm{re}}$ is asymptotically efficient in the linear unbiased class containing $\widehat{\beta} _ {\mathrm{fe}}$, and direct covariance algebra gives $\mathop{\mathrm{cov}}\nolimits(\widehat{\beta} _ {\mathrm{fe}} - \beta, \widehat{\beta} _ {\mathrm{re}} - \beta \mid 𝑿) = (\dot{𝑿}^{\prime}\dot{𝑿})^{-1}\dot{𝑿}^{\prime}(\sigma _ {\varepsilon}^{2}\boldsymbol{\Omega})\boldsymbol{\Omega}^{-1}𝑿(𝑿^{\prime}\boldsymbol{\Omega}^{-1}𝑿)^{-1} = \sigma _ {\varepsilon}^{2}(\dot{𝑿}^{\prime}\dot{𝑿})^{-1}(\dot{𝑿}^{\prime}𝑿)(𝑿^{\prime}\boldsymbol{\Omega}^{-1}𝑿)^{-1} = \sigma _ {\varepsilon}^{2}(𝑿^{\prime}\boldsymbol{\Omega}^{-1}𝑿)^{-1} = 𝑽 _ {\mathrm{re}}^{0}$ (using $\dot{𝑿}^{\prime}𝑿 = \dot{𝑿}^{\prime}\dot{𝑿}$ since $\dot{𝑿}^{\prime}𝑷 _ {𝑫}𝑿 = 𝟎$, and noting $𝑿^{\prime}\boldsymbol{\Omega}^{-1}𝑿 - \dot{𝑿}^{\prime}\dot{𝑿} \gt 𝟎$ is required so $𝑽 _ {\mathrm{fe}}^{0} - 𝑽 _ {\mathrm{re}}^{0} \gt 𝟎$ is invertible, i.e. $\sum _ {i=1}^{N} T _ {i}\rho _ {i}^{2}(\bar{X} _ {i} - \bar{X})(\bar{X} _ {i} - \bar{X})^{\prime} \gt 𝟎$), whence $\mathop{\mathrm{var}}\nolimits(\widehat{\beta} _ {\mathrm{fe}} - \widehat{\beta} _ {\mathrm{re}} \mid 𝑿) = 𝑽 _ {\mathrm{fe}}^{0} - 2𝑽 _ {\mathrm{re}}^{0} + 𝑽 _ {\mathrm{re}}^{0} = 𝑽 _ {\mathrm{fe}}^{0} - 𝑽 _ {\mathrm{re}}^{0}$ (Hausman (1978, Lemma 2.1)). In finite samples, however, because $\widehat{𝑽} _ {\mathrm{fe}}^{0}$ and $\widehat{𝑽} _ {\mathrm{re}}^{0}$ use *different* $\sigma _ {\varepsilon}^{2}$ estimators, $\widehat{𝑽} _ {\mathrm{fe}}^{0} - \widehat{𝑽} _ {\mathrm{re}}^{0}$ can fail to be positive definite unless a common $\widehat{\sigma} _ {\varepsilon}^{2}$ is used; worse, under conditional heteroskedasticity or within-unit serial correlation, $\widehat{\beta} _ {\mathrm{re}}$ is no longer efficient so $\mathop{\mathrm{avar}}\nolimits(\widehat{\beta} _ {\mathrm{fe}}) - \mathop{\mathrm{avar}}\nolimits(\widehat{\beta} _ {\mathrm{re}})$ is *not* equal to $\mathop{\mathrm{avar}}\nolimits(\widehat{\beta} _ {\mathrm{fe}} - \widehat{\beta} _ {\mathrm{re}})$ and need not even be positive semidefinite! (2) *Mundlak–Chamberlain Correlated Random Effects (CRE) equivalence and cluster-robust Hausman test* (Mundlak (1978, Section 2); Baltagi (2006, Result (Eqs. 4-6)); Wooldridge (2019, Proposition 2.1)): Augment the model with the observed cluster means $\bar{X} _ {i} = T _ {i}^{-1}\sum _ {s \in S _ {i}} X _ {is}$ on *any* balanced or unbalanced panel: $Y _ {it} = \alpha + X _ {it}^{\prime}\beta + \bar{X} _ {i}^{\prime}\xi + Z _ {i}^{\prime}\delta + a _ {i} + \varepsilon _ {it}$ ($t \in S _ {i}$, $T _ {i} \ge 1$). We prove that both pooled OLS and random-effects GLS (with any weights $\rho _ {i} \gt 0$) on this Mundlak regression yield $\widehat{\beta} _ {\mathrm{CRE}} \equiv \widehat{\beta} _ {\mathrm{fe}}$ **identically in finite samples**! Apply the RE transformation $\boldsymbol{\Omega} _ {i}^{-1/2} = 𝑴 _ {i} + \rho _ {i}𝑷 _ {i}$ ($\rho _ {i} = 1$ gives pooled OLS): $\boldsymbol{\Omega} _ {i}^{-1/2}𝑿 _ {i} = \dot{𝑿} _ {i} + \rho _ {i}𝟏 _ {i}\bar{X} _ {i}^{\prime}$, while every between regressor $𝑩 _ {i} := 𝟏 _ {i}[1, \bar{X} _ {i}^{\prime}, Z _ {i}^{\prime}]$ satisfies $\boldsymbol{\Omega} _ {i}^{-1/2}𝑩 _ {i} = \rho _ {i}𝑩 _ {i}$. Observe that the column space of $[\dot{𝑿} _ {i} + \rho _ {i}𝟏 _ {i}\bar{X} _ {i}^{\prime},\mkern5mu \rho _ {i}𝑩 _ {i}]$ is identical to that of $[\dot{𝑿} _ {i},\mkern5mu \rho _ {i}𝑩 _ {i}]$ via $[\dot{𝑿} _ {i} + \rho _ {i}𝟏 _ {i}\bar{X} _ {i}^{\prime}]\beta + \rho _ {i}𝟏 _ {i}\bar{X} _ {i}^{\prime}\xi = \dot{𝑿} _ {i}\beta + \rho _ {i}𝟏 _ {i}\bar{X} _ {i}^{\prime}(\xi + \beta)$, and crucially $\dot{𝑿} _ {i}^{\prime}(\rho _ {i}𝑩 _ {i}) = \rho _ {i}𝑿 _ {i}^{\prime}𝑴 _ {i}𝟏 _ {i}[1, \bar{X} _ {i}^{\prime}, Z _ {i}^{\prime}] = 𝟎$ for *every* $i = 1, \dots, N$! Therefore, in the full sample, $\dot{𝑿}$ is *exactly orthogonal* to the transformed between regressors $\widetilde{𝑩}$, so by the Frisch–Waugh–Lovell theorem (`Theorem 3.5`), partialling out $\widetilde{𝑩}$ from $\boldsymbol{\Omega}^{-1/2}𝑿 = \dot{𝑿} + \widetilde{\overline{𝑿}}$ leaves $\dot{𝑿}$ unchanged and yields $\widehat{\beta} _ {\mathrm{CRE}} = (\dot{𝑿}^{\prime}\dot{𝑿})^{-1}\dot{𝑿}^{\prime}\boldsymbol{\Omega}^{-1/2}𝒀 = (\dot{𝑿}^{\prime}\dot{𝑿})^{-1}\sum _ {i=1}^{N}\dot{𝑿} _ {i}^{\prime}(\dot{𝒀} _ {i} + \rho _ {i}𝟏 _ {i}\bar{Y} _ {i}) = (\dot{𝑿}^{\prime}\dot{𝑿})^{-1}\dot{𝑿}^{\prime}\dot{𝒀} = \widehat{\beta} _ {\mathrm{fe}}$ identically! Moreover, on a balanced panel without $Z _ {i}$, $\widehat{\xi} _ {\mathrm{CRE}} = \widehat{\beta} _ {\mathrm{be}} - \widehat{\beta} _ {\mathrm{fe}}$, so the cluster-robust Wald test of $H _ {0}: \xi = 𝟎$ (Arellano (1993); Wooldridge (2019, Section 2.2)) is guaranteed nonnegative and asymptotically $\chi _ {k _ {1}}^{2}$ under arbitrary heteroskedasticity, serial correlation, and unbalancedness! (3) *Pretest distortion*: Under local alternatives $𝔼[u _ {i} \mid \bar{X} _ {i}] = N^{-1/2}\bar{X} _ {i}^{\prime}\delta$, the Hausman pretest estimator $\widehat{\beta} _ {\mathrm{pre}} = \mathbb{1}\lbrace H \le c _ {1-\alpha}\rbrace\widehat{\beta} _ {\mathrm{re}} + \mathbb{1}\lbrace H \gt c _ {1-\alpha}\rbrace\widehat{\beta} _ {\mathrm{fe}}$ has non-normal bimodal limiting distribution and unboundedly distorted nominal confidence-interval coverage (Guggenberger (2010)).

**Note.** Section 17.24 Hausman Test for Random vs Fixed Effects. Source passage: Ch_17/Ch_17.md, lines 1282-1299; manuscript p. 628.

**Note (references).** (1) Arellano, Manuel (1993): “On the testing of correlated effects with panel data,” *Journal of Econometrics*, 59, 87-97. · [DOI 10.1016/0304-4076(93)90040-c](https://doi.org/10.1016/0304-4076%2893%2990040-c) (2) Baltagi, B. H. (2006). "An alternative derivation of Mundlak's fixed effects results using system estimation." Econometric Theory, 22(6), 1191–1194. · [DOI 10.1017/S0266466606060567](https://doi.org/10.1017/S0266466606060567) (3) Guggenberger, Patrik (2010): “The impact of a Hausman pretest on the size of a hypothesis test: The panel data case,” *Journal of Econometrics*, 156, 337-343. · [DOI 10.1016/j.jeconom.2009.11.003](https://doi.org/10.1016/j.jeconom.2009.11.003) (4) Hausman, Jerry A. (1978): “Specification tests in econometrics,” *Econometrica*, 46, 1251-1271. · [DOI 10.2307/1913827](https://doi.org/10.2307/1913827) (5) Mundlak, Y. (1978). "On the Pooling of Time Series and Cross Section Data." Econometrica, 46(1), 69–85. · [DOI 10.2307/1913646](https://doi.org/10.2307/1913646) (6) Wooldridge, J. M. (2019). "Correlated random effects models with unbalanced panels." Journal of Econometrics, 211, 137–150. · [DOI 10.1016/j.jeconom.2018.12.010](https://doi.org/10.1016/j.jeconom.2018.12.010)

---

### Definition (17.26 panel fixed effects models with common and individual-specific time trends)

**Depends on:** Definition (17.7 fixed effect model), Definition (17.9 fixed effects estimator)

**Statement.**
The simplest specification is a linear time trend

$$
    Y _ {i t}=X _ {i t}^{\prime} \beta+\gamma t+u _ {i}+\varepsilon _ {i t} .
$$

For a introduction to time trends see Section 14.42. More flexible specifications (such as a quadratic) can also be used. For estimation it is appropriate to include the time trend $t$ as an element of the regressor vector $X _ {i t}$ and then apply fixed effects.

In some cases the time trends may be individual-specific. Series may be growing or declining at different rates. A linear time trend specification only extracts a common time trend. To allow for individual-specific time trends we need to include an interaction effect. This can be written as

$$
    Y _ {i t}=X _ {i t}^{\prime} \beta+\gamma _ {i} t+u _ {i}+\varepsilon _ {i t} .
$$

In a fixed effects specification the coefficients $\left(\gamma _ {i}, u _ {i}\right)$ are treated as possibly correlated with the regressors. To eliminate them from the model we treat them as unknown parameters and estimate all by least squares. By the FWL theorem the estimator for $\beta$ equals least squares of $\dot{𝒀}$ on $\dot{𝑿}$ where their elements are the residuals from the least squares regressions on a linear time trend fit separately for each individual and variable.

**Note (addendum).** Mathematical completion: (1) *Common linear trend*: In $Y _ {it} = X _ {it}^{\prime}\beta + \gamma t + u _ {i} + \varepsilon _ {it}$, identification of $(\beta, \gamma)$ requires $T _ {i} \ge 2$ for some units and $\sum _ {i=1}^{N}\dot{𝑾} _ {i}^{\prime}\dot{𝑾} _ {i} \gt 𝟎$ for $W _ {it} = (X _ {it}^{\prime}, t)^{\prime}$ (ruling out any regressor such as chronological age $\mathrm{Age} _ {it} = \mathrm{BirthYear} _ {i} + t$ whose within-unit variation $\dot{\mathrm{Age}} _ {it} = t - \bar{t} _ {i}$ is perfectly collinear with $\dot{t} _ {it}$!). (2) *Individual-specific linear trends*: In $Y _ {it} = X _ {it}^{\prime}\beta + \gamma _ {i}t + u _ {i} + \varepsilon _ {it}$, stacking $𝑮 _ {i} := [𝟏 _ {T _ {i}}, 𝒕 _ {i}] \in ℝ^{T _ {i} \times 2}$ where $𝒕 _ {i} = (t) _ {t \in S _ {i}}^{\prime}$, we have $\mathop{\mathrm{rank}}\nolimits(𝑮 _ {i}) = 2$ whenever $T _ {i} \ge 2$, and the individual detrending residual maker $𝑴 _ {𝑮 _ {i}} := 𝑰 _ {T _ {i}} - 𝑮 _ {i}(𝑮 _ {i}^{\prime}𝑮 _ {i})^{-1}𝑮 _ {i}^{\prime}$ has $\mathop{\mathrm{rank}}\nolimits(𝑴 _ {𝑮 _ {i}}) = \max(T _ {i} - 2, 0)$. Consequently, **every individual with $T _ {i} \le 2$ is completely annihilated** ($𝑴 _ {𝑮 _ {i}}𝒀 _ {i} = 𝟎$ and $𝑴 _ {𝑮 _ {i}}𝑿 _ {i} = 𝟎$ because a line fits any two points exactly!), so identification of $\beta$ requires **at least $T _ {i} \ge 3$ observed periods** for a positive fraction of individuals, $\sum _ {i: T _ {i} \ge 3}𝑿 _ {i}^{\prime}𝑴 _ {𝑮 _ {i}}𝑿 _ {i} \gt 𝟎$, and classical homoskedastic residual variance degrees of freedom $\sum _ {i=1}^{N}\max(T _ {i} - 2, 0) - k$ ($N(T - 2) - k$ in a balanced panel with $T \ge 3$, where estimating ${2}N$ incidental parameters $(u _ {i}, \gamma _ {i})$ makes naive variance estimators biased by $(T - 2)/T$!).

**Note.** Section 17.26 Time Trends. Source passage: Ch_17/Ch_17.md, lines 1315-1329; manuscript p. 629-630.

---

### Definition (17.27 two-way error component model and two-way within estimator)

**Depends on:** Assumption 17.1, Definition (17.8 within transformation and demeaning operators)

**Statement.**
The model we consider is the **two-way error component model**

$$
    Y _ {i t}=X _ {i t}^{\prime} \beta+v _ {t}+u _ {i}+\varepsilon _ {i t} . \qquad (17.63)
$$

In this model $u _ {i}$ is an unobserved individual-specific effect, $v _ {t}$ is an unobserved time-specific effect, and $\varepsilon _ {i t}$ is an idiosyncratic error.

The two-way model (17.63) can be handled either using random effects or fixed effects. In a random effects framework the errors $v _ {t}$ and $u _ {i}$ are modeled as in Assumption 17.1. When the panel is balanced the covariance matrix of the error vector $𝒆=v \otimes 𝟏 _ {N}+𝟏 _ {T} \otimes u+\boldsymbol{\varepsilon}$ is

$$
    \mathop{\mathrm{var}}\nolimits[𝒆]=\Omega=\left(𝑰 _ {T} \otimes 𝟏 _ {N} 𝟏 _ {N}^{\prime}\right) \sigma _ {v}^{2}+\left(𝟏 _ {T} 𝟏 _ {T}^{\prime} \otimes 𝑰 _ {N}\right) \sigma _ {u}^{2}+𝑰 _ {n} \sigma _ {\varepsilon}^{2} . \qquad (17.64)
$$

When the panel is unbalanced a similar but cumbersome expression for (17.64) can be derived. This variance (17.64) can be used for GLS estimation of $\beta$.

More typically (17.63) is handled using fixed effects. The two-way within transformation subtracts both individual-specific means and time-specific means to eliminate both $v _ {t}$ and $u _ {i}$ from the two-way model (17.63). For a variable $Y _ {i t}$ we define the time-specific mean as follows. Let $S _ {t}$ be the set of individuals $i$ for which the observation $t$ is included in the sample and let $N _ {t}$ be the number of these individuals. Then the time-specific mean at time $t$ is

$$
    \widetilde{Y} _ {t}=\frac{1}{N _ {t}} \sum _ {i \in S _ {t}} Y _ {i t} .
$$

This is the average across all values of $Y _ {i t}$ observed at time $t$.

For the case of balanced panels the **two-way within transformation** is

$$
    \ddot{Y} _ {i t}=Y _ {i t}-\bar{Y} _ {i}-\widetilde{Y} _ {t}+\bar{Y} \qquad (17.65)
$$

where $\bar{Y}=n^{-1} \sum _ {i=1}^{N} \sum _ {t=1}^{T} Y _ {i t}$ is the full-sample mean. If $Y _ {i t}$ satisfies the two-way component model

$$
    Y _ {i t}=v _ {t}+u _ {i}+\varepsilon _ {i t}
$$

then $\bar{Y} _ {i}=\bar{v}+u _ {i}+\bar{\varepsilon} _ {i}, \widetilde{Y} _ {t}=v _ {t}+\bar{u}+\widetilde{\varepsilon} _ {t}$ and $\bar{Y}=\bar{v}+\bar{u}+\bar{\varepsilon}$. Hence

$$
    \begin{aligned}
    \ddot{Y} _ {i t} & =v _ {t}+u _ {i}+\varepsilon _ {i t}-\left(\bar{v}+u _ {i}+\bar{\varepsilon} _ {i}\right)-\left(v _ {t}+\bar{u}+\widetilde{\varepsilon} _ {t}\right)+\bar{v}+\bar{u}+\bar{\varepsilon} \cr
    & =\varepsilon _ {i t}-\bar{\varepsilon} _ {i}-\widetilde{\varepsilon} _ {t}+\bar{\varepsilon}=\ddot{\varepsilon} _ {i t}
    \end{aligned}
$$

so the individual and time effects are eliminated.

The two-way within transformation applied to (17.63) yields

$$
    \ddot{Y} _ {i t}=\ddot{X} _ {i t}^{\prime} \beta+\ddot{\varepsilon} _ {i t} \qquad (17.66)
$$

which is invariant to both $v _ {t}$ and $u _ {i}$. The **two-way within estimator** is least squares applied to (17.66).

For the unbalanced case there are two computational approaches to implement the estimator. Both are based on the realization that the estimator is equivalent to including dummy variables for all time periods. Let $\tau _ {t}$ be a set of $T$ dummy variables where the $t^{\text {th }}$ indicates the $t^{\text {th }}$ time period. Thus the $t^{\text {th }}$ element of $\tau _ {t}$ is 1 and the remaining elements are zero. Set $v=\left(v _ {1}, \ldots, v _ {T}\right)^{\prime}$ as the vector of time fixed effects. Notice that $v _ {t}=\tau _ {t}^{\prime} v$. We can write the two-way model as

$$
    Y _ {i t}=X _ {i t}^{\prime} \beta+\tau _ {t}^{\prime} v+u _ {i}+\varepsilon _ {i t} . \qquad (17.67)
$$

This is the dummy variable representation of the two-way error components model.

Model (17.67) can be estimated by one-way fixed effects with regressors $X _ {i t}$ and $\tau _ {t}$ and coefficient vectors $\beta$ and $v$. This can be implemented by standard one-way fixed effects methods including xtreg or areg in Stata. This produces estimates of the slopes $\beta$ as well as the time effects $v$. To achieve identification one time dummy variable is omitted from $\tau _ {t}$ so the estimated time effects are all relative to this baseline time period. This is the most common method in practice to estimate a two-way fixed effects model. As the number of time periods is typically modest this is a computationally attractive approach.

**Note (addendum).** Mathematical completion: (1) *Ordering and spectral inverse of (17.64)*: Notice that (17.64) $\boldsymbol{\Omega} = \sigma _ {v}^{2}(𝑰 _ {T} \otimes 𝟏 _ {N}𝟏 _ {N}^{\prime}) + \sigma _ {u}^{2}(𝟏 _ {T}𝟏 _ {T}^{\prime} \otimes 𝑰 _ {N}) + \sigma _ {\varepsilon}^{2}𝑰 _ {NT}$ stacks $𝒆$ *slowly by* $t = 1, \dots, T$ *and quickly by* $i = 1, \dots, N$ (opposite to the individual-major stacking in Section 17.3, where the first two Kronecker factors swap). Defining the four mutually orthogonal symmetric idempotent projectors $𝑸 _ {1} := 𝑴 _ {T} \otimes 𝑴 _ {N}$ (two-way within operator producing $\ddot{Y} _ {it}$ in (17.65), rank $(N - 1)(T - 1){}$), $𝑸 _ {2} := 𝑴 _ {T} \otimes 𝑷 _ {N}$ (rank $T - 1$), $𝑸 _ {3} := 𝑷 _ {T} \otimes 𝑴 _ {N}$ (rank $N - 1$), and $𝑸 _ {4} := 𝑷 _ {T} \otimes 𝑷 _ {N}$ (grand mean, rank ${1}$) satisfying $\sum _ {m=1}^{4}𝑸 _ {m} = 𝑰 _ {NT}$ and $𝑸 _ {m}𝑸 _ {\ell} = 𝟎$ ($m \ne \ell$), direct expansion gives the exact spectral decomposition $\boldsymbol{\Omega} = \lambda _ {1}𝑸 _ {1} + \lambda _ {2}𝑸 _ {2} + \lambda _ {3}𝑸 _ {3} + \lambda _ {4}𝑸 _ {4}$ with eigenvalues $\lambda _ {1} = \sigma _ {\varepsilon}^{2}$, $\lambda _ {2} = \sigma _ {\varepsilon}^{2} + N\sigma _ {v}^{2}$, $\lambda _ {3} = \sigma _ {\varepsilon}^{2} + T\sigma _ {u}^{2}$, and $\lambda _ {4} = \sigma _ {\varepsilon}^{2} + T\sigma _ {u}^{2} + N\sigma _ {v}^{2}$ (Baltagi (2023, Chapter 3); Wallace and Hussain (1969)), whence $\boldsymbol{\Omega}^{-1} = \sum _ {m=1}^{4}\lambda _ {m}^{-1}𝑸 _ {m}$ and $\boldsymbol{\Omega}^{-1/2} = \sum _ {m=1}^{4}\lambda _ {m}^{-1/2}𝑸 _ {m}$ whenever $\sigma _ {\varepsilon}^{2} \gt 0, \sigma _ {u}^{2} \ge 0, \sigma _ {v}^{2} \ge 0$! Note an essential asymptotic contrast in two-way random effects: if $T$ is fixed as $N \to \infty$, there are only $T$ realizations of $v _ {1}, \dots, v _ {T}$, so $\sigma _ {v}^{2}$ *cannot* be consistently estimated and cross-sectional correlation $\mathop{\mathrm{cov}}\nolimits(e _ {it}, e _ {jt}) = \sigma _ {v}^{2}$ breaks cross-unit independence unless $v _ {t}$ is absorbed as $T - 1$ fixed time dummies ((17.67)). (2) *Balanced vs unbalanced two-way FE and two-way Mundlak*: On a balanced panel ($N \ge 2, T \ge 2$), $𝑸 _ {1}$ has rank $(N - 1)(T - 1)$, eliminates any regressor of the additive form $a _ {i} + b _ {t}$, yields classical residual variance degrees of freedom $N T - N - T + 1 - k = (N - 1)(T - 1) - k$ (one collinearity $\sum _ {i} d _ {i} = \sum _ {t}\tau _ {t} = 𝟏 _ {n}$ between individual and time dummies), and satisfies the two-way Mundlak equivalence (Wooldridge (2025) / Arkhangelsky and Imbens (2024, Section 2)): OLS of $Y _ {i t}$ on $(1, X _ {it}^{\prime}, \bar{X} _ {i}^{\prime}, \widetilde{X} _ {t}^{\prime})$ equals $\widehat{\beta} _ {\mathrm{twfe}}$ on balanced panels, whereas on *unbalanced* panels naive double-demeaning (17.65) does **not** annihilate $u _ {i} + v _ {t}$ (because $T _ {i}^{-1}\sum _ {t \in S _ {i}} v _ {t}$ depends on $i$ and $N _ {t}^{-1}\sum _ {i \in S _ {t}} u _ {i}$ depends on $t$!), requiring dummy-variable within regression (17.67) or `Procedure (17.27 two-step residual regression for unbalanced two-way fixed effects)`.

**Note.** Section 17.27 Two-Way Error Components. Source passage: Ch_17/Ch_17.md, lines 1335-1398; manuscript p. 629-631.

**Note (references).** (1) Arkhangelsky, D. and Imbens, G. W. (2024). "Fixed effects and the generalized Mundlak estimator." The Review of Economic Studies, 91(5), 2545–2571. · [DOI 10.1093/restud/rdad089](https://doi.org/10.1093/restud/rdad089) (2) Baltagi, B. H. (2023). "The two-way Mundlak estimator." Econometric Reviews, 42(2), 240–246. · [DOI 10.1080/07474938.2023.2178139](https://doi.org/10.1080/07474938.2023.2178139) (3) Wallace, T. D. and Ashiq Hussain (1969): “The use of error components models in combining cross section with time series data,” *Econometrica*, 37, 55-72. · [DOI 10.2307/1909205](https://doi.org/10.2307/1909205) (4) Wooldridge, J. M. (2025). "Two-way fixed effects, the two-way Mundlak regression, and difference-in-differences estimators." Empirical Economics, 69, 2545–2587. · [DOI 10.1007/s00181-025-02807-z](https://doi.org/10.1007/s00181-025-02807-z)

---

### Procedure (17.27 two-step residual regression for unbalanced two-way fixed effects)

**Depends on:** Definition (17.8 within transformation and demeaning operators), Definition (17.27 two-way error component model and two-way within estimator)

**Statement.**
The second computational approach is to eliminate the time effects by residual regression. This is done by the following steps. First, subtract individual-specific means for (17.67). This yields

$$
    \dot{Y} _ {i t}=\dot{X} _ {i t}^{\prime} \beta+\dot{\tau} _ {t}^{\prime} v+\dot{\varepsilon} _ {i t} .
$$

Second, regress $\dot{Y} _ {i t}$ on $\dot{\tau} _ {t}$ to obtain a residual $\ddot{Y} _ {i t}$ and regress each element of $\dot{X} _ {i t}$ on $\dot{\tau} _ {t}$ to obtain a residual $\ddot{X} _ {i t}$. Third, regress $\ddot{Y} _ {i t}$ on $\ddot{X} _ {i t}$ to obtain the within estimator of $\beta$. These steps eliminate the fixed effects $v _ {t}$ so the estimator is invariant to their value. What is important about this two-step procedure is that the second step is not a within transformation across the time index but rather standard regression.

**Referenced equations:**

$$
    Y _ {i t}=X _ {i t}^{\prime} \beta+\tau _ {t}^{\prime} v+u _ {i}+\varepsilon _ {i t} . \qquad (17.67)
$$

**Note (addendum).** Mathematical completion (exact FWL equivalence, bipartite connectivity rank condition, and degrees of freedom): Let $𝑫 \in ℝ^{n \times N}$ and $𝑻 _ {\mathrm{dum}} \in ℝ^{n \times T}$ denote the individual and time indicator matrices on an arbitrary unbalanced panel ($n = \sum _ {i=1}^{N} T _ {i}$). Because $𝑫𝟏 _ {N} = 𝟏 _ {n} = 𝑻 _ {\mathrm{dum}}𝟏 _ {T}$, $\mathop{\mathrm{col}}\nolimits(𝑫) \cap \mathop{\mathrm{col}}\nolimits(𝑻 _ {\mathrm{dum}})$ always has dimension at least ${1}$ (and equals $C$, the number of connected components of the bipartite individual–time observation graph $𝒢 = (\lbrace1, \dots, N\rbrace \sqcup \lbrace1, \dots, T\rbrace, \lbrace(i, t): t \in S _ {i}\rbrace)$; Abowd, Kramarz and Margolis (1999)), so $\dot{𝑻} := 𝑴 _ {𝑫}𝑻 _ {\mathrm{dum}}$ has $\dot{𝑻}𝟏 _ {T} = 𝟎$ and $\mathop{\mathrm{rank}}\nolimits(\dot{𝑻}) = T - C$ (assuming $T _ {i} \ge 1$ and $N _ {t} \ge 1$ for all $i, t$; $C = 1$ when $𝒢$ is connected, in which case dropping one baseline column from $\tau _ {t}$ makes the remaining $T - 1$ columns of $\dot{𝑻} _ {-1}$ full column rank, or else the Moore–Penrose pseudoinverse $(\dot{𝑻}^{\prime}\dot{𝑻})^{+}$ defines the unique orthogonal projector $𝑷 _ {\dot{𝑻}} = \dot{𝑻}(\dot{𝑻}^{\prime}\dot{𝑻})^{+}\dot{𝑻}^{\prime}$). Since $\mathop{\mathrm{col}}\nolimits(\dot{𝑻}) \subseteq \mathop{\mathrm{col}}\nolimits(𝑴 _ {𝑫})$, we have $𝑴 _ {𝑫}𝑷 _ {\dot{𝑻}} = 𝑷 _ {\dot{𝑻}}𝑴 _ {𝑫} = 𝑷 _ {\dot{𝑻}}$, so $𝑴 _ {𝑫,𝑻} := (𝑰 _ {n} - 𝑷 _ {\dot{𝑻}})𝑴 _ {𝑫} = 𝑴 _ {𝑫} - 𝑷 _ {\dot{𝑻}}$ is symmetric idempotent and equals the exact orthogonal projector onto $\mathop{\mathrm{col}}\nolimits([𝑫, 𝑻 _ {\mathrm{dum}}])^{\perp}$ of rank $n - N - T + C$. Provided $\ddot{𝑿}^{\prime}\ddot{𝑿} = 𝑿^{\prime}𝑴 _ {𝑫,𝑻}𝑿 \gt 𝟎$ (hence $n - N - T + C \ge k$), `Theorem 3.5` guarantees that step 3 OLS $(\ddot{𝑿}^{\prime}\ddot{𝑿})^{-1}\ddot{𝑿}^{\prime}\ddot{𝒀}$ equals the joint two-way LSDV slope on (17.67) identically (note that classical standard errors from step 3 alone must adjust residual degrees of freedom from $n - k$ to $n - N - T + C - k$, and under fixed $T$ as $N \to \infty$ with connected $𝒢$, the $T - 1$ time-dummy slopes are $\sqrt{N}$-consistent so individual-clustered CRVE (17.39) on (17.67) remains consistent without $T$-clustering when $v _ {t}$ captures all common shocks).

**Note.** Section 17.27 Two-Way Error Components. Source passage: Ch_17/Ch_17.md, lines 1400-1406; manuscript p. 631.

**Note (references).** (1) Abowd, John M., Francis Kramarz, and David N. Margolis (1999): “High wage workers and high wage firms,” *Econometrica*, 67, 251-333. · [DOI 10.1111/1468-0262.00020](https://doi.org/10.1111/1468-0262.00020)

---

### Definition (17.28 fixed effects 2SLS model and estimator)

**Depends on:** Definition (17.7 fixed effect model), Definition (17.8 within transformation and demeaning operators), Definition (17.11 dummy variable estimator)

**Statement.**
Take the fixed effects model

$$
    Y _ {i t}=X _ {i t}^{\prime} \beta+u _ {i}+\varepsilon _ {i t} . \qquad (17.68)
$$

We say $X _ {i t}$ is exogenous for $\varepsilon _ {i t}$ if $𝔼\left[X _ {i t} \varepsilon _ {i t}\right]=0$, and we say $X _ {i t}$ is endogenous for $\varepsilon _ {i t}$ if $𝔼\left[X _ {i t} \varepsilon _ {i t}\right] \neq 0$. In Chapter 12 we discussed several economic examples of endogeneity and the same issues apply in the panel data context. The primary difference is that in the fixed effects model we only need to be concerned if the regressors are correlated with the idiosyncratic error $\varepsilon _ {i t}$, as correlation between $X _ {i t}$ and $u _ {i}$ is allowed.

As in Chapter 12 if the regressors are endogenous the fixed effects estimator will be biased and inconsistent for the structural coefficient $\beta$. The standard approach to handling endogeneity is to specify instrumental variables $Z _ {i t}$ which are both relevant (correlated with $X _ {i t}$ ) yet exogenous (uncorrelated with $\varepsilon _ {i t}$ ).

Let $Z _ {i t}$ be an ${\ell \times 1}$ instrumental variable where $\ell \geq k$. As in the cross-section case, $Z _ {i t}$ may contain both included exogenous variables (variables in $X _ {i t}$ that are exogenous) and excluded exogenous variables (variables not in $X _ {i t}$ ). Let $𝒁 _ {i}$ be the stacked instruments by individual and $𝒁$ be the stacked instruments for the full sample.

The dummy variable formulation of the fixed effects model is $Y _ {i t}=X _ {i t}^{\prime} \beta+d _ {i}^{\prime} u+\varepsilon _ {i t}$ where $d _ {i}$ is an $N \times 1$ vector of dummy variables, one for each individual in the sample. The model in matrix notation for the full sample is

$$
    𝒀=𝑿 \beta+𝑫 u+\boldsymbol{\varepsilon} . \qquad (17.69)
$$

Consider 2SLS estimation of $\beta$ using the instruments $𝒁$ for $𝑿$. Since $𝑫$ is an included exogenous variable it should also be used as an instrument. Thus 2SLS estimation of the fixed effects model (17.68) is algebraically 2SLS of the regression (17.69) of $𝒀$ on $(𝑿, 𝑫)$ using the pair $(𝒁, 𝑫)$ as instruments.

**Note (addendum).** Mathematical completion: Two panel-specific exogeneity subtleties in Section 17.28 are essential: (1) Although the prose defines contemporaneous exogeneity $𝔼[X _ {it}\varepsilon _ {it}] = 𝟎$ vs endogeneity $𝔼[X _ {it}\varepsilon _ {it}] \ne 𝟎$ by analogy with cross-section Chapter 12, in $\text{fixed-}T$ fixed-effects 2SLS **both included exogenous regressors and excluded instruments $Z _ {it} \in ℝ^{\ell}$ ($\ell \ge k$) must be strictly exogenous across all periods $s, t$**, i.e. $𝔼[Z _ {is}\varepsilon _ {it}] = 𝟎$ for all $s, t \in \lbrace1, \dots, T\rbrace$ (`Assumption 17.4`.3), because within-demeaning $\dot{Z} _ {it} = Z _ {it} - T _ {i}^{-1}\sum _ {s \in S _ {i}} Z _ {is}$ mixes all periods $s \in S _ {i}$ (if $Z _ {i t}$ is merely predetermined, e.g. $Z _ {i t} = Y _ {i,t-1}$, within-demeaned 2SLS is inconsistent for fixed $T$ and one must instead use first-differencing or forward orthogonal deviations as in Sections 17.38–17.43!). (2) Conversely, correlation between $Z _ {i t}$ and the individual fixed effect $u _ {i}$ ($𝔼[Z _ {it}u _ {i}] \ne 𝟎$) is *completely unrestricted*, because including the dummy matrix $𝑫$ as both regressor and instrument projects $u _ {i}$ out via $𝑴 _ {𝑫}𝑫u = 𝟎$ (`Result (17.28 within-transformation representation of fixed effects 2SLS)`). Finite-sample existence and uniqueness of dummy-variable 2SLS on (17.69) require $T _ {i} \ge 1$ ($\forall i$), $\dot{𝒁}^{\prime}\dot{𝒁} = 𝒁^{\prime}𝑴 _ {𝑫}𝒁 \gt 𝟎$ (hence $n - N \ge \ell$, ruling out time-invariant instruments!), and $\mathop{\mathrm{rank}}\nolimits(\dot{𝒁}^{\prime}\dot{𝑿}) = k$.

**Note.** Section 17.28 Instrumental Variables. Source passage: Ch_17/Ch_17.md, lines 1418-1434, 1438-1438; manuscript p. 631-632.

---

[Previous part](part_06.md) · [Next part](part_08.md)
