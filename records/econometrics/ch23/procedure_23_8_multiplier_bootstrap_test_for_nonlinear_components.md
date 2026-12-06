[Econometrics: records](../README.md) / [`ch23`](README.md)

### Procedure (23.8 multiplier bootstrap test for nonlinear components)

**Depends on:** Definition (23.3 nonlinear least squares estimator), Definition (23.8 sup-F test for nonlinear components)

**Statement.**
The asymptotic theory of the test has been worked out by Andrews and Ploberger (1994) and B. E. Hansen (1996). In particular, Hansen shows the validity of the multiplier bootstrap for calculation of p-values for independent observations. The method is as follows.

1. On the observations $\left(Y _ {i}, X _ {i}\right)$ calculate the F test statistic for $ℍ _ {0}$ against $ℍ _ {1}$ (or any other standard statistic such as a Wald or likelihood ratio).
2. For $b=1, \ldots, B$ :
    (a) Generate $n$ random variables $\xi _ {i}^{\ast}$ with mean zero and variance 1 (standard choices are normal and Rademacher).
    (b) Set $Y _ {i}^{\ast}=\widehat{e} _ {i} \xi _ {i}^{\ast}$ where $\widehat{e} _ {i}$ are the NLLS residuals.
    (c) On $\left(Y _ {i}^{\ast}, X _ {i}\right)$ calculate the F statistic $\mathrm{F} _ {b}^{\ast}$ for $ℍ _ {0}$ against $ℍ _ {1}$.

3. The multiplier bootstrap p-value is $p _ {n}^{\ast}=\frac{1}{B} \sum _ {b=1}^{B} \mathbb{1}\left\lbrace\mathrm{F} _ {b}^{\ast}\gt\mathrm{F}\right\rbrace$.
4. If $p _ {n}^{\ast}\lt\alpha$ the test is significant at level $\alpha$.
5. Critical values can be calcualted as empirical quantiles of the bootstrap statistics $\mathrm{F} _ {b}^{\ast}$.

In step 2b you can alternatively set $Y _ {i}^{\ast}=\widehat{\beta}^{\prime} Z _ {i}+\widehat{e} _ {i} \xi _ {i}^{\ast}$. Tests on $\delta$ are invariant to the bootstrap value of $\delta$. What is important is that the bootstrap data satisfy the null hypothesis.

**Note (printed slip).** The paragraph following step 5 prints $Y _ {i}^{\ast}=\widehat{\beta}^{\prime} Z _ {i}+\widehat{e} _ {i} \xi _ {i}^{\ast}$ and states that 'Tests on $\delta$ are invariant to the bootstrap value of $\delta$'; in this section's notation the linear regressor is $X _ {i}$ rather than $Z _ {i}$, and tests of $ℍ _ {0}: \delta=0$ are invariant to the bootstrap value of $\beta$ (whereas the bootstrap DGP must set $\delta=0$ to satisfy $ℍ _ {0}$).

**Note (addendum).** Mathematical completion: Require the multipliers $\lbrace\xi _ {i}^{\ast}\rbrace _ {i=1}^{n}$ to be drawn i.i.d. across $i = 1, \dots, n$ (and independently across $b = 1, \dots, B$) *independently of the sample* $𝒲 _ {n} := \lbrace(Y _ {i}, X _ {i})\rbrace _ {i=1}^{n}$, with $𝔼[\xi _ {i}^{\ast} \mid 𝒲 _ {n}] = 0$, $𝔼[(\xi _ {i}^{\ast})^{2} \mid 𝒲 _ {n}] = 1$, and $𝔼[(\xi _ {i}^{\ast})^{4} \mid 𝒲 _ {n}] \lt \infty$. Under $ℍ _ {0}: \delta = 0$, even though $\widehat{\gamma}$ converges in distribution rather than in probability, $\sup _ {\gamma \in \Gamma}(\Vert\widehat{\beta}(\gamma) - \beta _ {0}\Vert + \Vert\widehat{\delta}(\gamma)\Vert) = O _ {p}(n^{-1/2})$ implies $\widehat{e} _ {i} = e _ {i} - X _ {i}^{\prime}(\widehat{\beta}(\widehat{\gamma}) - \beta _ {0}) - X _ {i}(\widehat{\gamma})^{\prime}\widehat{\delta}(\widehat{\gamma})$ approximates $e _ {i}$ uniformly in sample second moments (while under fixed alternatives $\delta _ {0} \ne 0$, consistency of $(\widehat{\beta}, \widehat{\delta}, \widehat{\gamma})$ prevents the variance inflation suffered by restricted OLS residuals $\widetilde{e} _ {i}$, improving finite-sample power). Conditional on $𝒲 _ {n}$, the residualized bootstrap score process $s _ {n}^{\ast}(\gamma) := n^{-1/2}\sum _ {i=1}^{n}\widehat{\widetilde{X}} _ {i}(\gamma)\widehat{e} _ {i}\xi _ {i}^{\ast}$ has exact mean ${0}$ and conditional covariance $n^{-1}\sum _ {i=1}^{n}\widehat{\widetilde{X}} _ {i}(\gamma _ {1})\widehat{\widetilde{X}} _ {i}(\gamma _ {2})^{\prime}\widehat{e} _ {i}^{2} \xrightarrow{p} 𝔼[\widetilde{X} _ {i}(\gamma _ {1})\widetilde{X} _ {i}(\gamma _ {2})^{\prime}e _ {i}^{2}] =: 𝑽(\gamma _ {1}, \gamma _ {2})$, so by the conditional multiplier CLT (Hansen (1996, Theorem 2)) $\mathrm{F} _ {b}^{\ast}$ converges weakly in probability conditional on $𝒲 _ {n}$ to the exact asymptotic null distribution $\mathrm{F} _ {\infty} := \sup _ {\gamma \in \Gamma}\sigma^{-2}𝑮(\gamma)^{\prime}𝑲(\gamma, \gamma)^{-1}𝑮(\gamma)$ ($𝑮$ Gaussian with covariance $𝑽$, automatically adapting to conditional heteroskedasticity!). Provided the CDF of $\mathrm{F} _ {\infty}$ is continuous at its $1 - \alpha$ quantile (guaranteed when $𝑽(\gamma, \gamma) \gt 0$ on $\Gamma$ by Tsirelson's theorem for Gaussian-process suprema), $\lim _ {n, B \to \infty}ℙ[p _ {n}^{\ast} \lt \alpha] = \alpha$. Finally, invariance in step 2(b) under $Y _ {i}^{\ast} = X _ {i}^{\prime}b + \widehat{e} _ {i}\xi _ {i}^{\ast}$ for *any* $b \in ℝ^{k}$ holds identically in finite samples because both $𝑴 _ {X} = 𝑰 _ {n} - 𝑿(𝑿^{\prime}𝑿)^{-1}𝑿^{\prime}$ and $𝑴 _ {[𝑿, 𝑿(\gamma)]}$ annihilate $𝑿b$.

**Note.** Valid for independent observations; asymptotic justification is attributed by the text to Andrews and Ploberger (1994) and B. E. Hansen (1996). Section 23.8 Testing for Nonlinear Components. Source passage: Ch_23/Ch_23.md, lines 438-450; manuscript p. 785-786.

**Note (references).** (1) Andrews, Donald W. K. and Werner Ploberger (1994): “Optimal tests when a nuisance parameter is present only under the alternative,” *Econometrica,* 62, 1383-1414. · [DOI 10.2307/2951753](https://doi.org/10.2307/2951753) (2) Hansen, Bruce E. (1996): “Inference when a nuisance parameter is not identified under the null hypothesis,” *Econometrica*, 64, 413-430. · [DOI 10.2307/2171789](https://doi.org/10.2307/2171789)
