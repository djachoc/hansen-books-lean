[Econometrics: records](../README.md) / [`ch12`](../ch12.md) / part 10 of 14

### Theorem 12.14

**Depends on:** Theorem 12.9, Definition (12.28 control function regression), Definition (12.29 control function Wald and F endogeneity tests)

**Regime.** i.i.d. regular generated-regressor regime under H_0: E[X_2 e] = 0 (equivalently alpha = 0); inherited: Theorem 12.9

**Delivers.** null convergence W ->\_d chi^2\_{k_2} and asymptotic size alpha of the robust control-function endogeneity test

**Statement.**
**Theorem 12.14** Under $ℍ _ {0}, W \underset{d}{\longrightarrow} \chi _ {k _ {2}}^{2}$. Let $c _ {1-\alpha}$ solve $ℙ\left[\chi _ {k _ {2}}^{2} \leq c _ {1-\alpha}\right]=1-\alpha$. The test "Reject $ℍ _ {0}$ if $W\gt c _ {1-\alpha}$ " has asymptotic size $\alpha$.

**Referenced equations:**

$$
    \begin{aligned}
    Y & =X _ {1}^{\prime} \beta _ {1}+X _ {2}^{\prime} \beta _ {2}+u _ {2}^{\prime} \alpha+\nu  \qquad (12.59)\cr
    𝔼\left[X _ {1} \nu\right] & =0 \cr
    𝔼\left[X _ {2} \nu\right] & =0 \cr
    𝔼\left[u _ {2} \nu\right] & =0 .
    \end{aligned}
$$

$$
    Y _ {i}=X _ {i}^{\prime} \widehat{\beta}+\widehat{u} _ {2 i}^{\prime} \widehat{\alpha}+\widehat{\nu} _ {i} . \qquad (12.63)
$$

**Proof.**
Notice that $𝔼\left[X _ {2} e\right]=0$ if and only if $𝔼\left[u _ {2} e\right]=0$, so the hypothesis can be restated as $ℍ _ {0}: \alpha=0$ against $ℍ _ {1}: \alpha \neq 0$. Thus a natural test is based on the Wald statistic $W$ for $\alpha=0$ in the control function regression (12.28). Under Theorem 12.9, Theorem 12.10, and $ℍ _ {0}, W$ is asymptotically chi-square with $k _ {2}$ degrees of freedom. In addition, under the normal regression assumption the $F$ statistic has an exact $F\left(k _ {2}, n-k _ {1}-2 k _ {2}\right)$ distribution. We accept the null hypothesis that $X _ {2}$ is exogenous if $W$ (or F) is smaller than the critical value, and reject in favor of the hypothesis that $X _ {2}$ is endogenous if the statistic is larger than the critical value.

**Note (printed slip).** The justification paragraph cites 'the control function regression (12.28)', which is the Wald estimator; read '(12.59)' (or '(12.63)').

**Note (addendum).** Mathematical completion: State the complete `Mathlib` hypotheses omitted from the printed theorem box (Wooldridge (1995, Section 3); Rivers and Vuong (1988, Theorem 3)): assume `Assumption 12.1` holds (in particular i.i.d. $(Y _ {i}, X _ {i}, Z _ {i}) _ {i=1}^{n}$, $𝔼[ZZ^{\prime}] \gt 0$, full-rank relevance $\mathop{\mathrm{rank}}\nolimits(𝔼[ZX^{\prime}]) = k$—equivalently $\mathop{\mathrm{rank}}\nolimits(\Gamma _ {22}) = k _ {2}$—and maintained instrument exogeneity $𝔼[Z e] = 0$), together with finite fourth moments $𝔼[Y^{4}] \lt \infty$, $𝔼\Vert X\Vert^{4} \lt \infty$, $𝔼\Vert Z\Vert^{4} \lt \infty$, reduced-form non-degeneracy $\Sigma _ {22} := 𝔼[u _ {2}u _ {2}^{\prime}] \gt 0$, and positive-definite null asymptotic covariance $𝑽 _ {\alpha}^{H _ {0}} \gt 0$ (implied, e.g., by $𝔼[\widetilde{D}\widetilde{D}^{\prime}e^{2}] \gt 0$ for $\widetilde{D} := (X _ {1}^{\prime}, X _ {2}^{\prime}, u _ {2}^{\prime})^{\prime}$). Complete step-by-step proof reducing (12.63) rigorously to `Theorem 12.9`: (1) *Equivalence of* $ℍ _ {0} : 𝔼[X _ {2}e] = 0$ *and* $\alpha = 0$: Under the maintained condition $𝔼[Z e] = 0$, $X _ {2} = \Gamma _ {12}^{\prime}Z _ {1} + \Gamma _ {22}^{\prime}Z _ {2} + u _ {2}$ yields $𝔼[X _ {2}e] = \Gamma _ {12}^{\prime}𝔼[Z _ {1}e] + \Gamma _ {22}^{\prime}𝔼[Z _ {2}e] + 𝔼[u _ {2}e] = 𝔼[u _ {2}e]$; since $\Sigma _ {22} \gt 0$, $\alpha = \Sigma _ {22}^{-1}𝔼[u _ {2}e] = 0 \iff 𝔼[u _ {2}e] = 0 \iff 𝔼[X _ {2}e] = 0$, and under $ℍ _ {0}$ we have $\nu = e - u _ {2}^{\prime}\cdot 0 = e$. (2) *Exact embedding into `Theorem 12.9`*: Notice that $\widehat{u} _ {2i} = X _ {2i} - \widehat{\Gamma}^{\prime}Z _ {i}$ depends on *both* $X _ {2i}$ and $Z _ {i}$ (not $Z _ {i}$ alone!). Under $ℍ _ {0} : 𝔼[X _ {2}e] = 0$ combined with $𝔼[Z e] = 0$, define the expanded exogenous vector $\widetilde{Z} _ {i} := (X _ {2i}^{\prime}, Z _ {i}^{\prime})^{\prime} \in ℝ^{k _ {2} + \ell}$, which satisfies $𝔼[\widetilde{Z} _ {i}e _ {i}] = (𝔼[X _ {2}e]^{\prime}, 𝔼[Ze]^{\prime})^{\prime} = 0$ and $𝔼\Vert\widetilde{Z}\Vert^{4} \le 8𝔼\Vert X _ {2}\Vert^{4} + 8𝔼\Vert Z\Vert^{4} \lt \infty$! Then the control-function regressor vector $\widehat{D} _ {i} := (X _ {1i}^{\prime}, X _ {2i}^{\prime}, \widehat{u} _ {2i}^{\prime})^{\prime} = \widehat{𝑨} _ {\mathrm{cf}}^{\prime}\widetilde{Z} _ {i}$ *is* an exact linear generated regressor from $\widetilde{Z} _ {i}$, where $\widehat{𝑨} _ {\mathrm{cf}} \xrightarrow{p} 𝑨 _ {\mathrm{cf}}$ with $𝑨 _ {\mathrm{cf}}^{\prime}\widetilde{Z} _ {i} = \widetilde{D} _ {i} = (X _ {1i}^{\prime}, X _ {2i}^{\prime}, u _ {2i}^{\prime})^{\prime}$! (3) *Proof that* $𝔼[\widetilde{D}\widetilde{D}^{\prime}] \gt 0$ *requires* $\mathop{\mathrm{rank}}\nolimits(\Gamma _ {22}) = k _ {2}$: For $c = (c _ {1}^{\prime}, c _ {2}^{\prime}, c _ {3}^{\prime})^{\prime} \in ℝ^{k _ {1} + 2k _ {2}}$, $\widetilde{D}^{\prime}c = Z _ {1}^{\prime}(c _ {1} + \Gamma _ {12}c _ {2}) + Z _ {2}^{\prime}\Gamma _ {22}c _ {2} + u _ {2}^{\prime}(c _ {2} + c _ {3})$; since $Z \perp u _ {2}$ in $L^{2}$ with $𝔼[ZZ^{\prime}] \gt 0$ and $\Sigma _ {22} \gt 0$, $𝔼[(\widetilde{D}^{\prime}c)^{2}] = 0 \iff c _ {2} + c _ {3} = 0$, $\Gamma _ {22}c _ {2} = 0$, and $c _ {1} + \Gamma _ {12}c _ {2} = 0$, which forces $c = 0$ *if and only if* $\mathop{\mathrm{rank}}\nolimits(\Gamma _ {22}) = k _ {2}$! (Counterexample if $\mathop{\mathrm{rank}}\nolimits(\Gamma _ {22}) = k _ {2}$ is dropped: if $\Gamma _ {22} = 0$, $u _ {2} = X _ {2} - \Gamma _ {12}^{\prime}X _ {1}$ is collinear with $(X _ {1}, X _ {2})$ in the population so $𝔼[\widetilde{D}\widetilde{D}^{\prime}]$ is singular and $W$ fails to converge to $\chi _ {k _ {2}}^{2}$!) Applying `Theorem 12.9` to $(Y _ {i}, \widetilde{Z} _ {i}, \widehat{𝑨} _ {\mathrm{cf}})$ under $\alpha = 0$ immediately yields $W \xrightarrow{d} \chi _ {k _ {2}}^{2}$ and $ℙ(W \gt c _ {1-\alpha} \mid ℍ _ {0}) \to \alpha$.

**Note.** The paragraph preceding (12.63) establishes the equivalence of $ℍ _ 0: 𝔼[X _ 2 e] = 0$ with $ℍ _ 0: \alpha = 0$ and invokes Theorem 12.9. Section 12.29 Endogeneity Tests. Source passage: Ch_12/Ch_12.md, lines 2059-2059; proof lines 2043-2043; manuscript p. 373.

**Note (references).** (1) Rivers, Douglas and Quang H. Vuong (1988): “Limited information estimators and exogeneity tests for simultaneous probit models,” *Journal of Econometrics*, 39, 347-366. · [DOI 10.1016/0304-4076(88)90063-2](https://doi.org/10.1016/0304-4076%2888%2990063-2) (2) Wooldridge, Jeffrey M. (1995): “Score diagnostics for linear models estimated by two stage least squares,” in *Advances in Econometrics and Quantitative Economics: Essays in Honor of Professor C. R. Rao*, G. S. Maddala, Peter C. B. Phillips, and T. N. Srinivasan (editors), 66-87. Blackwell. · [ISBN 1-55786-382-2](https://openlibrary.org/isbn/1557863822)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch12/GeneratedRegressors.lean#L3588-L4210)

---

### Theorem 12.15

**Depends on:** Theorem 12.10, Definition (12.28 control function regression), Definition (12.29 control function Wald and F endogeneity tests)

**Regime.** exact conditional normality e &#124; X, Z ~ N(0, sigma^2) under H_0: E[X_2 e] = 0

**Delivers.** exact null distribution F ~ F(k_2, n - k_1 - 2k_2) and exact size alpha of the control-function F test

**Statement.**
**Theorem 12.15** Suppose $e \mid X, Z \sim \mathrm{\nobreakspace N}\left(0, \sigma^{2}\right)$. Under $ℍ _ {0}, \mathrm{\nobreakspace F} \sim F\left(k _ {2}, n-k _ {1}-2 k _ {2}\right)$. Let $c _ {1-\alpha}$ solve $ℙ\left[F\left(k _ {2}, n-k _ {1}-2 k _ {2}\right) \leq c _ {1-\alpha}\right]=1-\alpha$. The test "Reject $ℍ _ {0}$ if $\mathrm{F}\gt$ $c _ {1-\alpha}$ " has exact size $\alpha$.

**Referenced equations:**

$$
    \begin{aligned}
    Y & =X _ {1}^{\prime} \beta _ {1}+X _ {2}^{\prime} \beta _ {2}+u _ {2}^{\prime} \alpha+\nu  \qquad (12.59)\cr
    𝔼\left[X _ {1} \nu\right] & =0 \cr
    𝔼\left[X _ {2} \nu\right] & =0 \cr
    𝔼\left[u _ {2} \nu\right] & =0 .
    \end{aligned}
$$

$$
    Y _ {i}=X _ {i}^{\prime} \widehat{\beta}+\widehat{u} _ {2 i}^{\prime} \widehat{\alpha}+\widehat{\nu} _ {i} . \qquad (12.63)
$$

**Proof.**
Notice that $𝔼\left[X _ {2} e\right]=0$ if and only if $𝔼\left[u _ {2} e\right]=0$, so the hypothesis can be restated as $ℍ _ {0}: \alpha=0$ against $ℍ _ {1}: \alpha \neq 0$. Thus a natural test is based on the Wald statistic $W$ for $\alpha=0$ in the control function regression (12.28). Under Theorem 12.9, Theorem 12.10, and $ℍ _ {0}, W$ is asymptotically chi-square with $k _ {2}$ degrees of freedom. In addition, under the normal regression assumption the $F$ statistic has an exact $F\left(k _ {2}, n-k _ {1}-2 k _ {2}\right)$ distribution. We accept the null hypothesis that $X _ {2}$ is exogenous if $W$ (or F) is smaller than the critical value, and reject in favor of the hypothesis that $X _ {2}$ is endogenous if the statistic is larger than the critical value.

**Note (printed slip).** The justification paragraph cites 'the control function regression (12.28)'; read '(12.59)' (or '(12.63)').

**Note (addendum).** Mathematical completion: Precise finite-sample hypotheses for `Theorem 12.15` (Wu (1973, Theorem 2)) are $n \gt k _ {1} + 2k _ {2}$, $\sigma^{2} \gt 0$, joint conditional normality $𝒆 \mid (𝑿, 𝒁) \sim \mathrm{N}(0, \sigma^{2}𝑰 _ {n})$ across the $n$ sample observations (note that $𝔼[𝒆 \mid 𝑿, 𝒁] = 0$ already encodes the null hypothesis $ℍ _ {0}$ in conditional-mean form, since $𝔼[X _ {2i}e _ {i}] = 𝔼[X _ {2i}𝔼[e _ {i} \mid 𝑿, 𝒁]] = 0$ and $𝔼[Z _ {i}e _ {i}] = 0$ by `Theorem 2.1` and `Theorem 2.3`; under joint normality of $(Y, X, Z)$, uncorrelatedness $ℍ _ {0} : 𝔼[X _ {2}e] = 0$ together with $𝔼[Z e] = 0$ is equivalent to $e \perp (X, Z)$ and hence $𝒆 \mid (𝑿, 𝒁) \sim \mathrm{N}(0, \sigma^{2}𝑰 _ {n})$!), almost-sure full column rank $\mathop{\mathrm{rank}}\nolimits([𝑿 _ {1}, 𝑿 _ {2}, \widehat{𝑼} _ {2}]) = k _ {1} + 2k _ {2}$ (requiring $\ell _ {2} \ge k _ {2}$, $\mathop{\mathrm{rank}}\nolimits(𝒁) = \ell$, $\mathop{\mathrm{rank}}\nolimits(𝑷 _ {𝒁}𝑿) = k$, and $\widehat{𝑼} _ {2}^{\prime}\widehat{𝑼} _ {2} \gt 0$), and definition of $\mathrm{F} = W^{0}/k _ {2} = \frac{\widehat{\alpha}^{\prime}(\widehat{𝑼} _ {2}^{\prime}𝑴 _ {𝑿}\widehat{𝑼} _ {2})\widehat{\alpha}/k _ {2}}{\widehat{\boldsymbol{\nu}}^{\prime}\widehat{\boldsymbol{\nu}}/(n - k _ {1} - 2k _ {2})}$ using the degrees-of-freedom-adjusted residual variance denominator $n - k _ {1} - 2k _ {2}$. Because $\widehat{𝑼} _ {2} = (𝑰 _ {n} - 𝑷 _ {𝒁})𝑿 _ {2}$ is a deterministic measurable function of $(𝑿, 𝒁)$ and under $ℍ _ {0}$ we have $𝒀 = 𝑿 _ {1}\beta _ {1} + 𝑿 _ {2}\beta _ {2} + \widehat{𝑼} _ {2}\cdot 0 + 𝒆$, `Theorem 12.10` (with total regressor dimension $k _ {1} + 2k _ {2}$ and restriction dimension $q = k _ {2}$) delivers $\mathrm{F} \sim F(k _ {2}, n - k _ {1} - 2k _ {2})$ conditionally on $(𝑿, 𝒁)$ and hence unconditionally; continuity of the $F(k _ {2}, n - k _ {1} - 2k _ {2})$ CDF yields exact finite-sample size $ℙ(\mathrm{F} \gt c _ {1-\alpha} \mid ℍ _ {0}) = \alpha$.

**Note.** The paragraph preceding (12.63) reduces $ℍ _ 0$ to $\alpha = 0$ in the $(k _ 1 + 2k _ 2)$-regressor control function regression and invokes Theorem 12.10 (note that $\widehat{u} _ 2$ is a deterministic function of $(𝑿, 𝒁)$, so classical normal regression theory conditional on $(𝑿, 𝒁)$ applies when $F = W^0 / k _ 2$ uses the degrees-of-freedom-adjusted variance estimator). Section 12.29 Endogeneity Tests. Source passage: Ch_12/Ch_12.md, lines 2061-2061; proof lines 2043-2043; manuscript p. 373.

**Note (references).** (1) Wu, De-Min (1973): “Alternative tests of independence between stochastic regressors and disturbances,” *Econometrica*, 41, 733-750. · [DOI 10.2307/1914093](https://doi.org/10.2307/1914093)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch12/EndogeneityAndOveridentification.lean#L1686-L1830)

---

### Result (12.29 Durbin-Wu-Hausman endogeneity statistic and equivalence to control function Wald statistic)

**Depends on:** Definition (12.12 projection-matrix and fitted-value representations of 2SLS), Definition (12.29 control function Wald and F endogeneity tests)

**Regime.** deterministic sample algebra for T = W^0 and full-contrast invariance under common sigma_hat^2 from (12.63); conditional homoskedasticity under H_0 for the Hausman variance difference

**Delivers.** Durbin-Wu-Hausman contrast statistic T in (12.64) and exact algebraic equalities between subvector T, full-contrast (beta_hat - beta_tilde), and control-function homoskedastic Wald statistic W^0

**Statement.**
There is an alternative (and traditional) way to derive a test for endogeneity. Under $ℍ _ {0}$, both OLS and 2SLS are consistent estimators. But under $ℍ _ {1}$ they converge to different values. Thus the difference between the OLS and 2SLS estimators is a valid test statistic for endogeneity. It also measures what we often care most about - the impact of endogeneity on the parameter estimates. This literature was developed under the assumption of conditional homoskedasticity (and it is important for these results) so we assume this condition for the development of the statistic.

Let $\widehat{\beta}=\left(\widehat{\beta} _ {1}, \widehat{\beta} _ {2}\right)$ be the OLS estimator and let $\widetilde{\beta}=\left(\widetilde{\beta} _ {1}, \widetilde{\beta} _ {2}\right)$ be the 2SLS estimator. Under $ℍ _ {0}$ and homoskedasticity the OLS estimator is Gauss-Markov efficient so by the Hausman equality

$$
    \begin{aligned}
    \mathop{\mathrm{var}}\nolimits\left[\widehat{\beta} _ {2}-\widetilde{\beta} _ {2}\right] & =\mathop{\mathrm{var}}\nolimits\left[\widetilde{\beta} _ {2}\right]-\mathop{\mathrm{var}}\nolimits\left[\widehat{\beta} _ {2}\right] \cr
    & =\left(\left(𝑿 _ {2}^{\prime}\left(𝑷 _ {𝒁}-𝑷 _ {1}\right) 𝑿 _ {2}\right)^{-1}-\left(𝑿 _ {2}^{\prime} 𝑴 _ {1} 𝑿 _ {2}\right)^{-1}\right) \sigma^{2}
    \end{aligned}
$$

where $𝑷 _ {𝒁}=𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime}, 𝑷 _ {1}=𝑿 _ {1}\left(𝑿 _ {1}^{\prime} 𝑿 _ {1}\right)^{-1} 𝑿 _ {1}^{\prime}$, and $𝑴 _ {1}=𝑰 _ {n}-𝑷 _ {1}$. Thus a valid test statistic for $ℍ _ {0}$ is

$$
    T=\frac{\left(\widehat{\beta} _ {2}-\widetilde{\beta} _ {2}\right)^{\prime}\left(\left(𝑿 _ {2}^{\prime}\left(𝑷 _ {𝒁}-𝑷 _ {1}\right) 𝑿 _ {2}\right)^{-1}-\left(𝑿 _ {2}^{\prime} 𝑴 _ {1} 𝑿 _ {2}\right)^{-1}\right)^{-1}\left(\widehat{\beta} _ {2}-\widetilde{\beta} _ {2}\right)}{\widehat{\sigma}^{2}} \qquad (12.64)
$$

for some estimator $\widehat{\sigma}^{2}$ of $\sigma^{2}$. Durbin (1954) first proposed $T$ as a test for endogeneity in the context of IV estimation setting $\widehat{\sigma}^{2}$ to be the least squares estimator of $\sigma^{2}$. Wu (1973) proposed $T$ as a test for endogeneity in the context of 2SLS estimation, considering a set of possible estimators $\widehat{\sigma}^{2}$ including the regression estimator from (12.63). Hausman (1978) proposed a version of $T$ based on the full contrast $\widehat{\beta}-\widetilde{\beta}$, and observed that it equals the regression Wald statistic $W^{0}$ described earlier. In fact, when $\widehat{\sigma}^{2}$ is the regression estimator from (12.63) the statistic (12.64) algebraically equals both $W^{0}$ and the version of (12.64) based on the full contrast $\widehat{\beta}-\widetilde{\beta}$. We show these equalities below. Thus these three approaches yield exactly the same statistic except for possible differences regarding the choice of $\widehat{\sigma}^{2}$. Since the regression $F$ test described earlier has an exact $F$ distribution in the normal sampling model and thus can exactly control test size, this is the preferred version of the test. The general class of tests are called **Durbin-Wu-Hausman** tests, **Wu-Hausman** tests, or **Hausman** tests, depending on the author.

When $k _ {2}=1$ (there is one right-hand-side endogenous variable), which is quite common in applications, the endogeneity test can be equivalently expressed at the t-statistic for $\widehat{\alpha}$ in the estimated control function. Thus it is sufficient to estimate the control function regression and check the t-statistic for $\widehat{\alpha}$. If $\vert\widehat{\alpha}\vert\gt2$ then we can reject the hypothesis that $X _ {2}$ is exogenous for $\beta$.

**Referenced equations:**

$$
    Y _ {i}=X _ {i}^{\prime} \widehat{\beta}+\widehat{u} _ {2 i}^{\prime} \widehat{\alpha}+\widehat{\nu} _ {i} . \qquad (12.63)
$$

**Proof.**
We now show the equality of the various statistics.

We first show that the statistic (12.64) is not altered if based on the full contrast $\widehat{\beta}-\widetilde{\beta}$. Indeed, $\widehat{\beta} _ {1}-\widetilde{\beta} _ {1}$ is a linear function of $\widehat{\beta} _ {2}-\widetilde{\beta} _ {2}$, so there is no extra information in the full contrast. To see this, observe that given $\widehat{\beta} _ {2}$ we can solve by least squares to find

$$
    \widehat{\beta} _ {1}=\left(𝑿 _ {1}^{\prime} 𝑿 _ {1}\right)^{-1}\left(𝑿 _ {1}^{\prime}\left(𝒀-𝑿 _ {2} \widehat{\beta} _ {2}\right)\right)
$$

and similarly

$$
    \widetilde{\beta} _ {1}=\left(𝑿 _ {1}^{\prime} 𝑿 _ {1}\right)^{-1}\left(𝑿 _ {1}^{\prime}\left(𝒀-𝑷 _ {𝒁} 𝑿 _ {2} \widetilde{\beta}\right)\right)=\left(𝑿 _ {1}^{\prime} 𝑿 _ {1}\right)^{-1}\left(𝑿 _ {1}^{\prime}\left(𝒀-𝑿 _ {2} \widetilde{\beta}\right)\right)
$$

the second equality because $𝑷 _ {𝒁} 𝑿 _ {1}=𝑿 _ {1}$. Thus

$$
    \begin{aligned}
    \widehat{\beta} _ {1}-\widetilde{\beta} _ {1} & =\left(𝑿 _ {1}^{\prime} 𝑿 _ {1}\right)^{-1} 𝑿 _ {1}^{\prime}\left(𝒀-𝑿 _ {2} \widehat{\beta} _ {2}\right)-\left(𝑿 _ {1}^{\prime} 𝑿 _ {1}\right)^{-1} 𝑿 _ {1}^{\prime}\left(𝒀-𝑷 _ {𝒁} 𝑿 _ {2} \widetilde{\beta}\right) \cr
    & =\left(𝑿 _ {1}^{\prime} 𝑿 _ {1}\right)^{-1} 𝑿 _ {1}^{\prime} 𝑿 _ {2}\left(\widetilde{\beta} _ {2}-\widehat{\beta} _ {2}\right)
    \end{aligned}
$$

as claimed.

We next show that $T$ in (12.64) equals the homoskedastic Wald statistic $W^{0}$ for $\widehat{\alpha}$ from the regression (12.63). Consider the latter regression. Since $𝑿 _ {2}$ is contained in $𝑿$ the coefficient estimate $\widehat{\alpha}$ is invariant to replacing $\widehat{𝑼} _ {2}=𝑿 _ {2}-\widehat{𝑿} _ {2}$ with $-\widehat{𝑿} _ {2}=-𝑷 _ {𝒁} 𝑿 _ {2}$. By the FWL representation, setting $𝑴 _ {𝑿}=$ $𝑰 _ {n}-𝑿\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime}$,

$$
    \widehat{\alpha}=-\left(\widehat{𝑿} _ {2}^{\prime} 𝑴 _ {𝑿} \widehat{𝑿} _ {2}\right)^{-1} \widehat{𝑿} _ {2}^{\prime} 𝑴 _ {𝑿} 𝒀=-\left(𝑿 _ {2}^{\prime} 𝑷 _ {𝒁} 𝑴 _ {𝑿} 𝑷 _ {𝒁} 𝑿 _ {2}\right)^{-1} 𝑿 _ {2}^{\prime} 𝑷 _ {𝒁} 𝑴 _ {𝑿} 𝒀 .
$$

It follows that

$$
    W^{0}=\frac{𝒀^{\prime} 𝑴 _ {𝑿} 𝑷 _ {𝒁} 𝑿 _ {2}\left(𝑿 _ {2}^{\prime} 𝑷 _ {𝒁} 𝑴 _ {𝑿} 𝑷 _ {𝒁} 𝑿 _ {2}\right)^{-1} 𝑿 _ {2}^{\prime} 𝑷 _ {𝒁} 𝑴 _ {𝑿} 𝒀}{\widehat{\sigma}^{2}} .
$$

Our goal is to show that $T=W^{0}$. Define $\widetilde{𝑿} _ {2}=\left(𝑰 _ {n}-𝑷 _ {1}\right) 𝑿 _ {2}$ so $\widehat{\beta} _ {2}=\left(\widetilde{𝑿} _ {2}^{\prime} \widetilde{𝑿} _ {2}\right)^{-1} \widetilde{𝑿} _ {2}^{\prime} 𝒀$. Then using $\left(𝑷 _ {𝒁}-𝑷 _ {1}\right)\left(𝑰 _ {n}-𝑷 _ {1}\right)=\left(𝑷 _ {𝒁}-𝑷 _ {1}\right)$ and defining $𝑸=\widetilde{𝑿} _ {2}\left(\widetilde{𝑿} _ {2}^{\prime} \widetilde{𝑿} _ {2}\right)^{-1} \widetilde{𝑿} _ {2}^{\prime}$ we find

$$
    \begin{aligned}
    & \boldsymbol{\Delta} \stackrel{\text { def }}{=}\left(𝑿 _ {2}^{\prime}\left(𝑷 _ {𝒁}-𝑷 _ {1}\right) 𝑿 _ {2}\right)\left(\widetilde{\beta} _ {2}-\widehat{\beta} _ {2}\right) \cr
    & =𝑿 _ {2}^{\prime}\left(𝑷 _ {𝒁}-𝑷 _ {1}\right) 𝒀-\left(𝑿 _ {2}^{\prime}\left(𝑷 _ {𝒁}-𝑷 _ {1}\right) 𝑿 _ {2}\right)\left(\widetilde{𝑿} _ {2}^{\prime} \widetilde{𝑿} _ {2}\right)^{-1} \widetilde{𝑿} _ {2}^{\prime} 𝒀 \cr
    & =𝑿 _ {2}^{\prime}\left(𝑷 _ {𝒁}-𝑷 _ {1}\right)\left(𝑰 _ {n}-𝑸\right) 𝒀 \cr
    & =𝑿 _ {2}^{\prime}\left(𝑷 _ {𝒁}-𝑷 _ {1}-𝑷 _ {𝒁} 𝑸\right) 𝒀 \cr
    & =𝑿 _ {2}^{\prime} 𝑷 _ {𝒁}\left(𝑰 _ {n}-𝑷 _ {1}-𝑸\right) 𝒀 \cr
    & =𝑿 _ {2}^{\prime} 𝑷 _ {𝒁} 𝑴 _ {𝑿} 𝒀 .
    \end{aligned}
$$

The third-to-last equality is $𝑷 _ {1} 𝑸=0$ and the final uses $𝑴 _ {𝑿}=𝑰 _ {n}-𝑷 _ {1}-𝑸$. We also calculate that

$$
    \begin{aligned}
    & 𝑸^{\ast} \stackrel{\text { def }}{=}\left(𝑿 _ {2}^{\prime}\left(𝑷 _ {𝒁}-𝑷 _ {1}\right) 𝑿 _ {2}\right)\left(\left(𝑿 _ {2}^{\prime}\left(𝑷 _ {𝒁}-𝑷 _ {1}\right) 𝑿 _ {2}\right)^{-1}-\left(𝑿 _ {2}^{\prime} 𝑴 _ {1} 𝑿 _ {2}\right)^{-1}\right)\left(𝑿 _ {2}^{\prime}\left(𝑷 _ {𝒁}-𝑷 _ {1}\right) 𝑿 _ {2}\right) \cr
    & =𝑿 _ {2}^{\prime}\left(𝑷 _ {𝒁}-𝑷 _ {1}-\left(𝑷 _ {𝒁}-𝑷 _ {1}\right) 𝑸\left(𝑷 _ {𝒁}-𝑷 _ {1}\right)\right) 𝑿 _ {2} \cr
    & =𝑿 _ {2}^{\prime}\left(𝑷 _ {𝒁}-𝑷 _ {1}-𝑷 _ {𝒁} 𝑸 𝑷 _ {𝒁}\right) 𝑿 _ {2} \cr
    & =𝑿 _ {2}^{\prime} 𝑷 _ {𝒁} 𝑴 _ {𝑿} 𝑷 _ {𝒁} 𝑿 _ {2} .
    \end{aligned}
$$

Thus

$$
    \begin{aligned}
    T & =\frac{\boldsymbol{\Delta}^{\prime} 𝑸^{\ast-1} \boldsymbol{\Delta}}{\widehat{\sigma}^{2}} \cr
    & =\frac{𝒀^{\prime} 𝑴 _ {𝑿} 𝑷 _ {𝒁} 𝑿 _ {2}\left(𝑿 _ {2}^{\prime} 𝑷 _ {𝒁} 𝑴 _ {𝑿} 𝑷 _ {𝒁} 𝑿 _ {2}\right)^{-1} 𝑿 _ {2}^{\prime} 𝑷 _ {𝒁} 𝑴 _ {𝑿} 𝒀}{\widehat{\sigma}^{2}} \cr
    & =W^{0}
    \end{aligned}
$$

as claimed.

**Note (printed slip).** For the $k _ 2 = 1$ case, the statement prints 'If $\vert\widehat{\alpha}\vert \gt 2$ then we can reject the hypothesis that $X _ 2$ is exogenous for $\beta$'; read $\text{'}\vert t\vert \gt 2$' (for the $t$-statistic on $\widehat{\alpha}$) in place of $\text{'}\vert\widehat{\alpha}\vert \gt 2$'.

**Note (printed slip).** In the first part of the proof, the displays for $\widetilde{\beta} _ 1$ and $\widehat{\beta} _ 1 - \widetilde{\beta} _ 1$ omit the subscript ${2}$ on $\widetilde{\beta} _ 2$ in three places ($𝑷 _ {𝒁}𝑿 _ 2\widetilde{\beta}$ and $𝑿 _ 2\widetilde{\beta}$).

**Note (addendum).** Mathematical completion: Complete matrix-algebraic verification of all claims in `Result (12.29 Durbin-Wu-Hausman endogeneity statistic and equivalence to control function Wald statistic)` and their exact finite-sample rank hypotheses (Durbin (1954, Section 2); Wu (1973, Section 2); Hausman (1978, Theorem 2.1)): (1) *Exact invertibility hypothesis for (12.64) and* $W^{0}$: Assume $𝒁^{\prime}𝒁 \gt 0$, $\mathop{\mathrm{rank}}\nolimits(𝑷 _ {𝒁}𝑿) = k$ (so $𝑿 _ {2}^{\prime}(𝑷 _ {𝒁} - 𝑷 _ {1})𝑿 _ {2} \gt 0$), $\widehat{𝑼} _ {2}^{\prime}\widehat{𝑼} _ {2} = 𝑿 _ {2}^{\prime}(𝑰 _ {n} - 𝑷 _ {𝒁})𝑿 _ {2} \gt 0$ (which automatically implies $𝑿 _ {2}^{\prime}𝑴 _ {1}𝑿 _ {2} = 𝑿 _ {2}^{\prime}(𝑷 _ {𝒁} - 𝑷 _ {1})𝑿 _ {2} + \widehat{𝑼} _ {2}^{\prime}\widehat{𝑼} _ {2} \gt 0$!), and $\widehat{\sigma}^{2} \gt 0$. Notice that $𝑿 _ {2}^{\prime}(𝑷 _ {𝒁} - 𝑷 _ {1})𝑿 _ {2} \lt 𝑿 _ {2}^{\prime}𝑴 _ {1}𝑿 _ {2}$ in the strict Loewner order (`Theorem A.4`) if and only if $\widehat{𝑼} _ {2}^{\prime}\widehat{𝑼} _ {2} \gt 0$! Hence (Horn and Johnson (2012, Corollary 7.7.4), applied to $𝑿 _ {2}^{\prime}(𝑷 _ {𝒁} - 𝑷 _ {1})𝑿 _ {2} \preceq 𝑿 _ {2}^{\prime}𝑴 _ {1}𝑿 _ {2} - \varepsilon 𝑰$ with $\varepsilon := \lambda _ {\min}(\widehat{𝑼} _ {2}^{\prime}\widehat{𝑼} _ {2}) \gt 0$, which gives strict order reversal), the variance-difference matrix $𝑽 _ {\Delta,2} := (𝑿 _ {2}^{\prime}(𝑷 _ {𝒁} - 𝑷 _ {1})𝑿 _ {2})^{-1} - (𝑿 _ {2}^{\prime}𝑴 _ {1}𝑿 _ {2})^{-1}$ is *strictly positive definite and invertible* if and only if both $𝑿 _ {2}^{\prime}(𝑷 _ {𝒁} - 𝑷 _ {1})𝑿 _ {2} \gt 0$ and $\widehat{𝑼} _ {2}^{\prime}\widehat{𝑼} _ {2} \gt 0$ (which also ensures $𝑸^{\ast} = 𝑿 _ {2}^{\prime}𝑷 _ {𝒁}𝑴 _ {𝑿}𝑷 _ {𝒁}𝑿 _ {2} \gt 0$ in the proof!). (2) *Hausman covariance equality under* $\mathop{\mathrm{Var}}\nolimits(𝒆 \mid 𝑿, 𝒁) = \sigma^{2}𝑰 _ {n}$: Writing $𝑷 _ {2} := 𝑷 _ {𝒁} - 𝑷 _ {1}$, since $𝑷 _ {2}𝑴 _ {1} = 𝑷 _ {2}$ we have $\mathop{\mathrm{Cov}}\nolimits(\widetilde{\beta} _ {2}, \widehat{\beta} _ {2} \mid 𝑿, 𝒁) = \sigma^{2}(𝑿 _ {2}^{\prime}𝑷 _ {2}𝑿 _ {2})^{-1}𝑿 _ {2}^{\prime}𝑷 _ {2}𝑴 _ {1}𝑿 _ {2}(𝑿 _ {2}^{\prime}𝑴 _ {1}𝑿 _ {2})^{-1} = \sigma^{2}(𝑿 _ {2}^{\prime}𝑴 _ {1}𝑿 _ {2})^{-1} = \mathop{\mathrm{Var}}\nolimits(\widehat{\beta} _ {2} \mid 𝑿, 𝒁)$, hence $\mathop{\mathrm{Var}}\nolimits(\widehat{\beta} _ {2} - \widetilde{\beta} _ {2} \mid 𝑿, 𝒁) = \mathop{\mathrm{Var}}\nolimits(\widetilde{\beta} _ {2} \mid 𝑿, 𝒁) + \mathop{\mathrm{Var}}\nolimits(\widehat{\beta} _ {2} \mid 𝑿, 𝒁) - 2\mathop{\mathrm{Var}}\nolimits(\widehat{\beta} _ {2} \mid 𝑿, 𝒁) = \sigma^{2}𝑽 _ {\Delta,2}$ (Hausman (1978, Lemma 2.1); Newey and McFadden (1994, Theorem 5.3)). (3) *Pseudoinverse requirement for the full contrast* $\widehat{\beta} - \widetilde{\beta}$ *when* $k _ {1} \ge 1$: Part 1 of the proof shows $\widehat{\beta} - \widetilde{\beta} = 𝑳(\widehat{\beta} _ {2} - \widetilde{\beta} _ {2})$ where $𝑳 := \binom{-(𝑿 _ {1}^{\prime}𝑿 _ {1})^{-1}𝑿 _ {1}^{\prime}𝑿 _ {2}}{𝑰 _ {k _ {2}}} \in ℝ^{k \times k _ {2}}$ has full column rank $k _ {2}$. Consequently, the $k \times k$ full-contrast variance matrix $\sigma^{2}𝑳𝑽 _ {\Delta,2}𝑳^{\prime}$ has *deficient rank* $k _ {2} \lt k$ whenever $k _ {1} \ge 1$ and *cannot* be inverted by an ordinary inverse! Using the Moore–Penrose pseudoinverse (`Definition (A.6 Moore-Penrose generalized inverse)`), set $𝑩 := 𝑳𝑽 _ {\Delta,2}^{1/2} \in ℝ^{k \times k _ {2}}$ ($\mathop{\mathrm{rank}}\nolimits(𝑩) = k _ {2}$), so $(𝑩𝑩^{\prime})^{+} = 𝑩(𝑩^{\prime}𝑩)^{-2}𝑩^{\prime}$; then for $d := \widehat{\beta} _ {2} - \widetilde{\beta} _ {2} = 𝑽 _ {\Delta,2}^{1/2}w$, $(𝑳d)^{\prime}(𝑳𝑽 _ {\Delta,2}𝑳^{\prime})^{+}(𝑳d) = w^{\prime}𝑩^{\prime}𝑩(𝑩^{\prime}𝑩)^{-2}𝑩^{\prime}𝑩w = w^{\prime}w = d^{\prime}𝑽 _ {\Delta,2}^{-1}d$, proving exact equality of the full-contrast Moore–Penrose Hausman statistic with $T$ in (12.64)! (4) *Orthogonal projector step* $𝑴 _ {𝑿} = 𝑰 _ {n} - 𝑷 _ {1} - 𝑸$: Since $\widetilde{𝑿} _ {2} = 𝑴 _ {1}𝑿 _ {2} \perp \mathop{\mathrm{col}}\nolimits(𝑿 _ {1})$ and $\mathop{\mathrm{col}}\nolimits(𝑿) = \mathop{\mathrm{col}}\nolimits(𝑿 _ {1}) \oplus^{\perp} \mathop{\mathrm{col}}\nolimits(\widetilde{𝑿} _ {2})$, the orthogonal projector onto $\mathop{\mathrm{col}}\nolimits(𝑿)$ decomposes additively as $𝑷 _ {𝑿} = 𝑷 _ {1} + 𝑸$ with $𝑷 _ {1}𝑸 = 0$, hence $𝑴 _ {𝑿} = 𝑰 _ {n} - 𝑷 _ {1} - 𝑸$. Note finally that under conditional *heteroskedasticity*, OLS is no longer asymptotically efficient under $ℍ _ {0}$, so $\widehat{\mathop{\mathrm{var}}\nolimits}(\widetilde{\beta} _ {2}) - \widehat{\mathop{\mathrm{var}}\nolimits}(\widehat{\beta} _ {2})$ can fail to be positive semidefinite and one should always use the robust control-function Wald statistic $W$ (`Theorem 12.14`) instead of (12.64).

**Note.** The two-part matrix-algebra proof appears at the end of Section 12.29 following the empirical illustration. Section 12.29 Endogeneity Tests. Source passage: Ch_12/Ch_12.md, lines 2065-2084; proof lines 2088-2159; manuscript p. 373-374.

**Note (references).** (1) Durbin, James (1954): “Errors in variables,” *Review of the International Statistical Institute*, 22, 23-32. · [DOI 10.2307/1401917](https://doi.org/10.2307/1401917) (2) Hausman, Jerry A. (1978): “Specification tests in econometrics,” *Econometrica*, 46, 1251-1271. · [DOI 10.2307/1913827](https://doi.org/10.2307/1913827) (3) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (4) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4) (5) Wu, De-Min (1973): “Alternative tests of independence between stochastic regressors and disturbances,” *Econometrica*, 41, 733-750. · [DOI 10.2307/1914093](https://doi.org/10.2307/1914093)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch12/EndogeneityAndOveridentification.lean#L710-L1206). Also: [`result_12_29_durbin_wu_hausman_endogeneity_hausman_cov`](../../../lean/Hansen_METRICS/Ch12/EndogeneityAndOveridentification.lean#L1208-L1318)

---

### Definition (12.30 subset endogeneity Durbin-Wu-Hausman test)

**Depends on:** Definition (12.12 two-stage least squares estimator), Definition (12.29 control function Wald and F endogeneity tests)

**Statement.**
In some cases we may only wish to test the endogeneity of a subset of the variables. In the Card proximity example we may wish test the exogeneity of education separately from experience and its square. To execute a subset endogeneity test it is useful to partition the regressors into three groups so that the structural model is

$$
    \begin{aligned}
    Y & =X _ {1}^{\prime} \beta _ {1}+X _ {2}^{\prime} \beta _ {2}+X _ {3}^{\prime} \beta _ {3}+e \cr
    𝔼[Z e] & =0 .
    \end{aligned}
$$

As before, the instrument vector $Z$ includes $X _ {1}$. The vector $X _ {3}$ is treated as endogenous and $X _ {2}$ is treated as potentially endogenous. The hypothesis to test is that $X _ {2}$ is exogenous, or $ℍ _ {0}: 𝔼\left[X _ {2} e\right]=0$ against $ℍ _ {1}: 𝔼\left[X _ {2} e\right] \neq 0$.

Under homoskedasticity a straightfoward test can be constructed by the Durbin-Wu-Hausman principle. Under $ℍ _ {0}$ the appropriate estimator is 2SLS using the instruments $\left(Z, X _ {2}\right)$. Let this estimator of $\beta _ {2}$
be denoted $\widehat{\beta} _ {2}$. Under $ℍ _ {1}$ the appropriate estimator is 2SLS using the smaller instrument set $Z$. Let this estimator of $\beta _ {2}$ be denoted $\widetilde{\beta} _ {2}$. A Durbin-Wu-Hausman statistic for $ℍ _ {0}$ against $ℍ _ {1}$ is

$$
    T=\left(\widehat{\beta} _ {2}-\widetilde{\beta} _ {2}\right)^{\prime}\left(\widehat{\mathop{\mathrm{var}}\nolimits}\left[\widetilde{\beta} _ {2}\right]-\widehat{\mathop{\mathrm{var}}\nolimits}\left[\widehat{\beta} _ {2}\right]\right)^{-1}\left(\widehat{\beta} _ {2}-\widetilde{\beta} _ {2}\right) .
$$

The asymptotic distribution under $ℍ _ {0}$ is $\chi _ {k _ {2}}^{2}$ where $k _ {2}=\mathop{\mathrm{dim}}\nolimits\left(X _ {2}\right)$, so we reject the hypothesis that the variables $X _ {2}$ are exogenous if $T$ exceeds an upper critical value from the $\chi _ {k _ {2}}^{2}$ distribution.

Instead of using the Wald statistic one could use the $F$ version of the test by dividing by $k _ {2}$ and using the $F$ distribution for critical values. There is no finite sample justification for this modification, however, since $X _ {3}$ is endogenous under the null hypothesis.

**Note (addendum).** Mathematical completion: Precise asymptotic hypotheses for $T \xrightarrow{d} \chi _ {k _ {2}}^{2}$ under $ℍ _ {0} : 𝔼[X _ {2}e] = 0$ (with maintained $𝔼[Z e] = 0$) are i.i.d. observations satisfying finite fourth moments of $(Y, X _ {1}, X _ {2}, X _ {3}, Z)$, positive-definite expanded instrument covariance $𝔼[Z _ {+}Z _ {+}^{\prime}] \gt 0$ for $Z _ {+} := (Z^{\prime}, X _ {2}^{\prime})^{\prime}$ (ruling out exact linear predictability of any component of $X _ {2}$ from $Z$, i.e., $\Sigma _ {u _ {2}u _ {2}} \gt 0$), full-rank identification under the *smaller* instrument set $Z$ ($\mathop{\mathrm{rank}}\nolimits(𝔼[ZX^{\prime}]) = k _ {1} + k _ {2} + k _ {3}$, requiring $\ell \ge k _ {1} + k _ {2} + k _ {3}$; note this automatically implies $\mathop{\mathrm{rank}}\nolimits(𝔼[Z _ {+}X^{\prime}]) = k$ under $Z _ {+}$!), conditional homoskedasticity $𝔼[e^{2} \mid Z, X _ {2}] = \sigma^{2} \gt 0$, nonsingularity of the population $\beta _ {2}$-block of the asymptotic variance difference ($\mathop{\mathrm{plim}}\nolimits _ {n \to \infty} n\big([(𝑿^{\prime}𝑷 _ {𝒁}𝑿)^{-1}] _ {22} - [(𝑿^{\prime}𝑷 _ {𝒁 _ {+}}𝑿)^{-1}] _ {22}\big) \gt 0$), and use of a common consistent variance estimator $\widehat{\sigma}^{2}$ (e.g., from the unrestricted 2SLS residuals $\widetilde{e} _ {i} = Y _ {i} - X _ {i}^{\prime}\widetilde{\beta}$ or augmented control-function residuals) so that $\widehat{\mathop{\mathrm{var}}\nolimits}[\widetilde{\beta} _ {2}] - \widehat{\mathop{\mathrm{var}}\nolimits}[\widehat{\beta} _ {2}] = \widehat{\sigma}^{2}\big([(𝑿^{\prime}𝑷 _ {𝒁}𝑿)^{-1}] _ {22} - [(𝑿^{\prime}𝑷 _ {𝒁 _ {+}}𝑿)^{-1}] _ {22}\big)$ is guaranteed positive semidefinite in finite samples and strictly positive definite w.p.a. 1 (Hausman (1978, Section 2); Newey and McFadden (1994, Theorem 5.3)). **Heteroskedasticity-robust regression formulation** (Wooldridge (1995, Section 3)): Without homoskedasticity, regress $X _ {2}$ on $Z$ by OLS to obtain $\widehat{u} _ {2i} = X _ {2i} - \widehat{\Gamma} _ {2}^{\prime}Z _ {i}$, estimate the augmented equation $Y _ {i} = X _ {1i}^{\prime}\beta _ {1} + X _ {2i}^{\prime}\beta _ {2} + X _ {3i}^{\prime}\beta _ {3} + \widehat{u} _ {2i}^{\prime}\alpha _ {2} + \eta _ {i}$ by **2SLS** using the instrument vector $(Z _ {i}^{\prime}, X _ {2i}^{\prime})^{\prime}$ (equivalently $(Z _ {i}^{\prime}, X _ {2i}^{\prime}, \widehat{u} _ {2i}^{\prime})^{\prime}$), and compute the standard heteroskedasticity-robust 2SLS Wald statistic for $ℍ _ {0} : \alpha _ {2} = 0$ (under $\alpha _ {2} = 0$, first-step estimation of $\widehat{u} _ {2i}$ has zero asymptotic effect on $\sqrt{n}\widehat{\alpha} _ {2}$, yielding an asymptotically $\chi _ {k _ {2}}^{2}$ test under general heteroskedasticity!).

**Note.** Defines the homoskedastic Durbin-Wu-Hausman test (extending Result (12.29 Durbin-Wu-Hausman endogeneity statistic and equivalence to control function Wald statistic)) for exogeneity of a regressor subset $X _ 2$ while maintaining endogeneity of $X _ 3$, with asymptotic $\chi^2 _ {k _ 2}$ null distribution. Section 12.30 Subset Endogeneity Tests. Source passage: Ch_12/Ch_12.md, lines 2163-2183; manuscript p. 375-376.

**Note (references).** (1) Hausman, Jerry A. (1978): “Specification tests in econometrics,” *Econometrica*, 46, 1251-1271. · [DOI 10.2307/1913827](https://doi.org/10.2307/1913827) (2) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4) (3) Wooldridge, Jeffrey M. (1995): “Score diagnostics for linear models estimated by two stage least squares,” in *Advances in Econometrics and Quantitative Economics: Essays in Honor of Professor C. R. Rao*, G. S. Maddala, Peter C. B. Phillips, and T. N. Srinivasan (editors), 66-87. Blackwell. · [ISBN 1-55786-382-2](https://openlibrary.org/isbn/1557863822)

---

[Previous part](part_09.md) · [Next part](part_11.md)
