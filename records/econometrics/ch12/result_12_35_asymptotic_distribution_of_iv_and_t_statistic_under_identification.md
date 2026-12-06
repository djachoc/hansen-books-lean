[Econometrics: records](../README.md) / [`ch12`](README.md)

### Result (12.35 asymptotic distribution of IV and t-statistic under identification failure)

**Depends on:** Definition (12.9 instrumental variables and indirect least squares estimators), Definition (12.35 scalar homoskedastic model under complete identification failure)

**Regime.** i.i.d. scalar model (12.69)-(12.70) under complete identification failure gamma = 0 with unit-variance Z and bivariate CLT for n^{-1/2} sum (Z_i e_i, Z_i u_i)' ->\_d (xi_1, xi_2)'

**Delivers.** non-normal Cauchy-shifted limit beta_hat_iv - beta ->\_d rho + xi_0 / xi_2 (inconsistency and median bias) and non-normal limiting distribution of the homoskedastic t-statistic

**Statement.**
Under identification failure $\gamma=0$ the asymptotic distribution of the IV estimator is

$$
    \widehat{\beta} _ {\mathrm{iv}}-\beta=\frac{\frac{1}{\sqrt{n}} \sum _ {i=1}^{n} Z _ {i} e _ {i}}{\frac{1}{\sqrt{n}} \sum _ {i=1}^{n} Z _ {i} X _ {i}} \underset{d}{\longrightarrow} \frac{\xi _ {1}}{\xi _ {2}}=\rho+\frac{\xi _ {0}}{\xi _ {2}} .
$$

Together, these results show that $\gamma=0$ renders the IV estimator particularly poorly behaved - it is inconsistent, median biased, and non-normally distributed.

Thus the t-statistic has the asymptotic distribution

$$
    T=\frac{\widehat{\beta} _ {\mathrm{iv}}-\beta}{\sqrt{\widehat{\sigma}^{2} \sum _ {i=1}^{n} Z _ {i}^{2}} /\left\vert\sum _ {i=1}^{n} Z _ {i} X _ {i}\right\vert} \underset{d}{\longrightarrow} \frac{\xi _ {1} / \xi _ {2}}{\sqrt{1-2 \rho \frac{\xi _ {1}}{\xi _ {2}}+\left(\frac{\xi _ {1}}{\xi _ {2}}\right)^{2}}} .
$$

**Proof.**
By the CLT we have the joint convergence

$$
    \frac{1}{\sqrt{n}} \sum _ {i=1}^{n}\binom{Z _ {i} e _ {i}}{Z _ {i} u _ {i}} \xrightarrow[d]{ }\binom{\xi _ {1}}{\xi _ {2}} \sim \mathrm{\nobreakspace N}\left(0,\left(\begin{array}{cc}
    1 & \rho \cr
    \rho & 1
    \end{array}\right)\right) .
$$

It is convenient to define $\xi _ {0}=\xi _ {1}-\rho \xi _ {2}$ which is normal and independent of $\xi _ {2}$.

As a benchmark it is useful to observe that the least squares estimator of $\beta$ satisfies

$$
    \widehat{\beta} _ {\mathrm{ols}}-\beta=\frac{n^{-1} \sum _ {i=1}^{n} u _ {i} e _ {i}}{n^{-1} \sum _ {i=1}^{n} u _ {i}^{2}} \xrightarrow[p]{ } \rho \neq 0
$$

so endogeneity causes $\widehat{\beta} _ {\text {ols }}$ to be inconsistent for $\beta$.

This asymptotic convergence result uses the continuous mapping theorem which applies since the function $\xi _ {1} / \xi _ {2}$ is continuous everywhere except at $\xi _ {2}=0$, which occurs with probability equal to zero.

This limiting distribution has several notable features.

First, $\widehat{\beta} _ {\mathrm{iv}}$ does not converge in probability to a limit, rather it converges in distribution to a random variable. Thus the IV estimator is inconsistent. Indeed, it is not possible to consistently estimate an unidentified parameter and $\beta$ is not identified when $\gamma=0$.

Second, the ratio $\xi _ {0} / \xi _ {2}$ is symmetrically distributed about zero so the median of the limiting distribution of $\widehat{\beta} _ {\mathrm{iv}}$ is $\beta+\rho$. This means that the IV estimator is median biased under endogeneity. Thus under identification failure the IV estimator does not correct the centering (median bias) of least squares.

Third, the ratio $\xi _ {0} / \xi _ {2}$ of two independent normal random variables is Cauchy distributed. This is particularly nasty as the Cauchy distribution does not have a finite mean. The distribution has thick tails meaning that extreme values occur with higher frequency than the normal. Inferences based on the normal distribution can be quite incorrect.

We can also examine the behavior of the t-statistic. For simplicity consider the classical (homoskedastic) t-statistic. The error variance estimate has the asymptotic distribution

$$
    \begin{aligned}
    \widehat{\sigma}^{2} & =\frac{1}{n} \sum _ {i=1}^{n}\left(Y _ {i}-X _ {i} \widehat{\beta} _ {\mathrm{iv}}\right)^{2} \cr
    & =\frac{1}{n} \sum _ {i=1}^{n} e _ {i}^{2}-\frac{2}{n} \sum _ {i=1}^{n} e _ {i} X _ {i}\left(\widehat{\beta} _ {\mathrm{iv}}-\beta\right)+\frac{1}{n} \sum _ {i=1}^{n} X _ {i}^{2}\left(\widehat{\beta} _ {\mathrm{iv}}-\beta\right)^{2} \cr
    & \xrightarrow[d]{ } 1-2 \rho \frac{\xi _ {1}}{\xi _ {2}}+\left(\frac{\xi _ {1}}{\xi _ {2}}\right)^{2} .
    \end{aligned}
$$

**Note (printed slip).** In the $t$-statistic display, the limiting numerator prints $\xi _ 1 / \xi _ 2$ instead of $\xi _ 1 \mathop{\mathrm{sgn}}\nolimits(\xi _ 2)$, omitting multiplication by $n^{-1/2}\vert\sum _ {i=1}^n Z _ i X _ i\vert \xrightarrow{d} \vert\xi _ 2\vert$ from the denominator (compare (12.82) at $\mu = 0$).

**Note (addendum).** Mathematical completion: Assume i.i.d. observations $(Y _ {i}, X _ {i}, Z _ {i}) _ {i=1}^{n}$ from (12.69)–(12.70) with $\gamma = 0$ ($X _ {i} = u _ {i}$), $𝔼[e \mid Z] = 𝔼[u \mid Z] = 0$, $𝔼[Z^{2}] = 1$, and ${\vert\rho\vert \lt 1}$ (Phillips (1989, Theorem 2.1); Staiger and Stock (1997, Corollary 2.2)). Complete verification and exact $t$-statistic limit correction: (1) *Shifted-Cauchy limit of* $\widehat{\beta} _ {\mathrm{iv}} - \beta$: By the bivariate Lindeberg–Lévy CLT (`Theorem 6.3`), $(n^{-1/2}\sum _ {i=1}^{n}Z _ {i}e _ {i}, n^{-1/2}\sum _ {i=1}^{n}Z _ {i}u _ {i})^{\prime} \xrightarrow{d} (\xi _ {1}, \xi _ {2})^{\prime}$ with $\mathop{\mathrm{Cov}}\nolimits(\xi _ {1}, \xi _ {2}) = \rho$ and $\mathop{\mathrm{Var}}\nolimits(\xi _ {1}) = \mathop{\mathrm{Var}}\nolimits(\xi _ {2}) = 1$. Setting $\xi _ {0} := \xi _ {1} - \rho\xi _ {2}$, bivariate normality gives $\mathop{\mathrm{Cov}}\nolimits(\xi _ {0}, \xi _ {2}) = \rho - \rho = 0 \implies \xi _ {0} \perp \xi _ {2}$ (`Theorem 5.3`, part 2) with $\xi _ {0} \sim \mathrm{N}(0, 1 - \rho^{2})$ and $\xi _ {2} \sim \mathrm{N}(0, 1)$. Since $ℙ(\xi _ {2} = 0) = 0$, the Continuous Mapping Theorem (`Theorem 6.7`) gives $\widehat{\beta} _ {\mathrm{iv}} - \beta \xrightarrow{d} \rho + \xi _ {0}/\xi _ {2} \stackrel{d}{=} \rho + \sqrt{1 - \rho^{2}}\thinspace 𝒞$ where $𝒞 \sim \mathrm{Cauchy}(0, 1)$ (`hansen_2022_probabilitystatistics :: Theorem 5.24`), which has median $\rho$ and undefined expectation ($𝔼\vert 𝒞\vert = \infty$; note that in the degenerate limit $\rho = \pm 1$ where $e = \pm u$ a.s., $\xi _ {0} = 0$ so $\widehat{\beta} _ {\mathrm{iv}} - \beta = \pm 1$ identically!). (2) *Exact joint limit of* $\widehat{\sigma}^{2}$ *and* $T$: Because $(\widehat{\beta} _ {\mathrm{iv}} - \beta, n^{-1}\sum _ {i=1}^{n}e _ {i}^{2}, n^{-1}\sum _ {i=1}^{n}e _ {i}u _ {i}, n^{-1}\sum _ {i=1}^{n}u _ {i}^{2}, n^{-1}\sum _ {i=1}^{n}Z _ {i}^{2})$ converges *jointly* by Slutsky's theorem (`hansen_2022_probabilitystatistics :: Theorem 8.7`, as the last four components converge in probability to the constants $(1, \rho, 1, 1)$ by `Theorem 6.1`), we obtain $\widehat{\sigma}^{2} \xrightarrow{d} 1 - 2\rho(\xi _ {1}/\xi _ {2}) + (\xi _ {1}/\xi _ {2})^{2} = 1 - \rho^{2} + (\xi _ {0}/\xi _ {2})^{2} = \frac{(1 - \rho^{2})\xi _ {2}^{2} + \xi _ {0}^{2}}{\xi _ {2}^{2}} \gt 0$ $ℙ$-a.s. Multiplying numerator and denominator of $T$ by $n^{-1/2}$ gives $T = \frac{(\widehat{\beta} _ {\mathrm{iv}} - \beta)\cdot\vert n^{-1/2}\sum _ {i=1}^{n}Z _ {i}X _ {i}\vert}{\sqrt{\widehat{\sigma}^{2}(n^{-1}\sum _ {i=1}^{n}Z _ {i}^{2})}} \xrightarrow{d} \frac{(\xi _ {1}/\xi _ {2})\vert\xi _ {2}\vert}{\sqrt{1 - 2\rho(\xi _ {1}/\xi _ {2}) + (\xi _ {1}/\xi _ {2})^{2}}} = \frac{\xi _ {1}\mathop{\mathrm{sgn}}\nolimits(\xi _ {2})}{\sqrt{1 - 2\rho(\xi _ {1}/\xi _ {2}) + (\xi _ {1}/\xi _ {2})^{2}}} = \frac{\xi _ {1}\xi _ {2}}{\sqrt{\xi _ {2}^{2} - 2\rho\xi _ {1}\xi _ {2} + \xi _ {1}^{2}}}$ (correcting the printed numerator $\xi _ {1}/\xi _ {2}$, which omitted multiplying by $\vert\xi _ {2}\vert$!). In particular, $T^{2} \xrightarrow{d} \frac{\xi _ {1}^{2}\xi _ {2}^{2}}{(1 - \rho^{2})\xi _ {2}^{2} + \xi _ {0}^{2}}$: when $\rho = 0$, $T^{2} \xrightarrow{d} \frac{\xi _ {1}^{2}\xi _ {2}^{2}}{\xi _ {1}^{2} + \xi _ {2}^{2}} \lt \xi _ {1}^{2} \sim \chi _ {1}^{2}$ *under-rejects* ($ℙ(\vert T\vert \gt 1.96) \lt 0.05$), whereas as ${\vert\rho\vert \to 1}$, $(1 - \rho^{2})\xi _ {2}^{2} + \xi _ {0}^{2} \xrightarrow{p} 0$ while $\xi _ {1}^{2}\xi _ {2}^{2} \to \xi _ {2}^{4} \gt 0$ a.s., so $\vert T\vert \xrightarrow{p} +\infty$ and the null rejection probability approaches ${1}$ (100% size distortion)!

**Note.** The bivariate CLT setup $(\xi _ 1, \xi _ 2)'$ with $\xi _ 0 = \xi _ 1 - \rho\xi _ 2$ precedes the IV ratio limit, and the Continuous Mapping Theorem and residual variance limit $\widehat{\sigma}^2$ connect the two parts of the statement. Section 12.35 Identification Failure. Source passage: Ch_12/Ch_12.md, lines 2591-2595, 2607-2607, 2619-2623; proof lines 2572-2589, 2597-2605, 2609-2617; manuscript p. 386.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Phillips, Peter C. B. (1989): “Partially identified econometric models,” *Econometric Theory*, 5, 181-240. · [DOI 10.1017/s0266466600012408](https://doi.org/10.1017/s0266466600012408) (3) Staiger, Douglas and James H. Stock (1997): “Instrumental variables regression with weak instruments,” *Econometrica,* 65, 557-586. · [DOI 10.2307/2171753](https://doi.org/10.2307/2171753)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch12/LATEAndWeakInstruments.lean#L449-L1415)
