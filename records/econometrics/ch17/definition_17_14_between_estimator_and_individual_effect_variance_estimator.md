[Econometrics: records](../README.md) / [`ch17`](README.md)

### Definition (17.14 between estimator and individual-effect variance estimator)

**Depends on:** Assumption 17.1, Definition (17.8 within transformation and demeaning operators), Definition (17.12 classical and cluster-robust covariance estimators for fixed effects)

**Statement.**
The **between estimator** is calculated from the individual-mean equation (17.20)

$$
    \bar{Y} _ {i}=\bar{X} _ {i}^{\prime} \beta+u _ {i}+\bar{\varepsilon} _ {i} . \qquad (17.41)
$$

Estimation can be done at the level of individuals or at the level of observations. Least squares applied to (17.41) at the level of the $N$ individuals is

$$
    \widehat{\beta} _ {\mathrm{be}}=\left(\sum _ {i=1}^{N} \bar{X} _ {i} \bar{X} _ {i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{N} \bar{X} _ {i} \bar{Y} _ {i}\right) .
$$

Least squares applied to (17.41) at the level of observations is

$$
    \widetilde{\beta} _ {\mathrm{be}}=\left(\sum _ {i=1}^{N} \sum _ {t \in S _ {i}} \bar{X} _ {i} \bar{X} _ {i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{N} \sum _ {t \in S _ {i}} \bar{X} _ {i} \bar{Y} _ {i}\right)=\left(\sum _ {i=1}^{N} T _ {i} \bar{X} _ {i} \bar{X} _ {i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{N} T _ {i} \bar{X} _ {i} \bar{Y} _ {i}\right) .
$$

In balanced panels $\widetilde{\beta} _ {\mathrm{be}}=\widehat{\beta} _ {\mathrm{be}}$ but they differ on unbalanced panels. $\widetilde{\beta} _ {\mathrm{be}}$ equals weighted least squares applied at the level of individuals with weight $T _ {i}$.

Under the random effects assumptions (Assumption 17.1) $\widehat{\beta} _ {\text {be }}$ is unbiased for $\beta$ and has variance

$$
    𝑽 _ {\mathrm{be}}=\mathop{\mathrm{var}}\nolimits\left[\widehat{\beta} _ {\mathrm{be}} \mid 𝑿\right]=\left(\sum _ {i=1}^{N} \bar{X} _ {i} \bar{X} _ {i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{N} \bar{X} _ {i} \bar{X} _ {i}^{\prime} \mkern0mu \sigma _ {i}^{2}\right)\left(\sum _ {i=1}^{N} \bar{X} _ {i} \bar{X} _ {i}^{\prime}\right)^{-1}
$$

where

$$
    \sigma _ {i}^{2}=\mathop{\mathrm{var}}\nolimits\left[u _ {i}+\bar{\varepsilon} _ {i}\right]=\sigma _ {u}^{2}+\frac{\sigma _ {\varepsilon}^{2}}{T _ {i}}
$$

is the variance of the error in (17.41). When the panel is balanced the variance formula simplifies to

$$
    𝑽 _ {\mathrm{be}}=\mathop{\mathrm{var}}\nolimits\left[\widehat{\beta} _ {\mathrm{be}} \mid 𝑿\right]=\left(\sum _ {i=1}^{N} \bar{X} _ {i} \bar{X} _ {i}^{\prime}\right)^{-1}\left(\sigma _ {u}^{2}+\frac{\sigma _ {\varepsilon}^{2}}{T}\right) .
$$

Instead, its primary application is to construct an estimate of $\sigma _ {u}^{2}$. First, consider estimation of

$$
    \sigma _ {b}^{2}=\frac{1}{N} \sum _ {i=1}^{N} \sigma _ {i}^{2}=\sigma _ {u}^{2}+\frac{1}{N} \sum _ {i=1}^{N} \frac{\sigma _ {\varepsilon}^{2}}{T _ {i}}=\sigma _ {u}^{2}+\frac{\sigma _ {\varepsilon}^{2}}{\bar{T}}
$$

where $\bar{T}=N / \sum _ {i=1}^{N} T _ {i}^{-1}$ is the harmonic mean of $T _ {i}$. (In the case of a balanced panel $\bar{T}=T$.) A natural estimator of $\sigma _ {b}^{2}$ is

$$
    \widehat{\sigma} _ {b}^{2}=\frac{1}{N-k} \sum _ {i=1}^{N} \widehat{e} _ {b i}^{2} . \qquad (17.42)
$$

where $\widehat{e} _ {b i}=\bar{Y} _ {i}-\bar{X} _ {i}^{\prime} \widehat{\beta} _ {\text {be }}$ are the between residuals. (Either $\widehat{\beta} _ {\text {be }}$ or $\widetilde{\beta} _ {\text {be }}$ can be used.)

From the relation $\sigma _ {b}^{2}=\sigma _ {u}^{2}+\sigma _ {\varepsilon}^{2} / \bar{T}$ and (17.42) we can deduce an estimator for $\sigma _ {u}^{2}$. We have already described an estimator $\widehat{\sigma} _ {\varepsilon}^{2}$ for $\sigma _ {\varepsilon}^{2}$ in (17.37) for the fixed effects model. Since the fixed effects model holds under weaker conditions than the random effects model, $\widehat{\sigma} _ {\varepsilon}^{2}$ is valid for the latter as well. This suggests the following estimator for $\sigma _ {u}^{2}$

$$
    \widehat{\sigma} _ {u}^{2}=\widehat{\sigma} _ {b}^{2}-\frac{\widehat{\sigma} _ {\varepsilon}^{2}}{\bar{T}} . \qquad (17.43)
$$

To summarize, the fixed effect estimator is used for $\widehat{\sigma} _ {\varepsilon}^{2}$, the between estimator for $\widehat{\sigma} _ {b}^{2}$, and $\widehat{\sigma} _ {u}^{2}$ is constructed from the two.

It is possible for (17.43) to be negative. It is typical to use the constrained estimator

$$
    \widehat{\sigma} _ {u}^{2}=\max \left[0, \widehat{\sigma} _ {b}^{2}-\frac{\widehat{\sigma} _ {\varepsilon}^{2}}{\bar{T}}\right] . \qquad (17.44)
$$

(17.44) is the most common estimator for $\sigma _ {u}^{2}$ in the random effects model.

**Referenced equations:**

$$
    \bar{Y} _ {i}=\bar{X} _ {i}^{\prime} \beta+u _ {i}+\bar{\varepsilon} _ {i} \qquad (17.20)
$$

$$
    \widehat{\sigma} _ {\varepsilon}^{2}=\frac{1}{n-N-k} \sum _ {i=1}^{n} \sum _ {t \in S _ {i}} \widehat{\varepsilon} _ {i t}^{2}=\frac{1}{n-N-k} \sum _ {i=1}^{n} \widehat{\boldsymbol{\varepsilon}} _ {i}^{\prime} \widehat{\boldsymbol{\varepsilon}} _ {i} . \qquad (17.37)
$$

**Note (addendum).** Mathematical completion: (1) *Rank, intercept, and Gauss–Markov comparison*: Uniqueness of $\widehat{\beta} _ {\mathrm{be}}$ (and $\widetilde{\beta} _ {\mathrm{be}}$) requires $\sum _ {i=1}^{N}\bar{X} _ {i}\bar{X} _ {i}^{\prime} \gt 𝟎$ (hence $N \ge k$, with an explicit constant ${1}$ included in $X _ {i t}$ whenever $𝔼[u _ {i}] \ne 0$). Under `Assumption 17.1` conditional on $𝑿$ across independent individuals with $T _ {i} \ge 1$, $\sigma _ {i}^{2} = \mathop{\mathrm{var}}\nolimits[u _ {i} + \bar{\varepsilon} _ {i} \mid 𝑿 _ {i}] = \sigma _ {u}^{2} + \sigma _ {\varepsilon}^{2}/T _ {i} = \sigma _ {\varepsilon}^{2}/(T _ {i}\rho _ {i}^{2})$ ((17.46)), so WLS on (17.41) with optimal weights $\sigma _ {i}^{-2}$ has variance $𝑽 _ {\mathrm{be}}^{\mathrm{GLS}} = \sigma _ {\varepsilon}^{2}(\sum _ {i=1}^{N} T _ {i}\rho _ {i}^{2}\bar{X} _ {i}\bar{X} _ {i}^{\prime})^{-1} \le \min(𝑽 _ {\mathrm{be}}, \mathop{\mathrm{var}}\nolimits[\widetilde{\beta} _ {\mathrm{be}} \mid 𝑿])$ by `Theorem 4.5`; and since $\sum _ {i=1}^{N}𝑿 _ {i}^{\prime}\boldsymbol{\Omega} _ {i}^{-1}𝑿 _ {i} = \sum _ {i=1}^{N}\dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i} + \sum _ {i=1}^{N} T _ {i}\rho _ {i}^{2}\bar{X} _ {i}\bar{X} _ {i}^{\prime} \ge \sum _ {i=1}^{N} T _ {i}\rho _ {i}^{2}\bar{X} _ {i}\bar{X} _ {i}^{\prime} \gt 𝟎$, Loewner inversion gives $𝑽 _ {\mathrm{gls}} \le 𝑽 _ {\mathrm{be}}^{\mathrm{GLS}} \le 𝑽 _ {\mathrm{be}}$. (2) *Exact finite-sample expectation vs asymptotic validity of Swamy–Arora (17.42)–(17.44)*: Let $\overline{𝑿} _ {N} := (\bar{X} _ {1}, \dots, \bar{X} _ {N})^{\prime} \in ℝ^{N \times k}$ have full rank $k \lt N$ and leverages $h _ {bi} := \bar{X} _ {i}^{\prime}(\overline{𝑿} _ {N}^{\prime}\overline{𝑿} _ {N})^{-1}\bar{X} _ {i}$ ($\sum _ {i=1}^{N} h _ {bi} = k$). For $\widehat{e} _ {bi} = \bar{Y} _ {i} - \bar{X} _ {i}^{\prime}\widehat{\beta} _ {\mathrm{be}}$, `Assumption 17.1` gives $𝔼[\sum _ {i=1}^{N}\widehat{e} _ {bi}^{2} \mid 𝑿] = \mathop{\mathrm{tr}}\nolimits((𝑰 _ {N} - 𝑷 _ {\overline{𝑿} _ {N}})\mathop{\mathrm{diag}}\nolimits(\sigma _ {1}^{2}, \dots, \sigma _ {N}^{2})) = \sum _ {i=1}^{N}(1 - h _ {bi})(\sigma _ {u}^{2} + \sigma _ {\varepsilon}^{2}/T _ {i}) = (N - k)\sigma _ {u}^{2} + \sigma _ {\varepsilon}^{2}\sum _ {i=1}^{N}(1 - h _ {bi})/T _ {i}$. In a *balanced* panel ($T _ {i} \equiv T = \bar{T}$), this equals $(N - k)(\sigma _ {u}^{2} + \sigma _ {\varepsilon}^{2}/T)$, so (17.43) $\widehat{\sigma} _ {b}^{2} - \widehat{\sigma} _ {\varepsilon}^{2}/T$ is **exactly unbiased** for $\sigma _ {u}^{2}$ (Swamy and Arora (1972)); in an *unbalanced* panel, $\frac{1}{N - k}\sum _ {i=1}^{N}\frac{1 - h _ {bi}}{T _ {i}}$ differs from $\bar{T}^{-1} = \frac{1}{N}\sum _ {i=1}^{N} T _ {i}^{-1}$ by $\frac{1}{N - k}(\frac{k}{\bar{T}} - \sum _ {i=1}^{N}\frac{h _ {bi}}{T _ {i}}) = O(N^{-1})$, so (17.43) is $O(N^{-1})$-biased in finite samples and consistent as $N \to \infty$ (compare Baltagi (2013, Section 9.2.1)). Truncating negative draws at ${0}$ in (17.44) ensures $\widehat{\sigma} _ {u}^{2} \ge 0$ (hence real $\widehat{\rho} _ {i} \in (0, 1]$ in (17.48)) and preserves consistency $\widehat{\sigma} _ {u}^{2} \xrightarrow{p} \sigma _ {u}^{2}$ by `Theorem 6.6` since $u \mapsto \max(0, u)$ is continuous on $ℝ$, though at the boundary $\sigma _ {u}^{2} = 0$ the centered error $\sqrt{N}(\widehat{\sigma} _ {b}^{2} - \widehat{\sigma} _ {\varepsilon}^{2}/\bar{T})$ converges in distribution to a mean-zero normal law so $ℙ(\widehat{\sigma} _ {u}^{2} = 0) \to 1/2$.

**Note.** Section 17.14 Between Estimator. Source passage: Ch_17/Ch_17.md, lines 760-796, 800-828; manuscript p. 617-619.

**Note (references).** (1) Baltagi, Badi H. (2013): *Econometric Analysis of Panel Data*, Fifth Edition, Wiley. · [ISBN 978-1-118-67232-7](https://openlibrary.org/isbn/9781118672327) (2) Swamy, P. A. V. B. and S. S. Arora (1972): “The exact finite sample properties of the estimators of coefficients in the error components regression models,” *Econometrica*, 40, 261-275. · [DOI 10.2307/1909405](https://doi.org/10.2307/1909405)
