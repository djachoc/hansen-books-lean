[Econometrics: records](../README.md) / [`ch12`](README.md)

### Definition (12.27 covariance matrix estimators for expectation-error regression)

**Depends on:** Definition (12.27 expectation-error generated regressor model and joint OLS estimator)

**Statement.**
The asymptotic covariance matrix is estimated by

$$
    \begin{aligned}
    & \widehat{𝑽} _ {\beta \beta}=\left(\frac{1}{n} \widehat{𝑾}^{\prime} \widehat{𝑾}\right)^{-1}\left(\frac{1}{n} \sum _ {i=1}^{n} \widehat{W} _ {i} \widehat{W} _ {i}^{\prime} \mkern0mu \widehat{e} _ {i}^{2}\right)\left(\frac{1}{n} \widehat{𝑾}^{\prime} \widehat{𝑾}\right)^{-1} \cr
    & \widehat{𝑽} _ {\alpha \beta}=\left(\frac{1}{n} \widehat{𝑼}^{\prime} \widehat{𝑼}\right)^{-1}\left(\frac{1}{n} \sum _ {i=1}^{n} \widehat{u} _ {i} \widehat{W} _ {i}^{\prime} \widehat{e} _ {i} \widehat{\nu} _ {i}\right)\left(\frac{1}{n} \widehat{𝑾}^{\prime} \widehat{𝑾}\right)^{-1} \cr
    & \widehat{𝑽} _ {\alpha \alpha}=\left(\frac{1}{n} \widehat{𝑼}^{\prime} \widehat{𝑼}\right)^{-1}\left(\frac{1}{n} \sum _ {i=1}^{n} \widehat{U} _ {i} \widehat{U} _ {i}^{\prime} \mkern0mu \widehat{\nu} _ {i}^{2}\right)\left(\frac{1}{n} \widehat{𝑼}^{\prime} \widehat{𝑼}\right)^{-1}
    \end{aligned}
$$

where

$$
    \begin{aligned}
    \widehat{W} _ {i} & =\widehat{𝑨}^{\prime} Z _ {i} \cr
    \widehat{u} _ {i} & =\widehat{X} _ {i}-\widehat{W} _ {i} \cr
    \widehat{e} _ {i} & =Y _ {i}-X _ {i}^{\prime} \widehat{\beta} \cr
    \widehat{\nu} _ {i} & =Y _ {i}-\widehat{W} _ {i}^{\prime} \widehat{\beta}-\widehat{u} _ {i}^{\prime} \widehat{\alpha} .
    \end{aligned}
$$

Under conditional homoskedasticity, specifically

$$
    𝔼\left[\left.\left(\begin{array}{cc}
    e _ {i}^{2} & e _ {i} \nu _ {i} \cr
    e _ {i} \nu _ {i} & v _ {i}^{2}
    \end{array}\right) \right\rvert\thinspace Z _ {i}\right]=𝑪
$$

then $𝑽 _ {\alpha \beta}=0$ and the coefficient estimates $\widehat{\beta}$ and $\widehat{\alpha}$ are asymptotically independent. The variance components also simplify to

$$
    \begin{aligned}
    𝑽 _ {\beta \beta} & =\left(𝑨^{\prime} 𝔼\left[Z Z^{\prime}\right] 𝑨\right)^{-1} 𝔼\left[e _ {i}^{2}\right] \cr
    𝑽 _ {\alpha \alpha} & =\left(𝔼\left[u u^{\prime}\right]\right)^{-1} 𝔼\left[\nu^{2}\right] .
    \end{aligned}
$$

In this case we have the covariance matrix estimators

$$
    \begin{aligned}
    & \widehat{𝑽} _ {\beta \beta}^{0}=\left(\frac{1}{n} \widehat{𝑾}^{\prime} \widehat{𝑾}\right)^{-1}\left(\frac{1}{n} \sum _ {i=1}^{n} \mkern0mu \widehat{e} _ {i}^{2}\right) \cr
    & \widehat{𝑽} _ {\alpha \alpha}^{0}=\left(\frac{1}{n} \widehat{𝑼}^{\prime} \widehat{𝑼}\right)^{-1}\left(\frac{1}{n} \sum _ {i=1}^{n} \mkern0mu \widehat{\nu} _ {i}^{2}\right)
    \end{aligned}
$$

and $\widehat{𝑽} _ {\alpha \beta}^{0}=0$.

**Note (printed slip).** In $\widehat{𝑽} _ {\alpha\alpha}$, the middle sum prints uppercase $\widehat{U} _ i \widehat{U} _ i' \widehat{\nu} _ i^2$ in place of the observation vector $\widehat{u} _ i \widehat{u} _ i' \widehat{\nu} _ i^2$; the residual list repeats $\widehat{u} _ i = \widehat{X} _ i - \widehat{W} _ i$ instead of $X _ i - \widehat{W} _ i$; and the $(2, 2)$ entry of the conditional homoskedasticity display prints Latin $v _ i^2$ instead of $\nu _ i^2$.

**Note (addendum).** Mathematical completion: **Critical correction to the conditional homoskedasticity condition**: Conditioning *only* on $Z _ {i}$ in $𝔼\big[\bigl(\substack{e _ {i}^{2}\cr e _ {i}\nu _ {i}}\mkern4mu \substack{e _ {i}\nu _ {i}\cr \nu _ {i}^{2}}\bigr) \mid Z _ {i}\big] = 𝑪$ suffices for $𝑽 _ {\beta\beta} = (𝑨^{\prime}𝔼[ZZ^{\prime}]𝑨)^{-1}𝔼[e _ {i}^{2}]$ (by `Theorem 2.1`, $𝔼[Z _ {i}Z _ {i}^{\prime}e _ {i}^{2}] = 𝔼[Z _ {i}Z _ {i}^{\prime}𝔼[e _ {i}^{2} \mid Z _ {i}]] = C _ {11}𝔼[Z _ {i}Z _ {i}^{\prime}]$), **but does NOT imply $𝑽 _ {\alpha\beta} = 0$ or $𝑽 _ {\alpha\alpha} = (𝔼[uu^{\prime}])^{-1}𝔼[\nu^{2}]$** because $u _ {i} = X _ {i} - 𝑨^{\prime}Z _ {i}$ is NOT $Z _ {i}$-measurable! Explicit counterexample: take $k = \ell = 1$, $Z _ {i} \equiv 1$, $A = 1$, $\alpha = \beta$ (so $e _ {i} = \nu _ {i}$), $u _ {i} \sim \mathrm{N}(0, 1)$, and $\nu _ {i} := \xi _ {i}(1 + u _ {i})$ where $\xi _ {i} \in \lbrace-1, +1\rbrace$ is an independent Rademacher variable ($𝔼[\xi _ {i}] = 0$, $\xi _ {i}^{2} = 1$). Then $𝔼[Z _ {i}\nu _ {i}] = 0$, $𝔼[u _ {i}\nu _ {i}] = 𝔼[\xi _ {i}]𝔼[u _ {i}(1 + u _ {i})] = 0$, $𝔼[Z _ {i}u _ {i}] = 0$, and since $Z _ {i} \equiv 1$ is deterministic, $𝔼\big[\bigl(\substack{e _ {i}^{2}\cr e _ {i}\nu _ {i}}\mkern4mu \substack{e _ {i}\nu _ {i}\cr \nu _ {i}^{2}}\bigr) \mid Z _ {i}\big] = \bigl(\substack{2\cr 2}\mkern4mu \substack{2\cr 2}\bigr)$ is a constant matrix $𝑪$; yet $𝔼[u _ {i}Z _ {i}^{\prime}e _ {i}\nu _ {i}] = 𝔼[u _ {i}(1 + u _ {i})^{2}] = 𝔼[u _ {i} + 2u _ {i}^{2} + u _ {i}^{3}] = 2 \neq 0$ (giving $𝑽 _ {\alpha\beta} = 2 \neq 0$) and $𝔼[u _ {i}^{2}\nu _ {i}^{2}] = 𝔼[u _ {i}^{2}(1 + u _ {i})^{2}] = 1 + 3 = 4 \neq 2 = 𝔼[u _ {i}^{2}]𝔼[\nu _ {i}^{2}]$ (giving $𝑽 _ {\alpha\alpha} = 4 \neq 2$)! Exact sufficient conditions for all three homoskedastic simplifications are $𝔼[\nu _ {i} \mid X _ {i}, Z _ {i}] = 0$, $𝔼[\nu _ {i}^{2} \mid X _ {i}, Z _ {i}] = \sigma _ {\nu}^{2}$ (homoskedasticity of $\nu _ {i}$ given $(X _ {i}, Z _ {i}){}$), and $𝔼[u _ {i}u _ {i}^{\prime} \mid Z _ {i}] = \Sigma _ {uu}$ (first-stage homoskedasticity of $u _ {i}$ given $Z _ {i}$, Pagan (1984, Theorem 7)): then $e _ {i} = \nu _ {i} + u _ {i}^{\prime}(\alpha - \beta)$ satisfies $𝔼[e _ {i}\nu _ {i} \mid X _ {i}, Z _ {i}] = \sigma _ {\nu}^{2}$, so $𝔼[u _ {i}Z _ {i}^{\prime}e _ {i}\nu _ {i}] = \sigma _ {\nu}^{2}𝔼[u _ {i}Z _ {i}^{\prime}] = 0$ ($𝑽 _ {\alpha\beta} = 0$), $𝔼[u _ {i}u _ {i}^{\prime}\nu _ {i}^{2}] = \sigma _ {\nu}^{2}𝔼[u _ {i}u _ {i}^{\prime}]$ ($𝑽 _ {\alpha\alpha} = \Sigma _ {uu}^{-1}\sigma _ {\nu}^{2}$), and $𝔼[e _ {i}^{2} \mid Z _ {i}] = \sigma _ {\nu}^{2} + (\alpha - \beta)^{\prime}\Sigma _ {uu}(\alpha - \beta) = 𝔼[e _ {i}^{2}]$ ($𝑽 _ {\beta\beta} = (𝑨^{\prime}𝑸 _ {ZZ}𝑨)^{-1}𝔼[e _ {i}^{2}]$). Under the general conditions of `Theorem 12.12` (with $𝔼[ZZ^{\prime}] \gt 0$), expanding $\widehat{u} _ {i} = u _ {i} - (\widehat{𝑨} - 𝑨)^{\prime}Z _ {i}$, $\widehat{e} _ {i} = e _ {i} - X _ {i}^{\prime}(\widehat{\beta} - \beta)$, and $\widehat{\nu} _ {i} = \nu _ {i} - Z _ {i}^{\prime}(\widehat{𝑨}\widehat{\beta} - 𝑨\beta) - \widehat{u} _ {i}^{\prime}\widehat{\alpha} + u _ {i}^{\prime}\alpha$ via `Result (Hölder's Inequality B.31)` and `Theorem 6.1` proves $(\widehat{𝑽} _ {\beta\beta}, \widehat{𝑽} _ {\alpha\beta}, \widehat{𝑽} _ {\alpha\alpha}) \xrightarrow{p} (𝑽 _ {\beta\beta}, 𝑽 _ {\alpha\beta}, 𝑽 _ {\alpha\alpha})$.

**Note.** Section 12.27 Regression with Expectation Errors. Source passage: Ch_12/Ch_12.md, lines 1801-1849; manuscript p. 369.

**Note (references).** (1) Pagan, Adrian (1984): “Econometric issues in the analysis of regressions with generated regressors,” *International Economic Review*, 25, 221-247. · [DOI 10.2307/2648877](https://doi.org/10.2307/2648877)
