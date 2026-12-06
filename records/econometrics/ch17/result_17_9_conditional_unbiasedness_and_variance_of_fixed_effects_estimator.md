[Econometrics: records](../README.md) / [`ch17`](README.md)

### Result (17.9 conditional unbiasedness and variance of fixed effects estimator)

**Depends on:** Definition (17.7 strict mean independence in fixed effect model), Definition (17.9 fixed effects estimator)

**Regime.** fixed effects model under strict mean independence (17.18) with independent individuals and full-rank within-regressor sum; simplified variance under conditional homoskedasticity (17.25) and serial uncorrelation (17.26)

**Delivers.** finite-sample conditional unbiasedness and conditional variance formulas (17.24) and (17.27) of the fixed effects estimator

**Statement.**
Thus $\widehat{\beta} _ {\mathrm{fe}}$ is unbiased for $\beta$ under (17.18).

Let $\Sigma _ {i}=𝔼\left[\boldsymbol{\varepsilon} _ {i} \boldsymbol{\varepsilon} _ {i}^{\prime} \mid 𝑿 _ {i}\right]$ denote the $T _ {i} \times T _ {i}$ conditional covariance matrix of the idiosyncratic errors. The variance of $\widehat{\beta} _ {\mathrm{fe}}$ is

$$
    𝑽 _ {\mathrm{fe}}=\mathop{\mathrm{var}}\nolimits\left[\widehat{\beta} _ {\mathrm{fe}} \mid 𝑿\right]=\left(\sum _ {i=1}^{N} \mkern0mu \dot{𝑿} _ {i}^{\prime} \dot{𝑿} _ {i}\right)^{-1}\left(\sum _ {i=1}^{N} \mkern0mu \dot{𝑿} _ {i}^{\prime} \Sigma _ {i} \dot{𝑿} _ {i}\right)\left(\sum _ {i=1}^{N} \mkern0mu \dot{𝑿} _ {i}^{\prime} \dot{𝑿} _ {i}\right)^{-1} . \qquad (17.24)
$$

This expression simplifies when the idiosyncratic errors are homoskedastic and serially uncorrelated:

$$
    \begin{aligned}
    𝔼\left[\varepsilon _ {i t}^{2} \mid 𝑿 _ {i}\right] & =\sigma _ {\varepsilon}^{2}  \qquad (17.25)
    \end{aligned}
$$

$$
    \begin{aligned}
    𝔼\left[\varepsilon _ {i j} \varepsilon _ {i t} \mid 𝑿 _ {i}\right] & =0 \qquad (17.26)
    \end{aligned}
$$

for all $j \neq t$. In this case, $\Sigma _ {i}=𝑰 _ {i} \sigma _ {\varepsilon}^{2}$ and (17.24) simplifies to

$$
    𝑽 _ {\mathrm{fe}}^{0}=\sigma _ {\varepsilon}^{2}\left(\sum _ {i=1}^{N} \mkern0mu \dot{𝑿} _ {i}^{\prime} \dot{𝑿} _ {i}\right)^{-1} . \qquad (17.27)
$$

**Referenced equations:**

$$
    𝔼\left[\varepsilon _ {i t} \mid 𝑿 _ {i}\right]=0 . \qquad (17.18)
$$

**Proof.**
Let us describe some of the statistical properties of the estimator under strict mean independence (17.18). By linearity and the fact $𝑴 _ {i} 𝟏 _ {i}=0$, we can write

$$
    \widehat{\beta} _ {\mathrm{fe}}-\beta=\left(\sum _ {i=1}^{N} \mkern0mu 𝑿 _ {i}^{\prime} 𝑴 _ {i} 𝑿 _ {i}\right)^{-1}\left(\sum _ {i=1}^{N} \mkern0mu 𝑿 _ {i}^{\prime} 𝑴 _ {i} \boldsymbol{\varepsilon} _ {i}\right) .
$$

Then (17.18) implies

$$
    𝔼\left[\widehat{\beta} _ {\mathrm{fe}}-\beta \mid 𝑿\right]=\left(\sum _ {i=1}^{N} \mkern0mu 𝑿 _ {i}^{\prime} 𝑴 _ {i} 𝑿 _ {i}\right)^{-1}\left(\sum _ {i=1}^{N} \mkern0mu 𝑿 _ {i}^{\prime} 𝑴 _ {i} 𝔼\left[\boldsymbol{\varepsilon} _ {i} \mid 𝑿 _ {i}\right]\right)=0 .
$$

**Note (addendum).** Mathematical completion (complete hypotheses and omitted proof of (17.24) and (17.27)): Assume (17.16) $𝒀 _ {i} = 𝑿 _ {i}\beta + 𝟏 _ {i}u _ {i} + \boldsymbol{\varepsilon} _ {i}$ ($i = 1, \dots, N$, $T _ {i} \ge 1$) with full within rank $\widehat{𝑸} _ {\mathrm{fe}} := \sum _ {i=1}^{N}\dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i} \gt 𝟎$ on the conditioning event, finite conditional second moments $𝔼[\Vert\boldsymbol{\varepsilon} _ {i}\Vert^{2} \mid 𝑿] \lt \infty$, and full-sample strict conditional mean independence $𝔼[\boldsymbol{\varepsilon} _ {i} \mid 𝑿] = 𝟎$ a.s. together with cross-individual conditional uncorrelatedness $𝔼[\boldsymbol{\varepsilon} _ {i}\boldsymbol{\varepsilon} _ {j}^{\prime} \mid 𝑿] = 𝟎$ ($i \ne j$) and $𝔼[\boldsymbol{\varepsilon} _ {i}\boldsymbol{\varepsilon} _ {i}^{\prime} \mid 𝑿] = \boldsymbol{\Sigma} _ {i}$ (which follow from (17.18) $𝔼[\varepsilon _ {it} \mid 𝑿 _ {i}] = 0$ and $\boldsymbol{\Sigma} _ {i} = 𝔼[\boldsymbol{\varepsilon} _ {i}\boldsymbol{\varepsilon} _ {i}^{\prime} \mid 𝑿 _ {i}]$ when $(\boldsymbol{\varepsilon} _ {i}, 𝑿 _ {i}) _ {i=1}^{N}$ are mutually independent across individuals; note that *no* distributional or moment assumption on $(u _ {1}, \dots, u _ {N})$ is needed, because $𝑴 _ {i}𝟏 _ {i}u _ {i} = 𝟎$ pointwise makes $\widehat{\beta} _ {\mathrm{fe}} - \beta = \widehat{𝑸} _ {\mathrm{fe}}^{-1}\sum _ {i=1}^{N}\dot{𝑿} _ {i}^{\prime}\boldsymbol{\varepsilon} _ {i}$ invariant to $u _ {i}$ regardless of any dependence between $u _ {i}$ and $(𝑿, \boldsymbol{\varepsilon}){}$). By $𝑴 _ {i}^{\prime} = 𝑴 _ {i}$ and `Theorem 2.3`, $𝔼[\widehat{\beta} _ {\mathrm{fe}} - \beta \mid 𝑿] = \widehat{𝑸} _ {\mathrm{fe}}^{-1}\sum _ {i=1}^{N}\dot{𝑿} _ {i}^{\prime}𝔼[\boldsymbol{\varepsilon} _ {i} \mid 𝑿] = 𝟎$ a.s. Next, expanding $(\widehat{\beta} _ {\mathrm{fe}} - \beta)(\widehat{\beta} _ {\mathrm{fe}} - \beta)^{\prime} = \widehat{𝑸} _ {\mathrm{fe}}^{-1}(\sum _ {i=1}^{N}\sum _ {j=1}^{N}\dot{𝑿} _ {i}^{\prime}\boldsymbol{\varepsilon} _ {i}\boldsymbol{\varepsilon} _ {j}^{\prime}\dot{𝑿} _ {j})\widehat{𝑸} _ {\mathrm{fe}}^{-1}$ and taking conditional expectation given $𝑿$ eliminates all $i \ne j$ cross-terms to yield $𝑽 _ {\mathrm{fe}} = \mathop{\mathrm{var}}\nolimits[\widehat{\beta} _ {\mathrm{fe}} \mid 𝑿] = \widehat{𝑸} _ {\mathrm{fe}}^{-1}(\sum _ {i=1}^{N}\dot{𝑿} _ {i}^{\prime}\boldsymbol{\Sigma} _ {i}\dot{𝑿} _ {i})\widehat{𝑸} _ {\mathrm{fe}}^{-1}$, proving (17.24). Finally, under (17.25)–(17.26), $\boldsymbol{\Sigma} _ {i} = \sigma _ {\varepsilon}^{2}𝑰 _ {i}$, so $\sum _ {i=1}^{N}\dot{𝑿} _ {i}^{\prime}\boldsymbol{\Sigma} _ {i}\dot{𝑿} _ {i} = \sigma _ {\varepsilon}^{2}\sum _ {i=1}^{N}\dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i} = \sigma _ {\varepsilon}^{2}\widehat{𝑸} _ {\mathrm{fe}}$ and (17.24) simplifies to $𝑽 _ {\mathrm{fe}}^{0} = \sigma _ {\varepsilon}^{2}\widehat{𝑸} _ {\mathrm{fe}}^{-1}\widehat{𝑸} _ {\mathrm{fe}}\widehat{𝑸} _ {\mathrm{fe}}^{-1} = \sigma _ {\varepsilon}^{2}(\sum _ {i=1}^{N}\dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i})^{-1}$, proving (17.27).

**Note.** Conditional unbiasedness is proved in the two displays immediately preceding the statement; verification of (17.24) is left to Exercise 17.4. Section 17.9 Fixed Effects Estimator. Source passage: Ch_17/Ch_17.md, lines 515-541; proof lines 503-513; manuscript p. 611-612.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch17/FixedMoments.lean#L25-L98)
