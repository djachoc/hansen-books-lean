[Econometrics: records](../README.md) / [`ch17`](README.md)

### Definition (17.18 two-step system GMM estimator for fixed effects)

**Depends on:** Definition (17.9 fixed effects estimator)

**Statement.**
The 2SLS estimator is the appropriate GMM estimator when the equation error is serially uncorrelated and homoskedastic. If we use a two-step efficient weight matrix which allows for heteroskedasticity and serial correlation the GMM estimator is

$$
    \begin{aligned}
    \widehat{\beta} _ {\mathrm{gmm}} & =\left(\sum _ {t=1}^{T}\left(\sum _ {i=1}^{n} \dot{X} _ {i t} \dot{X} _ {i t}^{\prime}\right)\left(\sum _ {i=1}^{n} \dot{X} _ {i t} \dot{X} _ {i t}^{\prime} \mkern0mu \widehat{e} _ {i t}^{2}\right)^{-1}\left(\sum _ {i=1}^{n} \dot{X} _ {i t} \dot{X} _ {i t}^{\prime}\right)\right)^{-1} \cr
    & \times\left(\sum _ {t=1}^{T}\left(\sum _ {i=1}^{n} \dot{X} _ {i t} \dot{X} _ {i t}^{\prime}\right)\left(\sum _ {i=1}^{n} \dot{X} _ {i t} \dot{X} _ {i t}^{\prime} \mkern0mu \widehat{e} _ {i t}^{2}\right)^{-1}\left(\sum _ {i=1}^{n} \dot{X} _ {i t} \dot{Y} _ {i t}\right)\right)
    \end{aligned}
$$

where $\widehat{e} _ {i t}$ are the fixed effects residuals.

Notationally, this GMM estimator has been written for a balanced panel. For an unbalanced panel the sums over $i$ need to be replaced by sums over individuals observed during time period $t$. Otherwise no changes need to be made.

**Note (printed slip).** In the display for $\widehat{\beta} _ {\mathrm{gmm}}$, all six sums over individuals $i$ print upper limit $n$ instead of $N$.

**Note (addendum).** The text introduces $\widehat{\beta} _ {\mathrm{gmm}}$ as using a two-step weight matrix that 'allows for heteroskedasticity and serial correlation', but the displayed formula sums period-by-period over $t = 1, \ldots, T$ with weight matrix $\left(\sum _ i \dot{X} _ {it}\dot{X} _ {it}^{\prime} \mkern0mu \widehat{e} _ {it}^2\right)^{-1}$. That weight matrix is block-diagonal across $t$ and therefore accounts for heteroskedasticity only, not cross-period serial correlation.

**Note (addendum).** Mathematical completion: Beyond the addendum noting that the displayed period-by-period formula omits cross-period terms (and reading upper limit $N$ for printed $n$), two further $\text{fixed-}T$ properties are critical: (1) Even when the underlying idiosyncratic errors $\varepsilon _ {it}$ are conditionally serially uncorrelated ((17.26)), the *within-transformed* errors $\dot{\varepsilon} _ {it} = \varepsilon _ {it} - T^{-1}\sum _ {s=1}^{T}\varepsilon _ {is}$ are mechanically negatively correlated across $s \ne t$ ($\mathop{\mathrm{cov}}\nolimits[\dot{\varepsilon} _ {is}, \dot{\varepsilon} _ {it} \mid 𝑿 _ {i}] = -T^{-1}(\sigma _ {is}^{2} + \sigma _ {it}^{2}) + T^{-2}\sum _ {r=1}^{T}\sigma _ {ir}^{2} \ne 0$) and $𝔼[\dot{\varepsilon} _ {it}^{2} \mid 𝑿 _ {i}] = \frac{T - 2}{T}\sigma _ {it}^{2} + \frac{1}{T}\bar{\sigma} _ {i}^{2}$ ((17.57)), so the displayed block-diagonal weight matrix is *not* the efficient GMM weight matrix for $𝔼[\overline{𝑿} _ {i}^{\prime}(\dot{𝒀} _ {i} - \dot{𝑿} _ {i}\beta)] = 𝟎$ even under zero serial correlation of $\varepsilon _ {it}$! (2) To achieve genuine two-step GMM efficiency under heteroskedasticity and arbitrary serial correlation on a balanced panel (`Theorem 13.4`), one must invert the full individual-clustered covariance matrix $\widehat{\boldsymbol{\Omega}} _ {\mathrm{sys}} = N^{-1}\sum _ {i=1}^{N}\overline{𝑿} _ {i,-T}^{\prime}\widehat{\boldsymbol{\varepsilon}} _ {i,-T}\widehat{\boldsymbol{\varepsilon}} _ {i,-T}^{\prime}\overline{𝑿} _ {i,-T}$ after dropping one redundant time period when $T = 2$ (since at $T = 2$, $\dot{X} _ {i1}\widehat{\varepsilon} _ {i1} \equiv \dot{X} _ {i2}\widehat{\varepsilon} _ {i2}$ makes the full $2k \times 2k$ cluster covariance strictly singular; more generally, Chamberlain (1982) instruments $T - 1$ linearly independent first-differenced equations $\Delta 𝒀 _ {i} - \Delta 𝑿 _ {i}\beta$ with the full regressor history $𝑰 _ {T-1} \otimes \mathop{\mathrm{vec}}\nolimits(𝑿 _ {i})^{\prime}$ to exploit all $k T(T - 1)$ strict-exogeneity moments).

**Note.** Section 17.18 GMM Interpretation of Fixed Effects. Source passage: Ch_17/Ch_17.md, lines 1020-1031; manuscript p. 622.

**Note (references).** (1) Chamberlain, Gary (1982): “Multivariate regression models for panel data,” *Journal of Econometrics*, 18, 5-46. · [DOI 10.1016/0304-4076(82)90094-x](https://doi.org/10.1016/0304-4076%2882%2990094-x)
