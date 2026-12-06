[Econometrics: records](../README.md) / [`ch17`](README.md)

### Result (17.22 unbiasedness of Stock-Watson variance estimator)

**Depends on:** Result (17.22 fixed-T bias of White heteroskedasticity-robust variance estimator), Definition (17.22 Stock-Watson bias-corrected heteroskedasticity-robust variance estimator), Exercise 17.11

**Regime.** balanced fixed effects panel with T > 2 under (17.18), (17.26), and (17.55), evaluated at idealized residuals with k = 0

**Delivers.** finite-sample conditional unbiasedness of the Stock-Watson bias-corrected variance estimator (17.58) for V_fe

**Statement.**
You can check that $𝔼\left[\widehat{\sigma} _ {i}^{2} \mid 𝑿 _ {i}\right]=\bar{\sigma} _ {i}^{2}$ and $𝔼\left[\widetilde{𝑽} _ {\mathrm{fe}} \mid 𝑿 _ {i}\right]=𝑽 _ {\mathrm{fe}}$ so $\widetilde{𝑽} _ {\mathrm{fe}}$ is unbiased for $𝑽 _ {\mathrm{fe}}$. (See Exercise 17.11.)

**Referenced equations:**

$$
    \begin{aligned}
    \widetilde{𝑽} _ {\mathrm{fe}} & =\left(\frac{T-1}{T-2}\right) \widehat{𝑽} _ {\mathrm{fe}}-\frac{1}{T-1} \widehat{𝑩} _ {\mathrm{fe}}  \qquad (17.58)\cr
    \widehat{𝑩} _ {\mathrm{fe}} & =\left(\dot{𝑿}^{\prime} \dot{𝑿}\right)^{-1}\left(\sum _ {i=1}^{N} \mkern0mu \dot{𝑿} _ {i}^{\prime} \dot{𝑿} _ {i} \widehat{\sigma} _ {i}^{2}\right)\left(\dot{𝑿}^{\prime} \dot{𝑿}\right)^{-1}
    \end{aligned}
$$

$$
    \begin{aligned}
    \widehat{\sigma} _ {i}^{2} & =\frac{1}{T-1} \sum _ {t=1}^{T} \widehat{\varepsilon} _ {i t}^{2} . \qquad (17.59)
    \end{aligned}
$$

**Proof.** Not proved in source. The book says: "(See Exercise 17.11.)"

**Note (printed slip).** The statement prints $𝔼[\widetilde{𝑽} _ {\mathrm{fe}} \mid 𝑿 _ {i}] = 𝑽 _ {\mathrm{fe}}$; read $𝔼[\widetilde{𝑽} _ {\mathrm{fe}} \mid 𝑿] = 𝑽 _ {\mathrm{fe}}$ (conditioning on the full-sample regressor matrix $𝑿$, as in Exercise 17.11(b)).

**Note (addendum).** Mathematical completion (complete derivation of $𝔼[\widehat{\sigma} _ {i}^{2} \mid 𝑿 _ {i}] = \bar{\sigma} _ {i}^{2}$ and unbiasedness of corrected (17.58)): Assume a balanced panel with $T \gt 2$, $\dot{𝑿}^{\prime}\dot{𝑿} \gt 𝟎$, full-sample conditional moments $𝔼[\boldsymbol{\varepsilon} _ {i} \mid 𝑿] = 𝟎$, $𝔼[\varepsilon _ {is}\varepsilon _ {it} \mid 𝑿] = 0$ ($s \ne t$), $𝔼[\varepsilon _ {it}^{2} \mid 𝑿] = \sigma _ {it}^{2} \lt \infty$, and $𝔼[\boldsymbol{\varepsilon} _ {i}\boldsymbol{\varepsilon} _ {j}^{\prime} \mid 𝑿] = 𝟎$ ($i \ne j$), evaluated at idealized within residuals $\widehat{\varepsilon} _ {it} = \dot{\varepsilon} _ {it}$ ($k = 0$). First, summing (17.57) over $t = 1, \dots, T$ gives $\sum _ {t=1}^{T}𝔼[\dot{\varepsilon} _ {it}^{2} \mid 𝑿] = \frac{T - 2}{T}\sum _ {t=1}^{T}\sigma _ {it}^{2} + \frac{1}{T}(T\bar{\sigma} _ {i}^{2}) = (T - 2)\bar{\sigma} _ {i}^{2} + \bar{\sigma} _ {i}^{2} = (T - 1)\bar{\sigma} _ {i}^{2}$; dividing by $T - 1 \gt 0$ in (17.59) proves $𝔼[\widehat{\sigma} _ {i}^{2} \mid 𝑿] = \bar{\sigma} _ {i}^{2}$ (and $𝔼[\widehat{\sigma} _ {i}^{2} \mid 𝑿 _ {i}] = \bar{\sigma} _ {i}^{2}$). Consequently, $𝔼[\widehat{𝑩} _ {\mathrm{fe}} \mid 𝑿] = (\dot{𝑿}^{\prime}\dot{𝑿})^{-1}(\sum _ {i=1}^{N}\dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i}\bar{\sigma} _ {i}^{2})(\dot{𝑿}^{\prime}\dot{𝑿})^{-1} =: 𝑩 _ {\mathrm{fe}}$. Combining this with $𝔼[\widehat{𝑽} _ {\mathrm{fe}} \mid 𝑿] = \frac{T - 2}{T - 1}𝑽 _ {\mathrm{fe}} + \frac{1}{T - 1}𝑩 _ {\mathrm{fe}}$ (`Result (17.22 fixed-T bias of White heteroskedasticity-robust variance estimator)`), the Stock–Watson estimator with the corrected $-\frac{1}{T - 2}$ coefficient (`Definition (17.22 Stock-Watson bias-corrected heteroskedasticity-robust variance estimator)`, Stock and Watson (2008, Eq. 6)) satisfies $𝔼\bigl[\frac{T - 1}{T - 2}\widehat{𝑽} _ {\mathrm{fe}} - \frac{1}{T - 2}\widehat{𝑩} _ {\mathrm{fe}} \mkern5mu \big\vert\mkern5mu 𝑿\bigr] = \frac{T - 1}{T - 2}\bigl(\frac{T - 2}{T - 1}𝑽 _ {\mathrm{fe}} + \frac{1}{T - 1}𝑩 _ {\mathrm{fe}}\bigr) - \frac{1}{T - 2}𝑩 _ {\mathrm{fe}} = 𝑽 _ {\mathrm{fe}}$ (whereas the printed coefficient $-\frac{1}{T - 1}$ in (17.58) yields $𝑽 _ {\mathrm{fe}} + \frac{1}{(T - 1)(T - 2)}𝑩 _ {\mathrm{fe}} \ne 𝑽 _ {\mathrm{fe}}$). When $\widehat{\varepsilon} _ {it} = \dot{\varepsilon} _ {it} - \dot{X} _ {it}^{\prime}(\widehat{\beta} _ {\mathrm{fe}} - \beta)$ is formed with estimated $\widehat{\beta} _ {\mathrm{fe}}$ ($k \ge 1$) under `Assumption 17.2` plus conditional serial uncorrelation (17.26), $\widehat{\beta} _ {\mathrm{fe}} - \beta = O _ {p}(N^{-1/2})$ implies $N(\widetilde{𝑽} _ {\mathrm{fe}}^{\mathrm{SW}} - 𝑽 _ {\mathrm{fe}}) \xrightarrow{p} 𝟎$ as $N \to \infty$ for any fixed $T \gt 2$.

**Note.** The book defers the proof to Exercise 17.11, which is marked UNVERIFIED (an exercise posed without a solution). Section 17.22 Heteroskedasticity-Robust Covariance Matrix Estimation. Source passage: Ch_17/Ch_17.md, lines 1235-1235; manuscript p. 627.

**Note (references).** (1) Stock, James H. and Mark W. Watson (2008): “Heteroskedasticity-robust standard errors for fixed effects panel data regression,” *Econometrica*, 76, 155-174. · [DOI 10.1111/j.0012-9682.2008.00821.x](https://doi.org/10.1111/j.0012-9682.2008.00821.x)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch17/RobustVariance.lean#L251-L327). Also: [`result_17_22_unbiasedness_stock_watson_variance`](../../../lean/Hansen_METRICS/Ch17/RobustVariance.lean#L234-L249)
