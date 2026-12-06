[Econometrics: records](../README.md) / [`ch17`](README.md)

### Result (17.22 fixed-T bias of White heteroskedasticity-robust variance estimator)

**Depends on:** Definition (17.7 strict mean independence in fixed effect model), Result (17.9 conditional unbiasedness and variance of fixed effects estimator), Exercise 17.10

**Regime.** balanced fixed effects panel under strict mean independence (17.18), serial uncorrelation (17.26), conditional heteroskedasticity (17.55), and idealized residuals evaluated at true beta (k = 0)

**Delivers.** exact conditional expectation showing O(T^{-1}) fixed-T bias of the White heteroskedasticity-robust variance estimator for T > 2

**Statement.**
Assume that (17.18) and (17.26) hold but not necessarily (17.25). Define the conditional variances

$$
    𝔼\left[\varepsilon _ {i t}^{2} \mid 𝑿 _ {i}\right]=\sigma _ {i t}^{2} . \qquad (17.55)
$$

Then $\Sigma _ {i}=𝔼\left[\boldsymbol{\varepsilon} _ {i} \boldsymbol{\varepsilon} _ {i}^{\prime} \mid 𝑿 _ {i}\right]=\mathop{\mathrm{diag}}\nolimits\left(\sigma _ {i t}^{2}\right)$. The covariance matrix (17.24) can be written as

$$
    𝑽 _ {\mathrm{fe}}=\left(\dot{𝑿}^{\prime} \dot{𝑿}\right)^{-1}\left(\sum _ {i=1}^{N} \sum _ {t \in S _ {i}} \dot{X} _ {i t} \dot{X} _ {i t}^{\prime} \mkern0mu \sigma _ {i t}^{2}\right)\left(\dot{𝑿}^{\prime} \dot{𝑿}\right)^{-1} . \qquad (17.56)
$$

A natural estimator of $\sigma _ {i t}^{2}$ is $\widehat{\varepsilon} _ {i t}^{2}$. Replacing $\sigma _ {i t}^{2}$ with $\widehat{\varepsilon} _ {i t}^{2}$ in (17.56) and making a degree-of-freedom adjustment we obtain a White-type covariance matrix estimator

$$
    \widehat{𝑽} _ {\mathrm{fe}}=\frac{n}{n-N-k}\left(\dot{𝑿}^{\prime} \dot{𝑿}\right)^{-1}\left(\sum _ {i=1}^{N} \sum _ {t \in S _ {i}} \dot{X} _ {i t} \dot{X} _ {i t}^{\prime} \mkern0mu \widehat{\varepsilon} _ {i t}^{2}\right)\left(\dot{𝑿}^{\prime} \dot{𝑿}\right)^{-1} .
$$

Following the insight of White (1980) it may seem appropriate to expect $\widehat{𝑽} _ {\text {fe }}$ to be a reasonable estimator of $𝑽 _ {\text {fe }}$. Unfortunately this is not the case as discovered by Stock and Watson (2008). The problem is that $\widehat{𝑽} _ {\text {fe }}$ is a function of the individual-specific means $\bar{\varepsilon} _ {i}$ which are negligible only if the number of time series observations $T _ {i}$ are large.

Thus $\widehat{𝑽} _ {\text {fe }}$ is biased of order $O\left(T^{-1}\right)$. Unless $T \rightarrow \infty$ this bias will persist as $N \rightarrow \infty$. $\widehat{𝑽} _ {\text {fe }}$ is unbiased in two contexts. The first is when the errors $\varepsilon _ {i t}$ are homoskedastic. The second is when $T=2$. (To show the latter requires some algebra so is omitted.)

**Referenced equations:**

$$
    𝔼\left[\varepsilon _ {i t} \mid 𝑿 _ {i}\right]=0 . \qquad (17.18)
$$

$$
    𝑽 _ {\mathrm{fe}}=\mathop{\mathrm{var}}\nolimits\left[\widehat{\beta} _ {\mathrm{fe}} \mid 𝑿\right]=\left(\sum _ {i=1}^{N} \mkern0mu \dot{𝑿} _ {i}^{\prime} \dot{𝑿} _ {i}\right)^{-1}\left(\sum _ {i=1}^{N} \mkern0mu \dot{𝑿} _ {i}^{\prime} \Sigma _ {i} \dot{𝑿} _ {i}\right)\left(\sum _ {i=1}^{N} \mkern0mu \dot{𝑿} _ {i}^{\prime} \dot{𝑿} _ {i}\right)^{-1} . \qquad (17.24)
$$

$$
    \begin{aligned}
    𝔼\left[\varepsilon _ {i j} \varepsilon _ {i t} \mid 𝑿 _ {i}\right] & =0 \qquad (17.26)
    \end{aligned}
$$

**Proof.**
We can see this by a simple bias calculation. Assume that the sample is balanced and that the residuals are constructed with the true $\beta$. Then

$$
    \widehat{\varepsilon} _ {i t}=\dot{\varepsilon} _ {i t}=\varepsilon _ {i t}-\frac{1}{T} \sum _ {t=1}^{T} \varepsilon _ {i j} .
$$

Using (17.26) and (17.55)

$$
    𝔼\left[\widehat{\varepsilon} _ {i t}^{2} \mid 𝑿 _ {i}\right]=\left(\frac{T-2}{T}\right) \sigma _ {i t}^{2}+\frac{\bar{\sigma} _ {i}^{2}}{T} \qquad (17.57)
$$

where $\bar{\sigma} _ {i}^{2}=T^{-1} \sum _ {t=1}^{T} \sigma _ {i t}^{2}$. (See Exercise 17.10.) Using (17.57) and setting $k=0$ we obtain

$$
    \begin{aligned}
    𝔼\left[\widehat{𝑽} _ {\mathrm{fe}} \mid 𝑿\right] & =\frac{T}{T-1}\left(\dot{𝑿}^{\prime} \dot{𝑿}\right)^{-1}\left(\sum _ {i=1}^{N} \sum _ {t \in S _ {i}} \dot{X} _ {i t} \dot{X} _ {i t}^{\prime} 𝔼\left[\widehat{\varepsilon} _ {i t}^{2} \mid 𝑿 _ {i}\right]\right)\left(\dot{𝑿}^{\prime} \dot{𝑿}\right)^{-1} \cr
    & =\left(\frac{T-2}{T-1}\right) 𝑽 _ {\mathrm{fe}}+\frac{1}{T-1}\left(\dot{𝑿}^{\prime} \dot{𝑿}\right)^{-1}\left(\sum _ {i=1}^{N} \mkern0mu \dot{𝑿} _ {i}^{\prime} \dot{𝑿} _ {i} \bar{\sigma} _ {i}^{2}\right)\left(\dot{𝑿}^{\prime} \dot{𝑿}\right)^{-1} .
    \end{aligned}
$$

**Note (printed slip).** In the proof's display for $\widehat{\varepsilon} _ {i t}$, the sample mean prints $\frac{1}{T} \sum _ {t=1}^{T} \varepsilon _ {i j}$; read $\frac{1}{T} \sum _ {j=1}^{T} \varepsilon _ {i j}$.

**Note (addendum).** Mathematical completion (proof of deferred (17.57) and omitted $T = 2$ unbiasedness algebra): Assume a balanced panel ($T \ge 2$) with $\dot{𝑿}^{\prime}\dot{𝑿} \gt 𝟎$, full-sample conditional moments $𝔼[\boldsymbol{\varepsilon} _ {i} \mid 𝑿] = 𝟎$, $𝔼[\varepsilon _ {is}\varepsilon _ {it} \mid 𝑿] = 0$ ($s \ne t$), $𝔼[\varepsilon _ {it}^{2} \mid 𝑿] = \sigma _ {it}^{2} \lt \infty$, and $𝔼[\boldsymbol{\varepsilon} _ {i}\boldsymbol{\varepsilon} _ {j}^{\prime} \mid 𝑿] = 𝟎$ ($i \ne j$), evaluated at idealized within residuals $\dot{\varepsilon} _ {it} = \varepsilon _ {it} - \bar{\varepsilon} _ {i}$ ($k = 0$). (1) *Proof of (17.57)*: Expanding $\dot{\varepsilon} _ {it}^{2} = \varepsilon _ {it}^{2} - 2\varepsilon _ {it}\bar{\varepsilon} _ {i} + \bar{\varepsilon} _ {i}^{2}$ and using $𝔼[\varepsilon _ {it}\bar{\varepsilon} _ {i} \mid 𝑿] = T^{-1}\sum _ {j=1}^{T}𝔼[\varepsilon _ {it}\varepsilon _ {ij} \mid 𝑿] = T^{-1}\sigma _ {it}^{2}$ together with $𝔼[\bar{\varepsilon} _ {i}^{2} \mid 𝑿] = T^{-2}\sum _ {j=1}^{T}\sum _ {\ell=1}^{T}𝔼[\varepsilon _ {ij}\varepsilon _ {i\ell} \mid 𝑿] = T^{-2}\sum _ {j=1}^{T}\sigma _ {ij}^{2} = T^{-1}\bar{\sigma} _ {i}^{2}$ gives $𝔼[\dot{\varepsilon} _ {it}^{2} \mid 𝑿] = \sigma _ {it}^{2} - \frac{2}{T}\sigma _ {it}^{2} + \frac{1}{T}\bar{\sigma} _ {i}^{2} = \frac{T - 2}{T}\sigma _ {it}^{2} + \frac{1}{T}\bar{\sigma} _ {i}^{2}$, proving (17.57). Substituting (17.57) into $\widehat{𝑽} _ {\mathrm{fe}}$ at $k = 0$ (where $\frac{n}{n - N} = \frac{NT}{N(T - 1)} = \frac{T}{T - 1}$) yields $𝔼[\widehat{𝑽} _ {\mathrm{fe}} \mid 𝑿] = \frac{T - 2}{T - 1}𝑽 _ {\mathrm{fe}} + \frac{1}{T - 1}(\dot{𝑿}^{\prime}\dot{𝑿})^{-1}(\sum _ {i=1}^{N}\dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i}\bar{\sigma} _ {i}^{2})(\dot{𝑿}^{\prime}\dot{𝑿})^{-1}$ (Stock and Watson (2008, Theorem 1)). (2) *Proof of the two unbiasedness cases*: First, under conditional homoskedasticity within each unit ($\sigma _ {it}^{2} = \bar{\sigma} _ {i}^{2}$ for all $t$), $\sum _ {t=1}^{T}\dot{X} _ {it}\dot{X} _ {it}^{\prime}\sigma _ {it}^{2} = \dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i}\bar{\sigma} _ {i}^{2}$, so the second term equals $\frac{1}{T - 1}𝑽 _ {\mathrm{fe}}$ and $(\frac{T - 2}{T - 1} + \frac{1}{T - 1})𝑽 _ {\mathrm{fe}} = 𝑽 _ {\mathrm{fe}}$. Second, when $T = 2$ (under *arbitrary* heteroskedasticity $\sigma _ {i1}^{2} \ne \sigma _ {i2}^{2}$!), recall $\dot{X} _ {i1} = -\frac{1}{2}\Delta X _ {i2}$ and $\dot{X} _ {i2} = \frac{1}{2}\Delta X _ {i2}$, so $\dot{X} _ {i1}\dot{X} _ {i1}^{\prime} = \dot{X} _ {i2}\dot{X} _ {i2}^{\prime} = \frac{1}{4}\Delta X _ {i2}\Delta X _ {i2}^{\prime}$ is *identical across* $t = 1, 2$! Hence $\sum _ {t=1}^{2}\dot{X} _ {it}\dot{X} _ {it}^{\prime}\sigma _ {it}^{2} = \frac{1}{4}\Delta X _ {i2}\Delta X _ {i2}^{\prime}(\sigma _ {i1}^{2} + \sigma _ {i2}^{2}) = \frac{1}{2}\Delta X _ {i2}\Delta X _ {i2}^{\prime}\bar{\sigma} _ {i}^{2} = \dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i}\bar{\sigma} _ {i}^{2}$, so at $T = 2$ the first term $\frac{T - 2}{T - 1}𝑽 _ {\mathrm{fe}}$ vanishes while the second term $\frac{1}{2 - 1}(\dot{𝑿}^{\prime}\dot{𝑿})^{-1}(\sum _ {i=1}^{N}\dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i}\bar{\sigma} _ {i}^{2})(\dot{𝑿}^{\prime}\dot{𝑿})^{-1}$ equals $𝑽 _ {\mathrm{fe}}$ identically! (For actual estimated residuals $\widehat{\varepsilon} _ {it} = \dot{\varepsilon} _ {it} - \dot{X} _ {it}^{\prime}(\widehat{\beta} _ {\mathrm{fe}} - \beta)$ with $k \ge 1$, the estimation error adds only $O _ {p}(N^{-1})$ to $N\widehat{𝑽} _ {\mathrm{fe}}$, so the $O(T^{-1})$ asymptotic bias as $N \to \infty$ with fixed $T \ge 3$ is identical.)

**Note.** Derived in the intervening paragraphs by computing $𝔼[\widehat{\varepsilon} _ {it}^2 \mid 𝑿 _ i]$ in (17.57) and substituting into $𝔼[\widehat{𝑽} _ {\mathrm{fe}} \mid 𝑿]$. Step (17.57) in the derivation is deferred to Exercise 17.10, which is marked UNVERIFIED (an exercise posed without a solution). Section 17.22 Heteroskedasticity-Robust Covariance Matrix Estimation. Source passage: Ch_17/Ch_17.md, lines 1177-1195, 1218-1218; proof lines 1197-1216; manuscript p. 626.

**Note (references).** (1) Stock, James H. and Mark W. Watson (2008): “Heteroskedasticity-robust standard errors for fixed effects panel data regression,” *Econometrica*, 76, 155-174. · [DOI 10.1111/j.0012-9682.2008.00821.x](https://doi.org/10.1111/j.0012-9682.2008.00821.x) (2) White, Halbert (1980): “A heteroskedasticity-consistent covariance matrix estimator and a direct test for heteroskedasticity,” *Econometrica*, 48, 817-838. · [DOI 10.2307/1912934](https://doi.org/10.2307/1912934)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch17/RobustVariance.lean#L129-L158). Also: [`result_17_22_fixed_t_bias_white_unbiased`](../../../lean/Hansen_METRICS/Ch17/RobustVariance.lean#L160-L203)
