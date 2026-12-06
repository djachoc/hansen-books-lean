[Econometrics: records](../README.md) / [`ch17`](../ch17.md) / part 6 of 12

### Assumption 17.3

**Depends on:** Definition (17.7 fixed effect model), Definition (17.21 selection indicators and unbalanced within operator)

**Regime.** unbalanced panel with T_i >= 2; i.i.d. (varepsilon_i, X_i, s_i) across individuals; strict mean independence E[varepsilon\_{it} &#124; X_i, s_i] = 0 given regressors and selection; positive definite Q_T; finite fourth moments

**Statement.**
**Assumption 17.3**

1. $Y _ {i t}=X _ {i t}^{\prime} \beta+u _ {i}+\varepsilon _ {i t}$ for $i=1, \ldots, N$ with $T _ {i} \geq 2$.
2. The variables $\left(\boldsymbol{\varepsilon} _ {i}, 𝑿 _ {i}, 𝒔 _ {i}\right), i=1, \ldots, N$, are independent and identically distributed.
3. $𝔼\left[\varepsilon _ {i t} \mid 𝑿 _ {i}, 𝒔 _ {i}\right]=0$.
4. $𝑸 _ {T}=𝔼\left[\dot{𝑿} _ {i}^{\prime} \dot{𝑿} _ {i}\right]\gt0$.
5. $𝔼\left[\varepsilon _ {i t}^{4}\right]\lt\infty$.
6. $𝔼\left\Vert X _ {i t}\right\Vert^{4}\lt\infty$.

**Note (addendum).** Mathematical completion: Part 3 ($𝔼[\varepsilon _ {it} \mid 𝑿 _ {i}, 𝒔 _ {i}] = 0$ for all $t = 1, \dots, T$) is a *joint* strict exogeneity and ignorable-selection (missing-at-random with respect to $\boldsymbol{\varepsilon} _ {i}$) condition (Wooldridge (2019, Eq. 2.2)): crucially, because $u _ {i}$ is eliminated by $𝑴 _ {i}𝟏 _ {T}u _ {i} = 𝟎$ (`Definition (17.21 selection indicators and unbalanced within operator)`), selection $𝒔 _ {i}$ is allowed to depend arbitrarily on both the regressors $𝑿 _ {i}$ and the unobserved individual heterogeneity $u _ {i}$ (e.g., permanent firm exit or attrition driven by time-invariant productivity $u _ {i}$) without inducing selection bias in $\widehat{\beta} _ {\mathrm{fe}}$! By contrast, if selection $s _ {i t}$ responds to past or contemporaneous idiosyncratic shocks $\varepsilon _ {is}$ (for instance, firms drop out of Compustat in period $t = 2$ when $\varepsilon _ {i1} \lt c$), part 3 fails and $𝔼[\dot{𝑿} _ {i}^{\prime}\boldsymbol{\varepsilon} _ {i}] \ne 𝟎$ renders $\widehat{\beta} _ {\mathrm{fe}}$ inconsistent. Note also two technical weakenings for Lean 4 formalization: (i) $T _ {i} \ge 2$ a.s. in part 1 can be relaxed to $ℙ(T _ {i} \ge 2) \gt 0$ provided part 4 ($𝑸 _ {T} = 𝔼[\dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i}] \gt 𝟎$) holds, since singleton units with $T _ {i} \le 1$ simply contribute $\dot{𝑿} _ {i} = 𝟎$; and (ii) part 3 can be weakened from conditional mean independence to conditional orthogonality given $𝒔 _ {i}$, $𝔼[X _ {is}\varepsilon _ {it} \mid 𝒔 _ {i}] = 𝟎$ for all $s, t \in \lbrace1, \dots, T\rbrace$ (unconditional orthogonality does not suffice because of the random weight $T _ {i}^{-1}$; since $\dot{𝑿} _ {i}^{\prime}\boldsymbol{\varepsilon} _ {i} = \sum _ {t=1}^{T} s _ {it}X _ {it}\varepsilon _ {it} - T _ {i}^{-1}\mathbb{1}\lbrace T _ {i} \ge 1\rbrace\sum _ {s=1}^{T}\sum _ {t=1}^{T} s _ {is}s _ {it}X _ {is}\varepsilon _ {it}$, which has mean zero under $𝔼[\varepsilon _ {it} \mid 𝑿 _ {i}, 𝒔 _ {i}] = 0$ and also under $𝔼[X _ {is}\varepsilon _ {it} \mid 𝒔 _ {i}] = 𝟎$).

**Note.** Section 17.21 Asymptotic Distribution for Unbalanced Panels. Source passage: Ch_17/Ch_17.md, lines 1138-1145; manuscript p. 625.

**Note (references).** (1) Wooldridge, J. M. (2019). "Correlated random effects models with unbalanced panels." Journal of Econometrics, 211, 137–150. · [DOI 10.1016/j.jeconom.2018.12.010](https://doi.org/10.1016/j.jeconom.2018.12.010)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch17/PanelLimits.lean#L245-L259)

---

### Theorem 17.3

**Depends on:** Assumption 17.3, Definition (17.21 selection indicators and unbalanced within operator)

**Regime.** N -> infinity with T fixed on an unbalanced panel under random selection; inherited: Assumption 17.3

**Delivers.** sqrt(N)-asymptotic normality of the unbalanced-panel fixed effects estimator with sandwich asymptotic variance Q_T^{-1} Omega_T Q_T^{-1}

**Statement.**
**Theorem 17.3** Under Assumption 17.3, as $N \rightarrow \infty, \sqrt{N}\left(\widehat{\beta} _ {\mathrm{fe}}-\beta\right) \xrightarrow[d]{ } \mathrm{N}\left(0, 𝑽 _ {\beta}\right)$ where $𝑽 _ {\beta}=𝑸 _ {T}^{-1} \Omega _ {T} 𝑸 _ {T}^{-1}$ and $\Omega _ {T}=𝔼\left[\dot{𝑿} _ {i}^{\prime} \boldsymbol{\varepsilon} _ {i} \boldsymbol{\varepsilon} _ {i}^{\prime} \dot{𝑿} _ {i}\right]$.

**Proof.**
We now prove Theorem 17.3. The assumptions imply that the variables $\left(\dot{𝑿} _ {i}, \boldsymbol{\varepsilon} _ {i}\right)$ are i.i.d. across $i$ and have finite fourth moments. By the WLLN

$$
    \frac{1}{N} \sum _ {i=1}^{N} \dot{𝑿} _ {i}^{\prime} \dot{𝑿} _ {i} \underset{p}{\longrightarrow} 𝔼\left[\dot{𝑿} _ {i}^{\prime} \dot{𝑿} _ {i}\right]=𝑸 _ {T} .
$$

The random vectors $\dot{𝑿} _ {i}^{\prime} \boldsymbol{\varepsilon} _ {i}$ are i.i.d. The matrix $\dot{𝑿} _ {i}$ is a function of $\left(𝑿 _ {i}, 𝒔 _ {i}\right)$ only. Assumption 17.3.3 and the law of iterated expectations implies

$$
    𝔼\left[\dot{𝑿} _ {i}^{\prime} \boldsymbol{\varepsilon} _ {i}\right]=𝔼\left[\dot{𝑿} _ {i}^{\prime} 𝔼\left[\boldsymbol{\varepsilon} _ {i} \mid 𝑿 _ {i}, 𝒔 _ {i}\right]\right]=0 .
$$

so that $\dot{𝑿} _ {i}^{\prime} \boldsymbol{\varepsilon} _ {i}$ is mean zero. Assumptions 17.3.5 and 17.3.6 and the fact that $𝒔 _ {i}$ is bounded implies that $\dot{𝑿} _ {i}^{\prime} \boldsymbol{\varepsilon} _ {i}$ has a finite covariance matrix, which is $\Omega _ {T}$. The assumptions for the CLT hold, thus

$$
    \frac{1}{\sqrt{N}} \sum _ {i=1}^{N} \dot{𝑿} _ {i}^{\prime} \boldsymbol{\varepsilon} _ {i} \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, \Omega _ {T}\right) .
$$

Together we obtain the stated result.

**Note (addendum).** Mathematical completion (complete verification of measurability, moment bounds, and Slutsky steps): Under `Assumption 17.3`, $𝑴 _ {i} = 𝑺 _ {i} - T _ {i}^{-1}\mathbb{1}\lbrace T _ {i} \ge 1\rbrace 𝒔 _ {i}𝒔 _ {i}^{\prime}$ is a bounded Borel-measurable function of $𝒔 _ {i} \in \lbrace0, 1\rbrace^{T}$ satisfying operator-norm bound $\Vert 𝑴 _ {i}\Vert _ {\mathrm{op}} \le 1$ everywhere (as an orthogonal projector on $ℝ^{T}$). Consequently, $(\dot{𝑿} _ {i}, \dot{𝑿} _ {i}^{\prime}\boldsymbol{\varepsilon} _ {i}) _ {i=1}^{N}$ are i.i.d. across $i$ (`Assumption 17.3`.2), with $\Vert\dot{𝑿} _ {i}\Vert _ {\mathrm{F}} = \Vert 𝑴 _ {i}𝑿 _ {i}\Vert _ {\mathrm{F}} \le \Vert 𝑿 _ {i}\Vert _ {\mathrm{F}}$ and $\Vert\dot{𝑿} _ {i}^{\prime}\boldsymbol{\varepsilon} _ {i}\Vert = \Vert 𝑿 _ {i}^{\prime}𝑴 _ {i}\boldsymbol{\varepsilon} _ {i}\Vert \le \Vert 𝑿 _ {i}\Vert _ {\mathrm{F}}\Vert\boldsymbol{\varepsilon} _ {i}\Vert$, so parts 5–6 and Cauchy–Schwarz yield $𝔼\Vert\dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i}\Vert _ {\mathrm{F}}^{2} \le 𝔼\Vert 𝑿 _ {i}\Vert _ {\mathrm{F}}^{4} \lt \infty$ and $𝔼\Vert\dot{𝑿} _ {i}^{\prime}\boldsymbol{\varepsilon} _ {i}\Vert^{2} \le (𝔼\Vert 𝑿 _ {i}\Vert _ {\mathrm{F}}^{4})^{1/2}(𝔼\Vert\boldsymbol{\varepsilon} _ {i}\Vert^{4})^{1/2} \lt \infty$. Since $\dot{𝑿} _ {i}$ is $\sigma(𝑿 _ {i}, 𝒔 _ {i})$-measurable, `Theorem 2.3` and `Assumption 17.3`.3 give $𝔼[\dot{𝑿} _ {i}^{\prime}\boldsymbol{\varepsilon} _ {i}] = 𝔼[\dot{𝑿} _ {i}^{\prime}𝔼[\boldsymbol{\varepsilon} _ {i} \mid 𝑿 _ {i}, 𝒔 _ {i}]] = 𝟎$. Applying `Theorem 6.1` gives $N^{-1}\sum _ {i=1}^{N}\dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i} \xrightarrow{p} 𝑸 _ {T} \gt 𝟎$ (hence invertibility w.p.a. 1 by `Theorem 6.6`), `Theorem 6.3` gives $N^{-1/2}\sum _ {i=1}^{N}\dot{𝑿} _ {i}^{\prime}\boldsymbol{\varepsilon} _ {i} \xrightarrow{d} \mathrm{N}(𝟎, \boldsymbol{\Omega} _ {T})$, and Slutsky's theorem (`Theorem 6.7`) yields $\sqrt{N}(\widehat{\beta} _ {\mathrm{fe}} - \beta) \xrightarrow{d} \mathrm{N}(𝟎, 𝑸 _ {T}^{-1}\boldsymbol{\Omega} _ {T}𝑸 _ {T}^{-1})$. Note that although the *sampling* size is random ($n = \sum _ {i=1}^{N} T _ {i}$ with $n/N \xrightarrow{p} 𝔼[T _ {i}] \in [2, T]$), normalizing by $\sqrt{n}$ instead of $\sqrt{N}$ simply scales the asymptotic variance by $𝔼[T _ {i}]$, and studentized $t$/Wald statistics using (17.38) are invariant to whether $N$ or $n$ is used as the scaling rate.

**Note.** Proved in the paragraph immediately following the theorem statement ('We now prove Theorem 17.3.'). Section 17.21 Asymptotic Distribution for Unbalanced Panels. Source passage: Ch_17/Ch_17.md, lines 1151-1151; proof lines 1153-1171; manuscript p. 625.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch17/PanelLimits.lean#L700-L733). Also: [`theorem_17_3`](../../../lean/Hansen_METRICS/Ch17/PanelLimits.lean#L635-L698)

---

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

---

### Definition (17.22 Stock-Watson bias-corrected heteroskedasticity-robust variance estimator)

**Depends on:** Definition (17.9 fixed effects estimator)

**Statement.**
To correct the bias for the case $T\gt2$, Stock and Watson (2008) proposed the estimator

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

**Note (addendum).** Mathematical completion: **Critical printed-formula correction in (17.58)**: As printed, $\widetilde{𝑽} _ {\mathrm{fe}} = (\frac{T - 1}{T - 2})\widehat{𝑽} _ {\mathrm{fe}} - \frac{1}{T - 1}\widehat{𝑩} _ {\mathrm{fe}}$ has $-\frac{1}{T - 1}$ instead of $-\frac{1}{T - 2}$ on $\widehat{𝑩} _ {\mathrm{fe}}$! Indeed, since $𝔼[\widehat{𝑽} _ {\mathrm{fe}} \mid 𝑿] = \frac{T - 2}{T - 1}𝑽 _ {\mathrm{fe}} + \frac{1}{T - 1}𝑩 _ {\mathrm{fe}}$ (at $k = 0$, where $𝑩 _ {\mathrm{fe}} := (\dot{𝑿}^{\prime}\dot{𝑿})^{-1}(\sum _ {i=1}^{N}\dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i}\bar{\sigma} _ {i}^{2})(\dot{𝑿}^{\prime}\dot{𝑿})^{-1}$) and $𝔼[\widehat{𝑩} _ {\mathrm{fe}} \mid 𝑿] = 𝑩 _ {\mathrm{fe}}$, multiplying $\widehat{𝑽} _ {\mathrm{fe}}$ by $\frac{T - 1}{T - 2}$ produces expectation $𝑽 _ {\mathrm{fe}} + \frac{1}{T - 2}𝑩 _ {\mathrm{fe}}$, so one must subtract $\frac{1}{T - 2}\widehat{𝑩} _ {\mathrm{fe}}$—giving $\widetilde{𝑽} _ {\mathrm{fe}}^{\mathrm{SW}} = (\frac{T - 1}{T - 2})\widehat{𝑽} _ {\mathrm{fe}} - \frac{1}{T - 2}\widehat{𝑩} _ {\mathrm{fe}}$ (Stock and Watson (2008, Eq. 6), which also matches Hansen's own unbalanced formula (17.60) when $T _ {i} \equiv T \gt 2$ and $k = 0$: $\frac{T - 1}{T - 2}\frac{T}{T - 1}\widehat{\varepsilon} _ {it}^{2} - \frac{1}{T - 2}\widehat{\sigma} _ {i}^{2} = \frac{T\widehat{\varepsilon} _ {it}^{2} - \widehat{\sigma} _ {i}^{2}}{T - 2}$!), whereas printed (17.58) leaves a residual bias of $+\frac{1}{(T - 1)(T - 2)}𝑩 _ {\mathrm{fe}}$! Note also two practical caveats for $T \gt 2$: (i) because $\widetilde{𝑽} _ {\mathrm{fe}}^{\mathrm{SW}}$ subtracts a positive semidefinite matrix, it is not guaranteed to be positive semidefinite in small samples (though $N\widetilde{𝑽} _ {\mathrm{fe}}^{\mathrm{SW}} \xrightarrow{p} 𝑽 _ {\beta} \gt 𝟎$ w.p.a. 1 as $N \to \infty$ under zero serial correlation), and (ii) $\widetilde{𝑽} _ {\mathrm{fe}}^{\mathrm{SW}}$ is inconsistent whenever $\varepsilon _ {it}$ is serially correlated across $t$, so individual-level cluster-robust (17.38)/(17.39) (Arellano (1987)) dominates in $\text{fixed-}T$, $\text{large-}N$ practice.

**Note.** Section 17.22 Heteroskedasticity-Robust Covariance Matrix Estimation. Source passage: Ch_17/Ch_17.md, lines 1220-1233; manuscript p. 626-627.

**Note (references).** (1) Arellano, Manuel (1987): “Computing standard errors for robust within-groups estimators,” *Oxford Bulletin of Economics and Statistics*, 49, 431-434. · [DOI 10.1111/j.1468-0084.1987.mp49004006.x](https://doi.org/10.1111/j.1468-0084.1987.mp49004006.x) (2) Stock, James H. and Mark W. Watson (2008): “Heteroskedasticity-robust standard errors for fixed effects panel data regression,” *Econometrica*, 76, 155-174. · [DOI 10.1111/j.0012-9682.2008.00821.x](https://doi.org/10.1111/j.0012-9682.2008.00821.x)

---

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

---

### Definition (17.23 unbalanced-panel bias-corrected heteroskedasticity-robust variance estimator)

**Depends on:** Definition (17.9 fixed effects estimator), Definition (17.22 Stock-Watson bias-corrected heteroskedasticity-robust variance estimator)

**Statement.**
The estimator is

$$
    \begin{aligned}
    & \widetilde{𝑽} _ {\mathrm{fe}}=\left(\dot{𝑿}^{\prime} \dot{𝑿}\right)^{-1} \widetilde{\Omega} _ {\mathrm{fe}}\left(\dot{𝑿}^{\prime} \dot{𝑿}\right)^{-1}  \qquad (17.60)\cr
    & \widetilde{\Omega} _ {\mathrm{fe}}=\sum _ {i=1}^{N} \sum _ {t \in S _ {i}} \dot{X} _ {i t} \dot{X} _ {i t}^{\prime}\left[\left(\frac{T _ {i} \widehat{\varepsilon} _ {i t}^{2}-\widehat{\sigma} _ {i}^{2}}{T _ {i}-2}\right) \mathbb{1}\left\lbrace T _ {i}\gt2\right\rbrace+\left(\frac{T _ {i} \widehat{\varepsilon} _ {i t}^{2}}{T _ {i}-1}\right) \mathbb{1}\left\lbrace T _ {i}=2\right\rbrace\right]
    \end{aligned}
$$

where

$$
    \widehat{\sigma} _ {i}^{2}=\frac{1}{T _ {i}-1} \sum _ {t \in S _ {i}} \widehat{\varepsilon} _ {i t}^{2} .
$$

**Note (addendum).** Mathematical completion: Well-posedness of (17.60) requires $\dot{𝑿}^{\prime}\dot{𝑿} \gt 𝟎$ and requires understanding how singleton units ($T _ {i} = 1$) behave: for any unit with $T _ {i} = 1$, $\widehat{\sigma} _ {i}^{2} = (T _ {i} - 1)^{-1}\sum _ {t \in S _ {i}}\widehat{\varepsilon} _ {it}^{2}$ has a ${0}/0$ denominator, *but* both indicator weights $\mathbb{1}\lbrace T _ {i} \gt 2\rbrace$ and $\mathbb{1}\lbrace T _ {i} = 2\rbrace$ in $\widetilde{\boldsymbol{\Omega}} _ {\mathrm{fe}}$ equal ${0}$ (and $\dot{X} _ {it} = 𝟎$ as well), so in code/Lean 4 formalization one defines $\widehat{\sigma} _ {i}^{2} := (T _ {i} - 1)^{-1}\sum _ {t \in S _ {i}}\widehat{\varepsilon} _ {it}^{2}$ for $T _ {i} \ge 2$ and ${0}$ for $T _ {i} \le 1$. Observe that when $T _ {i} \equiv T \gt 2$ is balanced and $k = 0$, $\sum _ {t=1}^{T}\dot{X} _ {it}\dot{X} _ {it}^{\prime}\frac{T\widehat{\varepsilon} _ {it}^{2} - \widehat{\sigma} _ {i}^{2}}{T - 2} = \frac{T}{T - 2}\sum _ {t=1}^{T}\dot{X} _ {it}\dot{X} _ {it}^{\prime}\widehat{\varepsilon} _ {it}^{2} - \frac{1}{T - 2}\dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i}\widehat{\sigma} _ {i}^{2}$, which reduces (17.60) to $\frac{T - 1}{T - 2}\widehat{𝑽} _ {\mathrm{fe}} - \frac{1}{T - 2}\widehat{𝑩} _ {\mathrm{fe}}$, confirming the $-\frac{1}{T - 2}$ correction noted in `Definition (17.22 Stock-Watson bias-corrected heteroskedasticity-robust variance estimator)`.

**Note.** Section 17.23 Heteroskedasticity-Robust Estimation - Unbalanced Case. Source passage: Ch_17/Ch_17.md, lines 1247-1260; manuscript p. 627.

---

[Previous part](part_05.md) · [Next part](part_07.md)
