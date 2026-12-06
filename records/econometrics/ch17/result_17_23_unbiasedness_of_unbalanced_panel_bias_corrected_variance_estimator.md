[Econometrics: records](../README.md) / [`ch17`](README.md)

### Result (17.23 unbiasedness of unbalanced-panel bias-corrected variance estimator)

**Depends on:** Definition (17.7 strict mean independence in fixed effect model), Definition (17.23 unbalanced-panel bias-corrected heteroskedasticity-robust variance estimator), Exercise 17.12

**Regime.** unbalanced fixed effects panel with T_i >= 2 under strict mean independence (17.18), serial uncorrelation (17.26), and heteroskedasticity (17.55), evaluated at idealized residuals with true beta

**Delivers.** finite-sample conditional unbiasedness of the unbalanced-panel bias-corrected variance estimator (17.60) for V_fe

**Statement.**
To justify this estimator, as in the previous section make the simplifying assumption that the residuals are constructed with the true $\beta$. We calculate that

$$
    \begin{aligned}
    & 𝔼\left[\widehat{\varepsilon} _ {i t}^{2} \mid 𝑿 _ {i}\right]=\left(\frac{T _ {i}-2}{T _ {i}}\right) \sigma _ {i t}^{2}+\frac{\bar{\sigma} _ {i}^{2}}{T _ {i}}  \qquad (17.61)
    \end{aligned}
$$

$$
    \begin{aligned}
    & 𝔼\left[\widehat{\sigma} _ {i}^{2} \mid 𝑿 _ {i}\right]=\bar{\sigma} _ {i}^{2} . \qquad (17.62)
    \end{aligned}
$$

You can show that under these assumptions, $𝔼\left[\widetilde{𝑽} _ {\mathrm{fe}} \mid 𝑿\right]=𝑽 _ {\mathrm{fe}}$ and thus $\widetilde{𝑽} _ {\mathrm{fe}}$ is unbiased for $𝑽 _ {\mathrm{fe}}$. (See Exercise 17.12.)

**Referenced equations:**

$$
    \begin{aligned}
    & \widetilde{𝑽} _ {\mathrm{fe}}=\left(\dot{𝑿}^{\prime} \dot{𝑿}\right)^{-1} \widetilde{\Omega} _ {\mathrm{fe}}\left(\dot{𝑿}^{\prime} \dot{𝑿}\right)^{-1}  \qquad (17.60)\cr
    & \widetilde{\Omega} _ {\mathrm{fe}}=\sum _ {i=1}^{N} \sum _ {t \in S _ {i}} \dot{X} _ {i t} \dot{X} _ {i t}^{\prime}\left[\left(\frac{T _ {i} \widehat{\varepsilon} _ {i t}^{2}-\widehat{\sigma} _ {i}^{2}}{T _ {i}-2}\right) \mathbb{1}\left\lbrace T _ {i}\gt2\right\rbrace+\left(\frac{T _ {i} \widehat{\varepsilon} _ {i t}^{2}}{T _ {i}-1}\right) \mathbb{1}\left\lbrace T _ {i}=2\right\rbrace\right]
    \end{aligned}
$$

**Proof.** Not proved in source. The book says: "(See Exercise 17.12.)"

**Note (addendum).** Mathematical completion (complete proof of (17.61), (17.62), and $𝔼[\widetilde{𝑽} _ {\mathrm{fe}} \mid 𝑿] = 𝑽 _ {\mathrm{fe}}$): Assume an unbalanced panel with deterministic $S _ {i}$ (or condition throughout on $(𝑿, 𝑺)$ under `Assumption 17.3` with conditional serial uncorrelation $𝔼[\varepsilon _ {is}\varepsilon _ {it} \mid 𝑿, 𝑺] = 0$ for $s \ne t$ and $𝔼[\varepsilon _ {it}^{2} \mid 𝑿, 𝑺] = \sigma _ {it}^{2} \lt \infty$), cross-unit conditional uncorrelatedness, $\dot{𝑿}^{\prime}\dot{𝑿} \gt 𝟎$, and idealized residuals $\widehat{\varepsilon} _ {it} = \dot{\varepsilon} _ {it} = \varepsilon _ {it} - T _ {i}^{-1}\sum _ {j \in S _ {i}}\varepsilon _ {ij}$ for $t \in S _ {i}$ ($T _ {i} \ge 2$, with $\bar{\sigma} _ {i}^{2} := T _ {i}^{-1}\sum _ {j \in S _ {i}}\sigma _ {ij}^{2}$; singleton $T _ {i} = 1$ units contribute $𝟎$ to both $\widetilde{𝑽} _ {\mathrm{fe}}$ and $𝑽 _ {\mathrm{fe}}$). (1) *Proof of (17.61) and (17.62)*: For each $i$ with $T _ {i} \ge 2$ and $t \in S _ {i}$, $𝔼[\dot{\varepsilon} _ {it}^{2} \mid 𝑿] = 𝔼[\varepsilon _ {it}^{2} \mid 𝑿] - 2T _ {i}^{-1}\sum _ {j \in S _ {i}}𝔼[\varepsilon _ {it}\varepsilon _ {ij} \mid 𝑿] + T _ {i}^{-2}\sum _ {j \in S _ {i}}\sum _ {\ell \in S _ {i}}𝔼[\varepsilon _ {ij}\varepsilon _ {i\ell} \mid 𝑿] = \sigma _ {it}^{2} - \frac{2}{T _ {i}}\sigma _ {it}^{2} + \frac{1}{T _ {i}^{2}}\sum _ {j \in S _ {i}}\sigma _ {ij}^{2} = \frac{T _ {i} - 2}{T _ {i}}\sigma _ {it}^{2} + \frac{\bar{\sigma} _ {i}^{2}}{T _ {i}}$, establishing (17.61). Summing (17.61) over $t \in S _ {i}$ gives $\sum _ {t \in S _ {i}}𝔼[\dot{\varepsilon} _ {it}^{2} \mid 𝑿] = \frac{T _ {i} - 2}{T _ {i}}(T _ {i}\bar{\sigma} _ {i}^{2}) + \frac{T _ {i}\bar{\sigma} _ {i}^{2}}{T _ {i}} = (T _ {i} - 1)\bar{\sigma} _ {i}^{2}$, so dividing by $T _ {i} - 1 \ge 1$ yields (17.62) $𝔼[\widehat{\sigma} _ {i}^{2} \mid 𝑿] = \bar{\sigma} _ {i}^{2}$. (2) *Proof of* $𝔼[\widetilde{𝑽} _ {\mathrm{fe}} \mid 𝑿] = 𝑽 _ {\mathrm{fe}}$: Split units into $T _ {i} \gt 2$ and $T _ {i} = 2$. If $T _ {i} \gt 2$, (17.61) and (17.62) give $𝔼\bigl[\frac{T _ {i}\dot{\varepsilon} _ {it}^{2} - \widehat{\sigma} _ {i}^{2}}{T _ {i} - 2} \mkern5mu \big\vert\mkern5mu 𝑿\bigr] = \frac{(T _ {i} - 2)\sigma _ {it}^{2} + \bar{\sigma} _ {i}^{2} - \bar{\sigma} _ {i}^{2}}{T _ {i} - 2} = \sigma _ {it}^{2}$ pointwise for every $t \in S _ {i}$, so $𝔼[\sum _ {t \in S _ {i}}\dot{X} _ {it}\dot{X} _ {it}^{\prime}\frac{T _ {i}\dot{\varepsilon} _ {it}^{2} - \widehat{\sigma} _ {i}^{2}}{T _ {i} - 2} \mid 𝑿] = \sum _ {t \in S _ {i}}\dot{X} _ {it}\dot{X} _ {it}^{\prime}\sigma _ {it}^{2}$. If $T _ {i} = 2$ with $S _ {i} = \lbrace t _ {1}, t _ {2}\rbrace$, (17.61) gives $𝔼\bigl[\frac{T _ {i}\dot{\varepsilon} _ {it}^{2}}{T _ {i} - 1} \mkern5mu \big\vert\mkern5mu 𝑿\bigr] = 2(\frac{0}{2}\sigma _ {it}^{2} + \frac{\bar{\sigma} _ {i}^{2}}{2}) = \bar{\sigma} _ {i}^{2} = \frac{1}{2}(\sigma _ {it _ {1}}^{2} + \sigma _ {it _ {2}}^{2})$; because $\dot{X} _ {it _ {1}} = -\frac{1}{2}(X _ {it _ {2}} - X _ {it _ {1}}) = -\dot{X} _ {it _ {2}}$, we have $\dot{X} _ {it _ {1}}\dot{X} _ {it _ {1}}^{\prime} = \dot{X} _ {it _ {2}}\dot{X} _ {it _ {2}}^{\prime}$, hence $\sum _ {t \in S _ {i}}\dot{X} _ {it}\dot{X} _ {it}^{\prime}\bar{\sigma} _ {i}^{2} = 2\dot{X} _ {it _ {2}}\dot{X} _ {it _ {2}}^{\prime}\cdot\frac{1}{2}(\sigma _ {it _ {1}}^{2} + \sigma _ {it _ {2}}^{2}) = \sum _ {t \in S _ {i}}\dot{X} _ {it}\dot{X} _ {it}^{\prime}\sigma _ {it}^{2}$! Summing over $i = 1, \dots, N$ gives $𝔼[\widetilde{\boldsymbol{\Omega}} _ {\mathrm{fe}} \mid 𝑿] = \sum _ {i=1}^{N}\sum _ {t \in S _ {i}}\dot{X} _ {it}\dot{X} _ {it}^{\prime}\sigma _ {it}^{2}$, and pre-/post-multiplying by the $\sigma(𝑿)$-measurable matrix $(\dot{𝑿}^{\prime}\dot{𝑿})^{-1}$ establishes $𝔼[\widetilde{𝑽} _ {\mathrm{fe}} \mid 𝑿] = 𝑽 _ {\mathrm{fe}}$.

**Note.** The book defers the proof to Exercise 17.12, which is marked UNVERIFIED (an exercise posed without a solution). Section 17.23 Heteroskedasticity-Robust Estimation - Unbalanced Case. Source passage: Ch_17/Ch_17.md, lines 1262-1276; manuscript p. 627-628.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch17/RobustVariance.lean#L352-L406)
