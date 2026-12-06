[Econometrics: records](../README.md) / [`exercises_ch17`](README.md)

### Exercise 17.12

**Depends on:** Definition (17.7 strict mean independence in fixed effect model), Definition (17.23 unbalanced-panel bias-corrected heteroskedasticity-robust variance estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 17.12**

(a) Show (17.61).
(b) Show (17.62).
(c) For $\widetilde{𝑽} _ {\mathrm{fe}}$ defined in (17.60) show $𝔼\left[\widetilde{𝑽} _ {\mathrm{fe}} \mid 𝑿\right]=𝑽 _ {\mathrm{fe}}$.

**Referenced equations:**

$$
    \begin{aligned}
    & \widetilde{𝑽} _ {\mathrm{fe}}=\left(\dot{𝑿}^{\prime} \dot{𝑿}\right)^{-1} \widetilde{\Omega} _ {\mathrm{fe}}\left(\dot{𝑿}^{\prime} \dot{𝑿}\right)^{-1}  \qquad (17.60)\cr
    & \widetilde{\Omega} _ {\mathrm{fe}}=\sum _ {i=1}^{N} \sum _ {t \in S _ {i}} \dot{X} _ {i t} \dot{X} _ {i t}^{\prime}\left[\left(\frac{T _ {i} \widehat{\varepsilon} _ {i t}^{2}-\widehat{\sigma} _ {i}^{2}}{T _ {i}-2}\right) \mathbb{1}\left\lbrace T _ {i}\gt2\right\rbrace+\left(\frac{T _ {i} \widehat{\varepsilon} _ {i t}^{2}}{T _ {i}-1}\right) \mathbb{1}\left\lbrace T _ {i}=2\right\rbrace\right]
    \end{aligned}
$$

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

**Note (addendum).** Mathematical completion (problem hypotheses): Maintain the idealized-residual setup of Section 17.23 on an unbalanced panel with deterministic observation sets $S _ {i}$ satisfying $T _ {i} = \vert S _ {i}\vert \ge 2$ for $i = 1, \dots, N$ (or condition on $(𝑿, 𝑺)$ with $T _ {i} \le 1$ units contributing $𝟎$), $\widehat{\varepsilon} _ {it} = \dot{\varepsilon} _ {it} = \varepsilon _ {it} - T _ {i}^{-1}\sum _ {j \in S _ {i}}\varepsilon _ {ij}$ evaluated at the true $\beta$, $\dot{𝑿}^{\prime}\dot{𝑿} \gt 𝟎$, and (17.18), (17.26) ($j \ne t$), (17.55) ($\sigma _ {it}^{2} \lt \infty$, $\bar{\sigma} _ {i}^{2} := T _ {i}^{-1}\sum _ {j \in S _ {i}}\sigma _ {ij}^{2}$) holding conditional on the full-sample regressor matrix $𝑿$ with $𝔼[\boldsymbol{\varepsilon} _ {i}\boldsymbol{\varepsilon} _ {j}^{\prime} \mid 𝑿] = 𝟎$ for $i \ne j$.

**Note.** Asks for a proof of Result (17.23 unbiasedness of unbalanced-panel bias-corrected variance estimator). Section 17.45 Exercises. Source passage: Ch_17/Ch_17.md, lines 2434-2438; manuscript p. 652.
