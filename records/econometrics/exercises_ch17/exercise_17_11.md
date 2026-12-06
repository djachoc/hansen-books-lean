[Econometrics: records](../README.md) / [`exercises_ch17`](README.md)

### Exercise 17.11

**Depends on:** Result (17.22 fixed-T bias of White heteroskedasticity-robust variance estimator), Definition (17.22 Stock-Watson bias-corrected heteroskedasticity-robust variance estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 17.11**

(a) For $\widehat{\sigma} _ {i}^{2}$ defined in (17.59) show $𝔼\left[\widehat{\sigma} _ {i}^{2} \mid 𝑿 _ {i}\right]=\bar{\sigma} _ {i}^{2}$.
(b) For $\widetilde{𝑽} _ {\mathrm{fe}}$ defined in (17.58) show $𝔼\left[\widetilde{𝑽} _ {\mathrm{fe}} \mid 𝑿\right]=𝑽 _ {\mathrm{fe}}$.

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

**Note (addendum).** Mathematical completion (problem hypotheses): Maintain the idealized-residual setup of Section 17.22 ($\widehat{\varepsilon} _ {it} = \dot{\varepsilon} _ {it}$ evaluated at the true $\beta$, $k = 0$ in $\widehat{𝑽} _ {\mathrm{fe}}$, balanced $T \gt 2$, $\dot{𝑿}^{\prime}\dot{𝑿} \gt 𝟎$, and (17.18), (17.26) for $j \ne t$, (17.55) holding conditional on the full-sample matrix $𝑿$ with $𝔼[\boldsymbol{\varepsilon} _ {i}\boldsymbol{\varepsilon} _ {j}^{\prime} \mid 𝑿] = 𝟎$ for $i \ne j$). **Printed-formula correction for part (b)**: In (17.58), read $-\frac{1}{T - 2}\widehat{𝑩} _ {\mathrm{fe}}$ in place of printed $-\frac{1}{T - 1}\widehat{𝑩} _ {\mathrm{fe}}$ (matching Stock and Watson (2008, Eq. 6) and the balanced case of (17.60)), as required for exact conditional unbiasedness $𝔼[\widetilde{𝑽} _ {\mathrm{fe}} \mid 𝑿] = 𝑽 _ {\mathrm{fe}}$.

**Note.** Asks for a proof of Result (17.22 unbiasedness of Stock-Watson variance estimator). Section 17.45 Exercises. Source passage: Ch_17/Ch_17.md, lines 2429-2432; manuscript p. 652.

**Note (references).** (1) Stock, James H. and Mark W. Watson (2008): “Heteroskedasticity-robust standard errors for fixed effects panel data regression,” *Econometrica*, 76, 155-174. · [DOI 10.1111/j.0012-9682.2008.00821.x](https://doi.org/10.1111/j.0012-9682.2008.00821.x)
