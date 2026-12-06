[Econometrics: records](../README.md) / [`exercises_ch17`](README.md)

### Exercise 17.5

**Depends on:** Definition (17.4 pooled regression model and estimator), Result (17.9 conditional unbiasedness and variance of fixed effects estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 17.5** Show (17.28).

**Referenced equations:**

$$
    𝑽 _ {\mathrm{fe}}^{0}=\sigma _ {\varepsilon}^{2}\left(\sum _ {i=1}^{N} \mkern0mu \dot{𝑿} _ {i}^{\prime} \dot{𝑿} _ {i}\right)^{-1} \geq \sigma _ {\varepsilon}^{2}\left(\sum _ {i=1}^{N} \mkern0mu 𝑿 _ {i}^{\prime} 𝑿 _ {i}\right)^{-1}=𝑽 _ {\text {pool }} . \qquad (17.28)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume (17.16) with $u _ {i} \equiv 0$ (so $𝑽 _ {\mathrm{pool}}$ in (17.28) equals $\mathop{\mathrm{var}}\nolimits[\widehat{\beta} _ {\mathrm{pool}} \mid 𝑿]$), $\sigma _ {\varepsilon}^{2} \ge 0$, $T _ {i} \ge 1$, full within rank $\sum _ {i=1}^{N}\dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i} \gt 𝟎$, and (17.18), (17.25), (17.26) holding conditional on $𝑿$ with $𝔼[\boldsymbol{\varepsilon} _ {i}\boldsymbol{\varepsilon} _ {j}^{\prime} \mid 𝑿] = 𝟎$ ($i \ne j$), reading $\ge$ in the Loewner positive semidefinite order.

**Note.** Asks for a proof of Result (17.9 variance comparison of fixed effects and pooled estimators Eq. 17.28). Section 17.45 Exercises. Source passage: Ch_17/Ch_17.md, lines 2417-2417; manuscript p. 651.
