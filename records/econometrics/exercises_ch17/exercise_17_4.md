[Econometrics: records](../README.md) / [`exercises_ch17`](README.md)

### Exercise 17.4

**Depends on:** Definition (17.7 strict mean independence in fixed effect model), Definition (17.9 fixed effects estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 17.4** Show (17.24).

**Referenced equations:**

$$
    𝑽 _ {\mathrm{fe}}=\mathop{\mathrm{var}}\nolimits\left[\widehat{\beta} _ {\mathrm{fe}} \mid 𝑿\right]=\left(\sum _ {i=1}^{N} \mkern0mu \dot{𝑿} _ {i}^{\prime} \dot{𝑿} _ {i}\right)^{-1}\left(\sum _ {i=1}^{N} \mkern0mu \dot{𝑿} _ {i}^{\prime} \Sigma _ {i} \dot{𝑿} _ {i}\right)\left(\sum _ {i=1}^{N} \mkern0mu \dot{𝑿} _ {i}^{\prime} \dot{𝑿} _ {i}\right)^{-1} . \qquad (17.24)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume (17.16) with $T _ {i} \ge 1$ ($i = 1, \dots, N$), full within rank $\sum _ {i=1}^{N}\dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i} \gt 𝟎$ on the conditioning event, finite conditional second moments $𝔼[\Vert\boldsymbol{\varepsilon} _ {i}\Vert^{2} \mid 𝑿] \lt \infty$, and (17.18) together with $𝔼[\boldsymbol{\varepsilon} _ {i}\boldsymbol{\varepsilon} _ {i}^{\prime} \mid 𝑿] = \boldsymbol{\Sigma} _ {i}$ and cross-individual conditional uncorrelatedness $𝔼[\boldsymbol{\varepsilon} _ {i}\boldsymbol{\varepsilon} _ {j}^{\prime} \mid 𝑿] = 𝟎$ ($i \ne j$) given the full-sample regressor matrix $𝑿$.

**Note.** Asks for a derivation of the fixed effects conditional variance formula (17.24). Section 17.45 Exercises. Source passage: Ch_17/Ch_17.md, lines 2415-2415; manuscript p. 651.
