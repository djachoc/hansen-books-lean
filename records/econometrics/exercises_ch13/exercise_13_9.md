[Econometrics: records](../README.md) / [`exercises_ch13`](README.md)

### Exercise 13.9

**Depends on:** Result (13.15 efficient linearly constrained GMM estimator), Theorem 13.4, Theorem 13.9, Assumption 12.2, Assumption 8.3

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.9** Prove Theorem 13.10.

**Referenced equations:**

$$
    \widehat{\beta} _ {\mathrm{cgmm}}=\widehat{\beta} _ {\mathrm{gmm}}-\widehat{𝑽} _ {\beta} 𝑹\left(𝑹^{\prime} \widehat{𝑽} _ {\boldsymbol{\beta}} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta} _ {\mathrm{gmm}}-𝒄\right) \qquad (13.19)
$$

$$
    𝑽 _ {\mathrm{cgmm}}=𝑽 _ {\beta}-𝑽 _ {\beta} 𝑹\left(𝑹^{\prime} 𝑽 _ {\beta} 𝑹\right)^{-1} 𝑹^{\prime} 𝑽 _ {\beta} . \qquad (13.20)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume `Assumption 12.2` (including ${\Omega \gt 0}$), a consistent efficient covariance matrix estimator $\widehat{\Omega} \xrightarrow{p} \Omega$ (such as two-step or iterated GMM), and `Assumption 8.3` specialized to $𝑹^{\prime}\beta = 𝒄$ with $\mathop{\mathrm{rank}}\nolimits(𝑹) = q$ ($1 \le q \le k$).

**Note.** Asks for a proof of Theorem 13.10. Section 13.29 Exercises. Source passage: Ch_13/Ch_13.md, lines 1055-1055; manuscript p. 437.
