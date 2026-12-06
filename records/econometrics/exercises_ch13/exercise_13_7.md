[Econometrics: records](../README.md) / [`exercises_ch13`](README.md)

### Exercise 13.7

**Depends on:** Result (13.15 closed-form linearly constrained GMM estimator), Definition (13.8 efficient GMM estimator), Definition (13.12 GMM covariance matrix estimators and standard errors)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.7** Show that the constrained GMM estimator (13.16) with the efficient weight matrix is (13.19).

**Referenced equations:**

$$
    \widehat{\beta} _ {\mathrm{cgmm}}=\widehat{\beta} _ {\mathrm{gmm}}-\left(𝑿^{\prime} 𝒁 𝑾 𝒁^{\prime} 𝑿\right)^{-1} 𝑹\left(𝑹^{\prime}\left(𝑿^{\prime} 𝒁 𝑾 𝒁^{\prime} 𝑿\right)^{-1} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta} _ {\mathrm{gmm}}-𝒄\right) . \qquad (13.16)
$$

$$
    \widehat{\beta} _ {\mathrm{cgmm}}=\widehat{\beta} _ {\mathrm{gmm}}-\widehat{𝑽} _ {\beta} 𝑹\left(𝑹^{\prime} \widehat{𝑽} _ {\boldsymbol{\beta}} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta} _ {\mathrm{gmm}}-𝒄\right) \qquad (13.19)
$$

$$
    \widehat{𝑽} _ {\beta}=\left(\widehat{𝑸}^{\prime} \widehat{\Omega}^{-1} \widehat{𝑸}\right)^{-1}=\left(\left(\frac{1}{n} 𝑿^{\prime} 𝒁\right) \widehat{\Omega}^{-1}\left(\frac{1}{n} 𝒁^{\prime} 𝑿\right)\right)^{-1} . \qquad (13.11)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\widehat{\Omega} \gt 0$, $\mathop{\mathrm{rank}}\nolimits(𝒁^{\prime}𝑿) = k$, and $\mathop{\mathrm{rank}}\nolimits(𝑹) = q$ ($1 \le q \le k$), with $\widehat{𝑽} _ {\beta} = (\widehat{𝑸}^{\prime}\widehat{\Omega}^{-1}\widehat{𝑸})^{-1}$ defined by the efficient GMM covariance formula (13.11) where $\widehat{𝑸} = n^{-1}𝒁^{\prime}𝑿$.

**Note.** Asks for a derivation of (13.19) in Result (13.15 efficient linearly constrained GMM estimator). Section 13.29 Exercises. Source passage: Ch_13/Ch_13.md, lines 1051-1051; manuscript p. 437.
