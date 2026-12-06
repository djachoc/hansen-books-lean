[Econometrics: records](../README.md) / [`exercises_ch13`](README.md)

### Exercise 13.6

**Depends on:** Definition (13.15 linearly constrained GMM estimator), Theorem 13.1

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.6** Derive the constrained GMM estimator (13.16).

**Referenced equations:**

$$
    \widehat{\beta} _ {\mathrm{cgmm}}=\widehat{\beta} _ {\mathrm{gmm}}-\left(𝑿^{\prime} 𝒁 𝑾 𝒁^{\prime} 𝑿\right)^{-1} 𝑹\left(𝑹^{\prime}\left(𝑿^{\prime} 𝒁 𝑾 𝒁^{\prime} 𝑿\right)^{-1} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta} _ {\mathrm{gmm}}-𝒄\right) . \qquad (13.16)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume the linear IV model (`Definition (13.5 overidentified linear IV moment model)`) with symmetric weight matrix $𝑾 \in ℝ^{\ell \times \ell}$ such that $𝑿^{\prime}𝒁𝑾𝒁^{\prime}𝑿 \gt 0$ (e.g., $𝑾 \gt 0$ and $\mathop{\mathrm{rank}}\nolimits(𝒁^{\prime}𝑿) = k$) and constraint matrix $𝑹 \in ℝ^{k \times q}$ ($1 \le q \le k$) satisfying $\mathop{\mathrm{rank}}\nolimits(𝑹) = q$.

**Note.** Asks for a derivation of (13.16) in Result (13.15 closed-form linearly constrained GMM estimator). Section 13.29 Exercises. Source passage: Ch_13/Ch_13.md, lines 1049-1049; manuscript p. 437.
