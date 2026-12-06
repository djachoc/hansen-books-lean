[Econometrics: records](../README.md) / [`exercises_ch13`](README.md)

### Exercise 13.8

**Depends on:** Result (13.15 closed-form linearly constrained GMM estimator), Theorem 13.3, Definition (13.7 linear GMM population matrices), Assumption 12.2, Assumption 8.3

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.8** Prove Theorem 13.9.

**Referenced equations:**

$$
    \widehat{\beta} _ {\mathrm{cgmm}}=\widehat{\beta} _ {\mathrm{gmm}}-\left(𝑿^{\prime} 𝒁 𝑾 𝒁^{\prime} 𝑿\right)^{-1} 𝑹\left(𝑹^{\prime}\left(𝑿^{\prime} 𝒁 𝑾 𝒁^{\prime} 𝑿\right)^{-1} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta} _ {\mathrm{gmm}}-𝒄\right) . \qquad (13.16)
$$

$$
    \sqrt{n}\left(\widehat{\beta} _ {\mathrm{cgmm}}-\beta\right)=\left(𝑰 _ {k}-\left(𝑿^{\prime} 𝒁 𝑾 𝒁^{\prime} 𝑿\right)^{-1} 𝑹\left(𝑹^{\prime}\left(𝑿^{\prime} 𝒁 𝑾 𝒁^{\prime} 𝑿\right)^{-1} 𝑹\right)^{-1} 𝑹^{\prime}\right) \sqrt{n}\left(\widehat{\beta} _ {\mathrm{gmm}}-\beta\right) . \qquad (13.17)
$$

$$
    \begin{aligned}
    𝑽 _ {\mathrm{cgmm}} & =𝑽 _ {\beta}-\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1} 𝑹\left(𝑹^{\prime}\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1} 𝑹\right)^{-1} 𝑹^{\prime} 𝑽 _ {\beta}  \qquad (13.18)\cr
    & -𝑽 _ {\beta} 𝑹\left(𝑹^{\prime}\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1} 𝑹\right)^{-1} 𝑹^{\prime}\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1} \cr
    & +\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1} 𝑹\left(𝑹^{\prime}\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1} 𝑹\right)^{-1} 𝑹^{\prime} 𝑽 _ {\beta} 𝑹\left(𝑹^{\prime}\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1} 𝑹\right)^{-1} 𝑹^{\prime}\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1} .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume symmetric $𝑾 \gt 0$ (or random symmetric $\widehat{𝑾}$ with $c _ {n}\widehat{𝑾} \xrightarrow{p} 𝑾 \gt 0$) alongside `Assumption 12.2`, and specialize `Assumption 8.3` to the linear constraint $r(\beta) = 𝑹^{\prime}\beta - 𝒄$ so that $𝑹^{\prime}\beta = 𝒄$ holds at the true $\beta$ with $\mathop{\mathrm{rank}}\nolimits(𝑹) = q$ ($1 \le q \le k$).

**Note.** Asks for a proof of Theorem 13.9. Section 13.29 Exercises. Source passage: Ch_13/Ch_13.md, lines 1053-1053; manuscript p. 437.
