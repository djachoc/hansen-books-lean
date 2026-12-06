[Econometrics: records](../README.md) / [`exercises_ch29`](README.md)

### Exercise 29.3

**Depends on:** Definition (29.5 ridge regression estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 29.3** Derive the conditional bias (29.8) and variance (29.9) of the ridge regression estimator.

**Referenced equations:**

$$
    \mathop{\mathrm{bias}}\nolimits\left[\widehat{\beta} _ {\text {ridge }} \mid 𝑿\right]=-\lambda\left(𝑿^{\prime} 𝑿+\lambda 𝑰 _ {p}\right)^{-1} \beta . \qquad (29.8)
$$

$$
    \mathop{\mathrm{var}}\nolimits\left[\widehat{\beta} _ {\text {ridge }} \mid 𝑿\right]=\left(𝑿^{\prime} 𝑿+\lambda 𝑰 _ {p}\right)^{-1}\left(𝑿^{\prime} 𝑫 𝑿\right)\left(𝑿^{\prime} 𝑿+\lambda 𝑰 _ {p}\right)^{-1} \qquad (29.9)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $(Y _ {i}, X _ {i}) _ {i=1}^{n}$ are mutually independent across $i = 1, \dots, n$ with $Y _ {i} = X _ {i}^{\prime}\beta + e _ {i}$, $𝔼[e _ {i} \mid X _ {i}] = 0$ a.s., $\sigma^{2}(X _ {i}) = 𝔼[e _ {i}^{2} \mid X _ {i}] \lt \infty$ a.s. for each $i = 1, \dots, n$, and ${\lambda \gt 0}$ is nonrandom (or $\sigma(𝑿)$-measurable).

**Note.** Asks for a proof of Result (29.6 conditional bias and variance of ridge). Section 29.24 Exercises. Source passage: Ch_29/Ch_29.md, lines 1257-1257; manuscript p. 956.
