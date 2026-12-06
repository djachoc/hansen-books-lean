[Econometrics: records](../README.md) / [`exercises_ch03`](README.md)

### Exercise 3.1

**Depends on:** Definition (3.3 sample mean), Definition (3.3 moment estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 3.1** Let $Y$ be a random variable with $\mu=𝔼[Y]$ and $\sigma^{2}=\mathop{\mathrm{var}}\nolimits[Y]$. Define

$$
    g\left(y, \mu, \sigma^{2}\right)=\binom{y-\mu}{(y-\mu)^{2}-\sigma^{2}} .
$$

Let $\left(\widehat{\mu}, \widehat{\sigma}^{2}\right)$ be the values such that $\bar{g} _ {n}\left(\widehat{\mu}, \widehat{\sigma}^{2}\right)=0$ where $\bar{g} _ {n}(m, s)=n^{-1} \sum _ {i=1}^{n} g\left(y _ {i}, m, s\right)$. Show that $\widehat{\mu}$ and $\widehat{\sigma}^{2}$ are the sample mean and variance.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume sample size $n \ge 1$, real observations $y _ {1}, \dots, y _ {n} \in ℝ$ (with $𝔼[Y^{2}] \lt \infty$ so the population parameters $\mu = 𝔼[Y]$ and $\sigma^{2} = \mathop{\mathrm{var}}\nolimits[Y]$ in the preamble are finite), and read "sample variance" as the unadjusted plug-in moment estimator $n^{-1}\sum _ {i=1}^{n}(y _ {i} - \bar{y})^{2}$ of Section 3.3 rather than the $(n - 1)^{-1}$ estimator.

**Note.** Section 3.26 Exercises. Source passage: Ch_03/Ch_03.md, lines 1417-1423; manuscript p. 93.
