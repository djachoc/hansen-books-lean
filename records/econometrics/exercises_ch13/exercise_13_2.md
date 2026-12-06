[Econometrics: records](../README.md) / [`exercises_ch13`](README.md)

### Exercise 13.2

**Depends on:** Definition 13.1, Theorem 13.1, Theorem 13.3

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.2** Take the model $Y=X^{\prime} \beta+e$ with $𝔼[e \mid Z]=0$. Let $\widehat{\beta} _ {\text {gmm }}$ be the GMM estimator using the weight matrix $𝑾 _ {n}=\left(𝒁^{\prime} 𝒁\right)^{-1}$. Under the assumption $𝔼\left[e^{2} \mid Z\right]=\sigma^{2}$ show that

$$
    \sqrt{n}(\widehat{\beta}-\beta) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, \sigma^{2}\left(𝑸^{\prime} 𝑴^{-1} 𝑸\right)^{-1}\right)
$$

where $𝑸=𝔼\left[Z X^{\prime}\right]$ and $𝑴=𝔼\left[Z Z^{\prime}\right]$.

**Note (addendum).** Mathematical completion (problem hypotheses): Reading $\widehat{\beta}$ in the display as $\widehat{\beta} _ {\mathrm{gmm}}$, assume $(Y _ {i}, X _ {i}, Z _ {i}) _ {i=1}^{n}$ ($Y _ {i} \in ℝ$, $X _ {i} \in ℝ^{k}$, $Z _ {i} \in ℝ^{\ell}$ with $\ell \ge k$) are i.i.d. with $𝔼[Y^{2}] \lt \infty$, $𝔼\Vert X\Vert^{2} \lt \infty$, $𝔼\Vert Z\Vert^{2} \lt \infty$ (because $𝔼[e^{2} \mid Z] = \sigma^{2}$ is constant, $𝔼[\Vert Z\Vert^{2}e^{2}] = \sigma^{2}𝔼\Vert Z\Vert^{2} \lt \infty$ holds under finite second moments without requiring fourth moments!), $\sigma^{2} \gt 0$, $𝑴 = 𝔼[ZZ^{\prime}] \gt 0$, and full rank $\mathop{\mathrm{rank}}\nolimits(𝑸) = k$.

**Note.** Section 13.29 Exercises. Source passage: Ch_13/Ch_13.md, lines 1020-1026; manuscript p. 437.
