[Econometrics: records](../README.md) / [`exercises_ch10`](README.md)

### Exercise 10.4

**Depends on:** Definition (10.7 bootstrap estimator of variance)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 10.4** Show that if the bootstrap estimator of variance of $\widehat{\beta}$ is $\widehat{𝑽} _ {\widehat{\beta}}^{\text {boot }}$, then the bootstrap estimator of variance of $\widehat{\theta}=𝒂+𝑪 \widehat{\beta}$ is $\widehat{𝑽} _ {\widehat{\theta}}^{\text {boot }}=𝑪 \widehat{𝑽} _ {\widehat{\beta}}^{\text {boot }} 𝑪^{\prime}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $𝒂 \in ℝ^q$ and $𝑪 \in ℝ^{q \times k}$ are non-random constants, $B \ge 2$, and both $\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{boot}}$ and $\widehat{𝑽} _ {\widehat{\theta}}^{\mathrm{boot}}$ are computed on the identical sequence of $B$ bootstrap pseudo-samples $\lbrace\widehat{\beta} _ b^\ast\rbrace _ {b=1}^B$ (all finite; or $𝔼^\ast[\Vert\widehat{\beta}^\ast\Vert^2] \lt \infty$ for the ideal conditional variance).

**Note.** Section 10.32 Exercises. Source passage: Ch_10/Ch_10.md, lines 1772-1772; manuscript p. 301.
