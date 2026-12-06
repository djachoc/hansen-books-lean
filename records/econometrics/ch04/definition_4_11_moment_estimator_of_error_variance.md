[Econometrics: records](../README.md) / [`ch04`](README.md)

### Definition (4.11 moment estimator of error variance)

**Depends on:** none

**Statement.**
The error variance $\sigma^{2}=𝔼\left[e^{2}\right]$ can be a parameter of interest even in a heteroskedastic regression or a projection model. $\sigma^{2}$ measures the variation in the "unexplained" part of the regression. Its method of moments estimator (MME) is the sample average of the squared residuals:

$$
    \widehat{\sigma}^{2}=\frac{1}{n} \sum _ {i=1}^{n} \widehat{e} _ {i}^{2} .
$$

**Note (addendum).** Mathematical completion: Requires $n \ge 1$; because $\widehat{𝒀} = 𝑷 _ {\mathop{\mathrm{col}}\nolimits(𝑿)}𝒀$ is the unique Euclidean orthogonal projection of $𝒀$ onto $\mathop{\mathrm{col}}\nolimits(𝑿)$ even when $\mathop{\mathrm{rank}}\nolimits(𝑿) \lt k$, the residual vector $\widehat{𝒆} = 𝒀 - \widehat{𝒀}$ and $\widehat{\sigma}^{2} = n^{-1}\Vert\widehat{𝒆}\Vert^{2} \ge 0$ are always uniquely defined, while finiteness of $\sigma^{2} = 𝔼[e^{2}]$ holds under `Assumption 4.2` (or `Definition (3.2 population linear projection)` with $𝔼[Y^{2}] \lt \infty$).

**Note.** Section 4.11 Estimation of Error Variance. Source passage: Ch_04/Ch_04.md, lines 658-662; manuscript p. 110.
