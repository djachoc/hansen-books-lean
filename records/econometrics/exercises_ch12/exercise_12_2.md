[Econometrics: records](../README.md) / [`exercises_ch12`](README.md)

### Exercise 12.2

**Depends on:** Definition (12.9 instrumental variables and indirect least squares estimators)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 12.2** Take the linear model $Y=X^{\prime} \beta+e$ with $𝔼[e \mid X]=0$. Suppose $\sigma^{2}(x)=𝔼\left[e^{2} \mid X=x\right]$ is known. Show that the GLS estimator of $\beta$ can be written as an IV estimator using some instrument $Z$. (Find an expression for $Z$.)

**Note (addendum).** Mathematical completion (problem hypotheses): For both the known-variance GLS estimator and the corresponding IV estimator to be well-defined in finite samples (and consistent in population), assume Borel-measurable observations $(Y _ {i}, X _ {i}) _ {i=1}^{n}$ with strictly positive conditional error variance $\sigma^{2}(X _ {i}) \gt 0$ $ℙ$-a.s. (and for all $i = 1, \dots, n$), finite weighted second moments $𝔼[\Vert X\Vert^{2}/\sigma^{2}(X)] \lt \infty$ with $𝔼[XX^{\prime}/\sigma^{2}(X)] \gt 0$, and nonsingular sample GLS denominator matrix $\sum _ {i=1}^{n}\sigma^{-2}(X _ {i})X _ {i}X _ {i}^{\prime} \gt 0$ ($n \ge k$).

**Note.** Section 12.43 Exercises. Source passage: Ch_12/Ch_12.md, lines 3468-3468; manuscript p. 407.
