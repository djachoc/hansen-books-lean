[Econometrics: records](../README.md) / [`exercises_ch12`](README.md)

### Exercise 12.21

**Depends on:** Definition (12.9 instrumental variables and indirect least squares estimators)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 12.21** In the linear model $Y=X \beta+e$ with $X \in ℝ$ suppose $\sigma^{2}(x)=𝔼\left[e^{2} \mid X=x\right]$ is known. Show that the GLS estimator of $\beta$ can be written as an instrumental variables estimator using some instrument $Z$. (Find an expression for $Z$.)

**Note (addendum).** Mathematical completion (problem hypotheses): **Omitted exogeneity hypothesis**: Unlike `Exercise 12.2`, the printed statement of `Exercise 12.21` omits conditional mean independence **$𝔼[e \mid X] = 0$ $ℙ$-a.s.**—which is essential so that an instrument constructed as a measurable function of $X$ satisfies $𝔼[Z e] = 0$! Assume also strictly positive conditional variance $\sigma^{2}(X) \gt 0$ $ℙ$-a.s. (and $\sigma^{2}(X _ {i}) \gt 0$ for all $i = 1, \dots, n$), $0 \lt 𝔼[X^{2}/\sigma^{2}(X)] \lt \infty$, and $\sum _ {i=1}^{n}X _ {i}^{2}/\sigma^{2}(X _ {i}) \gt 0$.

**Note.** Section 12.43 Exercises. Source passage: Ch_12/Ch_12.md, lines 3625-3625; manuscript p. 411.
