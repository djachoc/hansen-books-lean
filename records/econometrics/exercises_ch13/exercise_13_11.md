[Econometrics: records](../README.md) / [`exercises_ch13`](README.md)

### Exercise 13.11

**Depends on:** Definition (13.8 efficient GMM estimator), Definition (13.10 two-step GMM and weight matrix estimators), Theorem 13.2, Exercise 12.7

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.11** As a continuation of Exercise 12.7 derive the efficient GMM estimator using the instrument $Z=\left(X \quad X^{2}\right)^{\prime}$. Does this differ from 2SLS and/or OLS?

**Note (addendum).** Mathematical completion (problem hypotheses): Inheriting the scalar-regressor setup of `Exercise 12.7` ($Y = X\beta + e$, $k = 1$, $\ell = 2$), well-posedness of efficient GMM with $Z = (X, X^{2})^{\prime}$ requires i.i.d. $(Y _ {i}, X _ {i}) _ {i=1}^{n}$, $𝔼[e \mid X] = 0$ (or $𝔼[X e] = 𝔼[X^{2}e] = 0$), finite moments $𝔼[Y^{4}] \lt \infty$ and $𝔼[X^{8}] \lt \infty$ (since $𝔼\Vert Z\Vert^{4} \lt \infty$ requires $𝔼[X^{8}] \lt \infty$), and that the support of $X$ is not contained in $\lbrace0, c\rbrace$ for any single scalar $c \in ℝ$ (so $X$ and $X^{2}$ are linearly independent in $L^{2}$ and $\Omega = 𝔼[ZZ^{\prime}e^{2}] \gt 0$ when $𝔼[e^{2} \mid X] \gt 0$ a.s.).

**Note.** Section 13.29 Exercises. Source passage: Ch_13/Ch_13.md, lines 1059-1059; manuscript p. 438.
