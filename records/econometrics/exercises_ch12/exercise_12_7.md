[Econometrics: records](../README.md) / [`exercises_ch12`](README.md)

### Exercise 12.7

**Depends on:** Definition 12.1, Definition (12.12 two-stage least squares estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 12.7** Take the linear model $Y=X^{\prime} \beta+e$ with $𝔼[e \mid X]=0$ where $X$ and $\beta$ are ${1 \times 1}$.

(a) Show that $𝔼[X e]=0$ and $𝔼\left[X^{2} e\right]=0$. Is $Z=\left(X \quad X^{2}\right)^{\prime}$ a valid instrument for estimation of $\beta$ ?
(b) Define the 2SLS estimator of $\beta$ using $Z$ as an instrument for $X$. How does this differ from OLS?

**Note (addendum).** Mathematical completion (problem hypotheses): For the expectations in part (a) and the 2SLS estimator in part (b) to be well-defined, assume i.i.d. scalar observations $(Y _ {i}, X _ {i}) _ {i=1}^{n}$ with finite moments $𝔼[e^{2}] \lt \infty$ and $𝔼[X^{4}] \lt \infty$ (so $𝔼\vert Xe\vert \lt \infty$, $𝔼\vert X^{2}e\vert \le (𝔼[X^{4}])^{1/2}(𝔼[e^{2}])^{1/2} \lt \infty$, and $𝔼\Vert Z\Vert^{2} = 𝔼[X^{2} + X^{4}] \lt \infty$), support of $X$ not concentrated on a two-point set $\lbrace0, c\rbrace$ for any single $c \in ℝ$ (required for $𝔼[ZZ^{\prime}] \gt 0$ with $Z = (X, X^{2})^{\prime}$ in `Definition 12.1`!), and at least two distinct non-zero sample values of $X _ {i}$ ($n \ge 2$) so $𝒁^{\prime}𝒁 \gt 0$ and $𝑿^{\prime}𝑷 _ {𝒁}𝑿 \gt 0$.

**Note.** Section 12.43 Exercises. Source passage: Ch_12/Ch_12.md, lines 3478-3481; manuscript p. 407.
