[Econometrics: records](../README.md) / [`exercises_ch12`](README.md)

### Exercise 12.9

**Depends on:** Definition (12.9 instrumental variables and indirect least squares estimators)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 12.9** Consider the model $Y=X^{\prime} \beta+e$ with $𝔼[e \mid Z]=0$ with $Y$ scalar and $X$ and $Z$ each a $k$ vector. You have a random sample $\left(Y _ {i}, X _ {i}, Z _ {i}: i=1, \ldots, n\right)$.

(a) Assume that $X$ is exogenous in the sense that $𝔼[e \mid Z, X]=0$. Is the IV estimator $\widehat{\beta} _ {\mathrm{iv}}$ unbiased?
(b) Continuing to assume that $X$ is exogenous, find the conditional covariance matrix $\mathop{\mathrm{var}}\nolimits\left[\widehat{\beta} _ {\mathrm{iv}} \mid 𝑿, 𝒁\right]$.

**Note (addendum).** Mathematical completion (problem hypotheses): Because finite-sample unconditional moments of $\widehat{\beta} _ {\mathrm{iv}}$ may fail to exist (`Theorem 12.7`) and $𝒁^{\prime}𝑿$ must be invertible, interpret part (a) on the conditioning event $\lbrace\det(𝒁^{\prime}𝑿) \neq 0\rbrace$ conditional on $(𝑿, 𝒁)$ (assuming $𝔼[\Vert 𝒆\Vert \mid 𝑿, 𝒁] \lt \infty$ and joint conditional mean independence $𝔼[𝒆 \mid 𝑿, 𝒁] = 0$, which follows from $𝔼[e _ {i} \mid Z _ {i}, X _ {i}] = 0$ under i.i.d. sampling), and in part (b) assume finite conditional second moments $𝔼[e _ {i}^{2} \mid Z _ {i}, X _ {i}] = \sigma^{2}(Z _ {i}, X _ {i}) \lt \infty$ on $\lbrace\det(𝒁^{\prime}𝑿) \neq 0\rbrace$.

**Note.** Section 12.43 Exercises. Source passage: Ch_12/Ch_12.md, lines 3494-3497; manuscript p. 408.
