[Econometrics: records](../README.md) / [`exercises_ch04`](README.md)

### Exercise 4.14

**Depends on:** Theorem 4.1, Theorem 4.2

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.14** Take a regression model $Y=X \beta+e$ with $𝔼[e \mid X]=0$ and i.i.d. observations ( $Y _ {i}, X _ {i}$ ) and scalar $X$. The parameter of interest is $\theta=\beta^{2}$. Consider the OLS estimators $\widehat{\beta}$ and $\widehat{\theta}=\widehat{\beta}^{2}$.

(a) Find $𝔼[\widehat{\theta} \mid 𝑿]$ using our knowledge of $𝔼[\widehat{\beta} \mid 𝑿]$ and $V _ {\widehat{\beta}}=\mathop{\mathrm{var}}\nolimits[\widehat{\beta} \mid 𝑿]$. Is $\widehat{\theta}$ biased for $\theta$ ?

(b) Suggest an (approximate) biased-corrected estimator $\widehat{\theta}^{\ast}$ using an estimator $\widehat{V} _ {\widehat{\beta}}$ for $V _ {\widehat{\beta}}$.

(c) For $\widehat{\theta}^{\ast}$ to be potentially unbiased, which estimator of $V _ {\widehat{\beta}}$ is most appropriate?

Under which conditions is $\widehat{\theta}^{\ast}$ unbiased?

**Note (addendum).** Mathematical completion (problem hypotheses): Requires $n \gt 1$, $\sum _ {i=1}^{n}X _ {i}^{2} \gt 0$ on the conditioning event (plus $\max _ {1 \le i \le n} h _ {ii} \lt 1$ when considering leverage-rescaled variance estimators in part (c)), and $𝔼[e _ {i}^{2} \mid X _ {i}] \lt \infty$ a.s.

**Note.** Section 4.25 Exercises. Source passage: Ch_04/Ch_04.md, lines 1802-1810; manuscript p. 135.
