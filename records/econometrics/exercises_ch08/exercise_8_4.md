[Econometrics: records](../README.md) / [`exercises_ch08`](README.md)

### Exercise 8.4

**Depends on:** Definition (8.2 constrained least squares), Definition (8.8 efficient minimum distance estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 8.4** In the linear projection model $Y=\alpha+X^{\prime} \beta+e$ consider the restriction $\beta=0$.

(a) Find the CLS estimator of $\alpha$ under the restriction $\beta=0$.

(b) Find an expression for the efficient minimum distance estimator of $\alpha$ under the restriction $\beta=0$.

**Note (addendum).** Mathematical completion (problem hypotheses): In the unrestricted linear projection with intercept, both $𝔼[e] = 0$ and $𝔼[X e] = 0$ hold ($X \in ℝ^{k}$). Part (a) requires $n \ge 1$, while part (b) additionally requires $n \gt k + 1$, full column rank $k + 1$ of the sample design matrix with rows $(1, X _ {i}^{\prime})$, and nonsingularity of the estimated $k \times k$ slope covariance block $\widehat{𝑽} _ {\beta\beta} \gt 0$ in a covariance estimator $\widehat{𝑽}$ for $(\widehat{\alpha}, \widehat{\beta}^{\prime})^{\prime}$ (insured w.p.a. 1 under i.i.d. sampling with finite fourth moments and $𝔼[(X - 𝔼[X])(X - 𝔼[X])^{\prime}e^{2}] \gt 0$).

**Note.** Section 8.17 Exercises. Source passage: Ch_08/Ch_08.md, lines 1132-1136; manuscript p. 218.
