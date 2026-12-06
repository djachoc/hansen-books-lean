[Econometrics: records](../README.md) / [`exercises_ch10`](README.md)

### Exercise 10.18

**Depends on:** Definition (10.27 pairs bootstrap), Definition (10.8 percentile interval)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 10.18** The observed data is $\left\lbrace Y _ {i}, X _ {i}\right\rbrace \in ℝ \times ℝ^{k}, k\gt1, i=1, \ldots, n$. Take the model $Y=X^{\prime} \beta+e$ with $𝔼[X e]=0$.

(a) Write down an estimator for $\mu _ {3}=𝔼\left[e^{3}\right]$.

(b) Explain how to use the percentile method to construct a 90\% confidence interval for $\mu _ {3}$ in this specific model.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume i.i.d. observations $(Y _ i, X _ i) _ {i=1}^n$ with $𝑸 _ {XX} = 𝔼[XX'] \gt 0$, $𝔼[\vert e\vert^6] \lt \infty$, $𝔼[\Vert X\Vert^6] \lt \infty$, and non-degenerate asymptotic variance of $\frac{1}{n}\sum _ {i=1}^n \widehat{e} _ i^3$ so $\sqrt{n}(\widehat{\mu} _ 3 - \mu _ 3)$ has a non-degenerate normal limit.

**Note.** Section 10.32 Exercises. Source passage: Ch_10/Ch_10.md, lines 1839-1843; manuscript p. 303.
