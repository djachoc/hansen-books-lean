[Econometrics: records](../README.md) / [`exercises_ch07`](README.md)

### Exercise 7.18

**Depends on:** Result (7.14 pointwise regression interval)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 7.18** Suppose an economic model suggests

$$
    m(x)=𝔼[Y \mid X=x]=\beta _ {0}+\beta _ {1} x+\beta _ {2} x^{2}
$$

where $X \in ℝ$. You have a random sample $\left(Y _ {i}, X _ {i}\right), i=1, \ldots, n$.

(a) Describe how to estimate $m(x)$ at a given value $x$.

(b) Describe (be specific) an appropriate confidence interval for $m(x)$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $𝔼[Y^{4}] \lt \infty$, $𝔼[X^{8}] \lt \infty$ (so the generated regressor vector $Z = (1, X, X^{2})'$ satisfies $𝔼\Vert Z\Vert^{4} \lt \infty$), $𝔼[ZZ'] \gt 0$ (which holds if and only if the support of $X$ contains at least three distinct points), and $(1, x, x^{2})𝑽 _ {\beta}(1, x, x^{2})' \gt 0$ at the evaluation point $x$.

**Note.** Section 7.22 Exercises. Source passage: Ch_07/Ch_07.md, lines 1520-1530; manuscript p. 193.
