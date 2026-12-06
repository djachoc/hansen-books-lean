[Econometrics: records](../README.md) / [`exercises_ch20`](README.md)

### Exercise 20.5

**Depends on:** Definition (20.1 series least squares estimator), Definition (20.5 spline regression model and sieve basis)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 20.5** Consider spline estimation with one knot $\tau$. Explain why the knot $\tau$ must be within the sample support of $X$. [Explain what happens if you estimate the regression with the knot placed outside the support of $X$ ].

**Note (addendum).** Mathematical completion (problem hypotheses): Assume a truncated-power spline of integer degree $p \ge 0$ (`Definition (20.5 spline regression model and sieve basis)`) with regressor vector $X _ {K}(x) = (1, x, \dots, x^{p}, (x - \tau)^{p}\mathbb{1}\lbrace x \ge \tau\rbrace)^{\prime}$ ($K = p + 2$), at least $p + 2$ distinct sample observations, and compact sample range $[X _ {\min}, X _ {\max}]$ where $X _ {\min} := \min _ {1 \le i \le n}X _ {i} \lt X _ {\max} := \max _ {1 \le i \le n}X _ {i}$; examine both $\tau \ge X _ {\max}$ (or $\tau \gt X _ {\max}$ when $p = 0$) and $\tau \le X _ {\min}$ so that every sample observation lies on one side of $\tau$.

**Note.** Section 20.32 Exercises. Source passage: Ch_20/Ch_20.md, lines 1423-1423; manuscript p. 743.
