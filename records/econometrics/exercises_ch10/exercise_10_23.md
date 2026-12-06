[Econometrics: records](../README.md) / [`exercises_ch10`](README.md)

### Exercise 10.23

**Depends on:** Definition (10.27 pairs bootstrap), Definition (10.8 percentile interval), Definition (10.19 percentile-t interval)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 10.23** Take the model $Y=X _ {1} \beta _ {1}+X _ {2} \beta _ {2}+e$ with $𝔼[X e]=0$ and scalar $X _ {1}$ and $X _ {2}$. The parameter of interest is $\theta=\beta _ {1} \beta _ {2}$. Show how to construct a confidence interval for $\theta$ using the following three methods.

(a) Asymptotic Theory.

(b) Percentile Bootstrap.

(c) Percentile-t Bootstrap.

Your answer should be specific to this problem, not general.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume i.i.d. observations $(Y _ i, X _ {1i}, X _ {2i}) _ {i=1}^n$ satisfying `Assumption 7.2`, and for parts (a) and (c) assume $(\beta _ 1, \beta _ 2) \neq (0, 0)$ with $𝑹'𝑽 _ \beta 𝑹 \gt 0$ where $𝑹 = (\beta _ 2, \beta _ 1)'$ (at $\beta _ 1 = \beta _ 2 = 0$, the first-order Jacobian $𝑹 = 0$ vanishes so the delta-method standard error degenerates and the bootstrap fails!).

**Note.** Section 10.32 Exercises. Source passage: Ch_10/Ch_10.md, lines 1861-1869; manuscript p. 304.
