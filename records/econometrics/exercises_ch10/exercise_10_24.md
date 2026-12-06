[Econometrics: records](../README.md) / [`exercises_ch10`](README.md)

### Exercise 10.24

**Depends on:** Definition (10.27 pairs bootstrap), Definition (10.19 percentile-t interval)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 10.24** Take the model $Y=X _ {1} \beta _ {1}+X _ {2} \beta _ {2}+e$ with i.i.d observations, $𝔼[X e]=0$ and scalar $X _ {1}$ and $X _ {2}$. Describe how you would construct the percentile-t bootstrap confidence interval for $\theta=\beta _ {1} / \beta _ {2}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume `Assumption 7.2`, $\beta _ 2 \neq 0$ (non-zero denominator so $r(\beta) = \beta _ 1/\beta _ 2$ is $C^1$ near $\beta$), and $𝑹'𝑽 _ \beta 𝑹 \gt 0$ where $𝑹 = (1/\beta _ 2, -\beta _ 1/\beta _ 2^2)'$, with measurable handling (or design/denominator trimming) on finite-sample draws where $\widehat{\beta} _ 2^\ast = 0$.

**Note.** Section 10.32 Exercises. Source passage: Ch_10/Ch_10.md, lines 1871-1871; manuscript p. 304.
