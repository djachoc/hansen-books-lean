[Econometrics: records](../README.md) / [`exercises_ch24`](README.md)

### Exercise 24.5

**Depends on:** Definition (24.3 LAD estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 24.5** You are interested in estimating the equation $Y=X^{\prime} \beta+e$. You believe the regressors are exogenous, but you are uncertain about the properties of the error. You estimate the equation both by least absolute deviations (LAD) and OLS. A colleague suggests that you should prefer the OLS estimate, because it produces a higher $R^{2}$ than the LAD estimate. Is your colleague correct?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $X _ {i}$ contains an intercept, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, and $\sum _ {i=1}^{n}(Y _ {i} - \bar{Y})^{2} \gt 0$ so the residual-based $R^{2}(\tilde{\beta}) := 1 - \sum _ {i=1}^{n}(Y _ {i} - X _ {i}^{\prime}\tilde{\beta})^{2}/\sum _ {i=1}^{n}(Y _ {i} - \bar{Y})^{2}$ is well-defined, and interpret regressor exogeneity so that $\beta$ is well-defined as the target parameter (e.g., $e \perp X$ or $𝔼[e \mid X] = \mathop{\mathrm{med}}\nolimits[e \mid X] = 0$ when $𝔼\vert e\vert \lt \infty$).

**Note.** Section 24.17 Exercises. Source passage: Ch_24/Ch_24.md, lines 751-751; manuscript p. 810.
