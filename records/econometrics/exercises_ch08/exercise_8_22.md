[Econometrics: records](../README.md) / [`exercises_ch08`](README.md)

### Exercise 8.22

**Depends on:** Definition (8.2 constrained least squares)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 8.22** Take the linear model $Y=X _ {1} \beta _ {1}+X _ {2} \beta _ {2}+e$ with $𝔼[X e]=0$. Consider the restriction $\frac{\beta _ {1}}{\beta _ {2}}=2$.

(a) Find an explicit expression for the CLS estimator $\widetilde{\beta}=\left(\widetilde{\beta} _ {1}, \widetilde{\beta} _ {2}\right)$ of $\beta=\left(\beta _ {1}, \beta _ {2}\right)$ under the restriction. Your answer should be specific to the restriction. It should not be a generic formula for an abstract general restriction.

(b) Derive the asymptotic distribution of $\widetilde{\beta} _ {1}$ under the assumption that the restriction is true.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume scalar regressors $X = (X _ {1}, X _ {2})^{\prime} \in ℝ^{2}$, i.i.d. observations $(Y _ {i}, X _ {1i}, X _ {2i}) _ {i=1}^{n}$ satisfying `Assumption 7.2` ($𝔼[Y^{4}] \lt \infty$, $𝔼\Vert X\Vert^{4} \lt \infty$, $𝑸 _ {XX} = 𝔼[XX^{\prime}] \gt 0$, with full sample rank $\mathop{\mathrm{rank}}\nolimits(𝑿) = 2$), and either interpret the restriction on its closed linear extension $\beta _ {1} - 2\beta _ {2} = 0$ or assume the true parameter satisfies $\beta _ {2} \ne 0$ (since the literal ratio $\beta _ {1}/\beta _ {2} = 2$ excludes the origin $(0, 0)^{\prime}$, leaving the feasible set non-closed if the constrained line minimizer hits $\widetilde{\beta} _ {2} = 0$).

**Note.** Section 8.17 Exercises. Source passage: Ch_08/Ch_08.md, lines 1237-1241; manuscript p. 220.
