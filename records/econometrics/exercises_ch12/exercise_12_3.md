[Econometrics: records](../README.md) / [`exercises_ch12`](README.md)

### Exercise 12.3

**Depends on:** Definition (12.2 structural equation and endogeneity), Definition (12.9 instrumental variables and indirect least squares estimators)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 12.3** Take the linear model $Y=X^{\prime} \beta+e$. Let the OLS estimator for $\beta$ be $\widehat{\beta}$ with OLS residual $\widehat{e} _ {i}$. Let the IV estimator for $\beta$ using some instrument $Z$ be $\widetilde{\beta}$ with IV residual $\widetilde{e} _ {i}=Y _ {i}-X _ {i}^{\prime} \widetilde{\beta}$. If $X$ is indeed endogenous, will IV "fit" better than OLS in the sense that $\sum _ {i=1}^{n} \widetilde{e} _ {i}^{2}\lt\sum _ {i=1}^{n} \widehat{e} _ {i}^{2}$, at least in large samples?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\mathop{\mathrm{dim}}\nolimits(Z) = \mathop{\mathrm{dim}}\nolimits(X) = k$ with nonsingular sample matrices $𝑿^{\prime}𝑿 \gt 0$ and $\det(𝒁^{\prime}𝑿) \neq 0$ (so both $\widehat{\beta}$ and $\widetilde{\beta}$ exist uniquely in finite samples), and for the large-sample comparison assume i.i.d. draws $(Y _ {i}, X _ {i}, Z _ {i}) _ {i=1}^{n}$ satisfying `Assumption 12.1` together with $𝔼[XX^{\prime}] \gt 0$ and $𝔼[Xe] \neq 0$.

**Note.** Section 12.43 Exercises. Source passage: Ch_12/Ch_12.md, lines 3470-3470; manuscript p. 407.
