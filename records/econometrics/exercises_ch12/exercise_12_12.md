[Econometrics: records](../README.md) / [`exercises_ch12`](README.md)

### Exercise 12.12

**Depends on:** Definition (12.2 structural equation and endogeneity), Definition (12.7 linear reduced form and least squares estimators)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 12.12** Consider the structural equation and reduced form

$$
    \begin{aligned}
    Y & =\beta X^{2}+e \cr
    X & =\gamma Z+u \cr
    𝔼[Z e] & =0 \cr
    𝔼[Z u] & =0
    \end{aligned}
$$

with $X^{2}$ treated as endogenous so that $𝔼\left[X^{2} e\right] \neq 0$. For simplicity assume no intercepts. $Y, Z$, and $X$ are scalar. Assume ${\gamma \neq 0}$. Consider the following estimator. First, estimate $\gamma$ by OLS of $X$ on $Z$ and construct the fitted values $\widehat{X} _ {i}=\widehat{\gamma} Z _ {i}$. Second, estimate $\beta$ by OLS of $Y _ {i}$ on $\left(\widehat{X} _ {i}\right)^{2}$.

(a) Write out this estimator $\widehat{\beta}$ explicitly as a function of the sample.
(b) Find its probability limit as $n \rightarrow \infty$.
(c) In general, is $\widehat{\beta}$ consistent for $\beta$ ? Is there a reasonable condition under which $\widehat{\beta}$ is consistent?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume an i.i.d. sample $(Y _ {i}, X _ {i}, Z _ {i}) _ {i=1}^{n}$ with $𝔼[Z^{4}] \lt \infty$, $𝔼[u^{4}] \lt \infty$ (so $𝔼[X^{4}] \lt \infty$), $𝔼[e^{2}] \lt \infty$, and $𝔼[Z^{2}] \gt 0$ (which implies $𝔼[Z^{4}] \ge (𝔼[Z^{2}])^{2} \gt 0$ by Jensen's inequality and w.p.a.-1 positivity of $\sum _ {i=1}^{n}Z _ {i}^{2}$ and $\sum _ {i=1}^{n}Z _ {i}^{4}$, provided $\widehat{\gamma} \neq 0$ w.p.a. 1 under ${\gamma \neq 0}$).

**Note.** Section 12.43 Exercises. Source passage: Ch_12/Ch_12.md, lines 3534-3549; manuscript p. 409.
