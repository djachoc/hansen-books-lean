[Econometrics: records](../README.md) / [`exercises_ch27`](README.md)

### Exercise 27.5

**Depends on:** Definition (27.2 Tobit regression model), Definition (27.2 truncated distribution), Definition (27.3 inverse Mills ratio), Result (27.3 censored and truncated conditional means)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
Exercise 27.5 For the truncated conditional mean (27.3) propose a NLLS estimator of $(\beta, \sigma)$.

**Referenced equations:**

$$
    \begin{aligned}
    m^{{\char"23}}(X) & =𝔼\left[Y^{{\char"23}} \mid X\right]=X^{\prime} \beta+\sigma \lambda\left(\frac{X^{\prime} \beta}{\sigma}\right) . \qquad (27.3)
    \end{aligned}
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Estimation is performed on the uncensored subsample $\lbrace i \le n : Y _ {i} \gt 0\rbrace$; assume $(\beta, \sigma) \in \Theta \subset ℝ^{k} \times (0, \infty)$ (with $\sigma \ge \underline{\sigma} \gt 0$), i.i.d. draws from (27.1) with $ℙ[Y \gt 0] \gt 0$ and $𝔼\Vert X\Vert^{2} \lt \infty$, and non-constant index variation $\mathop{\mathrm{var}}\nolimits(X'\beta _ {0} \mid Y \gt 0) \gt 0$ such that the $(k + 1) \times 1$ gradient $\nabla _ {(\beta', \sigma)'}m^{{\char"23}}(X; \beta _ {0}, \sigma _ {0})$ has positive-definite second-moment matrix conditional on $Y \gt 0$ (again excluding zero slopes when $X$ includes an intercept, where $m^{{\char"23}}(X; \beta, \sigma)$ reduces to a single constant).

**Note.** Section 27.13 Exercises. Source passage: Ch_27/Ch_27.md, lines 608-608; manuscript p. 867.
