[Econometrics: records](../README.md) / [`exercises_ch27`](README.md)

### Exercise 27.4

**Depends on:** Definition (27.2 Tobit regression model), Result (27.3 censored and truncated conditional means)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
Exercise 27.4 For the censored conditional mean (27.2) propose a NLLS estimator of $(\beta, \sigma)$.

**Referenced equations:**

$$
    \begin{aligned}
    m^{\ast}(X) & =𝔼\left[Y^{\ast} \mid X\right]=X^{\prime} \beta, \cr
    m(X) & =𝔼[Y \mid X]=X^{\prime} \beta \Phi\left(\frac{X^{\prime} \beta}{\sigma}\right)+\sigma \phi\left(\frac{X^{\prime} \beta}{\sigma}\right)  \qquad (27.2)
    \end{aligned}
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Restrict the parameter space to $(\beta, \sigma) \in \Theta \subset ℝ^{k} \times (0, \infty)$ (e.g., compact $\Theta$ with $\sigma \ge \underline{\sigma} \gt 0$ so $X'\beta/\sigma$ is everywhere defined), and assume i.i.d. observations $(Y _ {i}, X _ {i}) _ {i=1}^{n}$ from (27.1) with $𝔼\Vert X\Vert^{2} \lt \infty$ and non-degenerate index variation $\mathop{\mathrm{var}}\nolimits(X'\beta _ {0}) \gt 0$ such that the $(k + 1) \times 1$ conditional-mean gradient $\nabla _ {(\beta', \sigma)'}m(X; \beta _ {0}, \sigma _ {0})$ has positive-definite second-moment matrix (if $X$ contains an intercept and all slope coefficients vanish, $m(X; \beta, \sigma)$ is constant and $(\beta _ {0}, \sigma _ {0})$ is not separately identified from the conditional mean alone).

**Note.** Section 27.13 Exercises. Source passage: Ch_27/Ch_27.md, lines 606-606; manuscript p. 867.
