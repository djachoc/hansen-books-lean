[Econometrics: records](../README.md) / [`ch04`](README.md)

### Definition (4.6 conditional covariance matrix)

**Depends on:** none

**Statement.**
For any $r \times 1$ random vector $Z$ define the $r \times r$ covariance matrix

$$
    \mathop{\mathrm{var}}\nolimits[Z]=𝔼\left[(Z-𝔼[Z])(Z-𝔼[Z])^{\prime}\right]=𝔼\left[Z Z^{\prime}\right]-(𝔼[Z])(𝔼[Z])^{\prime}
$$

and for any pair $(Z, X)$ define the conditional covariance matrix

$$
    \mathop{\mathrm{var}}\nolimits[Z \mid X]=𝔼\left[(Z-𝔼[Z \mid X])(Z-𝔼[Z \mid X])^{\prime} \mid X\right] .
$$

We define $𝑽 _ {\widehat{\beta}} \stackrel{\text { def }}{=} \mathop{\mathrm{var}}\nolimits[\widehat{\beta} \mid 𝑿]$ as the conditional covariance matrix of the regression coefficient estimators.

**Note (addendum).** Mathematical completion: Finiteness of $\mathop{\mathrm{var}}\nolimits[Z] \in ℝ^{r \times r}$ requires $𝔼\Vert Z\Vert^{2} \lt \infty$ (`MemLp Z 2`), whereas existence of an a.s.-finite $\sigma(X)$-measurable matrix $\mathop{\mathrm{var}}\nolimits[Z \mid X]$ requires only conditional square-integrability $𝔼[\Vert Z\Vert^{2} \mid X] \lt \infty$ a.s. (guaranteed by Tonelli's theorem when $𝔼\Vert Z\Vert^{2} \lt \infty$, and holding for $\widehat{\beta}$ on $\lbrace\mathop{\mathrm{rank}}\nolimits(𝑿) = k\rbrace$ whenever $𝔼[\Vert 𝒆\Vert^{2} \mid 𝑿] \lt \infty$ a.s.—even when unconditional $𝔼\Vert\widehat{\beta}\Vert^{2} = +\infty$ as in `Theorem 4.3` for $n - k \le 1$). For every $\sigma(X)$-measurable vector $c \in ℝ^{r}$, $c'\mathop{\mathrm{var}}\nolimits[Z \mid X]c = 𝔼[(c'(Z - 𝔼[Z \mid X]))^{2} \mid X] \ge 0$ a.s., so $\mathop{\mathrm{var}}\nolimits[Z \mid X]$ is almost surely symmetric positive semidefinite.

**Note.** Section 4.6 Variance of Least Squares Estimator. Source passage: Ch_04/Ch_04.md, lines 217-229; manuscript p. 102.
