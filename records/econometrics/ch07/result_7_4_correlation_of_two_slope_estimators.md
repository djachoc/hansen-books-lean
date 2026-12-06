[Econometrics: records](../README.md) / [`ch07`](README.md)

### Result (7.4 correlation of two slope estimators)

**Depends on:** Definition (7.3 homoskedastic asymptotic covariance matrix), Theorem 7.3

**Regime.** Two mean-zero, unit-variance regressors with correlation ρ, no intercept and homoskedastic errors.

**Delivers.** Opposite signs for regressor correlation and slope-estimator correlation.

**Statement.**
Thus if $X _ {1}$ and $X _ {2}$ are positively correlated $(\rho\gt0)$ then $\widehat{\beta} _ {1}$ and $\widehat{\beta} _ {2}$ are negatively correlated (and vice-versa).

**Proof.**
Theorem 7.3 gives the joint asymptotic distribution of the coefficient estimators. We can use the result to study the covariance between the coefficient estimators. For simplicity, take the case of two regressors, no intercept, and homoskedastic error. Assume the regressors are mean zero, variance one, with correlation $\rho$. Then using the formula for inversion of a ${2 \times 2}$ matrix,

$$
    𝑽 _ {\beta}^{0}=\sigma^{2} 𝑸 _ {X X}^{-1}=\frac{\sigma^{2}}{1-\rho^{2}}\left[\begin{array}{cc}
    1 & -\rho \cr
    -\rho & 1
    \end{array}\right] .
$$

**Note (addendum).** Mathematical completion: Requires `Assumption 7.2` (or `Assumption 7.1` with $𝔼[\Vert X\Vert^{2}e^{2}] \lt \infty$), $𝔼[X _ {1}] = 𝔼[X _ {2}] = 0$, $\mathop{\mathrm{var}}\nolimits[X _ {1}] = \mathop{\mathrm{var}}\nolimits[X _ {2}] = 1$, strict non-collinearity $\rho = 𝔼[X _ {1}X _ {2}] \in (-1, 1)$ (so $\det 𝑸 _ {XX} = 1 - \rho^{2} \gt 0$; at $\rho = \pm 1$, $𝑸 _ {X X}$ is singular), condition (7.10) $\mathop{\mathrm{cov}}\nolimits(XX', e^{2}) = 0$, and strict error-variance positivity $\sigma^{2} = 𝔼[e^{2}] \gt 0$ (if $\sigma^{2} = 0$, $𝑽 _ {\beta}^{0} = 0$ and correlation ${0}/0$ is undefined). Under these conditions, the asymptotic distribution $(Z _ {1}, Z _ {2})' \sim \mathrm{N}(0, 𝑽 _ {\beta}^{0})$ of $\sqrt{n}(\widehat{\beta} - \beta)$ has correlation $\mathop{\mathrm{corr}}\nolimits(Z _ {1}, Z _ {2}) = \frac{-\rho\sigma^{2}/(1 - \rho^{2})}{\sigma^{2}/(1 - \rho^{2})} = -\rho$, which has strictly opposite sign to $\rho$ whenever $\rho \in (-1, 1) \setminus \lbrace0\rbrace$ (here "negatively correlated" refers to asymptotic correlation; under homoskedastic CEF errors the conditional correlation $\mathop{\mathrm{corr}}\nolimits(\widehat{\beta} _ {1}, \widehat{\beta} _ {2} \mid 𝑿) = -\sum _ {i=1}^{n} X _ {1i}X _ {2i}/(\sum _ {i=1}^{n} X _ {1i}^{2}\sum _ {i=1}^{n} X _ {2i}^{2})^{1/2}$ has the sign opposite to the sample cross moment $\sum _ {i=1}^{n} X _ {1i}X _ {2i}$, which equals $-\mathop{\mathrm{sign}}\nolimits(\rho)$ only with probability approaching one).

**Note.** Section 7.4 obtains the sign by explicitly inverting the two-by-two regressor moment matrix. Section 7.4 Joint Distribution. Source passage: Ch_07/Ch_07.md, lines 273-273; proof lines 264-271; manuscript p. 168.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch07/ConsistencyAndCLT.lean#L1500-L1536)
