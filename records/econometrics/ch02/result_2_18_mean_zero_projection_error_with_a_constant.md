[Econometrics: records](../README.md) / [`ch02`](README.md)

### Result (2.18 mean-zero projection error with a constant)

**Depends on:** Result (2.18 projection error orthogonality), Definition (2.18 projection error)

**Regime.** Population linear projection with a constant among the regressors, inherited: Assumption 2.1.

**Delivers.** Zero mean for the projection error and zero covariance with each regressor.

**Statement.**
Thus the projection error has a mean of zero when the regressor vector contains a constant. (When $X$ does not have a constant (2.28) is not guaranteed. As it is desirable for $e$ to have a zero mean this is a good reason to always include a constant in any regression model.)

It is also useful to observe that because $\mathop{\mathrm{cov}}\nolimits\left(X _ {j}, e\right)=𝔼\left[X _ {j} e\right]-𝔼\left[X _ {j}\right] 𝔼[e]$, then (2.27)-(2.28) together imply that the variables $X _ {j}$ and $e$ are uncorrelated.

**Referenced equations:**

$$
    X=\left(\begin{array}{c}
    X _ {1} \cr
    X _ {2} \cr
    \vdots \cr
    X _ {k-1} \cr
    1
    \end{array}\right) . \qquad (2.12)
$$

$$
    𝔼[X e]=0 . \qquad (2.25)
$$

**Proof.**
Equation (2.25) is a set of $k$ equations, one for each regressor. In other words, (2.25) is equivalent to

$$
    𝔼\left[X _ {j} e\right]=0 \qquad (2.27)
$$

for $j=1, \ldots, k$. As in (2.12), the regressor vector $X$ typically contains a constant, e.g. $X _ {k}=1$. In this case (2.27) for $j=k$ is the same as

$$
    𝔼[e]=0 . \qquad (2.28)
$$

**Note (addendum).** Mathematical completion: More generally than literally listing $X _ {k} = 1$, under `Assumption 2.1` the projection error satisfies $𝔼[e] = 0$ (and hence $\mathop{\mathrm{cov}}\nolimits(X _ {j}, e) = 𝔼[X _ {j}e] - 𝔼[X _ {j}]𝔼[e] = 0$ for all $j = 1, \ldots, k$) whenever the constant ${1}$ lies in the linear span of the regressors, i.e., there exists $c \in ℝ^{k}$ with $c^{\prime}X = 1$ $ℙ$-almost surely (covering both an explicit intercept $c = 𝒆 _ {k}$ and exhaustive dummy sets such as $(D, 1 - D)^{\prime}$ with $c = (1, 1)^{\prime}$), since $𝔼[e] = 𝔼[(c^{\prime}X)e] = c^{\prime}𝔼[Xe] = 0$. When $1 \notin \mathop{\mathrm{span}}\nolimits(X _ {1}, \ldots, X _ {k})$, both $𝔼[e] = 0$ and $\mathop{\mathrm{cov}}\nolimits(X _ {j}, e) = 0$ can fail: for $X \sim \mathrm{Uniform}(0, 1)$ ($k = 1$, no intercept) and $Y \equiv 1$, $𝔼[X^{2}] = 1/3$ and $𝔼[X Y] = 1/2$ give $\beta = 3/2$ and $e = 1 - \frac{3}{2}X$, which satisfies $𝔼[X e] = 0$ yet has $𝔼[e] = \frac{1}{4} \ne 0$ and $\mathop{\mathrm{cov}}\nolimits(X, e) = -\frac{1}{8} \ne 0$.

**Note.** The preceding displays take the component of the orthogonality restriction corresponding to the constant. Section 2.18 Best Linear Predictor. Source passage: Ch_02/Ch_02.md, lines 1077-1079; proof lines 1065-1075; manuscript p. 36.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch02/LinearProjectionAndCIA.lean#L281-L305). Also: [`result_2_18_mean_zero_projection_error_span`](../../../lean/Hansen_METRICS/Ch02/LinearProjectionAndCIA.lean#L994-L1031)
