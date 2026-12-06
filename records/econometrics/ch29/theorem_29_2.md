[Econometrics: records](../README.md) / [`ch29`](README.md)

### Theorem 29.2

**Depends on:** Definition (29.5 ridge regression estimator), Result (29.6 conditional bias and variance of ridge), Definition (29.6 conditional MSE matrix)

**Regime.** Random sampling; linear regression model with E[e &#124; X] = 0, full-rank X'X, positive minimum conditional error variance sigma-bar_lower^2 > 0, and 0 < lambda < 2 sigma-bar_lower^2 / (beta'beta).

**Delivers.** Strict matrix mean squared error dominance of ridge regression over ordinary least squares conditional on X.

**Statement.**
**Theorem 29.2** In the linear regression model, if $0\lt\lambda\lt2 \underline{\sigma}^{2} / \beta^{\prime} \beta$,

$$
    \mathop{\mathrm{mse}}\nolimits\left[\widehat{\beta} _ {\text {ridge }} \mid 𝑿\right]\lt\mathop{\mathrm{mse}}\nolimits\left[\widehat{\beta} _ {\text {ols }} \mid 𝑿\right] .
$$

**Referenced equations:**

$$
    \mathop{\mathrm{bias}}\nolimits\left[\widehat{\beta} _ {\text {ridge }} \mid 𝑿\right]=-\lambda\left(𝑿^{\prime} 𝑿+\lambda 𝑰 _ {p}\right)^{-1} \beta . \qquad (29.8)
$$

$$
    \mathop{\mathrm{var}}\nolimits\left[\widehat{\beta} _ {\text {ridge }} \mid 𝑿\right]=\left(𝑿^{\prime} 𝑿+\lambda 𝑰 _ {p}\right)^{-1}\left(𝑿^{\prime} 𝑫 𝑿\right)\left(𝑿^{\prime} 𝑿+\lambda 𝑰 _ {p}\right)^{-1} \qquad (29.9)
$$

**Proof.**
Combining (29.8) and (29.9) we find that

$$
    \begin{aligned}
    \mathop{\mathrm{mse}}\nolimits\left[\widehat{\beta} _ {\text {ridge }} \mid 𝑿\right] & =\mathop{\mathrm{var}}\nolimits\left[\widehat{\beta} _ {\text {ridge }} \mid 𝑿\right]+\text { bias }\left[\widehat{\beta} _ {\text {ridge }} \mid 𝑿\right] \text { bias }\left[\widehat{\beta} _ {\text {ridge }} \mid 𝑿\right]^{\prime} \cr
    & =\left(𝑿^{\prime} 𝑿+\lambda 𝑰 _ {p}\right)^{-1}\left(𝑿^{\prime} 𝑫 𝑿+\lambda^{2} \beta \beta^{\prime}\right)\left(𝑿^{\prime} 𝑿+\lambda 𝑰 _ {p}\right)^{-1}
    \end{aligned}
$$

The MSE of the least squares estimator is

$$
    \begin{aligned}
    \mathop{\mathrm{mse}}\nolimits\left[\widehat{\beta} _ {\mathrm{ols}} \mid 𝑿\right] & =\left(𝑿^{\prime} 𝑿\right)^{-1}\left(𝑿^{\prime} 𝑫 𝑿\right)\left(𝑿^{\prime} 𝑿\right)^{-1} \cr
    & =\left(𝑿^{\prime} 𝑿+\lambda 𝑰 _ {p}\right)^{-1}\left(𝑿^{\prime} 𝑿+\lambda 𝑰 _ {p}\right)\left(𝑿^{\prime} 𝑿\right)^{-1}\left(𝑿^{\prime} 𝑫 𝑿\right)\left(𝑿^{\prime} 𝑿\right)^{-1}\left(𝑿^{\prime} 𝑿+\lambda 𝑰 _ {p}\right)\left(𝑿^{\prime} 𝑿+\lambda 𝑰 _ {p}\right)^{-1} \cr
    & =\left(𝑿^{\prime} 𝑿+\lambda 𝑰 _ {p}\right)^{-1}\left(𝑿^{\prime} 𝑫 𝑿+\lambda\left(𝑿^{\prime} 𝑿\right)^{-1}\left(𝑿^{\prime} 𝑫 𝑿\right)+\lambda\left(𝑿^{\prime} 𝑫 𝑿\right)\left(𝑿^{\prime} 𝑿\right)^{-1}\right. \cr
    & \left.+\lambda^{2}\left(𝑿^{\prime} 𝑿\right)^{-1}\left(𝑿^{\prime} 𝑫 𝑿\right)\left(𝑿^{\prime} 𝑿\right)^{-1}\right)\left(𝑿^{\prime} 𝑿+\lambda 𝑰 _ {p}\right)^{-1} \cr
    & \geq\left(𝑿^{\prime} 𝑿+\lambda 𝑰 _ {p}\right)^{-1}\left(𝑿^{\prime} 𝑫 𝑿+\lambda\left(𝑿^{\prime} 𝑿\right)^{-1}\left(𝑿^{\prime} 𝑫 𝑿\right)+\lambda\left(𝑿^{\prime} 𝑫 𝑿\right)\left(𝑿^{\prime} 𝑿\right)^{-1}\right)\left(𝑿^{\prime} 𝑿+\lambda 𝑰 _ {p}\right)^{-1} .
    \end{aligned}
$$

Their difference is

$$
    \mathop{\mathrm{mse}}\nolimits\left[\widehat{\beta} _ {\text {ols }} \mid 𝑿\right]-\mathop{\mathrm{mse}}\nolimits\left[\widehat{\beta} _ {\text {ridge }} \mid 𝑿\right] \geq \lambda\left(𝑿^{\prime} 𝑿+\lambda 𝑰 _ {p}\right)^{-1} 𝑨\left(𝑿^{\prime} 𝑿+\lambda 𝑰 _ {p}\right)^{-1} \qquad (29.28)
$$

where

$$
    𝑨=\left(𝑿^{\prime} 𝑿\right)^{-1}\left(𝑿^{\prime} 𝑫 𝑿\right)+\left(𝑿^{\prime} 𝑫 𝑿\right)\left(𝑿^{\prime} 𝑿\right)^{-1}-\lambda \beta \beta^{\prime} .
$$

The right-hand-side of (29.28) is positive definite if $𝑨\gt0$. Its smallest eigenvalue satisfies

$$
    \lambda _ {\min }(𝑨)=2 \min _ {\alpha^{\prime} \alpha=1} \alpha^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1 / 2}\left(𝑿^{\prime} 𝑫 𝑿\right)\left(𝑿^{\prime} 𝑿\right)^{-1 / 2} \alpha-\lambda \beta^{\prime} \beta \geq 2 \min _ {h^{\prime} h=1} h^{\prime} 𝑫 h-\lambda \beta^{\prime} \beta=2 \underline{\sigma}^{2}-\lambda \beta^{\prime} \beta
$$

which is strictly positive when $0\lt\lambda\lt2 \underline{\sigma}^{2} / \beta^{\prime} \beta$ as assumed. This shows that (29.28) is positive definite.

**Note (addendum).** Mathematical completion (heteroskedastic matrix-commutativity gap, counterexample, and exact homoskedastic and trace-MSE repairs): First, comparing with $\widehat{\beta} _ {\mathrm{ols}}$ implicitly requires $n \ge p$, $𝑸 := 𝑿^{\prime}𝑿 \gt 0$, independent sampling with $𝔼[e _ {i} \mid X _ {i}] = 0$ and $\underline{\sigma}^{2} = \inf _ {x \in 𝒳} \sigma^{2}(x) \gt 0$, and ${\beta \ne 0}$ in the ratio $2\underline{\sigma}^{2}/\beta^{\prime}\beta$ (when $\beta = 0$, the upper bound is $+\infty$). Second, in line 989 of the printed proof, writing $\lambda _ {\min}(𝑨) = 2\min _ {\alpha^{\prime}\alpha=1}\alpha^{\prime}𝑸^{-1/2}𝑾𝑸^{-1/2}\alpha - \lambda\beta^{\prime}\beta$ ($𝑾 := 𝑿^{\prime}𝑫𝑿$) conflates the asymmetric Jordan quadratic form $\alpha^{\prime}(𝑸^{-1}𝑾 + 𝑾𝑸^{-1})\alpha = 2\alpha^{\prime}𝑸^{-1}𝑾\alpha$ with the symmetric sandwich $2\alpha^{\prime}𝑸^{-1/2}𝑾𝑸^{-1/2}\alpha$: when $𝑸$ and $𝑾$ do *not* commute under conditional heteroskedasticity, $𝑸^{-1}𝑾 + 𝑾𝑸^{-1}$ can have strictly *negative* eigenvalues, falsifying Loewner matrix dominance! *Explicit counterexample*: take $n = p = 2$, $𝑿 = \bigl[\substack{1\cr 0}\mkern4mu \substack{1\cr 1/10}\bigr]$, $𝑫 = \mathop{\mathrm{diag}}\nolimits(100, 1)$ ($\underline{\sigma}^{2} = 1$), $\beta = (1, 0)^{\prime}$ ($2\underline{\sigma}^{2}/\beta^{\prime}\beta = 2$), and $\lambda = 0.01 \in (0, 2)$; then $\lambda _ {\min}(𝑸^{-1}𝑾 + 𝑾𝑸^{-1}) \approx -39.01 \lt 0$ and $\lambda _ {\min}(\mathop{\mathrm{mse}}\nolimits[\widehat{\beta} _ {\mathrm{ols}} \mid 𝑿] - \mathop{\mathrm{mse}}\nolimits[\widehat{\beta} _ {\mathrm{ridge}} \mid 𝑿]) \approx -4.34 \lt 0$. *Two exact Lean-4-valid formulations*: (1) *Loewner matrix MSE dominance under homoskedasticity* (Theobald (1974, Theorem 2))—or more generally whenever $\lambda _ {\min}(𝑸^{-1}𝑾 + 𝑾𝑸^{-1}) =: 2c _ {0} \gt 0$ with $0 \lt \lambda \lt 2c _ {0}/\beta^{\prime}\beta$: when $𝑫 = \sigma^{2}𝑰 _ {n}$ ($\sigma^{2} \gt 0$), $𝑾 = \sigma^{2}𝑸$ commutes with $𝑸$, so $𝑸^{-1}𝑾 + 𝑾𝑸^{-1} = 2\sigma^{2}𝑰 _ {p}$ and Weyl's inequality gives $\lambda _ {\min}(𝑨) = 2\sigma^{2} - \lambda\beta^{\prime}\beta \gt 0$ for all $0 \lt \lambda \lt 2\sigma^{2}/\beta^{\prime}\beta$, establishing $\mathop{\mathrm{mse}}\nolimits[\widehat{\beta} _ {\mathrm{ridge}} \mid 𝑿] \lt \mathop{\mathrm{mse}}\nolimits[\widehat{\beta} _ {\mathrm{ols}} \mid 𝑿]$. (2) *Scalar Euclidean trace-MSE dominance under arbitrary heteroskedasticity with* $\underline{\sigma}^{2} \gt 0$ (extending Hoerl and Kennard (1970, Theorem 4.3)): for $R(\lambda) := \mathop{\mathrm{tr}}\nolimits(\mathop{\mathrm{mse}}\nolimits[\widehat{\beta} _ {\mathrm{ridge}}(\lambda) \mid 𝑿]) = 𝔼[\Vert\widehat{\beta} _ {\mathrm{ridge}}(\lambda) - \beta\Vert _ {2}^{2} \mid 𝑿] = \mathop{\mathrm{tr}}\nolimits((𝑸 + \lambda 𝑰 _ {p})^{-2}(𝑾 + \lambda^{2}\beta\beta^{\prime}))$, cyclic trace invariance gives $R^{\prime}(0^{+}) = -2\mathop{\mathrm{tr}}\nolimits(𝑸^{-3}𝑾) = -2\mathop{\mathrm{tr}}\nolimits(𝑸^{-3/2}𝑾𝑸^{-3/2}) \le -2\underline{\sigma}^{2}\mathop{\mathrm{tr}}\nolimits(𝑸^{-2}) \lt 0$ (and under homoskedasticity $𝑸 = 𝑯^{\prime}\mathop{\mathrm{diag}}\nolimits(r _ {1}, \dots, r _ {p})𝑯$ with $\theta = 𝑯\beta$, $R^{\prime}(\lambda) = 2\sum _ {j=1}^{p}\frac{r _ {j}(\lambda\theta _ {j}^{2} - \sigma^{2})}{(r _ {j} + \lambda)^{3}} \lt 0$ for all $0 \lt \lambda \lt \sigma^{2}/\max _ {1 \le j \le p}\theta _ {j}^{2}$, Hoerl and Kennard (1970, Theorem 4.3)), so there always exists $\lambda^{\ast} \gt 0$ such that $R(\lambda) \lt R(0) = 𝔼[\Vert\widehat{\beta} _ {\mathrm{ols}} - \beta\Vert _ {2}^{2} \mid 𝑿]$ for all $\lambda \in (0, \lambda^{\ast})$.

**Note.** The proof combines the conditional bias and covariance formulas (29.8)–(29.9), whose derivation is deferred to Exercise 29.3 (UNVERIFIED). Section 29.6 Statistical Properties of Ridge Regression. Source passage: Ch_29/Ch_29.md, lines 272-276; proof lines 953-992; manuscript p. 928.

**Note (references).** (1) Hoerl, Arthur E. and Robert W. Kennard (1970): “Ridge regression: Biased estimation for nonorthogonal problems,” *Technometrics*, 12, 55-67. · [DOI 10.1080/00401706.1970.10488634](https://doi.org/10.1080/00401706.1970.10488634) (2) Theobald, C. M. (1974): “Generalizations of mean square error applied to ridge regression,” *Journal of the Royal Statistical Society, Series B*, 36, 103-106. · [DOI 10.1111/j.2517-6161.1974.tb00990.x](https://doi.org/10.1111/j.2517-6161.1974.tb00990.x)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch29/RidgeMSE.lean#L35-L89)
