[Econometrics: records](../README.md) / [`ch29`](README.md)

### Result (29.8 Lasso under orthogonal regressors)

**Depends on:** Definition (29.8 Lasso estimator)

**Regime.** Deterministic; orthogonal design matrix X'X = I_p and penalty lambda > 0.

**Delivers.** Closed-form soft-thresholding formula expressing each Lasso coordinate in terms of the OLS coordinate.

**Statement.**
One case where we can explicitly calculate the Lasso estimates is when the regressors are orthogonal, e.g., $𝑿^{\prime} 𝑿=𝑰 _ {p}$.

which has the explicit solution

$$
    \widehat{\beta} _ {\text {Lasso }, j}=\left\lbrace\begin{array}{cc}
    \widehat{\beta} _ {\text {ols }, j}-\lambda / 2 & \widehat{\beta} _ {\text {ols }, j}\gt\lambda / 2 \cr
    0 & \left\vert\widehat{\beta} _ {\text {ols }, j}\right\vert \leq \lambda / 2 \cr
    \widehat{\beta} _ {\text {ols }, j}+\lambda / 2 & \widehat{\beta} _ {\text {ols }, j}\lt-\lambda / 2 .
    \end{array}\right.
$$

This shows that theLasso estimate is a continuous transformation of the least squares estimate. For small values of the least squares estimate the Lasso estimate is set to zero. For all other values the Lasso estimate moves the least squares estimate towards zero by $\lambda / 2$.

**Proof.**
Then the first order condition for minimization simplifies to

$$
    -2\left(\widehat{\beta} _ {\text {ols }, j}-\widehat{\beta} _ {\text {Lasso }, j}\right)+\lambda \mathop{\mathrm{sgn}}\nolimits\left(\widehat{\beta} _ {\text {Lasso }, j}\right)=0
$$

**Note (addendum).** Mathematical completion: Orthonormality $𝑿^{\prime}𝑿 = 𝑰 _ {p}$ implicitly requires $n \ge p$ (since $p = \mathop{\mathrm{rank}}\nolimits(𝑰 _ {p}) = \mathop{\mathrm{rank}}\nolimits(𝑿) \le n$) and yields $\widehat{\beta} _ {\mathrm{ols}} = 𝑿^{\prime}𝒀$ (if instead $n^{-1}𝑿^{\prime}𝑿 = 𝑰 _ {p}$ as in `Theorem 29.3`, replace $\lambda/2$ by $\lambda/(2n){}$). Using $𝑿^{\prime}(𝒀 - 𝑿\widehat{\beta} _ {\mathrm{ols}}) = 0$ and $𝑿^{\prime}𝑿 = 𝑰 _ {p}$, the objective decouples into $p$ strictly convex univariate problems: $\mathop{\mathrm{SSE}}\nolimits _ {1}(\beta, \lambda) = \Vert 𝒀 - 𝑿\widehat{\beta} _ {\mathrm{ols}}\Vert _ {2}^{2} + \sum _ {j=1}^{p} \bigl\lbrace(\beta _ {j} - \widehat{\beta} _ {\mathrm{ols},j})^{2} + \lambda\vert\beta _ {j}\vert\bigr\rbrace$. Applying the exact scalar subdifferential KKT condition $0 \in 2(\widehat{\beta} _ {\mathrm{Lasso},j} - \widehat{\beta} _ {\mathrm{ols},j}) + \lambda\partial\vert\widehat{\beta} _ {\mathrm{Lasso},j}\vert$ (avoiding undefined $\mathop{\mathrm{sgn}}\nolimits(0)$ in the printed equation): (i) if $\vert\widehat{\beta} _ {\mathrm{ols},j}\vert \le \lambda/2$, $\widehat{\beta} _ {\mathrm{Lasso},j} = 0$ satisfies $s _ {j} := (2/\lambda)\widehat{\beta} _ {\mathrm{ols},j} \in [-1, 1] = \partial\vert0\vert$; (ii) if $\widehat{\beta} _ {\mathrm{ols},j} \gt \lambda/2$, $\widehat{\beta} _ {\mathrm{Lasso},j} = \widehat{\beta} _ {\mathrm{ols},j} - \lambda/2 \gt 0$ satisfies $2(\widehat{\beta} _ {\mathrm{Lasso},j} - \widehat{\beta} _ {\mathrm{ols},j}) + \lambda = 0$; (iii) if $\widehat{\beta} _ {\mathrm{ols},j} \lt -\lambda/2$, $\widehat{\beta} _ {\mathrm{Lasso},j} = \widehat{\beta} _ {\mathrm{ols},j} + \lambda/2 \lt 0$ satisfies $2(\widehat{\beta} _ {\mathrm{Lasso},j} - \widehat{\beta} _ {\mathrm{ols},j}) - \lambda = 0$. Compactly, $\widehat{\beta} _ {\mathrm{Lasso},j} = \mathop{\mathrm{sgn}}\nolimits(\widehat{\beta} _ {\mathrm{ols},j})\max(\vert\widehat{\beta} _ {\mathrm{ols},j}\vert - \lambda/2, 0)$ (Wainwright (2019, Example 7.2)), which is ${1}$-Lipschitz on $ℝ$.

**Note.** The simplified coordinate-wise first-order condition sits between the opening hypothesis sentence and the explicit piecewise formula. Section 29.8 Lasso. Source passage: Ch_29/Ch_29.md, lines 354-354, 361-371; proof lines 355-359; manuscript p. 931-932.

**Note (references).** (1) Wainwright, M.J. (2019). "High-Dimensional Statistics: A Non-Asymptotic Viewpoint." Cambridge Series in Statistical and Probabilistic Mathematics 48. Cambridge University Press. · [DOI 10.1017/9781108627771](https://doi.org/10.1017/9781108627771)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch29/LassoAlgebra.lean#L67-L101)
