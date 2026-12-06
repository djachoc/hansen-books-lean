[Econometrics: records](../README.md) / [`ch29`](README.md)

### Result (29.5 ridge as penalized least squares)

**Depends on:** Definition (29.5 ridge regression estimator), Definition (29.5 penalized least squares criterion)

**Regime.** Deterministic; quadratic penalized least squares criterion with lambda > 0.

**Delivers.** Equivalence of the 2-norm penalized least squares minimizer and the ridge regression estimator.

**Statement.**
Thus the regularized (penalized) least squares estimator equals ridge regression. This shows that the ridge regression estimator minimizes the sum of squared errors subject to a penalty on the squared 2-norm of the regression coefficient. Penalizing large coefficient vectors keeps the latter from being too large and erratic. Hence one interpretation of $\lambda$ is as a penalty on the magnitude of the coefficient vector.

**Proof.**
The first order condition for minimization of $\mathop{\mathrm{SSE}}\nolimits _ {2}(\beta, \lambda)$ over $\beta$ is

$$
    -2 𝑿^{\prime}(𝒀-𝑿 \beta)+2 \lambda \beta=0 . \qquad (29.5)
$$

The solution is $\widehat{\beta} _ {\text {ridge }}$.

**Note (addendum).** Mathematical completion: Assume $𝑿 \in ℝ^{n \times p}$, $𝒀 \in ℝ^{n}$, and ${\lambda \gt 0}$. First-order stationarity (29.5) characterizes critical points, while global unique minimization on $ℝ^{p}$ (even when $p \gt n$) follows from positive definiteness of the Hessian $\nabla _ {\beta}^{2}\mathop{\mathrm{SSE}}\nolimits _ {2}(\beta, \lambda) = 2(𝑿^{\prime}𝑿 + \lambda 𝑰 _ {p}) \ge 2\lambda 𝑰 _ {p} \gt 0$, or directly without calculus by completing the square around $\widehat{\beta} _ {\mathrm{ridge}} = (𝑿^{\prime}𝑿 + \lambda 𝑰 _ {p})^{-1}𝑿^{\prime}𝒀$: using $(𝑿^{\prime}𝑿 + \lambda 𝑰 _ {p})\widehat{\beta} _ {\mathrm{ridge}} = 𝑿^{\prime}𝒀$, every $\beta \in ℝ^{p}$ satisfies $\mathop{\mathrm{SSE}}\nolimits _ {2}(\beta, \lambda) - \mathop{\mathrm{SSE}}\nolimits _ {2}(\widehat{\beta} _ {\mathrm{ridge}}, \lambda) = (\beta - \widehat{\beta} _ {\mathrm{ridge}})^{\prime}(𝑿^{\prime}𝑿 + \lambda 𝑰 _ {p})(\beta - \widehat{\beta} _ {\mathrm{ridge}}) \ge \lambda\Vert\beta - \widehat{\beta} _ {\mathrm{ridge}}\Vert _ {2}^{2} \gt 0$ for all $\beta \ne \widehat{\beta} _ {\mathrm{ridge}}$. When $\lambda = 0$ and $\mathop{\mathrm{rank}}\nolimits(𝑿) \lt p$, uniqueness fails along $\widehat{\beta} + \ker(𝑿)$.

**Note.** The first-order condition derivation immediately precedes the statement. Section 29.5 Ridge Regression. Source passage: Ch_29/Ch_29.md, lines 146-146; proof lines 139-145; manuscript p. 925.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch29/Ridge.lean#L44-L78)
