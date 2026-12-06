[Econometrics: records](../README.md) / [`ch08`](README.md)

### Result (8.2 closed-form CLS estimator)

**Depends on:** Definition (8.2 constrained least squares)

**Regime.** Deterministic least squares with full-column-rank design and independent linear constraints. No moment condition.

**Delivers.** Closed-form CLS coefficients in terms of OLS, the design and the restrictions.

**Statement.**
Substituting this expression into (8.6) and solving for $\widetilde{\beta} _ {\text {cls }}$ we find the solution to the constrained minimization problem (8.3)

$$
    \widetilde{\beta} _ {\mathrm{cls}}=\widehat{\beta} _ {\mathrm{ols}}-\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑹\left[𝑹^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑹\right]^{-1}\left(𝑹^{\prime} \widehat{\beta} _ {\mathrm{ols}}-𝒄\right) . \qquad (8.8)
$$

(See Exercise 8.5 to verify that (8.8) satisfies (8.1).)

This is a general formula for the CLS estimator. It also can be written as

$$
    \widetilde{\beta} _ {\mathrm{cls}}=\widehat{\beta} _ {\mathrm{ols}}-\widehat{𝑸} _ {X X}^{-1} 𝑹\left(𝑹^{\prime} \widehat{𝑸} _ {X X}^{-1} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta} _ {\mathrm{ols}}-𝒄\right) . \qquad (8.9)
$$

**Referenced equations:**

$$
    \widetilde{\beta} _ {\mathrm{cls}}=\underset{𝑹^{\prime} \beta=𝒄}{\mathop{\mathrm{argmin}}\nolimits} \mathop{\mathrm{SSE}}\nolimits(\beta) \qquad (8.3)
$$

$$
    𝑹^{\prime} \beta=𝒄 \qquad (8.1)
$$

**Proof.**
One method to find the solution to (8.3) is the technique of Lagrange multipliers. The problem (8.3) is equivalent to finding the critical points of the Lagrangian

$$
    ℒ(\beta, \lambda)=\frac{1}{2} \mathop{\mathrm{SSE}}\nolimits(\beta)+\lambda^{\prime}\left(𝑹^{\prime} \beta-𝒄\right) \qquad (8.5)
$$

over $(\beta, \lambda)$ where $\lambda$ is an $s \times 1$ vector of Lagrange multipliers. The solution is a saddlepoint. The Lagrangian is minimized over $\beta$ while maximized over $\lambda$. The first-order conditions for the solution of (8.5) are

$$
    \frac{\partial}{\partial \beta} ℒ\left(\tilde{\beta} _ {\text {cls }}, \tilde{\lambda} _ {\text {cls }}\right)=-𝑿^{\prime} 𝒀+𝑿^{\prime} 𝑿 \tilde{\beta} _ {\text {cls }}+𝑹 \tilde{\lambda} _ {\text {cls }}=0 \qquad (8.6)
$$

and

$$
    \frac{\partial}{\partial \lambda} ℒ\left(\widetilde{\beta} _ {\text {cls }}, \widetilde{\lambda} _ {\text {cls }}\right)=𝑹^{\prime} \widetilde{\beta}-𝒄=0 . \qquad (8.7)
$$

Premultiplying (8.6) by $𝑹^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1}$ we obtain

$$
    -𝑹^{\prime} \widehat{\beta}+𝑹^{\prime} \widetilde{\beta} _ {\mathrm{cls}}+𝑹^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑹 \widetilde{\lambda} _ {\mathrm{cls}}=0
$$

where $\widehat{\beta}=\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝒀$ is the unrestricted least squares estimator. Imposing $𝑹^{\prime} \widetilde{\beta} _ {\text {cls }}-𝒄=0$ from (8.7) and solving for $\widetilde{\lambda} _ {\text {cls }}$ we find

$$
    \tilde{\lambda} _ {\mathrm{cls}}=\left[𝑹^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑹\right]^{-1}\left(𝑹^{\prime} \widehat{\beta}-𝒄\right) .
$$

Notice that $\left(𝑿^{\prime} 𝑿\right)^{-1}\gt0$ and $𝑹$ full rank imply that $𝑹^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑹\gt0$ and is hence invertible. (See Section A.10.)

**Note (printed slip).** The Lagrange multiplier dimension is printed as s × 1. The restriction has q components.

**Note (addendum).** Mathematical completion (global unique optimality without second-order heuristics): Assume $n \ge k \ge 1$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, and $\mathop{\mathrm{rank}}\nolimits(𝑹) = q \le k$. Then $𝑿^{\prime}𝑿 \gt 0$ implies $(𝑿^{\prime}𝑿)^{-1} \gt 0$, and full column rank $\mathop{\mathrm{rank}}\nolimits(𝑹) = q$ gives $𝑹^{\prime}(𝑿^{\prime}𝑿)^{-1}𝑹 \gt 0$ (`Theorem A.4`; Horn and Johnson (2012, Observation 7.1.8); if $\mathop{\mathrm{rank}}\nolimits(𝑹) \lt q$, $𝑹^{\prime}(𝑿^{\prime}𝑿)^{-1}𝑹$ is singular and (8.8) is undefined). Because the printed derivation checks only the stationary equations (8.6)–(8.7), we establish feasibility and unique global optimality algebraically: first, premultiplying (8.8) by $𝑹^{\prime}$ gives $𝑹^{\prime}\widetilde{\beta} _ {\mathrm{cls}} = 𝑹^{\prime}\widehat{\beta} _ {\mathrm{ols}} - [𝑹^{\prime}(𝑿^{\prime}𝑿)^{-1}𝑹][𝑹^{\prime}(𝑿^{\prime}𝑿)^{-1}𝑹]^{-1}(𝑹^{\prime}\widehat{\beta} _ {\mathrm{ols}} - 𝒄) = 𝒄$ (completing the check deferred to `Exercise 8.5`), and substituting $𝑿^{\prime}𝑿 = n\widehat{𝑸} _ {XX}$ cancels $n^{-1}$ against $n$ to yield (8.9). Second, using $𝒀 - 𝑿\beta = \widehat{𝒆} - 𝑿(\beta - \widehat{\beta} _ {\mathrm{ols}})$ with $𝑿^{\prime}\widehat{𝒆} = 0$ (`Theorem 3.1`) gives the exact quadratic identity $\mathop{\mathrm{SSE}}\nolimits(\beta) = \mathop{\mathrm{SSE}}\nolimits(\widehat{\beta} _ {\mathrm{ols}}) + (\beta - \widehat{\beta} _ {\mathrm{ols}})^{\prime}(𝑿^{\prime}𝑿)(\beta - \widehat{\beta} _ {\mathrm{ols}})$ for all $\beta \in ℝ^{k}$. For any feasible $\beta \in B$ ($𝑹^{\prime}\beta = 𝒄$, so $𝑹^{\prime}(\beta - \widetilde{\beta} _ {\mathrm{cls}}) = 0$), splitting $\beta - \widehat{\beta} _ {\mathrm{ols}} = (\beta - \widetilde{\beta} _ {\mathrm{cls}}) + (\widetilde{\beta} _ {\mathrm{cls}} - \widehat{\beta} _ {\mathrm{ols}})$ and using $(𝑿^{\prime}𝑿)(\widetilde{\beta} _ {\mathrm{cls}} - \widehat{\beta} _ {\mathrm{ols}}) = -𝑹\widetilde{\lambda} _ {\mathrm{cls}}$ eliminates the cross term $(\beta - \widetilde{\beta} _ {\mathrm{cls}})^{\prime}(𝑿^{\prime}𝑿)(\widetilde{\beta} _ {\mathrm{cls}} - \widehat{\beta} _ {\mathrm{ols}}) = -[(\beta - \widetilde{\beta} _ {\mathrm{cls}})^{\prime}𝑹]\widetilde{\lambda} _ {\mathrm{cls}} = 0$, yielding $\mathop{\mathrm{SSE}}\nolimits(\beta) = \mathop{\mathrm{SSE}}\nolimits(\widetilde{\beta} _ {\mathrm{cls}}) + (\beta - \widetilde{\beta} _ {\mathrm{cls}})^{\prime}(𝑿^{\prime}𝑿)(\beta - \widetilde{\beta} _ {\mathrm{cls}}) \ge \mathop{\mathrm{SSE}}\nolimits(\widetilde{\beta} _ {\mathrm{cls}})$ with equality iff $\beta = \widetilde{\beta} _ {\mathrm{cls}}$ (and $\mathop{\mathrm{SSE}}\nolimits(\widetilde{\beta} _ {\mathrm{cls}}) - \mathop{\mathrm{SSE}}\nolimits(\widehat{\beta} _ {\mathrm{ols}}) = (𝑹^{\prime}\widehat{\beta} _ {\mathrm{ols}} - 𝒄)^{\prime}[𝑹^{\prime}(𝑿^{\prime}𝑿)^{-1}𝑹]^{-1}(𝑹^{\prime}\widehat{\beta} _ {\mathrm{ols}} - 𝒄) \ge 0$), as well as the global saddle-point inequalities $ℒ(\widetilde{\beta} _ {\mathrm{cls}}, \lambda) = ℒ(\widetilde{\beta} _ {\mathrm{cls}}, \widetilde{\lambda} _ {\mathrm{cls}}) \le ℒ(\beta, \widetilde{\lambda} _ {\mathrm{cls}})$ for all $(\beta, \lambda) \in ℝ^{k} \times ℝ^{q}$.

**Note.** Section 8.2 derives the first-order conditions and solves for the multiplier immediately before substituting into the formula for CLS. Section 3.6 defines the hatted regressor second-moment matrix in (8.9) as the sample average of the regressor outer products. Section 8.2 Constrained Least Squares. Source passage: Ch_08/Ch_08.md, lines 105-117; proof lines 73-103; manuscript p. 198.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch08/FiniteSampleCLSAndMD.lean#L217-L278). Also: [`result_8_2_closed_form_cls_estimator_sse_gap`](../../../lean/Hansen_METRICS/Ch08/FiniteSampleCLSAndMD.lean#L1634-L1651)
