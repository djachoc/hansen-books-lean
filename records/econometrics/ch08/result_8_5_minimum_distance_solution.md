[Econometrics: records](../README.md) / [`ch08`](README.md)

### Result (8.5 minimum distance solution)

**Depends on:** Definition (8.5 minimum distance estimator), Exercise 8.10

**Regime.** deterministic sample algebra with the indicated inverses, no moment condition, positive definite weight and full-column-rank constraint matrix

**Delivers.** Closed-form multiplier and constrained minimum distance coefficient estimates.

**Statement.**
We can solve for $\widetilde{\beta} _ {\text {md }}$ explicitly by the method of Lagrange multipliers. The Lagrangian is

$$
    ℒ(\beta, \lambda)=\frac{1}{2} J(\beta, \widehat{𝑾})+\lambda^{\prime}\left(𝑹^{\prime} \beta-𝒄\right) .
$$

The solution to the pair of first order conditions is

$$
    \begin{aligned}
    & \widetilde{\lambda} _ {\mathrm{md}}=n\left(𝑹^{\prime} \widehat{𝑾}^{-1} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\boldsymbol{\beta}}-𝒄\right)  \qquad (8.22)
    \end{aligned}
$$

$$
    \begin{aligned}
    & \widetilde{\beta} _ {\mathrm{md}}=\widehat{\boldsymbol{\beta}}-\widehat{𝑾}^{-1} 𝑹\left(𝑹^{\prime} \widehat{𝑾}^{-1} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta}-𝒄\right) . \qquad (8.23)
    \end{aligned}
$$

**Proof.** Not proved in source. The book says: "(See Exercise 8.10.)"

**Note (addendum).** Mathematical completion (omitted proof of (8.22)–(8.23) and global optimality): Assume $n \gt 0$, $\widehat{\beta} \in ℝ^{k}$, symmetric positive definite $\widehat{𝑾} \in ℝ^{k \times k}$ ($\widehat{𝑾} \gt 0$, so $\widehat{𝑾}^{-1} \gt 0$), and $𝑹 \in ℝ^{k \times q}$ with $\mathop{\mathrm{rank}}\nolimits(𝑹) = q \le k$, which ensures $𝑹^{\prime}\widehat{𝑾}^{-1}𝑹 \gt 0$ is nonsingular (`Theorem A.4`; Horn and Johnson (2012, Observation 7.1.8)). Differentiating $ℒ(\beta, \lambda) = \frac{n}{2}(\widehat{\beta} - \beta)^{\prime}\widehat{𝑾}(\widehat{\beta} - \beta) + \lambda^{\prime}(𝑹^{\prime}\beta - 𝒄)$ gives the first-order conditions $\frac{\partial ℒ}{\partial\beta}(\widetilde{\beta} _ {\mathrm{md}}, \widetilde{\lambda} _ {\mathrm{md}}) = -n\widehat{𝑾}(\widehat{\beta} - \widetilde{\beta} _ {\mathrm{md}}) + 𝑹\widetilde{\lambda} _ {\mathrm{md}} = 0$ and $\frac{\partial ℒ}{\partial\lambda}(\widetilde{\beta} _ {\mathrm{md}}, \widetilde{\lambda} _ {\mathrm{md}}) = 𝑹^{\prime}\widetilde{\beta} _ {\mathrm{md}} - 𝒄 = 0$. Solving the first equation for $\widehat{\beta} - \widetilde{\beta} _ {\mathrm{md}} = n^{-1}\widehat{𝑾}^{-1}𝑹\widetilde{\lambda} _ {\mathrm{md}}$, premultiplying by $𝑹^{\prime}$, and imposing $𝑹^{\prime}\widetilde{\beta} _ {\mathrm{md}} = 𝒄$ yields $𝑹^{\prime}\widehat{\beta} - 𝒄 = n^{-1}(𝑹^{\prime}\widehat{𝑾}^{-1}𝑹)\widetilde{\lambda} _ {\mathrm{md}}$, giving (8.22) $\widetilde{\lambda} _ {\mathrm{md}} = n(𝑹^{\prime}\widehat{𝑾}^{-1}𝑹)^{-1}(𝑹^{\prime}\widehat{\beta} - 𝒄)$ and, upon back-substitution, (8.23). To prove unique global optimality over $B = \lbrace\beta : 𝑹^{\prime}\beta = 𝒄\rbrace$ without second-order calculus, take any $\beta \in B$: since $𝑹^{\prime}(\widetilde{\beta} _ {\mathrm{md}} - \beta) = 0$, we have $(\widetilde{\beta} _ {\mathrm{md}} - \beta)^{\prime}\widehat{𝑾}(\widehat{\beta} - \widetilde{\beta} _ {\mathrm{md}}) = n^{-1}[(\widetilde{\beta} _ {\mathrm{md}} - \beta)^{\prime}𝑹]\widetilde{\lambda} _ {\mathrm{md}} = 0$, so expanding $\widehat{\beta} - \beta = (\widehat{\beta} - \widetilde{\beta} _ {\mathrm{md}}) + (\widetilde{\beta} _ {\mathrm{md}} - \beta)$ yields $J(\beta) = J(\widetilde{\beta} _ {\mathrm{md}}) + n(\beta - \widetilde{\beta} _ {\mathrm{md}})^{\prime}\widehat{𝑾}(\beta - \widetilde{\beta} _ {\mathrm{md}}) \ge J(\widetilde{\beta} _ {\mathrm{md}})$ with equality iff $\beta = \widetilde{\beta} _ {\mathrm{md}}$, and minimized criterion value $J(\widetilde{\beta} _ {\mathrm{md}}) = n(𝑹^{\prime}\widehat{\beta} - 𝒄)^{\prime}(𝑹^{\prime}\widehat{𝑾}^{-1}𝑹)^{-1}(𝑹^{\prime}\widehat{\beta} - 𝒄)$.

**Note.** The book gives the Lagrangian and defers verification of its solution to Exercise 8.10, which is marked UNVERIFIED (an exercise posed without a solution). Section 8.5 Minimum Distance. Source passage: Ch_08/Ch_08.md, lines 367-385; manuscript p. 203.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch08/FiniteSampleCLSAndMD.lean#L1539-L1601). Also: [`result_8_5_minimum_distance_solution_value`](../../../lean/Hansen_METRICS/Ch08/FiniteSampleCLSAndMD.lean#L1603-L1632)
