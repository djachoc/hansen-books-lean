[Econometrics: records](../README.md) / [`ch29`](README.md)

### Result (29.5 dual constrained ridge minimization)

**Depends on:** Definition (29.5 ridge regression estimator), Result (29.5 ridge as penalized least squares)

**Regime.** Deterministic; constrained least squares over beta'beta <= tau with tau > 0.

**Delivers.** Equivalence of 2-norm constrained least squares and ridge regression, plus the mapping between lambda and tau.

**Statement.**
Minimization subject to a penalty has a dual representation as constrained minimization. The latter is

$$
    \min _ {\beta^{\prime} \beta \leq \tau}(𝒀-𝑿 \beta)^{\prime}(𝒀-𝑿 \beta)
$$

The practical difference between the penalization and constraint problems is that in the first you specify the ridge parameter $\lambda$ while in the second you specify the constraint parameter $\tau$. They are connected because the values of $\lambda$ and $\tau$ satisfy the relationship

$$
    𝒀^{\prime} 𝑿\left(𝑿^{\prime} 𝑿+\lambda 𝑰 _ {p}\right)^{-1}\left(𝑿^{\prime} 𝑿+\lambda 𝑰 _ {p}\right)^{-1} 𝑿^{\prime} 𝒀=\tau .
$$

To find $\lambda$ given $\tau$ it is sufficient to (numerically) solve this equation.

**Referenced equations:**

$$
    -2 𝑿^{\prime}(𝒀-𝑿 \beta)+2 \lambda \beta=0 . \qquad (29.5)
$$

**Proof.**
for some ${\tau\gt0}$. To see the connection, the Lagrangian for the constrained problem is

$$
    \min _ {\beta}(𝒀-𝑿 \beta)^{\prime}(𝒀-𝑿 \beta)+\lambda\left(\beta^{\prime} \beta-\tau\right)
$$

where $\lambda$ is a Lagrange multiplier. The first order condition is (29.5) which is the same as the penalization problem. This shows that they have the same solution.

**Note (addendum).** Mathematical completion: Exact equivalence between the Ivanov ball-constrained problem $\min _ {\Vert\beta\Vert _ {2}^{2} \le \tau} \Vert 𝒀 - 𝑿\beta\Vert _ {2}^{2}$ (${\tau \gt 0}$) and penalized ridge regression with ${\lambda \gt 0}$ solving $\Vert\widehat{\beta} _ {\mathrm{ridge}}(\lambda)\Vert _ {2}^{2} = \tau$ requires the constraint to be strictly binding, namely $0 \lt \tau \lt \tau _ {\max} := \Vert\widehat{\beta} _ {\mathrm{ols}}^{\dagger}\Vert _ {2}^{2}$, where $\widehat{\beta} _ {\mathrm{ols}}^{\dagger} := 𝑿^{\dagger}𝒀$ is the $\text{minimum-}\ell _ {2}$-norm least squares solution. Because $\lbrace\beta \in ℝ^{p} : \Vert\beta\Vert _ {2}^{2} \le \tau\rbrace$ is convex, compact, and satisfies Slater's interiority condition at $\beta = 0$ (${0 \lt \tau}$), Karush–Kuhn–Tucker (KKT) theory (Boyd and Vandenberghe (2004, Section 5.5.3)) states that $\widehat{\beta}$ solves the constrained problem iff there exists ${\lambda \ge 0}$ such that $-2𝑿^{\prime}(𝒀 - 𝑿\widehat{\beta}) + 2\lambda\widehat{\beta} = 0$, $\Vert\widehat{\beta}\Vert _ {2}^{2} \le \tau$, and $\lambda(\Vert\widehat{\beta}\Vert _ {2}^{2} - \tau) = 0$. Writing $𝑿 = 𝑼𝑺𝑽^{\prime}$ with nonzero singular values $d _ {1}, \dots, d _ {r} \gt 0$ and $z _ {j} := 𝒖 _ {j}^{\prime}𝒀$, the norm-squared function $\phi(\lambda) := \Vert\widehat{\beta} _ {\mathrm{ridge}}(\lambda)\Vert _ {2}^{2} = \sum _ {j=1}^{r} \frac{d _ {j}^{2}z _ {j}^{2}}{(d _ {j}^{2} + \lambda)^{2}}$ is smooth and strictly decreasing on $(0, \infty)$ whenever $𝑿^{\prime}𝒀 \ne 0$, mapping $(0, \infty)$ bijectively onto $(0, \tau _ {\max})$. Thus if $0 \lt \tau \lt \tau _ {\max}$, there is a unique $\lambda(\tau) \gt 0$ solving $\phi(\lambda) = \tau$ and $\widehat{\beta} _ {\mathrm{ridge}}(\lambda(\tau))$ is the unique constrained minimizer; conversely, if $\tau \ge \tau _ {\max}$ (for instance whenever $𝑿^{\prime}𝒀 = 0$), the displayed equation $\phi(\lambda) = \tau$ has *no* root ${\lambda \gt 0}$—complementary slackness forces $\lambda = 0$, and $\widehat{\beta} _ {\mathrm{ols}}^{\dagger}$ (plus any $v \in \ker(𝑿)$ with $\Vert\widehat{\beta} _ {\mathrm{ols}}^{\dagger}\Vert _ {2}^{2} + \Vert v\Vert _ {2}^{2} \le \tau$) is optimal.

**Note.** The Lagrangian argument sits in the running text between the two parts of the statement. Section 29.5 Ridge Regression. Source passage: Ch_29/Ch_29.md, lines 148-152, 162-168; proof lines 154-160; manuscript p. 925-926.

**Note (references).** (1) Boyd, Stephen and Lieven Vandenberghe (2004): *Convex Optimization*, Cambridge University Press. · [DOI 10.1017/cbo9780511804441](https://doi.org/10.1017/cbo9780511804441) · [ISBN 0-521-83378-7](https://openlibrary.org/books/OL7765726M)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch29/Ridge.lean#L85-L115)
