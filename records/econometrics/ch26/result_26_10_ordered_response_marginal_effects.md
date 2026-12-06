[Econometrics: records](../README.md) / [`ch26`](README.md)

### Result (26.10 ordered response marginal effects)

**Depends on:** Definition (26.10 ordered response probit and logit)

**Regime.** Ordered response model U^* = X'beta + varepsilon with varepsilon &#124; X ~ G differentiable with density g, ordered thresholds alpha_0 = -infty < alpha_1 < ... < alpha\_{J-1} < alpha_J = infty.

**Delivers.** Response probabilities P_j(x) = G(alpha_j - x'beta) - G(alpha\_{j-1} - x'beta), cumulative probabilities G(alpha_j - x'beta), and marginal effects with respect to x.

**Statement.**
The marginal effects are

$$
    \frac{\partial}{\partial x} P _ {j}(x)=\beta\left(g\left(\alpha _ {j-1}-x^{\prime} \beta\right)-g\left(\alpha _ {j}-x^{\prime} \beta\right)\right)
$$

and marginal cumulative effects are

$$
    \frac{\partial}{\partial x} ℙ[Y \leq j \mid X=x]=-\beta g\left(\alpha _ {j}-x^{\prime} \beta\right) .
$$

**Proof.**
The response probabilities are

$$
    \begin{aligned}
    P _ {j}(x) & =ℙ[Y=j \mid X=x] \cr
    & =ℙ\left[\alpha _ {j-1}\lt U^{\ast} \leq \alpha _ {j} \mid X=x\right] \cr
    & =ℙ\left[\alpha _ {j-1}-X^{\prime} \beta\lt\varepsilon \leq \alpha _ {j}-X^{\prime} \beta \mid X=x\right] \cr
    & =G\left(\alpha _ {j}-x^{\prime} \beta\right)-G\left(\alpha _ {j-1}-x^{\prime} \beta\right) .
    \end{aligned}
$$

It may be easier to interpret the cumulative response probabilities

$$
    ℙ[Y \leq j \mid X=x]=G\left(\alpha _ {j}-x^{\prime} \beta\right) .
$$

**Note (addendum).** Mathematical completion: Require conditional independence $\varepsilon \mid X \sim G$ (not merely unconditional $\varepsilon \sim G$: if $\varepsilon \mid X \sim \mathrm{N}(0, \sigma^{2}(X))$ is conditionally heteroskedastic, $P _ {j}(x) = \Phi((\alpha _ {j} - x'\beta)/\sigma(x)) - \Phi((\alpha _ {j-1} - x'\beta)/\sigma(x))$ acquires additional $\nabla _ {x}\sigma(x)$ terms and both formulas fail) and differentiability of $G$ on $ℝ$ with $G' = g \gt 0$ and boundary conventions $G(-\infty) = 0$, $G(+\infty) = 1$, and $g(-\infty) := g(+\infty) := 0$ (conventions for the extreme categories, not limit requirements: the probability formulas hold for any $G$, and the derivative formulas need only differentiability of $G$ at $\alpha _ {j-1} - x'\beta$ and $\alpha _ {j} - x'\beta$; $g \gt 0$ is used only for the strict sign statements below). At the two extreme categories, $\frac{\partial}{\partial x}P _ {1}(x) = -\beta g(\alpha _ {1} - x'\beta)$ and $\frac{\partial}{\partial x}P _ {J}(x) = +\beta g(\alpha _ {J-1} - x'\beta)$ have unambiguous opposite and identical signs to $\beta$ (and $\frac{\partial}{\partial x}ℙ[Y \gt j \mid X = x] = \beta g(\alpha _ {j} - x'\beta)$ implies first-order stochastic dominance shifts in $x'\beta$), with telescoping sum $\sum _ {j=1}^{J}\frac{\partial}{\partial x}P _ {j}(x) = 0$. By contrast, for every *interior* category $2 \le j \le J - 1$ ($J \ge 3$), the sign of $\frac{\partial}{\partial x _ {m}}P _ {j}(x) = \beta _ {m}\bigl(g(\alpha _ {j-1} - x'\beta) - g(\alpha _ {j} - x'\beta)\bigr)$ is *ambiguous* and reverses across $x$: when $g$ is symmetric and strictly unimodal about ${0}$ (as for $\phi$ and $\Lambda(1 - \Lambda)$, where $g(u)$ decreases strictly in $\vert u\vert$), $\alpha _ {j-1} - x'\beta \lt \alpha _ {j} - x'\beta$ implies $g(\alpha _ {j-1} - x'\beta) - g(\alpha _ {j} - x'\beta) \gtrless 0 \iff \vert\alpha _ {j-1} - x'\beta\vert \lessgtr \vert\alpha _ {j} - x'\beta\vert \iff x'\beta \lessgtr \frac{\alpha _ {j-1} + \alpha _ {j}}{2}$ (for $a \lt b$, $\vert a\vert \lt \vert b\vert \iff a + b \gt 0$), so for $\beta _ {m} \gt 0$, $\frac{\partial}{\partial x _ {m}}P _ {j}(x)$ is positive when $x'\beta \lt \frac{\alpha _ {j-1} + \alpha _ {j}}{2}$, zero at $x'\beta = \frac{\alpha _ {j-1} + \alpha _ {j}}{2}$, and negative when $x'\beta \gt \frac{\alpha _ {j-1} + \alpha _ {j}}{2}$.

**Note.** Section 26.10 derives the response and cumulative response probabilities immediately before differentiating them with respect to x. Section 26.10 Ordered Response. Source passage: Ch_26/Ch_26.md, lines 530-540; proof lines 513-528; manuscript p. 844.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch26/OrderedAndPoissonCore.lean#L16-L47)
