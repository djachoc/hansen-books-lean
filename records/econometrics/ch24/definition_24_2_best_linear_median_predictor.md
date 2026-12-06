[Econometrics: records](../README.md) / [`ch24`](README.md)

### Definition (24.2 best linear median predictor)

**Depends on:** Definition (24.2 linear median regression model), Definition (24.2 sign function)

**Statement.**
In applications the linear assumption $X^{\prime} \beta$ is unlikely to be valid except in a saturated dummy variable regression. Thus in practice we should view a linear model as a useful approximation rather than a literal truth. To allow the model to be an approximation we define the coefficient $\beta$ as the **best linear median predictor**

$$
    \beta \stackrel{\text { def }}{=} \underset{b}{\mathop{\mathrm{argmin}}\nolimits} 𝔼\left\vert Y-X^{\prime} b\right\vert . \qquad (24.7)
$$

This equals the true conditional median coefficient when the conditional median is linear, but is defined for general distributions satisfying $E\vert Y\vert\lt\infty$. The first order condition for minimization implies that

$$
    𝔼[X \mathop{\mathrm{sgn}}\nolimits(e)]=0 . \qquad (24.8)
$$

**Note (addendum).** Mathematical completion: Three conditions govern well-posedness of (24.7)–(24.8): (1) *Finiteness*: $M(b) := 𝔼\vert Y - X^{\prime}b\vert \lt \infty$ for all $b \in ℝ^{k}$ requires $𝔼\Vert X\Vert \lt \infty$ in addition to $𝔼\vert Y\vert \lt \infty$ (via $\vert Y - X^{\prime}b\vert \le \vert Y\vert + \Vert X\Vert\Vert b\Vert$). (2) *Existence on* $ℝ^{k}$: When $X$ is non-collinear ($ℙ[X^{\prime}u = 0] \lt 1$ for all $u \in 𝕊^{k-1}$), continuity of $u \mapsto 𝔼\vert X^{\prime}u\vert$ on the compact unit sphere $𝕊^{k-1}$ gives $c _ {0} := \inf _ {\Vert u\Vert=1}𝔼\vert X^{\prime}u\vert \gt 0$, so $M(b) \ge c _ {0}\Vert b\Vert - 𝔼\vert Y\vert \to +\infty$ as $\Vert b\Vert \to \infty$ (coercivity), guaranteeing a nonempty compact minimizer set. (3) *First-order condition (24.8)*: Exact equality $𝔼[X\mathop{\mathrm{sgn}}\nolimits(e)] = 0$ additionally requires $ℙ[Y = X^{\prime}\beta] = 0$ (no probability mass on the fitted hyperplane, so $b \mapsto \vert Y - X^{\prime}b\vert$ is a.s. differentiable at $\beta$ with integrable envelope $\Vert X\Vert$); if $ℙ[e = 0] \gt 0$, only the convex subgradient inclusion $0 \in \lbrace-𝔼[X(\mathop{\mathrm{sgn}}\nolimits(e) + V\mathbb{1}\lbrace e = 0\rbrace)] : \vert V\vert \le 1 \text{ measurable}\rbrace$ holds (counterexample: $X \equiv 1$ and $ℙ[Y = 0] = 0.6, ℙ[Y = 1] = 0.4$ has unique minimizer $\beta = 0$, yet $𝔼[X\mathop{\mathrm{sgn}}\nolimits(Y - \beta)] = 0.4 \ne 0$).

**Note.** Here $e = Y - X'\beta$ denotes the error relative to the best linear median predictor. Section 24.2 Median Regression. Source passage: Ch_24/Ch_24.md, lines 94-104; manuscript p. 791.
