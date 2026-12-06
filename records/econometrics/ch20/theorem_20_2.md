[Econometrics: records](../README.md) / [`ch20`](README.md)

### Theorem 20.2

**Depends on:** Definition (20.2 polynomial regression model), Definition (20.5 spline regression model and sieve basis), Definition (20.8 best uniform approximation error), Theorem 20.1, Definition 20.1

**Regime.** X has compact support S; m^{(alpha)}(x) uniformly continuous on S (alpha >= 0); polynomial basis or spline basis of order s >= alpha (implicitly uniform knot spacing as in Theorem 20.1), or alpha = 2 with linear spline basis; K -> infinity

**Delivers.** L2 projection error bound delta_K <= delta_K^* <= o(K^{-alpha}), and delta_K <= O(K^{-2}) for linear splines when m^{(2)} is uniformly continuous

**Statement.**
**Theorem 20.2** If $X$ has compact support $S$, for some ${\alpha \geq 0}$ $m^{(\alpha)}(x)$ is uniformly continuous on $S$, and $X _ {K}(x)$ is either a polynomial basis or a spline basis of order $s \geq \alpha$, then as $K \rightarrow \infty$

$$
    \delta _ {K} \leq \delta _ {K}^{\ast} \leq o\left(K^{-\alpha}\right) .
$$

Furthermore, if $m^{(2)}(x)$ is uniformly continuous on $S$ and $X _ {K}(x)$ is a linear spline basis, then $\delta _ {K} \leq O\left(K^{-2}\right)$.

**Proof.**
Assuming that $X$ has compact support $S$ the expected squared projection error satisfies

$$
    \begin{aligned}
    \delta _ {K} & =\left(\int _ {S}\left(m(x)-X _ {K}(x)^{\prime} \beta _ {K}\right)^{2} d F(x)\right)^{1 / 2} \cr
    & \leq\left(\int _ {S}\left(m(x)-X _ {K}(x)^{\prime} \beta _ {K}^{\ast}\right)^{2} d F(x)\right)^{1 / 2} \cr
    & \leq\left(\int _ {S} \delta _ {K}^{\ast 2} d F(x)\right)^{1 / 2} \cr
    & =\delta _ {K}^{\ast} .
    \end{aligned}
    \qquad (20.14)
$$

The first inequality holds because the projection coefficient $\beta _ {K}$ minimizes the expected squared projection error (see Section 2.25). The second inequality is the definition of $\delta _ {K}^{\ast}$. Combined with Theorem 20.1 we have established the following result.

**Note (addendum).** Mathematical completion: Implicitly inherits from `Theorem 20.1` that $S = [a, b]$ ($-\infty \lt a \lt b \lt \infty$) is a compact connected interval with $ℙ[X \in S] = 1$, $𝑸 _ {K} = 𝔼[X _ {K}X _ {K}^{\prime}] \gt 0$ so $\beta _ {K}$ in (20.3) is unique, and—for splines of degree $s$—that the $K - s - 1$ interior knots are uniformly spaced (or quasi-uniform, $\max _ {k}(\tau _ {k+1} - \tau _ {k}) = O(K^{-1}){}$), an assumption stated in `Theorem 20.1` and omitted in `Theorem 20.2` (without $\max _ {k}(\tau _ {k+1} - \tau _ {k}) \to 0$, e.g., if all knots lie in $[a, (a+b)/2]$ while $m(x) = (x - \frac{a+b}{2}) _ {+}^{s+1}$ and $X \sim U[a, b]$, $\delta _ {K}$ stays bounded away from ${0}$ for all $K$). In the proof's first inequality $\delta _ {K}^{2} \le \int _ {S}(m(x) - X _ {K}(x)^{\prime}\beta _ {K}^{\ast})^{2}\thinspace dF(x)$, $L^{2}(P _ {X})$ optimality follows algebraically from $m(X) - X _ {K}^{\prime}\beta _ {K}^{\ast} = r _ {K}(X) + X _ {K}^{\prime}(\beta _ {K} - \beta _ {K}^{\ast})$ and $𝔼[X _ {K}r _ {K}(X)] = 0$: taking expectations gives $𝔼[(m(X) - X _ {K}^{\prime}\beta _ {K}^{\ast})^{2}] = \delta _ {K}^{2} + (\beta _ {K} - \beta _ {K}^{\ast})^{\prime}𝑸 _ {K}(\beta _ {K} - \beta _ {K}^{\ast}) \ge \delta _ {K}^{2}$ (`Result (2.18 projection error orthogonality)`), while the second inequality uses $\int _ {S} dF(x) = 1$ to bound $\int _ {S}(m(x) - X _ {K}(x)^{\prime}\beta _ {K}^{\ast})^{2}\thinspace dF(x) \le (\delta _ {K}^{\ast})^{2}$ (taking $\beta _ {K}^{\ast} = \beta _ {K}^{\infty}$, the minimax-attaining vector from `Definition (20.8 best uniform approximation error)`, avoids an extra $\varepsilon$-infimum step).

**Note.** The proof appears in the running text immediately preceding the theorem box, deriving $\delta _ K \leq \delta _ K^\ast$ in (20.14) from $L^2$ optimality of the projection coefficient $\beta _ K$ and combining with Theorem 20.1. Section 20.8 Stone-Weierstrass and Jackson Approximation Theory. Source passage: Ch_20/Ch_20.md, lines 356-362; proof lines 342-354; manuscript p. 717.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch20/SeriesProjections.lean#L245-L275). Also: [`theorem_20_2_linear_spline_uniform`](../../../lean/Hansen_METRICS/Ch20/SeriesSplineAndFunctionalForms.lean#L16-L31), [`theorem_20_2_linear_spline`](../../../lean/Hansen_METRICS/Ch20/SeriesSplineAndFunctionalForms.lean#L33-L49), [`theorem_20_2_polynomial_continuous`](../../../lean/Hansen_METRICS/Ch20/SeriesSplineAndFunctionalForms.lean#L51-L70)
