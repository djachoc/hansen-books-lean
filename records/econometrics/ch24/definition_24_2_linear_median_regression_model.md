[Econometrics: records](../README.md) / [`ch24`](README.md)

### Definition (24.2 linear median regression model)

**Depends on:** Definition 24.1, Definition (24.2 median regression model)

**Statement.**
We call $m(x)$ the **median regression function**. In general it can take any shape. However, for practical convenience we focus on models which are linear in parameters $m(x)=x^{\prime} \beta$. (This is not fundamentally restrictive as it allows series approximations.) This gives rise to the **linear median regression model**:

$$
    \begin{aligned}
    Y & =X^{\prime} \beta+e  \qquad (24.1)\cr
    \mathop{\mathrm{med}}\nolimits[e \mid X] & =0 .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Point identification of $\beta \in ℝ^{k}$ from the conditional median restriction $\mathop{\mathrm{med}}\nolimits[Y \mid X] = X^{\prime}\beta$ ($P _ {X}$-a.s.) requires two conditions: (1) ${0}$ is the unique conditional median of $e$ given $X$ with positive probability across linearly independent regressor directions—for instance, $F _ {e \mid X}(-\varepsilon \mid X) \lt 0.5 \lt F _ {e \mid X}(\varepsilon \mid X)$ for all ${\varepsilon \gt 0}$ $P _ {X}$-a.s.—so $m(X) = X^{\prime}\beta$ is uniquely pinned down $P _ {X}$-a.s., and (2) no-collinearity of $X$, i.e. $ℙ[X^{\prime}d = 0] \lt 1$ for every $d \in ℝ^{k} \setminus \lbrace0\rbrace$ (implied by $𝔼[XX^{\prime}] \gt 0$ when $𝔼\Vert X\Vert^{2} \lt \infty$, though no moments of $(Y, X)$ are needed for distributional identification itself).

**Note.** Section 24.2 Median Regression. Source passage: Ch_24/Ch_24.md, lines 34-41; manuscript p. 790.
