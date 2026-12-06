[Econometrics: records](../README.md) / [`ch02`](README.md)

### Result (2.27 coefficients of reverse regression)

**Depends on:** Definition (2.27 reverse regression), Result (2.26 regression slope in a stable population)

**Regime.** Simple bivariate population projections with the same means and variances in the stable population.

**Delivers.** The forward and reverse slopes both equal the correlation and the intercepts coincide.

**Statement.**
In any event, Galton's finding was that when the variables are standardized, the slope in both projections ( $Y$ on $X$, and $X$ on $Y$ ) equals the correlation and both equations exhibit regression to the mean. It is not a causal relation, but a natural feature of joint distributions.

**Referenced equations:**

$$
    Y=X \beta+\alpha+e \qquad (2.49)
$$

$$
    X=Y \beta^{\ast}+\alpha^{\ast}+e^{\ast} . \qquad (2.50)
$$

**Proof.**
In a stable population we find that

$$
    \begin{gathered}
    \beta^{\ast}=\mathop{\mathrm{corr}}\nolimits(X, Y)=\beta \cr
    \alpha^{\ast}=(1-\beta) \mu=\alpha
    \end{gathered}
$$

which are exactly the same as in the projection of $Y$ on $X$! The intercept and slope have exactly the same values in the forward and reverse projections! [This equality is not particularly imporant; it is an artifact of the assumption that $X$ and $Y$ have the same variances.]

While this algebraic discovery is quite simple, it is counter-intuitive. Instead, a common yet mistaken guess for the form of the reverse regression is to take the equation (2.49), divide through by $\beta$ and rewrite to find the equation

$$
    X=Y \frac{1}{\beta}-\frac{\alpha}{\beta}-\frac{1}{\beta} e \qquad (2.51)
$$

suggesting that the projection of $X$ on $Y$ should have a slope coefficient of $1 / \beta$ instead of $\beta$, and intercept of $-\alpha / \beta$ rather than $\alpha$. What went wrong? Equation (2.51) is perfectly valid because it is a simple manipulation of the valid equation (2.49). The trouble is that (2.51) is neither a CEF nor a linear projection. Inverting a projection (or CEF) does not yield a projection (or CEF). Instead, (2.50) is a valid projection, not (2.51).

**Note (addendum).** Mathematical completion: Assume $0 \lt \mathop{\mathrm{var}}\nolimits[X] \lt \infty$ and $0 \lt \mathop{\mathrm{var}}\nolimits[Y] \lt \infty$. In general (without equal variances), `Theorem 2.10` gives $\beta = \mathop{\mathrm{cov}}\nolimits(X, Y)/\mathop{\mathrm{var}}\nolimits[X]$ and $\beta^{\ast} = \mathop{\mathrm{cov}}\nolimits(X, Y)/\mathop{\mathrm{var}}\nolimits[Y] = \beta(\mathop{\mathrm{var}}\nolimits[X]/\mathop{\mathrm{var}}\nolimits[Y])$, so the product of the forward and reverse slopes satisfies $\beta\beta^{\ast} = \mathop{\mathrm{corr}}\nolimits(X, Y)^{2} \in [0, 1]$ (`hansen_2022_probabilitystatistics :: Theorem 4.12`)! Consequently, when ${\beta \ne 0}$ (required to divide by $\beta$ in (2.51)), the naive reciprocal $1/\beta$ equals the reverse projection slope $\beta^{\ast}$ if and only if $\mathop{\mathrm{corr}}\nolimits(X, Y)^{2} = 1$, i.e., $\mathop{\mathrm{var}}\nolimits[e] = 0$ ($Y = \alpha + \beta X$ $ℙ$-almost surely), and otherwise $\vert\beta^{\ast}\vert \lt \vert1/\beta\vert$. Explicitly, (2.51) fails to be the linear projection of $X$ on $(Y, 1)^{\prime}$ whenever $\mathop{\mathrm{var}}\nolimits[e] \gt 0$ because its rearranged error $\tilde{e} := -\beta^{-1}e$ violates regressor-error orthogonality: using $Y = X\beta + \alpha + e$ and $\mathop{\mathrm{cov}}\nolimits(X, e) = 0$, $\mathop{\mathrm{cov}}\nolimits(Y, -\beta^{-1}e) = -\beta^{-1}(\beta\mathop{\mathrm{cov}}\nolimits(X, e) + \mathop{\mathrm{var}}\nolimits[e]) = -\beta^{-1}\mathop{\mathrm{var}}\nolimits[e] \ne 0$.

**Note.** The text writes the reverse slope and intercept, then explains why algebraically inverting the original equation does not give the reverse projection. Section 2.27 Reverse Regression. Source passage: Ch_02/Ch_02.md, lines 1595-1595; proof lines 1576-1593; manuscript p. 46.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch02/LinearProjectionAndCIA.lean#L1636-L1695). Also: [`result_2_27_coefficients_reverse_regression_stable`](../../../lean/Hansen_METRICS/Ch02/LinearProjectionAndCIA.lean#L1697-L1737)
