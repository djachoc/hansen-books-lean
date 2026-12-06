[Econometrics: records](../README.md) / [`ch02`](README.md)

### Result (2.26 regression slope in a stable population)

**Depends on:** Theorem 2.10, Result (Cauchy-Schwarz Inequality B.32)

**Regime.** Simple population projection with common means, equal positive finite variances, and degeneracy excluded as in the text.

**Delivers.** The slope is the correlation and is strictly less than one in the stated nondegenerate case.

**Statement.**
One of Galton's fundamental insights was to recognize that if the marginal distributions of $Y$ and $X$ are the same (e.g. the heights of children and parents in a stable environment) then the regression slope in a linear projection is always less than one.

**Referenced equations:**

$$
    \alpha=\mu _ {Y}-\mu _ {X}^{\prime} \beta \qquad (2.39)
$$

$$
    \beta=\mathop{\mathrm{var}}\nolimits[X]^{-1} \mathop{\mathrm{cov}}\nolimits(X, Y) . \qquad (2.40)
$$

$$
    𝔼\left\Vert X^{\prime} Y\right\Vert \leq\left(𝔼\Vert X\Vert^{2}\right)^{1 / 2}\left(𝔼\Vert Y\Vert^{2}\right)^{1 / 2} . \qquad (\text{B.32})
$$

**Proof.**
To be more precise, take the simple linear projection

$$
    Y=X \beta+\alpha+e \qquad (2.49)
$$

where $Y$ equals the height of the child and $X$ equals the height of the parent. Assume that $Y$ and $X$ have the same expectation so that $\mu _ {Y}=\mu _ {X}=\mu$. Then from (2.39) $\alpha=(1-\beta) \mu$ so we can write the linear projection (2.49) as

$$
    𝒫(Y \mid X)=(1-\beta) \mu+X \beta .
$$

This shows that the projected height of the child is a weighted average of the population expectation $\mu$ and the parent's height $X$ with weights $\beta$ and $1-\beta$. When the height distribution is stable across generations so that $\mathop{\mathrm{var}}\nolimits[Y]=\mathop{\mathrm{var}}\nolimits[X]$, then this slope is the simple correlation of $Y$ and $X$. Using (2.40)

$$
    \beta=\frac{\mathop{\mathrm{cov}}\nolimits(X, Y)}{\mathop{\mathrm{var}}\nolimits[X]}=\mathop{\mathrm{corr}}\nolimits(X, Y) .
$$

By the Cauchy-Schwarz inequality (B.32), $-1 \leq \mathop{\mathrm{corr}}\nolimits(X, Y) \leq 1$, with $\mathop{\mathrm{corr}}\nolimits(X, Y)=1$ only in the degenerate case $Y=X$. Thus if we exclude degeneracy, $\beta$ is strictly less than 1.

This means that on average, a child's height is more mediocre (closer to the population average) than the parent's.

**Note (printed slip).** The text calls the projected height a weighted average of μ and the parent's height X “with weights β and 1 − β”. In the display for the projection of Y on X, (1 − β)μ + Xβ, the weight on μ is 1 − β and the weight on X is β.

**Note (addendum).** Mathematical completion: Complementing the printed-slip note on the weights $1 - \beta$ and $\beta$, make the moment, non-degeneracy, and equality/shrinkage conditions exact: (1) Forming $\beta = \mathop{\mathrm{cov}}\nolimits(X, Y)/\mathop{\mathrm{var}}\nolimits[X] = \mathop{\mathrm{corr}}\nolimits(X, Y)$ (`Theorem 2.10` and `hansen_2022_probabilitystatistics :: Definition 4.13`) requires $0 \lt \mathop{\mathrm{var}}\nolimits[X] = \mathop{\mathrm{var}}\nolimits[Y] \lt \infty$. (2) By the equality condition in `Result (Cauchy-Schwarz Inequality B.32)` (`hansen_2022_probabilitystatistics :: Theorem 4.12`), for $0 \lt \mathop{\mathrm{var}}\nolimits[X], \mathop{\mathrm{var}}\nolimits[Y] \lt \infty$, $\mathop{\mathrm{corr}}\nolimits(X, Y) = 1 \iff Y - \mu _ {Y} = c(X - \mu _ {X})$ $ℙ$-almost surely for some $c \gt 0$; imposing $\mu _ {Y} = \mu _ {X} = \mu$ and $\mathop{\mathrm{var}}\nolimits[Y] = c^{2}\mathop{\mathrm{var}}\nolimits[X] = \mathop{\mathrm{var}}\nolimits[X] \gt 0$ forces $c = 1$, so $\beta = 1$ holds if and only if $Y = X$ $ℙ$*-almost surely* (not merely identically). (3) Excluding $Y = X$ $ℙ$-a.s. yields $\beta \in [-1, 1)$, whereas strict shrinkage $\vert 𝒫(Y \mid X) - \mu\vert = \vert\beta\vert\thinspace\vert X - \mu\vert \lt \vert X - \mu\vert$ toward $\mu$ (on $\lbrace X \ne \mu\rbrace$) additionally requires ${\vert\beta\vert \lt 1}$, excluding the perfect negative-correlation case $\beta = \mathop{\mathrm{corr}}\nolimits(X, Y) = -1$ ($Y = 2\mu - X$ $ℙ$-a.s., where $𝒫(Y \mid X) - \mu = -(X - \mu)$ preserves distance from $\mu$).

**Note.** Section 2.26 evaluates the intercept and slope and bounds the correlation using Cauchy–Schwarz. Section 2.26 Regression to the Mean. Source passage: Ch_02/Ch_02.md, lines 1523-1523; proof lines 1525-1545; manuscript p. 45.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch02/LinearProjectionAndCIA.lean#L1526-L1571). Also: [`result_2_26_regression_slope_stable_population_ge_neg_one`](../../../lean/Hansen_METRICS/Ch02/LinearProjectionAndCIA.lean#L1573-L1584)
