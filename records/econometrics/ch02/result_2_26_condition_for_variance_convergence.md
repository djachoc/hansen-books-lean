[Econometrics: records](../README.md) / [`ch02`](README.md)

### Result (2.26 condition for variance convergence)

**Depends on:** Definition (2.18 linear projection model), Theorem 2.9

**Regime.** Simple population projection with positive regressor variance and finite second moments.

**Delivers.** Necessary and sufficient condition for outcome variance to be below regressor variance.

**Statement.**
Then $\mathop{\mathrm{var}}\nolimits[Y]\lt\mathop{\mathrm{var}}\nolimits[X]$ if and only if

$$
    \beta^{2}\lt1-\frac{\mathop{\mathrm{var}}\nolimits[e]}{\mathop{\mathrm{var}}\nolimits[X]}
$$

which is not implied by the simple condition ${\vert\beta\vert\lt1}$.

**Referenced equations:**

$$
    Y=X \beta+\alpha+e \qquad (2.49)
$$

**Proof.**
Another way of seeing this is to examine the conditions for convergence in the context of equation (2.49). Since $X$ and $e$ are uncorrelated, it follows that

$$
    \mathop{\mathrm{var}}\nolimits[Y]=\beta^{2} \mathop{\mathrm{var}}\nolimits[X]+\mathop{\mathrm{var}}\nolimits[e] .
$$

**Note (addendum).** Mathematical completion: Assume $𝔼[Y^{2}] \lt \infty$ and $0 \lt \mathop{\mathrm{var}}\nolimits[X] \lt \infty$, so `Theorem 2.10` and `Result (2.18 mean-zero projection error with a constant)` give $𝔼[e] = 0$, $\mathop{\mathrm{cov}}\nolimits(X, e) = 0$, and (`hansen_2022_probabilitystatistics :: Theorem 4.10`) $\mathop{\mathrm{var}}\nolimits[Y] = \mathop{\mathrm{var}}\nolimits[X\beta + \alpha] + \mathop{\mathrm{var}}\nolimits[e] = \beta^{2}\mathop{\mathrm{var}}\nolimits[X] + \mathop{\mathrm{var}}\nolimits[e]$; dividing by $\mathop{\mathrm{var}}\nolimits[X] \gt 0$ yields $\mathop{\mathrm{var}}\nolimits[Y] \lt \mathop{\mathrm{var}}\nolimits[X] \iff \beta^{2} \lt 1 - \mathop{\mathrm{var}}\nolimits[e]/\mathop{\mathrm{var}}\nolimits[X]$ (equivalently, when $\mathop{\mathrm{var}}\nolimits[Y] \gt 0$ and $\mathop{\mathrm{cov}}\nolimits(X, Y) \neq 0$, $\beta^{2} \lt \mathop{\mathrm{corr}}\nolimits(X, Y)^{2}$ since $\mathop{\mathrm{var}}\nolimits[e] = (1 - \mathop{\mathrm{corr}}\nolimits(X, Y)^{2})\mathop{\mathrm{var}}\nolimits[Y]$). Explicit counterexample showing ${\vert\beta\vert \lt 1}$ is even compatible with *diverging* variance $\mathop{\mathrm{var}}\nolimits[Y] \gt \mathop{\mathrm{var}}\nolimits[X]$: if $X \sim \mathrm{N}(0, 1)$ and $e \sim \mathrm{N}(0, 3)$ are independent with $Y = \frac{1}{2}X + e$, then $\vert\beta\vert = \frac{1}{2} \lt 1$ yet $\mathop{\mathrm{var}}\nolimits[Y] = \frac{1}{4} + 3 = \frac{13}{4} \gt 1 = \mathop{\mathrm{var}}\nolimits[X]$.

**Note.** The text uses orthogonality of the projection error to decompose the outcome variance. Section 2.26 Regression to the Mean. Source passage: Ch_02/Ch_02.md, lines 1555-1561; proof lines 1549-1553; manuscript p. 45.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch02/LinearProjectionAndCIA.lean#L1586-L1634)
