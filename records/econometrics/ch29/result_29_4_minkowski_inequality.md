[Econometrics: records](../README.md) / [`ch29`](README.md)

### Result (29.4 Minkowski inequality)

**Depends on:** Definition (29.4 vector p-norms and 0-norm), Result (Minkowski's Inequality B.13)

**Regime.** Deterministic; conformable real vectors and p >= 1.

**Delivers.** Triangle inequality for the vector p-norm.

**Statement.**
The Minkowski inequality for $p \geq 1$ is

$$
    \Vert a+b\Vert _ {p} \leq\Vert a\Vert _ {p}+\Vert b\Vert _ {p} . \qquad (29.3)
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of vector Minkowski inequality): Assume $k \ge 1$, $a, b \in ℝ^{k}$, and $p \in [1, \infty]$ (`Real.Lp_add_le` in `Mathlib`; `Result (Minkowski's Inequality B.13)`; Horn and Johnson (2012, Eq. (B9))). For $p = 1$, summing $\vert a _ {j} + b _ {j}\vert \le \vert a _ {j}\vert + \vert b _ {j}\vert$ (`Result (Triangle Inequality B.1)`) over $1 \le j \le k$ gives $\Vert a + b\Vert _ {1} \le \Vert a\Vert _ {1} + \Vert b\Vert _ {1}$; for $p = \infty$, $\vert a _ {j} + b _ {j}\vert \le \Vert a\Vert _ {\infty} + \Vert b\Vert _ {\infty}$ for every $j$ gives $\Vert a + b\Vert _ {\infty} \le \Vert a\Vert _ {\infty} + \Vert b\Vert _ {\infty}$. For $1 \lt p \lt \infty$, if $\Vert a + b\Vert _ {p} = 0$ then (29.3) is trivial; otherwise $\Vert a + b\Vert _ {p} \gt 0$, and setting $q := p/(p - 1) \in (1, \infty)$ (${1}/p + 1/q = 1$, $(p - 1)q = p$) and $c _ {j} := \vert a _ {j} + b _ {j}\vert^{p-1}$ gives $\Vert c\Vert _ {q} = (\sum _ {j=1}^{k} \vert a _ {j} + b _ {j}\vert^{(p-1)q})^{1/q} = \Vert a + b\Vert _ {p}^{p-1} \gt 0$. Applying `Result (29.4 Holder inequality)` twice to $\vert a _ {j} + b _ {j}\vert^{p} \le \vert a _ {j}\vert c _ {j} + \vert b _ {j}\vert c _ {j}$ yields $\Vert a + b\Vert _ {p}^{p} \le \sum _ {j=1}^{k} \vert a _ {j}\vert c _ {j} + \sum _ {j=1}^{k} \vert b _ {j}\vert c _ {j} \le (\Vert a\Vert _ {p} + \Vert b\Vert _ {p})\Vert a + b\Vert _ {p}^{p-1}$, and dividing by $\Vert a + b\Vert _ {p}^{p-1} \gt 0$ proves (29.3); applying (29.3) to $(a - b) + b$ yields the reverse triangle inequality $\vert\Vert a\Vert _ {p} - \Vert b\Vert _ {p}\vert \le \Vert a - b\Vert _ {p}$. The restriction $p \ge 1$ is sharp: for $0 \lt p \lt 1$, $\Vert\cdot\Vert _ {p}$ violates subadditivity (at $k = 2, p = 1/2, a = (1, 0)^{\prime}, b = (0, 1)^{\prime}$, $\Vert a + b\Vert _ {1/2} = 4 \gt 2 = \Vert a\Vert _ {1/2} + \Vert b\Vert _ {1/2}$), making $p = 1$ (Lasso) the smallest exponent for which $\Vert\beta\Vert _ {p}$ is convex.

**Note.** Section 29.4 p-norms. Source passage: Ch_29/Ch_29.md, lines 90-94; manuscript p. 924.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch29/VectorNorms.lean#L37-L41)
