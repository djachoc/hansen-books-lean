[Econometrics: records](../README.md) / [`ch29`](README.md)

### Result (29.4 Holder inequality)

**Depends on:** Definition (29.4 vector p-norms and 0-norm), Result (Hölder's Inequality B.11)

**Regime.** Deterministic; conformable real vectors with conjugate exponents 1/p + 1/q = 1 (including p = 1 and q = infinity).

**Delivers.** Upper bound on inner product &#124;a'b&#124; in terms of dual p- and q-norms.

**Statement.**
The following inequalities are useful. The Hölder inequality for ${1} / p+1 / q=1$ is

$$
    \left\vert a^{\prime} b\right\vert \leq\Vert a\Vert _ {p}\Vert b\Vert _ {q} . \qquad (29.1)
$$

The case $p=1$ and $q=\infty$ is

$$
    \left\vert a^{\prime} b\right\vert \leq\Vert a\Vert _ {1}\Vert b\Vert _ {\infty} . \qquad (29.2)
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of vector Hölder inequality): Assume $k \ge 1$, $a, b \in ℝ^{k}$, and extended real conjugate exponents $p, q \in [1, \infty]$ satisfying ${1}/p + 1/q = 1$ with $1/\infty := 0$ (`Real.inner_le_Lp_mul_Lq` in `Mathlib`; `Result (Hölder's Inequality B.11)`; Horn and Johnson (2012, Section 5.1)). *Case 1 (*$p = 1, q = \infty$ *or* $p = \infty, q = 1$): By `Result (Triangle Inequality B.1)` and $\vert b _ {j}\vert \le \max _ {1 \le \ell \le k} \vert b _ {\ell}\vert = \Vert b\Vert _ {\infty}$ for each $1 \le j \le k$, $\vert a^{\prime}b\vert = \vert\sum _ {j=1}^{k} a _ {j}b _ {j}\vert \le \sum _ {j=1}^{k} \vert a _ {j}\vert\thinspace\vert b _ {j}\vert \le (\sum _ {j=1}^{k} \vert a _ {j}\vert)\Vert b\Vert _ {\infty} = \Vert a\Vert _ {1}\Vert b\Vert _ {\infty}$, proving (29.2) (with dual sharpness $\sup _ {\Vert a\Vert _ {1} \le 1} \vert a^{\prime}b\vert = \Vert b\Vert _ {\infty}$, attained at $a = \mathop{\mathrm{sgn}}\nolimits(b _ {j^{\ast}})e _ {j^{\ast}}$ for $\vert b _ {j^{\ast}}\vert = \Vert b\Vert _ {\infty}$). *Case 2 (*$1 \lt p, q \lt \infty$): If $\Vert a\Vert _ {p} = 0$ or $\Vert b\Vert _ {q} = 0$, then $a = 0$ or $b = 0$ and $\vert a^{\prime}b\vert = 0 = \Vert a\Vert _ {p}\Vert b\Vert _ {q}$. If $\Vert a\Vert _ {p} \gt 0$ and $\Vert b\Vert _ {q} \gt 0$, set $\tilde{a} _ {j} := \vert a _ {j}\vert/\Vert a\Vert _ {p}$ and $\tilde{b} _ {j} := \vert b _ {j}\vert/\Vert b\Vert _ {q}$; applying Young's inequality (`Result (Geometric Mean Inequality B.4)`) with weights ${1}/p + 1/q = 1$ gives $\tilde{a} _ {j}\tilde{b} _ {j} = (\tilde{a} _ {j}^{p})^{1/p}(\tilde{b} _ {j}^{q})^{1/q} \le \tilde{a} _ {j}^{p}/p + \tilde{b} _ {j}^{q}/q$, and summing over $j = 1, \dots, k$ yields $(\Vert a\Vert _ {p}\Vert b\Vert _ {q})^{-1}\sum _ {j=1}^{k} \vert a _ {j}b _ {j}\vert \le \frac{1}{p}\sum _ {j=1}^{k} \tilde{a} _ {j}^{p} + \frac{1}{q}\sum _ {j=1}^{k} \tilde{b} _ {j}^{q} = \frac{1}{p} + \frac{1}{q} = 1$, whence $\vert a^{\prime}b\vert \le \sum _ {j=1}^{k} \vert a _ {j}b _ {j}\vert \le \Vert a\Vert _ {p}\Vert b\Vert _ {q}$. Conjugacy ${1}/p + 1/q = 1$ cannot be dropped: for $k = 2$, $a = b = (1, 1)^{\prime}$, and $p = q = 3$, $\vert a^{\prime}b\vert = 2 \gt 2^{2/3} = \Vert a\Vert _ {3}\Vert b\Vert _ {3}$.

**Note.** Section 29.4 p-norms. Source passage: Ch_29/Ch_29.md, lines 78-88; manuscript p. 924.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch29/VectorNorms.lean#L21-L35)
