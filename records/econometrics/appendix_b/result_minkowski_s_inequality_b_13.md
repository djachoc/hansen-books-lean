[Econometrics: records](../README.md) / [`appendix_b`](README.md)

### Result (Minkowski's Inequality B.13)

**Depends on:** Result (Triangle Inequality B.1), Result (Hölder's Inequality B.11)

**Regime.** deterministic; m x 1 vectors a and b; exponent p >= 1

**Delivers.** triangle inequality for the vector ell_p norm &#124;&#124;a + b&#124;&#124;\_p <= &#124;&#124;a&#124;&#124;\_p + &#124;&#124;b&#124;&#124;\_p

**Statement.**
**Minkowski's Inequality**. For any $m \times 1$ vectors $𝒂$ and $𝒃$, and any $p \geq 1$,

$$
    \Vert 𝒂+𝒃\Vert _ {p} \leq\Vert 𝒂\Vert _ {p}+\Vert 𝒃\Vert _ {p} . \qquad (\text{B.13})
$$

**Referenced equations:**

$$
    \left\vert\sum _ {j=1}^{m} x _ {j}\right\vert \leq \sum _ {j=1}^{m}\left\vert x _ {j}\right\vert . \qquad (\text{B.1})
$$

$$
    \left\vert 𝒂^{\prime} 𝒃\right\vert \leq\Vert 𝒂\Vert _ {p}\Vert 𝒃\Vert _ {q} . \qquad (\text{B.11})
$$

**Proof.**
**Proof of Minkowski's Inequality (B.13)**. Set $q=p /(p-1)$ so that ${1} / p+1 / q=1$. Using the triangle inequality for real numbers (B.1) and two applications of Hölder's inequality (B.11)

$$
    \begin{aligned}
    \Vert 𝒂+𝒃\Vert _ {p}^{p} & =\sum _ {j=1}^{m}\left\vert a _ {j}+b _ {j}\right\vert^{p} \cr
    & =\sum _ {j=1}^{m}\left\vert a _ {j}+b _ {j}\right\vert\left\vert a _ {j}+b _ {j}\right\vert^{p-1} \cr
    & \leq \sum _ {j=1}^{m}\left\vert a _ {j}\right\vert\left\vert a _ {j}+b _ {j}\right\vert^{p-1}+\sum _ {j=1}^{m}\left\vert b _ {j}\right\vert\left\vert a _ {j}+b _ {j}\right\vert^{p-1} \cr
    & \leq\Vert 𝒂\Vert _ {p}\left(\sum _ {j=1}^{m}\left\vert a _ {j}+b _ {j}\right\vert^{(p-1) q}\right)^{1 / q}+\Vert 𝒃\Vert _ {p}\left(\sum _ {j=1}^{m}\left\vert a _ {j}+b _ {j}\right\vert^{(p-1) q}\right)^{1 / q} \cr
    & =\left(\Vert 𝒂\Vert _ {p}+\Vert 𝒃\Vert _ {p}\right)\Vert 𝒂+𝒃\Vert _ {p}^{p-1} .
    \end{aligned}
$$

Solving, we find (B.13).

**Note (addendum).** Mathematical completion: Assume $m \ge 1$, $𝒂, 𝒃 \in ℝ^{m}$, and $1 \le p \lt \infty$ (`Real.Lp_add_le` in `Mathlib`; Horn and Johnson (2012, Eq. (B9))). Two edge cases in the printed proof require separate handling: (i) when $p = 1$, $q = p/(p-1)$ is undefined, and (B.13) instead follows directly by summing $\vert a _ {j} + b _ {j}\vert \le \vert a _ {j}\vert + \vert b _ {j}\vert$ (`Result (Triangle Inequality B.1)`) over $j = 1, \dots, m$; (ii) when $1 \lt p \lt \infty$, solving $\Vert 𝒂 + 𝒃\Vert _ {p}^{p} \le (\Vert 𝒂\Vert _ {p} + \Vert 𝒃\Vert _ {p})\Vert 𝒂 + 𝒃\Vert _ {p}^{p-1}$ divides by $\Vert 𝒂 + 𝒃\Vert _ {p}^{p-1}$, so one first observes that if $\Vert 𝒂 + 𝒃\Vert _ {p} = 0$ then $0 \le \Vert 𝒂\Vert _ {p} + \Vert 𝒃\Vert _ {p}$ is immediate, and otherwise $\Vert 𝒂 + 𝒃\Vert _ {p}^{p-1} \gt 0$ permits division (noting $(p - 1)q = p$ so $(\sum _ {j=1}^{m} \vert a _ {j} + b _ {j}\vert^{(p-1)q})^{1/q} = \Vert 𝒂 + 𝒃\Vert _ {p}^{p-1}$). The $p = \infty$ counterpart $\max _ {j}\vert a _ {j} + b _ {j}\vert \le \max _ {j}\vert a _ {j}\vert + \max _ {j}\vert b _ {j}\vert$ also holds, whereas $p \ge 1$ cannot be relaxed to $0 \lt p \lt 1$: for $m = 2$, $p = 1/2$, $𝒂 = (1, 0)^{\prime}$, and $𝒃 = (0, 1)^{\prime}$, $\Vert 𝒂 + 𝒃\Vert _ {1/2} = 4 \gt 2 = \Vert 𝒂\Vert _ {1/2} + \Vert 𝒃\Vert _ {1/2}$.

**Note.** Section B.2 Inequalities for Vectors. Source passage: Appendix_B/Appendix_B.md, lines 87-91; proof lines 428-440; manuscript p. 980.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L420-L427). Also: [`result_minkowski_s_inequality_b_top`](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L429-L436)
