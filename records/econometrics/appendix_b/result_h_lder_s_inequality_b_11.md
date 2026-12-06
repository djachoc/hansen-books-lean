[Econometrics: records](../README.md) / [`appendix_b`](README.md)

### Result (Hölder's Inequality B.11)

**Depends on:** Result (Geometric Mean Inequality B.4), Result (Triangle Inequality B.1)

**Regime.** deterministic; conjugate exponents p > 1 and q > 1 with 1/p + 1/q = 1; m x 1 vectors a and b

**Delivers.** Hölder bound &#124;a'b&#124; <= &#124;&#124;a&#124;&#124;\_p &#124;&#124;b&#124;&#124;\_q for inner products of vectors

**Statement.**
**Hölder's Inequality**. If $p\gt1, q\gt1$, and ${1} / p+1 / q=1$, then for any $m \times 1$ vectors $𝒂$ and $𝒃$,

$$
    \left\vert 𝒂^{\prime} 𝒃\right\vert \leq\Vert 𝒂\Vert _ {p}\Vert 𝒃\Vert _ {q} . \qquad (\text{B.11})
$$

**Referenced equations:**

$$
    \left\vert\sum _ {j=1}^{m} x _ {j}\right\vert \leq \sum _ {j=1}^{m}\left\vert x _ {j}\right\vert . \qquad (\text{B.1})
$$

$$
    x _ {1}^{a _ {1}} x _ {2}^{a _ {2}} \cdots x _ {m}^{a _ {m}} \leq \sum _ {j=1}^{m} a _ {j} x _ {j} . \qquad (\text{B.4})
$$

**Proof.**
**Proof of Hölder's Inequality (B.11)**. Without loss of generality assume $\sum _ {j=1}^{m}\left\vert a _ {j}\right\vert^{p}=\Vert 𝒂\Vert _ {p}^{p}=1$ and $\sum _ {j=1}^{m}\left\vert b _ {j}\right\vert^{q}=\Vert 𝒃\Vert _ {q}^{q}=1$. By the geometric mean inequality (B.4)

$$
    \left\vert a _ {j} b _ {j}\right\vert \leq\left\vert a _ {j}\right\vert\left\vert b _ {j}\right\vert \leq \frac{\left\vert a _ {j}\right\vert^{p}}{p}+\frac{\left\vert b _ {j}\right\vert^{q}}{q} . \qquad (\text{B.53})
$$

By the Triangle inequality (B.1), (B.53), the assumptions $\sum _ {j=1}^{m}\left\vert a _ {j}\right\vert^{p}=1, \sum _ {j=1}^{m}\left\vert b _ {j}\right\vert^{q}=1$, and ${1} / p+1 / q=1$

$$
    \begin{aligned}
    \left\vert 𝒂^{\prime} 𝒃\right\vert & =\left\vert\sum _ {j=1}^{m} a _ {j} b _ {j}\right\vert \cr
    & \leq \sum _ {j=1}^{m}\left\vert a _ {j} b _ {j}\right\vert \cr
    & \leq \sum _ {j=1}^{m}\left(\frac{\left\vert a _ {j}\right\vert^{p}}{p}+\frac{\left\vert b _ {j}\right\vert^{q}}{q}\right) \cr
    & =\frac{1}{p}+\frac{1}{q}=1
    \end{aligned}
$$

which is (B.11).

**Note (addendum).** Mathematical completion: Assume $m \ge 1$, $𝒂, 𝒃 \in ℝ^{m}$, and conjugate exponents $p, q \in (1, \infty)$ satisfying $\frac{1}{p} + \frac{1}{q} = 1$ (`Real.inner_le_Lp_mul_Lq` in `Mathlib`; Horn and Johnson (2012, Section 5.1)). In the printed proof, normalizing to $\Vert 𝒂\Vert _ {p} = \Vert 𝒃\Vert _ {q} = 1$ via $\tilde{𝒂} := 𝒂/\Vert 𝒂\Vert _ {p}$ and $\tilde{𝒃} := 𝒃/\Vert 𝒃\Vert _ {q}$ implicitly requires $\Vert 𝒂\Vert _ {p} \gt 0$ and $\Vert 𝒃\Vert _ {q} \gt 0$: if $𝒂 = 𝟎$ or $𝒃 = 𝟎$, then $a _ {j}b _ {j} = 0$ for all $j$, so all three expressions in (B.11) equal ${0}$ and hold trivially; when $\Vert 𝒂\Vert _ {p} \gt 0$ and $\Vert 𝒃\Vert _ {q} \gt 0$, Young's inequality $\vert\tilde{a} _ {j}\tilde{b} _ {j}\vert \le \vert\tilde{a} _ {j}\vert^{p}/p + \vert\tilde{b} _ {j}\vert^{q}/q$ summed over $j = 1, \dots, m$ gives $\sum _ {j=1}^{m} \vert\tilde{a} _ {j}\tilde{b} _ {j}\vert \le \frac{1}{p} + \frac{1}{q} = 1$, and multiplying by $\Vert 𝒂\Vert _ {p}\Vert 𝒃\Vert _ {q}$ yields (B.11). At the boundary pair $p = 1, q = \infty$ ($\Vert 𝒃\Vert _ {\infty} := \max _ {1 \le j \le m} \vert b _ {j}\vert$), $\vert 𝒂^{\prime}𝒃\vert \le \sum _ {j=1}^{m} \vert a _ {j}b _ {j}\vert \le \Vert 𝒂\Vert _ {1}\Vert 𝒃\Vert _ {\infty}$ also holds. For $p, q \in (1, \infty)$, equality holds in $\sum _ {j=1}^{m} \vert a _ {j}b _ {j}\vert \le \Vert 𝒂\Vert _ {p}\Vert 𝒃\Vert _ {q}$ iff $(\vert a _ {1}\vert^{p}, \dots, \vert a _ {m}\vert^{p})$ and $(\vert b _ {1}\vert^{q}, \dots, \vert b _ {m}\vert^{q})$ are linearly dependent, and in $\vert 𝒂^{\prime}𝒃\vert \le \Vert 𝒂\Vert _ {p}\Vert 𝒃\Vert _ {q}$ iff in addition $a _ {j}b _ {j}$ has constant sign across all $j$.

**Note.** Section B.2 Inequalities for Vectors. Source passage: Appendix_B/Appendix_B.md, lines 75-79; proof lines 401-418; manuscript p. 980.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L369-L384). Also: [`result_h_lder_s_inequality_one_top`](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L394-L405)
