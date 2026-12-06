[Econometrics: records](../README.md) / [`appendix_b`](README.md)

### Result (Schwarz Inequality B.12)

**Depends on:** Result (Hölder's Inequality B.11)

**Regime.** deterministic; m x 1 vectors a and b

**Delivers.** Cauchy-Schwarz inner-product bound &#124;a'b&#124; <= &#124;&#124;a&#124;&#124; &#124;&#124;b&#124;&#124;

**Statement.**
**Schwarz Inequality**. For any $m \times 1$ vectors $𝒂$ and $𝒃$,

$$
    \left\vert 𝒂^{\prime} 𝒃\right\vert \leq\Vert 𝒂\Vert\Vert 𝒃\Vert . \qquad (\text{B.12})
$$

**Referenced equations:**

$$
    \left\vert 𝒂^{\prime} 𝒃\right\vert \leq\Vert 𝒂\Vert _ {p}\Vert 𝒃\Vert _ {q} . \qquad (\text{B.11})
$$

**Proof.**
**Proof of Schwarz Inequality (B.12)**. This is a special case of Hölder's inequality (B.11) with $p=q=2$.

$$
    \left\vert 𝒂^{\prime} 𝒃\right\vert \leq \sum _ {j=1}^{m}\left\vert a _ {j} b _ {j}\right\vert \leq\Vert 𝒂\Vert\Vert 𝒃\Vert .
$$

**Note (addendum).** Mathematical completion: Assume $m \ge 1$ and $𝒂, 𝒃 \in ℝ^{m}$ (`abs_real_inner_le_norm` in `Mathlib`; Horn and Johnson (2012, Theorem 5.1.4)). Specializing the equality conditions of `Result (Hölder's Inequality B.11)` at $p = q = 2$ (or expanding $0 \le \Vert\Vert 𝒃\Vert 𝒂 \pm \Vert 𝒂\Vert 𝒃\Vert^{2}$), equality holds in $\sum _ {j=1}^{m} \vert a _ {j}b _ {j}\vert \le \Vert 𝒂\Vert\thinspace\Vert 𝒃\Vert$ if and only if $(\vert a _ {1}\vert, \dots, \vert a _ {m}\vert)^{\prime}$ and $(\vert b _ {1}\vert, \dots, \vert b _ {m}\vert)^{\prime}$ are linearly dependent, and equality holds in $\vert 𝒂^{\prime}𝒃\vert \le \Vert 𝒂\Vert\thinspace\Vert 𝒃\Vert$ if and only if $𝒂$ and $𝒃$ are linearly dependent in $ℝ^{m}$ ($𝒂 = 𝟎$ or $𝒃 = c𝒂$ for some $c \in ℝ$).

**Note.** Section B.2 Inequalities for Vectors. Source passage: Appendix_B/Appendix_B.md, lines 81-85; proof lines 420-426; manuscript p. 980.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L407-L411). Also: [`result_schwarz_inequality_b_12_eq_iff`](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L413-L418)
