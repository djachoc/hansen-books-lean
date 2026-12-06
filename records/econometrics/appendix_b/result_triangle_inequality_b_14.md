[Econometrics: records](../README.md) / [`appendix_b`](README.md)

### Result (Triangle Inequality B.14)

**Depends on:** Result (Minkowski's Inequality B.13)

**Regime.** deterministic; m x 1 vectors a and b

**Delivers.** triangle inequality for the Euclidean vector norm &#124;&#124;a + b&#124;&#124; <= &#124;&#124;a&#124;&#124; + &#124;&#124;b&#124;&#124;

**Statement.**
**Triangle Inequality**. For any $m \times 1$ vectors $𝒂$ and $𝒃$,

$$
    \Vert 𝒂+𝒃\Vert \leq\Vert 𝒂\Vert+\Vert 𝒃\Vert . \qquad (\text{B.14})
$$

**Referenced equations:**

$$
    \Vert 𝒂+𝒃\Vert _ {p} \leq\Vert 𝒂\Vert _ {p}+\Vert 𝒃\Vert _ {p} . \qquad (\text{B.13})
$$

**Proof.**
**Proof of Triangle Inequality (B.14)**. This is Minkowski's inequality (B.13) with $p=2$.

**Note (addendum).** Mathematical completion: Assume $m \ge 1$ and $𝒂, 𝒃 \in ℝ^{m}$ (`norm_add_le` in `Mathlib`; Horn and Johnson (2012, Lemma 5.1.2)). Since $\Vert 𝒂 + 𝒃\Vert^{2} = \Vert 𝒂\Vert^{2} + 2𝒂^{\prime}𝒃 + \Vert 𝒃\Vert^{2} \le (\Vert 𝒂\Vert + \Vert 𝒃\Vert)^{2}$, equality holds in (B.14) if and only if $𝒂^{\prime}𝒃 = \Vert 𝒂\Vert\thinspace\Vert 𝒃\Vert$, i.e., $𝒂 = 𝟎$ or $𝒃 = c𝒂$ for some nonnegative scalar $c \ge 0$; applying (B.14) to $(𝒂 - 𝒃) + 𝒃$ and $(𝒃 - 𝒂) + 𝒂$ also yields the reverse triangle inequality $\vert\Vert 𝒂\Vert - \Vert 𝒃\Vert\vert \le \Vert 𝒂 - 𝒃\Vert$.

**Note.** Section B.2 Inequalities for Vectors. Source passage: Appendix_B/Appendix_B.md, lines 93-97; proof lines 442-442; manuscript p. 980.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L438-L442). Also: [`result_triangle_inequality_b_14_eq_iff`](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L444-L459)
