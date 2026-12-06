[Econometrics: records](../README.md) / [`appendix_b`](README.md)

### Result (Triangle Inequality B.9)

**Depends on:** Result (Loève's cr Inequality B.5)

**Regime.** deterministic; vector a in R^m

**Delivers.** Euclidean norm bounded above by ell_1 sum of absolute coordinates

**Statement.**
**Triangle Inequality**. If $𝒂=\left(a _ {1}, \ldots, a _ {m}\right)^{\prime}$,

$$
    \Vert 𝒂\Vert \leq \sum _ {j=1}^{m}\left\vert a _ {j}\right\vert . \qquad (\text{B.9})
$$

**Referenced equations:**

$$
    \left\vert\sum _ {j=1}^{m} x _ {j}\right\vert^{r} \leq \sum _ {j=1}^{m}\left\vert x _ {j}\right\vert^{r} \qquad (\text{B.5})
$$

**Proof.**
**Proof of Triangle Inequality (B.9)**. Apply the $c _ {r}$ inequality (B.5) with $r=1 / 2$ to find

$$
    \Vert 𝒂\Vert=\left\vert\sum _ {j=1}^{m} \mkern0mu a _ {j}^{2}\right\vert^{1 / 2} \leq \sum _ {j=1}^{m}\left\vert a _ {j}\right\vert .
$$

**Note (addendum).** Mathematical completion: Assume $m \ge 1$ and $𝒂 = (a _ {1}, \dots, a _ {m})^{\prime} \in ℝ^{m}$; (B.9) is the $t = 1, s = 2$ specialization $\Vert 𝒂\Vert _ {2} \le \Vert 𝒂\Vert _ {1}$ of `Result (Norm Monotonicity B.8)` (as opposed to the subadditive vector triangle inequality in `Result (Triangle Inequality B.14)`). Because $(\sum _ {j=1}^{m} \vert a _ {j}\vert)^{2} - \sum _ {j=1}^{m} a _ {j}^{2} = 2\sum _ {1 \le i \lt j \le m} \vert a _ {i}\vert\thinspace\vert a _ {j}\vert \ge 0$, equality holds in (B.9) if and only if $\vert a _ {i}\vert\thinspace\vert a _ {j}\vert = 0$ for all $i \ne j$, i.e., at most one coordinate of $𝒂$ is nonzero; the companion reverse bound $\Vert 𝒂\Vert _ {1} \le \sqrt{m}\thinspace\Vert 𝒂\Vert$ follows immediately from `Result (Schwarz Inequality B.12)` applied to $(\vert a _ {1}\vert, \dots, \vert a _ {m}\vert)^{\prime}$ and $(1, \dots, 1)^{\prime}$.

**Note.** Section B.2 Inequalities for Vectors. Source passage: Appendix_B/Appendix_B.md, lines 63-67; proof lines 385-391; manuscript p. 980.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L295-L300). Also: [`result_triangle_inequality_b_9_reverse`](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L302-L313), [`result_triangle_inequality_b_9_eq_iff`](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L315-L338)
