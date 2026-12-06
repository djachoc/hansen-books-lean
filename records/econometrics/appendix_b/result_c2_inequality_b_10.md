[Econometrics: records](../README.md) / [`appendix_b`](README.md)

### Result (c2 Inequality B.10)

**Depends on:** Result (Loève's cr Inequality B.5)

**Regime.** deterministic; m x 1 vectors a and b

**Delivers.** squared Euclidean norm bound (a + b)'(a + b) <= 2 a'a + 2 b'b

**Statement.**
$c _ {2}$ **Inequality**. For any $m \times 1$ vectors $𝒂$ and $𝒃$,

$$
    (𝒂+𝒃)^{\prime}(𝒂+𝒃) \leq 2 𝒂^{\prime} 𝒂+2 𝒃^{\prime} 𝒃 . \qquad (\text{B.10})
$$

**Referenced equations:**

$$
    \left\vert\sum _ {j=1}^{m} x _ {j}\right\vert^{r} \leq m^{r-1} \sum _ {j=1}^{m}\left\vert x _ {j}\right\vert^{r} . \qquad (\text{B.6})
$$

**Proof.**
**Proof of** $c _ {2}$ **Inequality (B.10)**. By the $c _ {r}$ inequality (B.6) with $r=2,\left(a _ {j}+b _ {j}\right)^{2} \leq 2 a _ {j}^{2}+2 b _ {j}^{2}$. Thus

$$
    (𝒂+𝒃)^{\prime}(𝒂+𝒃)=\sum _ {j=1}^{m}\left(a _ {j}+b _ {j}\right)^{2} \leq 2 \sum _ {j=1}^{m} a _ {j}^{2}+2 \sum _ {j=1}^{m} b _ {j}^{2}=2 𝒂^{\prime} 𝒂+2 𝒃^{\prime} 𝒃 .
$$

**Note (addendum).** Mathematical completion: Assume $m \ge 1$ and $𝒂, 𝒃 \in ℝ^{m}$. Beyond the printed coordinatewise reduction to (B.7) at $r = 2$, the exact parallelogram law $\Vert 𝒂 + 𝒃\Vert^{2} + \Vert 𝒂 - 𝒃\Vert^{2} = 2\Vert 𝒂\Vert^{2} + 2\Vert 𝒃\Vert^{2}$ holds in every real inner-product space (`parallelogram_law_with_norm` in `Mathlib`), giving $2\Vert 𝒂\Vert^{2} + 2\Vert 𝒃\Vert^{2} - \Vert 𝒂 + 𝒃\Vert^{2} = \Vert 𝒂 - 𝒃\Vert^{2} \ge 0$ directly and showing that equality holds in (B.10) if and only if $𝒂 = 𝒃$.

**Note.** Section B.2 Inequalities for Vectors. Source passage: Appendix_B/Appendix_B.md, lines 69-73; proof lines 393-399; manuscript p. 980.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L340-L346). Also: [`result_c2_inequality_b_10_eq_iff`](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L356-L367)
