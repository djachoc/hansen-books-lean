[Econometrics: records](../README.md) / [`appendix_b`](README.md)

### Result (Quadratic Inequality B.18)

**Depends on:** Result (Trace Inequality B.17)

**Regime.** deterministic; m x 1 vector b and m x m symmetric matrix A

**Delivers.** quadratic-form bound b'Ab <= &#124;&#124;A&#124;&#124; b'b

**Statement.**
**Quadratic Inequality**. For any $m \times 1$ $𝒃$ and $m \times m$ symmetric matrix $𝑨$,

$$
    𝒃^{\prime} 𝑨 𝒃 \leq\Vert 𝑨\Vert 𝒃^{\prime} 𝒃 . \qquad (\text{B.18})
$$

**Referenced equations:**

$$
    \mathop{\mathrm{tr}}\nolimits(𝑨 𝑩) \leq\Vert 𝑨\Vert \mathop{\mathrm{tr}}\nolimits(𝑩) . \qquad (\text{B.17})
$$

**Proof.**
**Proof of Quadratic Inequality (B.18)**. In the trace inequality (B.17) set $𝑩=𝒃 𝒃^{\prime}$ and note $\mathop{\mathrm{tr}}\nolimits(𝑨 𝑩)=𝒃^{\prime} 𝑨 𝒃$ and $\mathop{\mathrm{tr}}\nolimits(𝑩)=𝒃^{\prime} 𝒃$.

**Note (addendum).** Mathematical completion: Assume $m \ge 1$, symmetric $𝑨 \in ℝ^{m \times m}$, and $𝒃 \in ℝ^{m}$. Applying the same trace argument to $-𝑨$ (or Rayleigh's theorem, Horn and Johnson (2012, Theorem 4.2.2)) gives the two-sided Rayleigh–Ritz sandwich $\lambda _ {\min}(𝑨)\Vert 𝒃\Vert^{2} \le 𝒃^{\prime}𝑨𝒃 \le \lambda _ {\max}(𝑨)\Vert 𝒃\Vert^{2}$ and hence $\vert 𝒃^{\prime}𝑨𝒃\vert \le \Vert 𝑨\Vert\thinspace\Vert 𝒃\Vert^{2}$, with equality at the upper (resp. lower) bound iff $𝒃$ lies in the eigenspace of $𝑨$ for $\lambda _ {\max}(𝑨)$ (resp. $\lambda _ {\min}(𝑨){}$). Symmetry of $𝑨$ is essential for $𝒃^{\prime}𝑨𝒃 \le \lambda _ {\max}(𝑨)𝒃^{\prime}𝒃$ (not for (B.18) itself, since $\vert 𝒃^{\prime}𝑨𝒃\vert \le \Vert 𝑨\Vert\thinspace\Vert 𝒃\Vert^{2}$ for every square $𝑨$): for $𝑨 = 2𝒆 _ {1}𝒆 _ {2}^{\prime} \in ℝ^{2 \times 2}$ ($\lambda _ {\max}(𝑨) = 0$) and $𝒃 = (1, 1)^{\prime}$, $𝒃^{\prime}𝑨𝒃 = 2 \gt 0$ (replace $𝑨$ by $(𝑨 + 𝑨^{\prime})/2$ when $𝑨$ is asymmetric, or use $\vert 𝒙^{\prime}𝑨𝒚\vert \le \Vert 𝑨\Vert\thinspace\Vert 𝒙\Vert\thinspace\Vert 𝒚\Vert$ for rectangular $𝑨 \in ℝ^{m \times k}$).

**Note.** Section B.3 Inequalities for Matrices. Source passage: Appendix_B/Appendix_B.md, lines 119-123; proof lines 489-489; manuscript p. 981.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L727-L733). Also: [`result_quadratic_inequality_b_18_symmetric_eq_iff`](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L744-L786)
