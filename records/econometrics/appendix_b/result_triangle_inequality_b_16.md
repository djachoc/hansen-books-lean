[Econometrics: records](../README.md) / [`appendix_b`](README.md)

### Result (Triangle Inequality B.16)

**Depends on:** Result (Triangle Inequality B.14)

**Regime.** deterministic; m x k matrices A and B; Frobenius and spectral norms

**Delivers.** triangle inequality &#124;&#124;A + B&#124;&#124; <= &#124;&#124;A&#124;&#124; + &#124;&#124;B&#124;&#124; for Frobenius and spectral matrix norms

**Statement.**
**Triangle Inequality**. For any $m \times k$ matrices $𝑨$ and $𝑩$, and both the Frobenius and spectral norms,

$$
    \Vert 𝑨+𝑩\Vert \leq\Vert 𝑨\Vert+\Vert 𝑩\Vert . \qquad (\text{B.16})
$$

**Referenced equations:**

$$
    \Vert 𝒂+𝒃\Vert \leq\Vert 𝒂\Vert+\Vert 𝒃\Vert . \qquad (\text{B.14})
$$

**Proof.**
**Proof of Triangle Inequality (B.16)**. The inequality holds for the spectral norm because it is an induced norm. Now consider the Frobenius norm. Let $𝒂=\mathop{\mathrm{vec}}\nolimits(𝑨)$ and $𝒃=\mathop{\mathrm{vec}}\nolimits(𝑩)$. Then by the definition of the Frobenius norm and the triangle inequality (B.14)

$$
    \Vert 𝑨+𝑩\Vert _ {F}=\Vert\mathop{\mathrm{vec}}\nolimits(𝑨+𝑩)\Vert _ {F}=\Vert 𝒂+𝒃\Vert \leq\Vert 𝒂\Vert+\Vert 𝒃\Vert=\Vert 𝑨\Vert _ {F}+\Vert 𝑩\Vert _ {F} .
$$

**Note (addendum).** Mathematical completion: Assume $m, k \ge 1$ and $𝑨, 𝑩 \in ℝ^{m \times k}$, under either the spectral norm $\Vert\cdot\Vert$ or the Frobenius norm $\Vert\cdot\Vert _ {F}$ (Horn and Johnson (2012, Section 5.6)). For the Frobenius norm, in the printed proof $𝒂 = \mathop{\mathrm{vec}}\nolimits 𝑨 \in ℝ^{mk}$ and $𝒃 = \mathop{\mathrm{vec}}\nolimits 𝑩 \in ℝ^{mk}$ satisfy $\Vert 𝑨 + 𝑩\Vert _ {F} = \Vert 𝒂 + 𝒃\Vert \le \Vert 𝒂\Vert + \Vert 𝒃\Vert = \Vert 𝑨\Vert _ {F} + \Vert 𝑩\Vert _ {F}$ by `Result (Triangle Inequality B.14)` (reading Euclidean vector norm $\Vert 𝒂 + 𝒃\Vert$ in place of $\Vert 𝒂 + 𝒃\Vert _ {F}$). For the rectangular spectral norm, since $\lambda _ {\max}((𝑨 + 𝑩)^{\prime}(𝑨 + 𝑩))^{1/2} = \sup _ {\Vert 𝒙\Vert = 1} \Vert(𝑨 + 𝑩)𝒙\Vert$ (`Result (A.23 spectral norm induced by the Euclidean norm)`), `Result (Triangle Inequality B.14)` gives $\Vert(𝑨 + 𝑩)𝒙\Vert \le \Vert{𝑨𝒙}\Vert + \Vert{𝑩𝒙}\Vert \le \Vert 𝑨\Vert + \Vert 𝑩\Vert$ for every unit vector $𝒙 \in ℝ^{k}$, and taking the supremum over $\Vert 𝒙\Vert = 1$ yields $\Vert 𝑨 + 𝑩\Vert \le \Vert 𝑨\Vert + \Vert 𝑩\Vert$ directly without cross-terms.

**Note.** Section B.3 Inequalities for Matrices. Source passage: Appendix_B/Appendix_B.md, lines 107-111; proof lines 467-473; manuscript p. 981.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L863-L876)
