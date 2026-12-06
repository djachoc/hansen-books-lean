[Econometrics: records](../README.md) / [`appendix_b`](README.md)

### Result (Trace Inequality B.17)

**Depends on:** Theorem A.3

**Regime.** deterministic; m x m symmetric matrix A and positive semi-definite m x m matrix B >= 0

**Delivers.** upper bound tr(AB) <= &#124;&#124;A&#124;&#124; tr(B)

**Statement.**
**Trace Inequality**. For any $m \times m$ matrices $𝑨$ and $𝑩$ such that $𝑨$ is symmetric and $𝑩 \geq 0$,

$$
    \mathop{\mathrm{tr}}\nolimits(𝑨 𝑩) \leq\Vert 𝑨\Vert \mathop{\mathrm{tr}}\nolimits(𝑩) . \qquad (\text{B.17})
$$

**Proof.**
**Proof of Trace Inequality (B.17)**. By the spectral decomposition for symmetric matices, $𝑨=𝑯 \Lambda 𝑯^{\prime}$ where $\Lambda$ has the eigenvalues $\lambda _ {j}$ of $𝑨$ on its diagonal and $𝑯$ is orthonormal. Define $𝑪=𝑯^{\prime} 𝑩 𝑯$ which has non-negative diagonal elements $C _ {j j}$ because $𝑩$ is positive semi-definite. Then

$$
    \mathop{\mathrm{tr}}\nolimits(𝑨𝑩)=\mathop{\mathrm{tr}}\nolimits(\Lambda 𝑪)=\sum _ {j=1}^{m} \lambda _ {j} C _ {j j} \leq \max _ {j}\left\vert\lambda _ {j}\right\vert \sum _ {j=1}^{m} C _ {j j}=\Vert 𝑨\Vert _ {2} \mathop{\mathrm{tr}}\nolimits(𝑪)
$$

where the inequality uses the fact that $C _ {j j} \geq 0$. Note that

$$
    \mathop{\mathrm{tr}}\nolimits(𝑪)=\mathop{\mathrm{tr}}\nolimits\left(𝑯^{\prime} 𝑩 𝑯\right)=\mathop{\mathrm{tr}}\nolimits\left(𝑯 𝑯^{\prime} 𝑩\right)=\mathop{\mathrm{tr}}\nolimits(𝑩)
$$

because $𝑯$ is orthonormal. Thus $\mathop{\mathrm{tr}}\nolimits(𝑨 𝑩) \leq\Vert 𝑨\Vert _ {2} \mathop{\mathrm{tr}}\nolimits(𝑩)$ as stated.

**Note (addendum).** Mathematical completion: Assume $m \ge 1$, symmetric $𝑨 \in ℝ^{m \times m}$, and symmetric positive semidefinite $𝑩 \in ℝ^{m \times m}$ ($𝑩 \ge 0$). In the printed proof, orthogonality $𝑯^{\prime}𝑯 = 𝑰 _ {m}$ implies $𝑪 = 𝑯^{\prime}𝑩𝑯 \ge 0$, so every diagonal entry satisfies $C _ {jj} = 𝒉 _ {j}^{\prime}𝑩𝒉 _ {j} \ge 0$, justifying multiplication of $\lambda _ {\min}(𝑨) \le \lambda _ {j} \le \lambda _ {\max}(𝑨)$ by $C _ {jj} \ge 0$ to obtain the two-sided bound $\lambda _ {\min}(𝑨)\mathop{\mathrm{tr}}\nolimits(𝑩) \le \mathop{\mathrm{tr}}\nolimits(𝑨𝑩) \le \lambda _ {\max}(𝑨)\mathop{\mathrm{tr}}\nolimits(𝑩)$ and hence $\vert\mathop{\mathrm{tr}}\nolimits(𝑨𝑩)\vert \le \Vert 𝑨\Vert\mathop{\mathrm{tr}}\nolimits(𝑩)$ (sharpened by Ruhe's / von Neumann's eigenvalue trace inequality $\sum _ {j=1}^{m} \lambda _ {j}^{\downarrow}(𝑨)\lambda _ {m+1-j}^{\downarrow}(𝑩) \le \mathop{\mathrm{tr}}\nolimits(𝑨𝑩) \le \sum _ {j=1}^{m} \lambda _ {j}^{\downarrow}(𝑨)\lambda _ {j}^{\downarrow}(𝑩)$ in Horn and Johnson (2012, Theorem 4.3.53)). Positive semidefiniteness of $𝑩$ is essential for (B.17), and symmetry of $𝑨$ is essential only for the bound $\mathop{\mathrm{tr}}\nolimits(𝑨𝑩) \le \lambda _ {\max}(𝑨)\mathop{\mathrm{tr}}\nolimits(𝑩)$: if $𝑩$ is indefinite, $𝑨 = 𝑩 = \mathop{\mathrm{diag}}\nolimits(1, -1)$ gives $\mathop{\mathrm{tr}}\nolimits(𝑨𝑩) = 2 \gt 0 = \lambda _ {\max}(𝑨)\mathop{\mathrm{tr}}\nolimits(𝑩)$; if $𝑨$ is asymmetric, $𝑨 = 𝒆 _ {1}𝒆 _ {2}^{\prime} \in ℝ^{2 \times 2}$ ($\lambda _ {\max}(𝑨) = 0$) and $𝑩 = 𝟏 _ {2}𝟏 _ {2}^{\prime} \ge 0$ ($𝟏 _ {2} = (1, 1)^{\prime}$) give $\mathop{\mathrm{tr}}\nolimits(𝑨𝑩) = 1 \gt 0 = \lambda _ {\max}(𝑨)\mathop{\mathrm{tr}}\nolimits(𝑩)$ (whereas $\vert\mathop{\mathrm{tr}}\nolimits(𝑨𝑩)\vert \le \Vert 𝑨\Vert\mathop{\mathrm{tr}}\nolimits(𝑩)$ still holds for arbitrary square $𝑨$ and symmetric $𝑩 \ge 0$ by spectrally decomposing $𝑩$).

**Note.** Section B.3 Inequalities for Matrices. Source passage: Appendix_B/Appendix_B.md, lines 113-117; proof lines 475-487; manuscript p. 981.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L788-L811)
