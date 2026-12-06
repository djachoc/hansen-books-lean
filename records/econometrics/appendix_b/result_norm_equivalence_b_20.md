[Econometrics: records](../README.md) / [`appendix_b`](README.md)

### Result (Norm Equivalence B.20)

**Depends on:** Result (A.23 equivalence of spectral and Frobenius norms)

**Regime.** deterministic; m x k matrix A of rank r

**Delivers.** equivalence bounds &#124;&#124;A&#124;&#124; <= &#124;&#124;A&#124;&#124;\_F <= sqrt(r) &#124;&#124;A&#124;&#124; between spectral and Frobenius norms

**Statement.**
**Norm Equivalence**. For any $m \times k$ matrix $𝑨$ of rank $r$,

$$
    \Vert 𝑨\Vert \leq\Vert 𝑨\Vert _ {F} \leq \sqrt{r}\Vert 𝑨\Vert . \qquad (\text{B.20})
$$

**Referenced equations:**

$$
    \Vert 𝑨\Vert=\left(\lambda _ {\max }\left(𝑨^{\prime} 𝑨\right)\right)^{1 / 2} \leq\left(\sum _ {j=1}^{k} \lambda _ {j}\left(𝑨^{\prime} 𝑨\right)\right)^{1 / 2}=\Vert 𝑨\Vert _ {F} . \qquad (\text{A.18})
$$

$$
    \Vert 𝑨\Vert _ {F}=\left(\sum _ {j=1}^{k} \lambda _ {j}\left(𝑨^{\prime} 𝑨\right)\right)^{1 / 2}=\left(\sum _ {j=1}^{r} \lambda _ {j}\left(𝑨^{\prime} 𝑨\right)\right)^{1 / 2} \leq\left(r \lambda _ {\max }\left(𝑨^{\prime} 𝑨\right)\right)^{1 / 2}=\sqrt{r}\Vert 𝑨\Vert . \qquad (\text{A.19})
$$

**Proof.**
**Proof of Norm Equivalence (B.20)**. The first inequality was established in (A.18), and the second in (A.19).

**Note (addendum).** Mathematical completion: Assume $m, k \ge 1$ and $𝑨 \in ℝ^{m \times k}$ with $r := \mathop{\mathrm{rank}}\nolimits(𝑨) \le \min(m, k)$ (when $r = 0$, $𝑨 = 𝟎$ and ${0 \le 0 \le 0}$; Horn and Johnson (2012, Section 5.6)). To make the reference to Appendix A self-contained: $𝑨^{\prime}𝑨 \in ℝ^{k \times k}$ is symmetric positive semidefinite with $\mathop{\mathrm{rank}}\nolimits(𝑨^{\prime}𝑨) = \mathop{\mathrm{rank}}\nolimits(𝑨) = r$ (`Theorem A.4` parts 1 and 5, with $\mathop{\mathrm{rank}}\nolimits(𝑨^{\prime}𝑨) = \mathop{\mathrm{rank}}\nolimits(𝑨)$ from `Definition (A.6 matrix rank nonsingularity and inverse)`), so its ordered eigenvalues satisfy $\sigma _ {1}^{2} \ge \dots \ge \sigma _ {r}^{2} \gt 0 = \sigma _ {r+1}^{2} = \dots = \sigma _ {k}^{2}$. By `Definition (A.23 spectral norm)` and `Theorem A.2`, $\Vert 𝑨\Vert _ {2}^{2} = \sigma _ {1}^{2} \le \sum _ {j=1}^{r} \sigma _ {j}^{2} = \mathop{\mathrm{tr}}\nolimits(𝑨^{\prime}𝑨) = \Vert 𝑨\Vert _ {F}^{2} \le r\sigma _ {1}^{2} = r\Vert 𝑨\Vert _ {2}^{2} \le \min(m, k)\Vert 𝑨\Vert _ {2}^{2}$, and taking square roots yields $\Vert 𝑨\Vert _ {2} \le \Vert 𝑨\Vert _ {F} \le \sqrt{r}\thinspace\Vert 𝑨\Vert _ {2} \le \sqrt{\min(m, k)}\thinspace\Vert 𝑨\Vert _ {2}$ (with left equality iff $r \le 1$, and equality $\Vert 𝑨\Vert _ {F} = \sqrt{r}\thinspace\Vert 𝑨\Vert _ {2}$ iff all $r$ nonzero singular values of $𝑨$ are equal). Note also the exact Kronecker multiplicativity identities $\Vert 𝑨 \otimes 𝑩\Vert _ {2} = \Vert 𝑨\Vert _ {2}\Vert 𝑩\Vert _ {2}$ and $\Vert 𝑨 \otimes 𝑩\Vert _ {F} = \Vert 𝑨\Vert _ {F}\Vert 𝑩\Vert _ {F}$ via `Theorem A.7`.

**Note.** Section B.3 Inequalities for Matrices. Source passage: Appendix_B/Appendix_B.md, lines 131-135; proof lines 504-504; manuscript p. 981.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L609-L684). Also: [`result_norm_equivalence_b_20_eq_iff_rank_le_one`](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L904-L998), [`result_norm_equivalence_b_20_eq_iff_singular_values_eq`](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L1000-L1081)
