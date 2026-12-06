[Econometrics: records](../README.md) / [`appendix_a`](README.md)

### Result (A.23 equivalence of spectral and Frobenius norms)

**Depends on:** Definition (A.6 matrix rank nonsingularity and inverse), Theorem A.2, Theorem A.4, Definition (A.23 Frobenius norm), Result (A.23 Frobenius norm of an outer product), Definition (A.23 spectral norm)

**Regime.** Deterministic; m x k real matrix A of rank r (and rank-1 outer product ab' in the opening identity).

**Delivers.** Norm-equivalence bounds &#124;&#124;A&#124;&#124; <= &#124;&#124;A&#124;&#124;\_F <= sqrt(r) &#124;&#124;A&#124;&#124; in (A.18)-(A.19), with equality when rank(A) = 1.

**Statement.**
The Frobenius and spectral norms are closely related. They are equivalent when applied to a matrix of rank 1, because $\left\Vert 𝒂 𝒃^{\prime}\right\Vert=\Vert 𝒂\Vert\Vert 𝒃\Vert=\left\Vert 𝒂 𝒃^{\prime}\right\Vert _ {F}$.
In general, for $m \times k$ matrix $𝑨$ with rank $r$

$$
    \Vert 𝑨\Vert=\left(\lambda _ {\max }\left(𝑨^{\prime} 𝑨\right)\right)^{1 / 2} \leq\left(\sum _ {j=1}^{k} \lambda _ {j}\left(𝑨^{\prime} 𝑨\right)\right)^{1 / 2}=\Vert 𝑨\Vert _ {F} . \qquad (\text{A.18})
$$

Since $𝑨^{\prime} 𝑨$ also has rank at most $r$ it has at most $r$ non-zero eigenvalues, and hence

$$
    \Vert 𝑨\Vert _ {F}=\left(\sum _ {j=1}^{k} \lambda _ {j}\left(𝑨^{\prime} 𝑨\right)\right)^{1 / 2}=\left(\sum _ {j=1}^{r} \lambda _ {j}\left(𝑨^{\prime} 𝑨\right)\right)^{1 / 2} \leq\left(r \lambda _ {\max }\left(𝑨^{\prime} 𝑨\right)\right)^{1 / 2}=\sqrt{r}\Vert 𝑨\Vert . \qquad (\text{A.19})
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (complete proof of rank-one equality and $\text{rank-}r$ bounds (A.18)–(A.19)): Let $𝑨 \in ℝ^{m \times k}$ ($m, k \ge 1$) have $\mathop{\mathrm{rank}}\nolimits(𝑨) = r \le \min(m, k)$ (Horn and Johnson (2012, Section 5.6)). (1) *Rank-one outer product*: For $𝒂 \in ℝ^{m}$ and $𝒃 \in ℝ^{k}$, if $𝒂 = 𝟎$ or $𝒃 = 𝟎$ then $\Vert{𝒂𝒃}^{\prime}\Vert = 0 = \Vert 𝒂\Vert\thinspace\Vert 𝒃\Vert = \Vert{𝒂𝒃}^{\prime}\Vert _ {F}$; otherwise $𝑴 := (𝒂𝒃^{\prime})^{\prime}(𝒂𝒃^{\prime}) = (𝒂^{\prime}𝒂)𝒃𝒃^{\prime} \in ℝ^{k \times k}$ satisfies $𝑴𝒃 = (𝒂^{\prime}𝒂)(𝒃^{\prime}𝒃)𝒃 = \Vert 𝒂\Vert^{2}\Vert 𝒃\Vert^{2}𝒃$ and $𝑴𝒖 = 𝟎$ for all $𝒖 \perp 𝒃$, so $\lambda _ {\max}(𝑴) = \Vert 𝒂\Vert^{2}\Vert 𝒃\Vert^{2}$ and $\Vert{𝒂𝒃}^{\prime}\Vert = \Vert 𝒂\Vert\thinspace\Vert 𝒃\Vert = \Vert{𝒂𝒃}^{\prime}\Vert _ {F}$ (`Result (A.23 Frobenius norm of an outer product)`). (2) *Proof of (A.18)–(A.19)*: If $r = 0$, $𝑨 = 𝟎$ and ${0 \le 0 \le 0}$. For $r \ge 1$, $𝑨^{\prime}𝑨 \in ℝ^{k \times k}$ satisfies $𝑨^{\prime}𝑨 \ge 0$ (`Theorem A.4` item 1) and $\mathop{\mathrm{rank}}\nolimits(𝑨^{\prime}𝑨) = \mathop{\mathrm{rank}}\nolimits(𝑨) = r$ (`Definition (A.6 matrix rank nonsingularity and inverse)`), so by items 4 and 5 of `Theorem A.4` its ordered eigenvalues satisfy $\lambda _ {1}(𝑨^{\prime}𝑨) \ge \dots \ge \lambda _ {r}(𝑨^{\prime}𝑨) \gt 0 = \lambda _ {r+1}(𝑨^{\prime}𝑨) = \dots = \lambda _ {k}(𝑨^{\prime}𝑨)$, while item 2 of `Theorem A.2` and `Definition (A.23 Frobenius norm)` give $\sum _ {j=1}^{k} \lambda _ {j}(𝑨^{\prime}𝑨) = \mathop{\mathrm{tr}}\nolimits(𝑨^{\prime}𝑨) = \Vert 𝑨\Vert _ {F}^{2}$. Since $\lambda _ {j}(𝑨^{\prime}𝑨) \ge 0$, $\lambda _ {1}(𝑨^{\prime}𝑨) \le \sum _ {j=1}^{r} \lambda _ {j}(𝑨^{\prime}𝑨) = \Vert 𝑨\Vert _ {F}^{2} \le r\lambda _ {1}(𝑨^{\prime}𝑨)$; taking non-negative square roots yields $\Vert 𝑨\Vert \le \Vert 𝑨\Vert _ {F} \le \sqrt{r}\thinspace\Vert 𝑨\Vert \le \sqrt{\min(m, k)}\thinspace\Vert 𝑨\Vert$ (with equality on the left iff $r \le 1$, and equality $\Vert 𝑨\Vert _ {F} = \sqrt{r}\thinspace\Vert 𝑨\Vert$ iff $\sigma _ {1}(𝑨) = \dots = \sigma _ {r}(𝑨){}$).

**Note.** Displays (A.18) and (A.19) in the statement write out the intermediate eigenvalue inequalities directly. Section A.23 Matrix Norms. Source passage: Appendix_A/Appendix_A.md, lines 1152-1163; manuscript p. 978.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppA/FactorizationsExtremaAndNorms.lean#L3431-L3545). Also: [`result_A_23_equivalence_spectral_frobenius_norms_equality_cases`](../../../lean/Hansen_METRICS/AppA/FactorizationsExtremaAndNorms.lean#L3547-L3665)
