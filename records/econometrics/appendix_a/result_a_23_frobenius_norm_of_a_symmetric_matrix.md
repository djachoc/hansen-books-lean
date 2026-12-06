[Econometrics: records](../README.md) / [`appendix_a`](README.md)

### Result (A.23 Frobenius norm of a symmetric matrix)

**Depends on:** Definition (A.5 trace), Result (A.5 trace of a matrix product), Theorem A.3, Definition (A.23 Frobenius norm)

**Regime.** Deterministic; m x m real symmetric matrix A with eigenvalues lambda_1, ..., lambda_m.

**Delivers.** Eigenvalue representation &#124;&#124;A&#124;&#124;\_F = (sum\_{ell=1}^m lambda_ell^2)^{1/2} in (A.16).

**Statement.**
When $m \times m 𝑨$ is real symmetric then

$$
    \Vert 𝑨\Vert _ {F}=\left(\sum _ {\ell=1}^{m} \mkern0mu \lambda _ {\ell}^{2}\right)^{1 / 2}
$$

where $\lambda _ {\ell}, \ell=1, \ldots, m$ are the eigenvalues of $𝑨$.

**Proof.**
To see this, by the spectral decomposition $𝑨=𝑯 \boldsymbol{\Lambda} 𝑯^{\prime}$ with $𝑯^{\prime} 𝑯=𝑰$ and $\boldsymbol{\Lambda}=\mathop{\mathrm{diag}}\nolimits\left\lbrace\lambda _ {1}, \ldots, \lambda _ {m}\right\rbrace$, so

$$
    \Vert 𝑨\Vert _ {F}=\left(\mathop{\mathrm{tr}}\nolimits\left(𝑯 \boldsymbol{\Lambda} 𝑯^{\prime} 𝑯 \boldsymbol{\Lambda} 𝑯^{\prime}\right)\right)^{1 / 2}=(\mathop{\mathrm{tr}}\nolimits(\boldsymbol{\Lambda} \boldsymbol{\Lambda}))^{1 / 2}=\left(\sum _ {\ell=1}^{m} \mkern0mu \lambda _ {\ell}^{2}\right)^{1 / 2} . \qquad (\text{A.16})
$$

**Note (addendum).** Mathematical completion: Assume $m \ge 1$ and $𝑨 = 𝑨^{\prime} \in ℝ^{m \times m}$. In the printed derivation (A.16), the first step uses symmetry $𝑨^{\prime}𝑨 = 𝑨^{2} = (\boldsymbol{H\Lambda H}^{\prime})(\boldsymbol{H\Lambda H}^{\prime})$ (`Theorem A.3`), the second step uses $𝑯^{\prime}𝑯 = 𝑰 _ {m}$ together with cyclic trace invariance (`Result (A.5 trace of a matrix product)`): $\mathop{\mathrm{tr}}\nolimits(\boldsymbol{H\Lambda}^{2}𝑯^{\prime}) = \mathop{\mathrm{tr}}\nolimits(𝑯^{\prime}\boldsymbol{H\Lambda}^{2}) = \mathop{\mathrm{tr}}\nolimits(\boldsymbol{\Lambda}^{2})$, and $\mathop{\mathrm{tr}}\nolimits(\boldsymbol{\Lambda}^{2}) = \sum _ {\ell=1}^{m} \lambda _ {\ell}^{2}$. Symmetry (more generally normality $𝑨^{\ast}𝑨 = 𝑨𝑨^{\ast}$ with $\vert\lambda _ {\ell}\vert^{2}$; Horn and Johnson (2012, Theorem 2.5.3)) cannot be dropped: for non-symmetric $𝑨 = \bigl[\substack{0\cr 0}\mkern4mu \substack{1\cr 0}\bigr]$, $\lambda _ {1} = \lambda _ {2} = 0$ gives $(\sum _ {\ell=1}^{2} \lambda _ {\ell}^{2})^{1/2} = 0 \lt 1 = \Vert 𝑨\Vert _ {F}$ (by Schur's inequality, $\sum _ {\ell=1}^{m} \vert\lambda _ {\ell}\vert^{2} \le \Vert 𝑨\Vert _ {F}^{2}$ always holds, with equality iff $𝑨$ is normal).

**Note.** The derivation ('To see this, by the spectral decomposition ...') immediately follows the claim and ends with (A.16). Section A.23 Matrix Norms. Source passage: Appendix_A/Appendix_A.md, lines 1107-1113; proof lines 1114-1118; manuscript p. 977.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppA/FactorizationsExtremaAndNorms.lean#L3247-L3288)
