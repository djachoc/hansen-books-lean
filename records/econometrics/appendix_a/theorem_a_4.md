[Econometrics: records](../README.md) / [`appendix_a`](README.md)

### Theorem A.4

**Depends on:** Definition (A.6 matrix rank nonsingularity and inverse), Definition (A.6 Moore-Penrose generalized inverse), Definition (A.9 characteristic equation eigenvalues and eigenvectors), Definition (A.10 positive semi-definite and positive definite matrices), Theorem A.3

**Regime.** Deterministic; k x k real symmetric positive semi-definite or positive definite matrix A (and conformable matrix G with B >= 0 or B > 0 in part 1).

**Delivers.** Congruence preservation, invertibility, eigenvalue characterizations, rank, inverse, and Moore-Penrose generalized inverse of positive semi-definite and positive definite matrices.

**Statement.**
**Theorem A.4** Properties of positive semi-definite matrices

1. If $𝑨=𝑮^{\prime} 𝑩 𝑮$ with $𝑩 \geq 0$ and some matrix $𝑮$ then $𝑨$ is positive semi-definite. (For any $𝒄 \neq 0, 𝒄^{\prime} 𝑨 𝒄=$ $\alpha^{\prime} 𝑩 \alpha \geq 0$ where $\alpha=𝑮 𝒄$.) If $𝑮$ has full column rank and $𝑩\gt0$ then $𝑨$ is positive definite.
2. If $𝑨$ is positive definite then $𝑨$ is non-singular and $𝑨^{-1}$ exists. Furthermore, $𝑨^{-1}\gt0$.
3. $𝑨\gt0$ if and only if it is symmetric and all its eigenvalues are positive.
4. By the spectral decomposition, $𝑨=𝑯 \Lambda 𝑯^{\prime}$ where $𝑯^{\prime} 𝑯=𝑰 _ {k}$ and $\Lambda$ is diagonal with non-negative diagonal elements. All diagonal elements of $\boldsymbol{\Lambda}$ are strictly positive if (and only if) $𝑨\gt0$.
5. The rank of $𝑨$ equals the number of strictly positive eigenvalues.
6. If $𝑨\gt0$ then $𝑨^{-1}=𝑯 \Lambda^{-1} 𝑯^{\prime}$.
7. If $𝑨 \geq 0$ and $\mathop{\mathrm{rank}}\nolimits(𝑨)=r \leq k$ then the Moore-Penrose generalized inverse of $𝑨$ is $𝑨^{-}=𝑯 \boldsymbol{\Lambda}^{-} 𝑯^{\prime}$ where $\boldsymbol{\Lambda}^{-}=\mathop{\mathrm{diag}}\nolimits\left(\lambda _ {1}^{-1}, \lambda _ {2}^{-1}, \ldots, \lambda _ {r}^{-1}, 0, \ldots, 0\right)$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (exact hypotheses and omitted proofs of all 7 PSD/PD properties): In part 1 let $𝑩 \in ℝ^{m \times m}$ be symmetric and $𝑮 \in ℝ^{m \times k}$; in parts 4 and 5 assume $𝑨 \ge 0$ ($𝑨 = -𝑰 _ {k}$ is symmetric of rank $k$ with zero positive eigenvalues); in part 7 order the eigenvalues as $\lambda _ {1} \ge \dots \ge \lambda _ {r} \gt 0 = \lambda _ {r+1} = \dots = \lambda _ {k}$ (Horn and Johnson (2012, Observation 7.1.8), Horn and Johnson (2012, Theorem 7.2.1), and Magnus and Neudecker (2019, Theorem 1.8)). *Proofs*: (1) Since $𝑩 = 𝑩^{\prime}$, $𝑨^{\prime} = (𝑮^{\prime}𝑩𝑮)^{\prime} = 𝑮^{\prime}𝑩^{\prime}𝑮 = 𝑨$ is symmetric, and $𝒄^{\prime}𝑨𝒄 = (𝑮𝒄)^{\prime}𝑩(𝑮𝒄) \ge 0$ gives $𝑨 \ge 0$; if $\mathop{\mathrm{rank}}\nolimits(𝑮) = k$ (full column rank, so $𝒄 \ne 𝟎 \implies {𝑮𝒄} \ne 𝟎$) and $𝑩 \gt 0$, then $𝒄^{\prime}𝑨𝒄 \gt 0$ for all $𝒄 \ne 𝟎$, giving $𝑨 \gt 0$ (dropping full column rank fails at $𝑮 = 𝟎$). (3 & 4) For any symmetric $𝑨 \in ℝ^{k \times k}$, `Theorem A.3` gives $𝑨 = \boldsymbol{H\Lambda H}^{\prime}$ with $𝑯^{\prime}𝑯 = 𝑯𝑯^{\prime} = 𝑰 _ {k}$ and real $\boldsymbol{\Lambda} = \mathop{\mathrm{diag}}\nolimits(\lambda _ {1}, \dots, \lambda _ {k})$. Setting $𝒚 := 𝑯^{\prime}𝒄$ ($𝒄 \ne 𝟎 \iff 𝒚 \ne 𝟎$) gives $𝒄^{\prime}𝑨𝒄 = \sum _ {i=1}^{k} \lambda _ {i}y _ {i}^{2}$: evaluating at $𝒄 = 𝒉 _ {i}$ ($𝒚 = 𝒆 _ {i}$) gives $\lambda _ {i} = 𝒉 _ {i}^{\prime}𝑨𝒉 _ {i} \ge 0$ when $𝑨 \ge 0$ (and $\lambda _ {i} \gt 0$ when $𝑨 \gt 0$), while conversely $\lambda _ {i} \ge 0$ (resp. $\lambda _ {i} \gt 0$) for all $i$ implies $\sum _ {i=1}^{k} \lambda _ {i}y _ {i}^{2} \ge 0$ (resp. $\ge (\min _ {i}\lambda _ {i})\Vert 𝒚\Vert^{2} \gt 0$ for $𝒄 \ne 𝟎$). (2 & 6) If $𝑨 \gt 0$, part 3 gives $\lambda _ {i} \gt 0$ for all $i$, so $𝑨$ is nonsingular (`Theorem A.2` item 3), `Result (A.9 spectral decomposition of a symmetric matrix inverse)` gives $𝑨^{-1} = \boldsymbol{H\Lambda}^{-1}𝑯^{\prime}$, and since $𝑨^{-1}$ is symmetric with eigenvalues $\lambda _ {i}^{-1} \gt 0$, part 3 gives $𝑨^{-1} \gt 0$. (5) For $𝑨 \ge 0$, nonsingularity of $𝑯$ and $𝑯^{\prime}$ implies $\mathop{\mathrm{rank}}\nolimits(𝑨) = \mathop{\mathrm{rank}}\nolimits(\boldsymbol{H\Lambda H}^{\prime}) = \mathop{\mathrm{rank}}\nolimits(\boldsymbol{\Lambda})$ (since $\boldsymbol{H\Lambda H}^{\prime}𝒙 = 𝟎 \iff \boldsymbol{\Lambda}(𝑯^{\prime}𝒙) = 𝟎$), which equals the count of non-zero—hence strictly positive, as $\lambda _ {i} \ge 0$—eigenvalues. (7) With $\lambda _ {1} \ge \dots \ge \lambda _ {r} \gt 0 = \lambda _ {r+1} = \dots = \lambda _ {k}$ and $𝑫 _ {r} := \mathop{\mathrm{diag}}\nolimits(𝑰 _ {r}, 𝟎 _ {k-r}) = \boldsymbol{\Lambda\Lambda}^{-} = \boldsymbol{\Lambda}^{-}\boldsymbol{\Lambda}$, setting $𝑿 := \boldsymbol{H\Lambda}^{-}𝑯^{\prime}$ gives symmetric $𝑨𝑿 = 𝑿𝑨 = 𝑯𝑫 _ {r}𝑯^{\prime}$, $𝑨𝑿𝑨 = 𝑯𝑫 _ {r}\boldsymbol{\Lambda H}^{\prime} = \boldsymbol{H\Lambda H}^{\prime} = 𝑨$, and $𝑿𝑨𝑿 = 𝑯𝑫 _ {r}\boldsymbol{\Lambda}^{-}𝑯^{\prime} = 𝑿$, satisfying all four equations of `Definition (A.6 Moore-Penrose generalized inverse)`, so $𝑨^{-} = \boldsymbol{H\Lambda}^{-}𝑯^{\prime}$ by uniqueness.

**Note.** Part 1 includes the parenthetical quadratic-form verification $𝒄^{\prime}𝑨𝒄=\boldsymbol{\alpha}^{\prime}𝑩\boldsymbol{\alpha}\geq 0$ with $\boldsymbol{\alpha}=𝑮𝒄$. Section A.10 Positive Definite Matrices. Source passage: Appendix_A/Appendix_A.md, lines 474-482; manuscript p. 965.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppA/InversesDetAndSpectral.lean#L1024-L1215)
