[Econometrics: records](../README.md) / [`appendix_a`](README.md)

### Result (A.9 spectral decomposition of a symmetric matrix inverse)

**Depends on:** Definition (A.6 matrix rank nonsingularity and inverse), Definition (A.7 unit vectors and orthogonal and orthonormal vectors and matrices), Result (A.6 basic properties of matrix inverses), Theorem A.3

**Regime.** Deterministic; k x k real symmetric invertible matrix A.

**Delivers.** Spectral decomposition A^{-1} = H Lambda^{-1} H' with eigenvectors H and eigenvalues lambda_1^{-1}, ..., lambda_k^{-1}.

**Statement.**
If $𝑨$ is real, symmetric, and invertible, then by the spectral decomposition and the properties of orthonormal matrices, $𝑨^{-1}=𝑯^{\prime-1} \Lambda^{-1} 𝑯^{-1}=𝑯 \Lambda^{-1} 𝑯^{\prime}$. Thus the columns of $𝑯$ are also the eigenvectors of $𝑨^{-1}$, and its eigenvalues are $\lambda _ {1}^{-1}, \lambda _ {2}^{-1}, \ldots, \lambda _ {k}^{-1}$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (complete justification of inverse spectral decomposition): Assume $k \ge 1$ and $𝑨 \in ℝ^{k \times k}$ is real, symmetric, and nonsingular. By `Theorem A.3`, $𝑨 = \boldsymbol{H\Lambda H}^{\prime}$ with $𝑯^{\prime}𝑯 = 𝑰 _ {k}$ and real $\boldsymbol{\Lambda} = \mathop{\mathrm{diag}}\nolimits(\lambda _ {1}, \dots, \lambda _ {k})$; by item 3 of `Theorem A.2`, nonsingularity of $𝑨$ ensures $\lambda _ {i} \ne 0$ for every $i = 1, \dots, k$, so $\boldsymbol{\Lambda}^{-1} := \mathop{\mathrm{diag}}\nolimits(\lambda _ {1}^{-1}, \dots, \lambda _ {k}^{-1})$ exists. Applying `Result (A.6 basic properties of matrix inverses)` ($𝑯^{-1} = 𝑯^{\prime}$, $(𝑯^{\prime})^{-1} = 𝑯$, and reverse-order product inversion) yields $𝑨^{-1} = (𝑯^{\prime})^{-1}\boldsymbol{\Lambda}^{-1}𝑯^{-1} = \boldsymbol{H\Lambda}^{-1}𝑯^{\prime}$, and right-multiplying by $𝑯$ gives $𝑨^{-1}𝑯 = \boldsymbol{H\Lambda}^{-1}$, i.e., $𝑨^{-1}𝒉 _ {i} = \lambda _ {i}^{-1}𝒉 _ {i}$ for $i = 1, \dots, k$ (noting that if $\lambda _ {1} \ge \dots \ge \lambda _ {k} \gt 0$, then $\lambda _ {k}^{-1} \ge \dots \ge \lambda _ {1}^{-1} \gt 0$ reverses the ordering).

**Note.** The single-paragraph statement includes the algebraic chain $𝑨^{-1}=𝑯^{\prime-1}\Lambda^{-1}𝑯^{-1}=𝑯\Lambda^{-1}𝑯^{\prime}$ directly. Section A.9 Eigenvalues. Source passage: Appendix_A/Appendix_A.md, lines 466-466; manuscript p. 965.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppA/InversesDetAndSpectral.lean#L942-L973)
