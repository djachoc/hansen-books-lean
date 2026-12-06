[Econometrics: records](../README.md) / [`appendix_a`](../appendix_a.md) / part 3 of 6

### Theorem A.2

**Depends on:** Definition (A.5 trace), Definition (A.6 matrix rank nonsingularity and inverse), Definition (A.8 determinant), Definition (A.9 characteristic equation eigenvalues and eigenvectors)

**Regime.** Deterministic; k x k square matrix A (and conformable or nonsingular matrix B where stated).

**Delivers.** Determinant, trace, nonsingularity, product, similarity, and shift properties of eigenvalues and eigenvectors.

**Statement.**
**Theorem A.2** Properties of eigenvalues. Let $\lambda _ {i}$ and $𝒉 _ {i}, i=1, \ldots, k$, denote the $k$ eigenvalues and eigenvectors of a square matrix $𝑨$.

1. $\mathop{\mathrm{det}}\nolimits(𝑨)=\prod _ {i=1}^{k} \lambda _ {i}$
2. $\mathop{\mathrm{tr}}\nolimits(𝑨)=\sum _ {i=1}^{k} \lambda _ {i}$
3. $𝑨$ is non-singular if and only if all its eigenvalues are non-zero.
4. The non-zero eigenvalues of $𝑨 𝑩$ and $𝑩 𝑨$ are identical.
5. If $𝑩$ is non-singular then $𝑨$ and $𝑩^{-1} 𝑨 𝑩$ have the same eigenvalues.
6. If $𝑨 𝒉=𝒉 \lambda$ then $(𝑰-𝑨) 𝒉=𝒉(1-\lambda)$. So $𝑰-𝑨$ has the eigenvalue $1-\lambda$ and associated eigenvector $𝒉$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (multiplicity conventions and omitted proofs of all 6 eigenvalue properties): Let $𝑨 \in ℂ^{k \times k}$ ($k \ge 1$) have characteristic polynomial $p _ {𝑨}(\lambda) = \mathop{\mathrm{det}}\nolimits(\lambda 𝑰 _ {k} - 𝑨) = \prod _ {i=1}^{k}(\lambda - \lambda _ {i})$, where $\lambda _ {1}, \dots, \lambda _ {k} \in ℂ$ are counted with *algebraic* multiplicity (Horn and Johnson (2012, Section 1.2), Horn and Johnson (2012, Theorem 1.3.22), and Magnus and Neudecker (2019, Theorem 1.17)). *Proofs*: (1) Evaluating $p _ {𝑨}(\lambda)$ at $\lambda = 0$ and applying item 2 of `Theorem A.1` ($c = -1$) gives $(-1)^{k}\mathop{\mathrm{det}}\nolimits(𝑨) = \mathop{\mathrm{det}}\nolimits(-𝑨) = \prod _ {i=1}^{k}(-\lambda _ {i}) = (-1)^{k}\prod _ {i=1}^{k} \lambda _ {i}$, so $\mathop{\mathrm{det}}\nolimits(𝑨) = \prod _ {i=1}^{k} \lambda _ {i}$. (2) Comparing the $\lambda^{k-1}$ coefficient of $p _ {𝑨}(\lambda) = \lambda^{k} - (\sum _ {i=1}^{k} a _ {ii})\lambda^{k-1} + O(\lambda^{k-2})$ (`Definition (A.9 characteristic equation eigenvalues and eigenvectors)`) with Vieta's expansion $\prod _ {i=1}^{k}(\lambda - \lambda _ {i}) = \lambda^{k} - (\sum _ {i=1}^{k} \lambda _ {i})\lambda^{k-1} + O(\lambda^{k-2})$ gives $\mathop{\mathrm{tr}}\nolimits(𝑨) = \sum _ {i=1}^{k} \lambda _ {i}$. (3) By item 9 of `Theorem A.1` and part 1, $𝑨$ is nonsingular $\iff \mathop{\mathrm{det}}\nolimits(𝑨) \ne 0 \iff \prod _ {i=1}^{k} \lambda _ {i} \ne 0 \iff \lambda _ {i} \ne 0$ for every $i = 1, \dots, k$. (4) Let $𝑨 \in ℂ^{p \times q}$ and $𝑩 \in ℂ^{q \times p}$ be conformable ($p \ge q$ without loss of generality): for every ${\lambda \ne 0}$, items 2 and 7 of `Theorem A.1` applied to $-\lambda^{-1}𝑨$ and $𝑩$ give $p _ {𝑨𝑩}(\lambda) = \lambda^{p}\mathop{\mathrm{det}}\nolimits(𝑰 _ {p} - \lambda^{-1}𝑨𝑩) = \lambda^{p}\mathop{\mathrm{det}}\nolimits(𝑰 _ {q} - \lambda^{-1}𝑩𝑨) = \lambda^{p-q}p _ {𝑩𝑨}(\lambda)$; since two polynomials agreeing on $ℂ \setminus \lbrace0\rbrace$ are identical, $𝑨𝑩$ and $𝑩𝑨$ have the exact same non-zero eigenvalues with the exact same algebraic multiplicities (and when $p \gt q$, $𝑨𝑩$ has $p - q$ additional zero eigenvalues; e.g., $𝑨 = (1, 0)^{\prime}, 𝑩 = (1, 0)$ gives $𝑨𝑩 = \mathop{\mathrm{diag}}\nolimits(1, 0)$ vs $𝑩𝑨 = [1]$). (5) For nonsingular $𝑩 \in ℂ^{k \times k}$, items 3 and 4 of `Theorem A.1` give $\mathop{\mathrm{det}}\nolimits(\lambda 𝑰 _ {k} - 𝑩^{-1}𝑨𝑩) = \mathop{\mathrm{det}}\nolimits(𝑩^{-1}(\lambda 𝑰 _ {k} - 𝑨)𝑩) = \mathop{\mathrm{det}}\nolimits(\lambda 𝑰 _ {k} - 𝑨)$, so $𝑨$ and $𝑩^{-1}𝑨𝑩$ have the same eigenvalues and multiplicities. (6) If $𝑨𝒉 = \lambda 𝒉$ ($𝒉 \ne 𝟎$), then $(𝑰 _ {k} - 𝑨)𝒉 = (1 - \lambda)𝒉$, and $\mathop{\mathrm{det}}\nolimits(\mu 𝑰 _ {k} - (𝑰 _ {k} - 𝑨)) = (-1)^{k}\mathop{\mathrm{det}}\nolimits((1 - \mu)𝑰 _ {k} - 𝑨)$ preserves algebraic multiplicities.

**Note.** Section A.9 Eigenvalues. Source passage: Appendix_A/Appendix_A.md, lines 449-456; manuscript p. 964.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppA/InversesDetAndSpectral.lean#L730-L831)

---

### Theorem A.3

**Depends on:** Definition (A.1 square symmetric diagonal and triangular matrices), Definition (A.7 unit vectors and orthogonal and orthonormal vectors and matrices), Definition (A.9 characteristic equation eigenvalues and eigenvectors)

**Regime.** Deterministic; k x k real symmetric matrix A.

**Delivers.** Spectral decomposition A = H Lambda H' with real eigenvalues in diagonal Lambda and orthonormal eigenvector matrix H.

**Statement.**
**Theorem A.3 Spectral Decomposition**. If $𝑨$ is a $k \times k$ real symmetric matrix then $𝑨=𝑯 \Lambda 𝑯^{\prime}$ where $𝑯$ contains the eigenvectors and $\Lambda$ is a diagonal matrix with the eigenvalues on the diagaonal. The eigenvalues are all real and the eigenvector matrix satisfies $𝑯^{\prime} 𝑯=𝑰 _ {k}$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of the real spectral theorem): Assume $k \ge 1$ and $𝑨 = 𝑨^{\prime} \in ℝ^{k \times k}$ (`Matrix.IsHermitian.spectral_theorem` in `Mathlib`; Horn and Johnson (2012, Theorem 4.1.5) and Magnus and Neudecker (2019, Theorem 1.13)). Symmetry is both necessary and sufficient: any $𝑨 = \boldsymbol{H\Lambda H}^{\prime}$ with real $𝑯, \boldsymbol{\Lambda}$ satisfies $𝑨^{\prime} = 𝑨$, whereas asymmetric $𝑨 = \bigl[\substack{0\cr 1}\mkern4mu \substack{-1\cr 0}\bigr]$ has non-real eigenvalues $\pm\mathrm{i}$ and $\bigl[\substack{0\cr 0}\mkern4mu \substack{1\cr 0}\bigr]$ is not diagonalizable. (Note also in the preceding text that eigenvectors for *distinct* eigenvalues are automatically orthogonal since $(\lambda _ {i} - \lambda _ {j})𝒉 _ {i}^{\prime}𝒉 _ {j} = (𝑨𝒉 _ {i})^{\prime}𝒉 _ {j} - 𝒉 _ {i}^{\prime}(𝑨𝒉 _ {j}) = 0$, whereas within a repeated eigenspace an orthonormal basis is *chosen*.) *Proof* (by induction on $k$): First, let $\lambda _ {1} \in ℂ$ be any root of $\mathop{\mathrm{det}}\nolimits(\lambda 𝑰 _ {k} - 𝑨) = 0$ with eigenvector $𝒛 \in ℂ^{k} \setminus \lbrace 𝟎\rbrace$ ($𝑨𝒛 = \lambda _ {1}𝒛$). Since $𝑨$ is real symmetric ($𝑨^{\ast} = 𝑨^{\prime} = 𝑨$), $\lambda _ {1}(𝒛^{\ast}𝒛) = 𝒛^{\ast}(𝑨𝒛) = (𝑨^{\ast}𝒛)^{\ast}𝒛 = (𝑨𝒛)^{\ast}𝒛 = \lambda _ {1}^{\ast}(𝒛^{\ast}𝒛)$; dividing by $𝒛^{\ast}𝒛 = \sum _ {j=1}^{k} \vert z _ {j}\vert^{2} \gt 0$ gives $\lambda _ {1} \in ℝ$. Writing $𝒛 = 𝒖 + \mathrm{i}𝒗$ ($𝒖, 𝒗 \in ℝ^{k}$ not both $𝟎$), $(𝑨 - \lambda _ {1}𝑰 _ {k})𝒖 = (𝑨 - \lambda _ {1}𝑰 _ {k})𝒗 = 𝟎$ yields a real non-zero eigenvector, normalized to $𝒉 _ {1} \in ℝ^{k}$ with $𝒉 _ {1}^{\prime}𝒉 _ {1} = 1$ and $𝑨𝒉 _ {1} = \lambda _ {1}𝒉 _ {1}$. For $k = 1$, $𝑯 = [1]$ and $\boldsymbol{\Lambda} = [a _ {11}]$ work. For $k \ge 2$, extend $𝒉 _ {1}$ via Gram–Schmidt to an orthonormal basis $[𝒉 _ {1}\mkern5mu 𝑸 _ {2}] \in ℝ^{k \times k}$ ($𝑸 _ {2} \in ℝ^{k \times (k-1)}$, $𝑸 _ {2}^{\prime}𝒉 _ {1} = 𝟎$, $𝑸 _ {2}^{\prime}𝑸 _ {2} = 𝑰 _ {k-1}$). Then $𝑸 _ {2}^{\prime}𝑨𝒉 _ {1} = \lambda _ {1}𝑸 _ {2}^{\prime}𝒉 _ {1} = 𝟎$ and $𝒉 _ {1}^{\prime}𝑨𝑸 _ {2} = (𝑸 _ {2}^{\prime}𝑨𝒉 _ {1})^{\prime} = 𝟎^{\prime}$, so $[𝒉 _ {1}\mkern5mu 𝑸 _ {2}]^{\prime}𝑨[𝒉 _ {1}\mkern5mu 𝑸 _ {2}] = \mathop{\mathrm{diag}}\nolimits(\lambda _ {1}, 𝑨 _ {2})$ where $𝑨 _ {2} := 𝑸 _ {2}^{\prime}𝑨𝑸 _ {2} \in ℝ^{(k-1) \times (k-1)}$ is real symmetric. By the induction hypothesis, $𝑨 _ {2} = 𝑼 _ {2}\boldsymbol{\Lambda} _ {2}𝑼 _ {2}^{\prime}$ with $𝑼 _ {2}^{\prime}𝑼 _ {2} = 𝑰 _ {k-1}$ and real diagonal $\boldsymbol{\Lambda} _ {2}$; setting $𝑯 := [𝒉 _ {1}\mkern5mu 𝑸 _ {2}𝑼 _ {2}]$ and $\boldsymbol{\Lambda} := \mathop{\mathrm{diag}}\nolimits(\lambda _ {1}, \boldsymbol{\Lambda} _ {2})$ (permuting columns and diagonal entries together into descending order) gives $𝑯^{\prime}𝑯 = 𝑰 _ {k}$, $𝑯𝑯^{\prime} = 𝑰 _ {k}$ (`Result (A.6 basic properties of matrix inverses)`), and $𝑨 = \boldsymbol{H\Lambda H}^{\prime}$.

**Note.** The two paragraphs preceding the theorem state without proof that a real symmetric matrix has real eigenvalues (conventionally ordered $\lambda _ {1}\geq \cdots \geq \lambda _ {k}$) and mutually orthogonal eigenvectors so $𝑯^{\prime}𝑯=𝑰 _ {k}$ and $𝑯𝑯^{\prime}=𝑰 _ {k}$, from which $𝑨=𝑯\Lambda 𝑯^{\prime}$ follows via $𝑨𝑯=𝑯\Lambda$. The sentence after the theorem notes the equivalent form $𝑯^{\prime}𝑨𝑯=\Lambda$. Section A.9 Eigenvalues. Source passage: Appendix_A/Appendix_A.md, lines 462-462; manuscript p. 965.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppA/InversesDetAndSpectral.lean#L899-L940)

---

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

---

### Definition (A.10 positive semi-definite and positive definite matrices)

**Depends on:** Definition (A.1 square symmetric diagonal and triangular matrices), Definition (A.4 scalar product vector inner product and orthogonality)

**Statement.**
We say that a $k \times k$ real symmetric square matrix $𝑨$ is **positive semi-definite** if for all $𝒄 \neq 0, 𝒄^{\prime} 𝑨 𝒄 \geq 0$. This is written as $𝑨 \geq 0$. We say that $𝑨$ is **positive definite** if for all $𝒄 \neq 0, 𝒄^{\prime} 𝑨 𝒄\gt0$. This is written as $𝑨\gt0$.

**Note (addendum).** Mathematical completion: Symmetry $𝑨 = 𝑨^{\prime}$ is an essential part of this definition (`Matrix.PosSemidef` and `Matrix.PosDef` in `Mathlib` likewise bundle Hermitian symmetry): for an asymmetric matrix $𝑴 \in ℝ^{k \times k}$, $𝒄^{\prime}𝑴𝒄 = \frac{1}{2}𝒄^{\prime}(𝑴 + 𝑴^{\prime})𝒄$ depends only on $(𝑴 + 𝑴^{\prime})/2$ (e.g., $𝑴 = \bigl[\substack{1\cr -1}\mkern4mu \substack{1\cr 1}\bigr]$ satisfies $𝒄^{\prime}𝑴𝒄 = \Vert 𝒄\Vert^{2} \gt 0$ for all $𝒄 \ne 𝟎$, yet has complex eigenvalues $1 \pm \mathrm{i}$ and violates `Theorem A.4`). Note also that $𝒄^{\prime}𝑨𝒄 \ge 0$ for all $𝒄 \ne 𝟎$ is equivalent to $𝒄^{\prime}𝑨𝒄 \ge 0$ for all $𝒄 \in ℝ^{k}$ since $𝟎^{\prime}𝑨𝟎 = 0$, and induces the Loewner partial order on symmetric $k \times k$ matrices via $𝑨 \ge 𝑩 \iff 𝑨 - 𝑩 \ge 0$ and $𝑨 \gt 𝑩 \iff 𝑨 - 𝑩 \gt 0$ (Horn and Johnson (2012, Definition 7.7.1)).

**Note.** Section A.10 Positive Definite Matrices. Source passage: Appendix_A/Appendix_A.md, lines 470-470; manuscript p. 965.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

---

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

---

### Definition (A.11 idempotent matrix)

**Depends on:** Definition (A.1 square symmetric diagonal and triangular matrices), Definition (A.4 matrix multiplication)

**Statement.**
A $k \times k$ square matrix $𝑨$ is **idempotent** if $𝑨 𝑨=𝑨$. When $k=1$ the only idempotent numbers are 1 and 0 . For $k\gt1$ there are many possibilities. For example, the following matrix is idempotent

$$
    𝑨=\left[\begin{array}{cc}
    1 / 2 & -1 / 2 \cr
    -1 / 2 & 1 / 2
    \end{array}\right] .
$$

**Note.** Section A.11 Idempotent Matrices. Source passage: Appendix_A/Appendix_A.md, lines 486-493; manuscript p. 965.

---

### Result (A.11 spectral decomposition and trace of symmetric idempotent matrices)

**Depends on:** Definition (A.5 trace), Definition (A.6 matrix rank nonsingularity and inverse), Definition (A.10 positive semi-definite and positive definite matrices), Definition (A.11 idempotent matrix), Theorem A.2, Theorem A.3, Theorem A.4

**Regime.** Deterministic; k x k real symmetric idempotent matrix A of rank r.

**Delivers.** Eigenvalues in {0, 1} with r ones and k - r zeros, block spectral representation (A.4), tr(A) = rank(A), and positive semi-definiteness.

**Statement.**
If $𝑨$ is idempotent and symmetric with rank $r$ then it has $r$ eigenvalues which equal 1 and $k-r$ eigenvalues which equal 0 .

Thus the spectral decomposition of an idempotent matrix $𝑨$ takes the form

$$
    𝑨=𝑯\left[\begin{array}{cc}
    𝑰 _ {r} & 0 \cr
    0 & 0 _ {k-r}
    \end{array}\right] 𝑯^{\prime} \qquad (\text{A.4})
$$

with $𝑯^{\prime} 𝑯=𝑰 _ {k}$. Additionally, $\mathop{\mathrm{tr}}\nolimits(𝑨)=\mathop{\mathrm{rank}}\nolimits(𝑨)$ and $𝑨$ is positive semi-definite.

**Proof.**
To see this, by the spectral decomposition we can write $𝑨=𝑯 \Lambda 𝑯^{\prime}$ where $𝑯$ is orthonormal and $\Lambda$ contains the eigenvalues. Then

$$
    𝑨=𝑨 𝑨=𝑯 \Lambda 𝑯^{\prime} 𝑯 \Lambda 𝑯^{\prime}=𝑯 \Lambda^{2} 𝑯^{\prime} .
$$

We deduce that $\Lambda^{2}=\Lambda$ and $\lambda _ {i}^{2}=\lambda _ {i}$ for $i=1, \ldots, k$. Hence each $\lambda _ {i}$ must equal either 0 or 1. Since the rank of $𝑨$ is $r$, and the rank equals the number of positive eigenvalues, it follows that

$$
    \Lambda=\left[\begin{array}{cc}
    𝑰 _ {r} & 0 \cr
    0 & 0 _ {k-r}
    \end{array}\right] .
$$

**Note (addendum).** Mathematical completion (audit of proof and distinction between symmetric and general idempotents): Assume $k \ge 1$ and symmetric idempotent $𝑨 \in ℝ^{k \times k}$ ($𝑨 = 𝑨^{\prime} = 𝑨^{2}$) of rank $r \in \lbrace0, \dots, k\rbrace$. In the printed proof, deducing $\boldsymbol{\Lambda}^{2} = \boldsymbol{\Lambda}$ from $\boldsymbol{H\Lambda H}^{\prime} = \boldsymbol{H\Lambda}^{2}𝑯^{\prime}$ uses left-multiplication by $𝑯^{\prime}$ and right-multiplication by $𝑯$ with $𝑯^{\prime}𝑯 = 𝑰 _ {k}$; permuting the $r$ unit eigenvalues to the first $r$ positions yields (A.4), $𝑨 = 𝑨^{\prime}𝑨$ gives $𝒄^{\prime}𝑨𝒄 = \Vert 𝑨𝒄\Vert^{2} \ge 0$ for every $𝒄$, so $𝑨 \ge 0$, and item 2 of `Theorem A.2` gives $\mathop{\mathrm{tr}}\nolimits(𝑨) = \sum _ {i=1}^{k} \lambda _ {i} = r = \mathop{\mathrm{rank}}\nolimits(𝑨)$. Crucially, $\lambda _ {i} \in \lbrace0, 1\rbrace$ and $\mathop{\mathrm{tr}}\nolimits(𝑨) = \mathop{\mathrm{rank}}\nolimits(𝑨)$ hold for **every** idempotent matrix $𝑨 = 𝑨^{2} \in ℝ^{k \times k}$ *without* assuming symmetry (Magnus and Neudecker (2019, Theorem 1.21)): every $𝒙 \in ℝ^{k}$ decomposes as $𝒙 = 𝑨𝒙 + (𝑰 _ {k} - 𝑨)𝒙 \in \mathop{\mathrm{col}}\nolimits(𝑨) + \ker(𝑨)$, and if $𝒛 = 𝑨𝒚 \in \mathop{\mathrm{col}}\nolimits(𝑨) \cap \ker(𝑨)$ then $𝒛 = 𝑨𝒚 = 𝑨^{2}𝒚 = 𝑨𝒛 = 𝟎$, so $ℝ^{k} = \mathop{\mathrm{col}}\nolimits(𝑨) \oplus \ker(𝑨)$; concatenating a basis of $\mathop{\mathrm{col}}\nolimits(𝑨)$ ($𝑨𝒑 _ {j} = 𝒑 _ {j}$, $1 \le j \le r$) with a basis of $\ker(𝑨)$ ($𝑨𝒑 _ {j} = 𝟎$, $r \lt j \le k$) forms a nonsingular $𝑷$ with $𝑷^{-1}𝑨𝑷 = \mathop{\mathrm{diag}}\nolimits(𝑰 _ {r}, 𝟎 _ {k-r})$, whence $\mathop{\mathrm{tr}}\nolimits(𝑨) = \mathop{\mathrm{tr}}\nolimits(𝑷^{-1}𝑨𝑷) = r = \mathop{\mathrm{rank}}\nolimits(𝑨)$. Symmetry $𝑨 = 𝑨^{\prime}$ is needed specifically for *orthogonal* diagonalizability ($\mathop{\mathrm{col}}\nolimits(𝑨) \perp \ker(𝑨){}$) and positive semi-definiteness $𝑨 \ge 0$.

**Note.** The derivation ('To see this, ...') sits between the opening eigenvalue claim and the concluding representation (A.4). Section A.11 Idempotent Matrices. Source passage: Appendix_A/Appendix_A.md, lines 495-495, 511-520; proof lines 496-509; manuscript p. 966.

**Note (references).** (1) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppA/InversesDetAndSpectral.lean#L1233-L1300). Also: [`result_A_11_spectral_decomposition_trace_symmetric_eigenvalues`](../../../lean/Hansen_METRICS/AppA/InversesDetAndSpectral.lean#L1302-L1316)

---

### Result (A.11 Moore-Penrose generalized inverse of a symmetric idempotent matrix)

**Depends on:** Definition (A.6 Moore-Penrose generalized inverse), Definition (A.11 idempotent matrix)

**Regime.** Deterministic; k x k symmetric idempotent matrix A with rank r < k.

**Delivers.** Identity A^{-} = A for the Moore-Penrose generalized inverse of a symmetric idempotent matrix.

**Statement.**
If $𝑨$ is idempotent and symmetric with rank $r\lt k$ then it does not possess an inverse, but its Moore-Penrose generalized inverse takes the simple form $𝑨^{-}=𝑨$.

**Proof.**
This can be verified by checking the conditions for the Moore-Penrose generalized inverse , for example $𝑨 𝑨^{-} 𝑨=𝑨 𝑨 𝑨=𝑨$.

**Note (addendum).** Mathematical completion: Checking all four conditions of `Definition (A.6 Moore-Penrose generalized inverse)` for $𝑨 = 𝑨^{\prime} = 𝑨^{2} \in ℝ^{k \times k}$ (which also holds at $r = k$, where $𝑨 = 𝑰 _ {k}$ and $𝑨^{-} = 𝑨^{-1} = 𝑰 _ {k}$; Magnus and Neudecker (2019, Theorem 2.5)): setting $𝑿 := 𝑨$ gives (1) $𝑨𝑿𝑨 = 𝑨^{3} = 𝑨$, (2) $𝑿𝑨𝑿 = 𝑨^{3} = 𝑨 = 𝑿$, (3) $(𝑨𝑿)^{\prime} = (𝑨^{2})^{\prime} = 𝑨^{\prime} = 𝑨 = 𝑨𝑿$, and (4) $(𝑿𝑨)^{\prime} = 𝑨 = 𝑿𝑨$, so $𝑨^{-} = 𝑨$ by uniqueness. Symmetry cannot be dropped: for the non-symmetric idempotent $𝑨 = \bigl[\substack{1\cr 0}\mkern4mu \substack{1\cr 0}\bigr]$, $𝑿 = 𝑨$ violates $(𝑨𝑿)^{\prime} = 𝑨𝑿$ since $𝑨^{\prime} \ne 𝑨$, and instead $𝑨^{-} = \bigl[\substack{1/2\cr 1/2}\mkern4mu \substack{0\cr 0}\bigr] \ne 𝑨$.

**Note.** The sentence immediately following the claim verifies the Moore-Penrose conditions. Section A.11 Idempotent Matrices. Source passage: Appendix_A/Appendix_A.md, lines 522-522; proof lines 523-523; manuscript p. 966.

**Note (references).** (1) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppA/InversesDetAndSpectral.lean#L1318-L1330)

---

### Result (A.11 quadratic form bounds for idempotent matrices)

**Depends on:** Definition (A.10 positive semi-definite and positive definite matrices), Definition (A.11 idempotent matrix), Result (A.11 spectral decomposition and trace of symmetric idempotent matrices)

**Regime.** Deterministic; k x k idempotent matrix A (implicitly symmetric in the proof) and conformable k x 1 vector c.

**Delivers.** Idempotence of I - A and quadratic-form bounds c'Ac <= c'c and c'(I - A)c <= c'c in (A.5)-(A.6).

**Statement.**
If $𝑨$ is idempotent then $𝑰-𝑨$ is also idempotent.

One useful fact is that if $𝑨$ is idempotent then for any conformable vector $𝒄$,

$$
    \begin{aligned}
    𝒄^{\prime} 𝑨 𝒄 & \leq 𝒄^{\prime} 𝒄  \qquad (\text{A.5})
    \end{aligned}
$$

$$
    \begin{aligned}
    𝒄^{\prime}(𝑰-𝑨) 𝒄 & \leq 𝒄^{\prime} 𝒄 \qquad (\text{A.6})
    \end{aligned}
$$

**Proof.**
To see this, note that

$$
    𝒄^{\prime} 𝒄=𝒄^{\prime} 𝑨 𝒄+𝒄^{\prime}(𝑰-𝑨) 𝒄 .
$$

Since $𝑨$ and $𝑰-𝑨$ are idempotent they are both positive semi-definite, so both $𝒄^{\prime} 𝑨 𝒄$ and $𝒄^{\prime}(𝑰-𝑨) 𝒄$ are non-negative. Thus they must satisfy (A.5)-(A.6).

**Note (addendum).** The statement and its derivation assume only that $𝑨$ is idempotent, omitting symmetry. Without $𝑨=𝑨^{\prime}$, an idempotent matrix need not satisfy $𝒄^{\prime}𝑨𝒄\geq 0$ or $𝒄^{\prime}𝑨𝒄\leq 𝒄^{\prime}𝒄$ (for example, $𝑨=\bigl[\substack{1\cr 0}\mkern4mu \substack{2\cr 0}\bigr]$ satisfies $𝑨^2=𝑨$ yet gives $𝒄^{\prime}𝑨𝒄=3\gt2=𝒄^{\prime}𝒄$ and $𝒄^{\prime}(𝑰-𝑨)𝒄=-1\lt0$ for $𝒄=(1,1)^{\prime}$).

**Note (addendum).** Mathematical completion: First, idempotence of $𝑰 _ {k} - 𝑨$ holds for *any* idempotent $𝑨 \in ℝ^{k \times k}$ ($𝑨^{2} = 𝑨$) without symmetry: $(𝑰 _ {k} - 𝑨)^{2} = 𝑰 _ {k} - 𝑨 - 𝑨 + 𝑨^{2} = 𝑰 _ {k} - 𝑨$ (with $\mathop{\mathrm{rank}}\nolimits(𝑰 _ {k} - 𝑨) = \mathop{\mathrm{tr}}\nolimits(𝑰 _ {k} - 𝑨) = k - \mathop{\mathrm{rank}}\nolimits(𝑨){}$). Second, under the added symmetry hypothesis $𝑨 = 𝑨^{\prime}$ required for (A.5)–(A.6) (see addendum), $(𝑰 _ {k} - 𝑨)^{\prime} = 𝑰 _ {k} - 𝑨$ is also symmetric idempotent, so `Result (A.11 spectral decomposition and trace of symmetric idempotent matrices)` gives $𝑨 \ge 0$ and $𝑰 _ {k} - 𝑨 \ge 0$; indeed, $𝒄^{\prime}𝑨𝒄 = 𝒄^{\prime}𝑨^{\prime}𝑨𝒄 = \Vert{𝑨𝒄}\Vert^{2} \ge 0$ and $𝒄^{\prime}(𝑰 _ {k} - 𝑨)𝒄 = \Vert(𝑰 _ {k} - 𝑨)𝒄\Vert^{2} \ge 0$, so the orthogonal Pythagorean decomposition $\Vert 𝒄\Vert^{2} = \Vert{𝑨𝒄}\Vert^{2} + \Vert(𝑰 _ {k} - 𝑨)𝒄\Vert^{2}$ yields $0 \le 𝒄^{\prime}𝑨𝒄 \le 𝒄^{\prime}𝒄$ (with equality on the right iff $𝒄 \in \mathop{\mathrm{col}}\nolimits(𝑨){}$) and $0 \le 𝒄^{\prime}(𝑰 _ {k} - 𝑨)𝒄 \le 𝒄^{\prime}𝒄$ (with equality on the right iff $𝒄 \in \ker(𝑨){}$).

**Note.** The derivation ('To see this, note that ...') immediately follows (A.5)-(A.6). Section A.11 Idempotent Matrices. Source passage: Appendix_A/Appendix_A.md, lines 525-539; proof lines 541-547; manuscript p. 966.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppA/InversesDetAndSpectral.lean#L1332-L1365). Also: [`result_A_11_quadratic_form_bounds_idempotent_eq`](../../../lean/Hansen_METRICS/AppA/InversesDetAndSpectral.lean#L1367-L1411)

---

### Definition (A.12 singular values)

**Depends on:** Definition (A.6 matrix rank nonsingularity and inverse), Definition (A.9 characteristic equation eigenvalues and eigenvectors), Definition (A.10 positive semi-definite and positive definite matrices)

**Statement.**
The **singular values** $\sigma _ {j}$ of a $k \times r$ real matrix $𝑨$ are the positive square roots of the eigenvalues of $𝑨^{\prime} 𝑨$. Thus for $j=1, \ldots, r$

$$
    \sigma _ {j}=\sqrt{\lambda _ {j}\left(𝑨^{\prime} 𝑨\right)} .
$$

Since $𝑨^{\prime} 𝑨$ is positive semi-definite its eigenvalues are non-negative. Thus singular values are always real and non-negative.

The non-zero singular values of $𝑨$ and $𝑨^{\prime}$ are the same. The number of non-zero singular values equals the rank of $𝑨$.

When $𝑨$ is positive semi-definite then the singular values of $𝑨$ correspond to its eigenvalues.

It is convention to write the singular values in decending order $\sigma _ {1} \geq \sigma _ {2} \geq \cdots \geq \sigma _ {r}$.

**Note (addendum).** Mathematical completion (proofs of the four stated singular-value properties): Let $𝑨 \in ℝ^{k \times r}$ ($k, r \ge 1$; note that defining $r$ singular values via $𝑨^{\prime}𝑨 \in ℝ^{r \times r}$ automatically includes at least $r - k$ zeros whenever $r \gt k$, whereas many texts index only $1 \le j \le \min(k, r)$; Horn and Johnson (2012, Section 2.6)). (1) *Non-negativity*: By item 1 of `Theorem A.4` with $𝑩 = 𝑰 _ {k}$ and $𝑮 = 𝑨$, $𝑨^{\prime}𝑨 \ge 0$, so item 4 of `Theorem A.4` gives $\lambda _ {j}(𝑨^{\prime}𝑨) \ge 0$ and $\sigma _ {j} := \sqrt{\lambda _ {j}(𝑨^{\prime}𝑨)} \in [0, \infty)$. (2) *Equality of non-zero singular values of* $𝑨$ *and* $𝑨^{\prime}$: By item 4 of `Theorem A.2`, $𝑨^{\prime}𝑨 \in ℝ^{r \times r}$ and $𝑨𝑨^{\prime} \in ℝ^{k \times k}$ share the exact same strictly positive eigenvalues with identical multiplicities, so their positive square roots coincide. (3) *Rank equals count of non-zero singular values*: Since $𝑨^{\prime}𝑨𝒙 = 𝟎 \implies \Vert{𝑨𝒙}\Vert^{2} = 𝒙^{\prime}𝑨^{\prime}𝑨𝒙 = 0 \implies {𝑨𝒙} = 𝟎$, $\ker(𝑨^{\prime}𝑨) = \ker(𝑨)$ and $\mathop{\mathrm{rank}}\nolimits(𝑨^{\prime}𝑨) = \mathop{\mathrm{rank}}\nolimits(𝑨)$ (`Definition (A.6 matrix rank nonsingularity and inverse)`); by item 5 of `Theorem A.4` applied to $𝑨^{\prime}𝑨 \ge 0$, $\mathop{\mathrm{rank}}\nolimits(𝑨^{\prime}𝑨)$ equals the number of strictly positive eigenvalues of $𝑨^{\prime}𝑨$, i.e., the number of $\sigma _ {j} \gt 0$. (4) *Positive semi-definite case*: If $𝑨 \in ℝ^{k \times k}$ satisfies $𝑨 \ge 0$, `Theorem A.3` and `Theorem A.4` give $𝑨 = \boldsymbol{H\Lambda H}^{\prime}$ with $\lambda _ {j}(𝑨) \ge 0$, so $𝑨^{\prime}𝑨 = 𝑨^{2} = \boldsymbol{H\Lambda}^{2}𝑯^{\prime}$ has eigenvalues $\lambda _ {j}(𝑨)^{2}$ and $\sigma _ {j} = \sqrt{\lambda _ {j}(𝑨)^{2}} = \lambda _ {j}(𝑨)$ (for symmetric indefinite $𝑨$, $\sigma _ {j}$ are $\vert\lambda _ {j}(𝑨)\vert$ sorted in descending order).

**Note.** Records that singular values are real and non-negative, that $𝑨$ and $𝑨^{\prime}$ share the same non-zero singular values whose count equals $\mathop{\mathrm{rank}}\nolimits(𝑨)$, and that for $𝑨\geq 0$ the singular values equal the eigenvalues. Section A.12 Singular Values. Source passage: Appendix_A/Appendix_A.md, lines 551-563; manuscript p. 966.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

---

### Result (A.13 eigendecomposition)

**Depends on:** Definition (A.6 matrix rank nonsingularity and inverse), Definition (A.9 characteristic equation eigenvalues and eigenvectors)

**Regime.** Deterministic; k x k real matrix A with distinct eigenvalues.

**Delivers.** Diagonalization A = P Lambda P^{-1} (equivalently P^{-1} A P = Lambda) with nonsingular eigenvector matrix P.

**Statement.**
**Eigendecomposition**: If $𝑨$ is $k \times k$ and has distinct eigenvalues there exists a nonsingular matrix $𝑷$ such that $𝑨=𝑷 \Lambda 𝑷^{-1}$ and $𝑷^{-1} 𝑨 𝑷=\Lambda$. The columns of $𝑷$ are the eigenvectors. $\Lambda$ is diagonal with the eigenvalues on the diagonal.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (complex-field caveat and omitted proof of diagonalizability under distinct eigenvalues): Although Section A.13 opens by stating that the listed decompositions apply to real matrices $𝑨 \in ℝ^{k \times k}$, when $𝑨$ has distinct *complex* eigenvalues its diagonalizing factors $𝑷, \boldsymbol{\Lambda}$ must in general be complex ($𝑷, \boldsymbol{\Lambda} \in ℂ^{k \times k}$; e.g., $𝑨 = \bigl[\substack{0\cr 1}\mkern4mu \substack{-1\cr 0}\bigr] \in ℝ^{2 \times 2}$ has distinct eigenvalues $\pm\mathrm{i}$ and no real diagonalization), whereas $𝑷, \boldsymbol{\Lambda} \in ℝ^{k \times k}$ can be chosen real if and only if all $k$ eigenvalues of $𝑨$ are real (Horn and Johnson (2012, Theorem 1.3.9) and Magnus and Neudecker (2019, Theorem 1.15)). (Distinctness of eigenvalues is sufficient, not necessary, as $𝑰 _ {k}$ shows, while dropping distinctness allows non-diagonalizable defective matrices such as $\bigl[\substack{0\cr 0}\mkern4mu \substack{1\cr 0}\bigr]$.) *Proof*: Let $\lambda _ {1}, \dots, \lambda _ {k} \in ℂ$ be distinct eigenvalues of $𝑨$ with non-zero eigenvectors $𝒑 _ {j} \ne 𝟎$ ($𝑨𝒑 _ {j} = \lambda _ {j}𝒑 _ {j}$, taken in $ℝ^{k}$ when $\lambda _ {j} \in ℝ$). We prove $𝒑 _ {1}, \dots, 𝒑 _ {m}$ are linearly independent by induction on $m \in \lbrace1, \dots, k\rbrace$ (Horn and Johnson (2012, Lemma 1.3.8)): $m = 1$ holds since $𝒑 _ {1} \ne 𝟎$; given independence for $m - 1$ and $\sum _ {j=1}^{m} c _ {j}𝒑 _ {j} = 𝟎$, applying $𝑨 - \lambda _ {m}𝑰 _ {k}$ gives $𝟎 = \sum _ {j=1}^{m-1} c _ {j}(\lambda _ {j} - \lambda _ {m})𝒑 _ {j}$, so the induction hypothesis and $\lambda _ {j} - \lambda _ {m} \ne 0$ ($j \lt m$) force $c _ {1} = \dots = c _ {m-1} = 0$, leaving $c _ {m}𝒑 _ {m} = 𝟎$ and thus $c _ {m} = 0$. At $m = k$, $𝑷 := [𝒑 _ {1} \cdots 𝒑 _ {k}]$ has rank $k$ and is nonsingular, so $𝑨𝑷 = \boldsymbol{P\Lambda}$ yields $𝑨 = \boldsymbol{P\Lambda P}^{-1}$ and $𝑷^{-1}𝑨𝑷 = \boldsymbol{\Lambda}$.

**Note.** Section A.13 Matrix Decompositions. Source passage: Appendix_A/Appendix_A.md, lines 571-571; manuscript p. 967.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppA/InversesDetAndSpectral.lean#L1477-L1544)

---

### Definition (A.13 matrix square root)

**Depends on:** Definition (A.10 positive semi-definite and positive definite matrices)

**Statement.**
**Matrix Square Root**: If $𝑨$ is $k \times k$ and positive definite we can find a matrix $𝑩$ such that $𝑨=𝑩 𝑩^{\prime}$. We call $𝑩$ a **matrix square root** of $𝑨$ and is typically written as $𝑩=𝑨^{1 / 2}$.

The matrix $𝑩$ need not be unique. One matrix square root is obtained using the spectral decomposition $𝑨=𝑯 \Lambda 𝑯^{\prime}$. Then $𝑩=𝑯 \Lambda^{1 / 2} 𝑯^{\prime}$ is itself symmetric and positive definite and satisfies $𝑨=𝑩 𝑩$. Another matrix square root is the Cholesky decomposition, described in Section A.16.

**Note (addendum).** Mathematical completion: Distinguish general *Gram square-root factors* $𝑩 \in ℝ^{k \times k}$ satisfying $𝑨 = 𝑩𝑩^{\prime}$—which exist for every symmetric positive *semi-definite* $𝑨 \ge 0$ (Horn and Johnson (2012, Theorem 7.2.7)) and are non-unique up to right-multiplication by any $k \times k$ orthogonal matrix $𝑸$ ($𝑸^{\prime}𝑸 = 𝑰 _ {k} \implies (𝑩𝑸)(𝑩𝑸)^{\prime} = 𝑩𝑩^{\prime} = 𝑨$)— from the *principal symmetric positive semi-definite square root* $𝑨^{1/2} := \boldsymbol{H\Lambda}^{1/2}𝑯^{\prime}$ (`CFC.sqrt` in `Mathlib`), which is the **unique** symmetric matrix $𝑺 \ge 0$ satisfying $𝑺^{2} = 𝑨$ (Horn and Johnson (2012, Theorem 7.2.6)). *Uniqueness proof*: If $𝑺 \ge 0$ satisfies $𝑺^{2} = 𝑨$, write $𝑺 = 𝑼𝑫𝑼^{\prime}$ with $𝑼^{\prime}𝑼 = 𝑰 _ {k}$ and $d _ {i} \ge 0$ (`Theorem A.4` item 4), so $𝑨 = 𝑼𝑫^{2}𝑼^{\prime}$; for any $𝒗$ in the $\mu$-eigenspace of $𝑨$ (${\mu \ge 0}$), $0 = \Vert(𝑨 - \mu 𝑰 _ {k})𝒗\Vert^{2} = \sum _ {i=1}^{k}(d _ {i}^{2} - \mu)^{2}(𝑼^{\prime}𝒗) _ {i}^{2}$ forces $d _ {i} = \sqrt{\mu}$ wherever $(𝑼^{\prime}𝒗) _ {i} \ne 0$, whence $𝑺𝒗 = 𝑼𝑫𝑼^{\prime}𝒗 = \sqrt{\mu}\thinspace 𝒗 = \boldsymbol{H\Lambda}^{1/2}𝑯^{\prime}𝒗$ on every eigenspace of $𝑨$ and thus on all of $ℝ^{k}$ (whereas without requiring $𝑺 \ge 0$, even $𝑰 _ {2}$ has infinitely many symmetric square roots $\bigl[\substack{\cos\theta\cr \sin\theta}\mkern4mu \substack{\sin\theta\cr -\cos\theta}\bigr]$).

**Note.** Notes that a matrix square root $𝑩$ satisfying $𝑨=𝑩𝑩^{\prime}$ need not be unique, and exhibits both the symmetric positive definite spectral square root $𝑩=𝑯\Lambda^{1/2}𝑯^{\prime}$ and the Cholesky factor of Section A.16. Section A.13 Matrix Decompositions. Source passage: Appendix_A/Appendix_A.md, lines 573-575; manuscript p. 967.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

---

### Result (A.13 singular value decomposition)

**Depends on:** Definition (A.7 unit vectors and orthogonal and orthonormal vectors and matrices), Definition (A.12 singular values)

**Regime.** Deterministic; k x r real matrix A.

**Delivers.** Singular value decomposition A = U Lambda V' with orthonormal U and V and k x r diagonal singular-value matrix Lambda.

**Statement.**
**Singular Value Decomposition**: If $𝑨$ is $k \times r$ then $𝑨=𝑼 \Lambda 𝑽^{\prime}$ where $𝑼$ is $k \times k, \boldsymbol{\Lambda}$ is $k \times r$ and $𝑽$ is $r \times r$. $𝑼$ and $𝑽$ are orthonormal ($𝑼^{\prime} 𝑼=𝑰 _ {k}$ and $𝑽^{\prime} 𝑽=𝑰 _ {r}$). $\Lambda$ is a diagonal matrix with the singular values of $𝑨$ on the diagonal.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (rectangular $\boldsymbol{\Lambda}$ structure and omitted proof of SVD): Let $𝑨 \in ℝ^{k \times r}$ ($k, r \ge 1$) have $\mathop{\mathrm{rank}}\nolimits(𝑨) = m \le \min(k, r)$ (Horn and Johnson (2012, Theorem 2.6.3), Horn and Johnson (2012, Corollary 2.6.7), and Magnus and Neudecker (2019, Theorem 1.16)). Here the $k \times r$ 'diagonal' matrix $\boldsymbol{\Lambda} = (\Lambda _ {ij}) \in ℝ^{k \times r}$ has $\Lambda _ {jj} = \sigma _ {j}$ for $1 \le j \le \min(k, r)$ ($\sigma _ {1} \ge \dots \ge \sigma _ {m} \gt 0 = \sigma _ {m+1} = \dots = \sigma _ {\min(k, r)}$) and $\Lambda _ {ij} = 0$ for all $i \ne j$ (when $r \gt k$, $\boldsymbol{\Lambda}$ has $r - k$ trailing zero columns corresponding to $\sigma _ {k+1} = \dots = \sigma _ {r} = 0$). *Proof*: Applying `Theorem A.3` and `Theorem A.4` to $𝑨^{\prime}𝑨 \ge 0$ (`Definition (A.12 singular values)`) yields an orthogonal matrix $𝑽 = [𝑽 _ {1}\mkern5mu 𝑽 _ {2}] \in ℝ^{r \times r}$ ($𝑽^{\prime}𝑽 = 𝑽𝑽^{\prime} = 𝑰 _ {r}$, $𝑽 _ {1} \in ℝ^{r \times m}$, $𝑽 _ {2} \in ℝ^{r \times (r-m)}$) such that $𝑽^{\prime}𝑨^{\prime}𝑨𝑽 = \mathop{\mathrm{diag}}\nolimits(\boldsymbol{\Sigma} _ {1}^{2}, 𝟎 _ {(r-m)\times(r-m)})$ where $\boldsymbol{\Sigma} _ {1} := \mathop{\mathrm{diag}}\nolimits(\sigma _ {1}, \dots, \sigma _ {m}) \gt 0$ (if $m = 0$, $𝑨 = 𝟎$, $𝑼 = 𝑰 _ {k}$, $𝑽 = 𝑰 _ {r}$, $\boldsymbol{\Lambda} = 𝟎$ work trivially). First, $𝑽 _ {2}^{\prime}𝑨^{\prime}𝑨𝑽 _ {2} = 𝟎$ implies $\mathop{\mathrm{tr}}\nolimits((𝑨𝑽 _ {2})^{\prime}(𝑨𝑽 _ {2})) = 0$ and hence $𝑨𝑽 _ {2} = 𝟎 _ {k \times (r-m)}$. Second, setting $𝑼 _ {1} := 𝑨𝑽 _ {1}\boldsymbol{\Sigma} _ {1}^{-1} \in ℝ^{k \times m}$ gives $𝑼 _ {1}^{\prime}𝑼 _ {1} = \boldsymbol{\Sigma} _ {1}^{-1}(𝑽 _ {1}^{\prime}𝑨^{\prime}𝑨𝑽 _ {1})\boldsymbol{\Sigma} _ {1}^{-1} = \boldsymbol{\Sigma} _ {1}^{-1}\boldsymbol{\Sigma} _ {1}^{2}\boldsymbol{\Sigma} _ {1}^{-1} = 𝑰 _ {m}$; extend $𝑼 _ {1}$ via Gram–Schmidt to an orthogonal matrix $𝑼 = [𝑼 _ {1}\mkern5mu 𝑼 _ {2}] \in ℝ^{k \times k}$ ($𝑼^{\prime}𝑼 = 𝑰 _ {k}$). Then $\boldsymbol{U\Lambda V}^{\prime} = [𝑼 _ {1}\mkern5mu 𝑼 _ {2}]\bigl[\substack{\boldsymbol{\Sigma} _ {1}\cr 𝟎}\mkern4mu \substack{𝟎\cr 𝟎}\bigr]\bigl[\substack{𝑽 _ {1}^{\prime}\cr 𝑽 _ {2}^{\prime}}\bigr] = 𝑼 _ {1}\boldsymbol{\Sigma} _ {1}𝑽 _ {1}^{\prime} = 𝑨𝑽 _ {1}𝑽 _ {1}^{\prime} = 𝑨(𝑽 _ {1}𝑽 _ {1}^{\prime} + 𝑽 _ {2}𝑽 _ {2}^{\prime}) = 𝑨𝑽𝑽^{\prime} = 𝑨$.

**Note.** Section A.13 Matrix Decompositions. Source passage: Appendix_A/Appendix_A.md, lines 577-577; manuscript p. 967.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppA/InversesDetAndSpectral.lean#L1548-L1686)

---

[Previous part](part_02.md) · [Next part](part_04.md)
