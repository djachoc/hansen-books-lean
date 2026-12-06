[Econometrics: records](../README.md) / [`appendix_a`](README.md)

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
