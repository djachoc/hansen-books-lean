[Econometrics: records](../README.md) / [`appendix_a`](README.md)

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
