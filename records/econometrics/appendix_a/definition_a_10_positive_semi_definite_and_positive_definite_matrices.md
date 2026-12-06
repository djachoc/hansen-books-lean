[Econometrics: records](../README.md) / [`appendix_a`](README.md)

### Definition (A.10 positive semi-definite and positive definite matrices)

**Depends on:** Definition (A.1 square symmetric diagonal and triangular matrices), Definition (A.4 scalar product vector inner product and orthogonality)

**Statement.**
We say that a $k \times k$ real symmetric square matrix $𝑨$ is **positive semi-definite** if for all $𝒄 \neq 0, 𝒄^{\prime} 𝑨 𝒄 \geq 0$. This is written as $𝑨 \geq 0$. We say that $𝑨$ is **positive definite** if for all $𝒄 \neq 0, 𝒄^{\prime} 𝑨 𝒄\gt0$. This is written as $𝑨\gt0$.

**Note (addendum).** Mathematical completion: Symmetry $𝑨 = 𝑨^{\prime}$ is an essential part of this definition (`Matrix.PosSemidef` and `Matrix.PosDef` in `Mathlib` likewise bundle Hermitian symmetry): for an asymmetric matrix $𝑴 \in ℝ^{k \times k}$, $𝒄^{\prime}𝑴𝒄 = \frac{1}{2}𝒄^{\prime}(𝑴 + 𝑴^{\prime})𝒄$ depends only on $(𝑴 + 𝑴^{\prime})/2$ (e.g., $𝑴 = \bigl[\substack{1\cr -1}\mkern4mu \substack{1\cr 1}\bigr]$ satisfies $𝒄^{\prime}𝑴𝒄 = \Vert 𝒄\Vert^{2} \gt 0$ for all $𝒄 \ne 𝟎$, yet has complex eigenvalues $1 \pm \mathrm{i}$ and violates `Theorem A.4`). Note also that $𝒄^{\prime}𝑨𝒄 \ge 0$ for all $𝒄 \ne 𝟎$ is equivalent to $𝒄^{\prime}𝑨𝒄 \ge 0$ for all $𝒄 \in ℝ^{k}$ since $𝟎^{\prime}𝑨𝟎 = 0$, and induces the Loewner partial order on symmetric $k \times k$ matrices via $𝑨 \ge 𝑩 \iff 𝑨 - 𝑩 \ge 0$ and $𝑨 \gt 𝑩 \iff 𝑨 - 𝑩 \gt 0$ (Horn and Johnson (2012, Definition 7.7.1)).

**Note.** Section A.10 Positive Definite Matrices. Source passage: Appendix_A/Appendix_A.md, lines 470-470; manuscript p. 965.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2
