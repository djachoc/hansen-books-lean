[Probability and Statistics: records](../README.md) / [`appendix_a`](README.md)

### Definition (A.11 positive semi-definite matrix)

**Depends on:** Definition (A.11 vector), Definition (A.11 transpose), Definition (A.11 symmetric matrix), Definition (A.11 conformable matrices and matrix product)

**Statement.**
A $k \times k$ real symmetric square matrix $𝑨$ is **positive semi-definite** if for all $𝒄 \neq 0, 𝒄^{\prime} 𝑨 𝒄 \geq 0$. This is written as $𝑨 \geq 0$.

**Note (addendum).** Mathematical completion: Symmetry $𝑨 = 𝑨^{\prime}$ (`Definition (A.11 symmetric matrix)`) is an essential component of this definition (`Matrix.PosSemidef` in `Mathlib` likewise bundles Hermitian symmetry; companion `hansen_2022_econometrics :: Definition (A.10 positive semi-definite and positive definite matrices)`): for an asymmetric matrix $𝑴 \in ℝ^{k \times k}$, $𝒄^{\prime}𝑴𝒄 = (𝒄^{\prime}𝑴𝒄)^{\prime} = 𝒄^{\prime}𝑴^{\prime}𝒄 = \frac{1}{2}𝒄^{\prime}(𝑴 + 𝑴^{\prime})𝒄$ ignores the skew-symmetric part $\frac{1}{2}(𝑴 - 𝑴^{\prime})$ (for instance, $𝑴 = \bigl[\substack{1\cr -1}\mkern4mu \substack{1\cr 1}\bigr]$ satisfies $𝒄^{\prime}𝑴𝒄 = \Vert 𝒄\Vert^{2} \gt 0$ for all $𝒄 \ne 𝟎$ yet has non-real eigenvalues $1 \pm \mathrm{i}$ and fails orthogonal diagonalizability). Note also that $𝒄^{\prime}𝑨𝒄 \ge 0$ for all $𝒄 \ne 𝟎$ is equivalent to $𝒄^{\prime}𝑨𝒄 \ge 0$ for all $𝒄 \in ℝ^{k}$ since $𝟎^{\prime}𝑨𝟎 = 0$, and that for symmetric $𝑨 \ge 0$ one has $𝒄^{\prime}𝑨𝒄 = 0 \iff {𝑨𝒄} = 𝟎$ (Horn and Johnson (2012, Observation 7.1.6): $0 \le (t𝒄 + 𝑨𝒄)^{\prime}𝑨(t𝒄 + 𝑨𝒄) = 2t\Vert{𝑨𝒄}\Vert^{2} + 𝒄^{\prime}𝑨^{3}𝒄$ for all $t \in ℝ$ forces $\Vert{𝑨𝒄}\Vert = 0$; compare covariance matrices $\boldsymbol{\Sigma} = 𝔼[(𝑿 - \boldsymbol{\mu})(𝑿 - \boldsymbol{\mu})^{\prime}] \ge 0$ in `Theorem 4.21`).

**Note.** Section A.11 Matrix Algebra. Source passage: Appendix_A/Appendix_A.md, lines 469-469; manuscript p. 381.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2
