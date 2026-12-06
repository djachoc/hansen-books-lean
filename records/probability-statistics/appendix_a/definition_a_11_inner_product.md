[Probability and Statistics: records](../README.md) / [`appendix_a`](README.md)

### Definition (A.11 inner product)

**Depends on:** Definition A.5, Definition (A.11 vector), Definition (A.11 transpose)

**Statement.**
If $𝒂$ and $𝒃$ are both $k \times 1$, then their inner product is

$$
    𝒂^{\prime} 𝒃=a _ {1} b _ {1}+a _ {2} b _ {2}+\cdots+a _ {k} b _ {k}=\sum _ {j=1}^{k} a _ {j} b _ {j} .
$$

Note that $𝒂^{\prime} 𝒃=𝒃^{\prime} 𝒂$.

**Note (addendum).** Mathematical completion: Assumes $𝒂, 𝒃 \in ℝ^{k}$ ($k \ge 1$; `dotProduct` / `EuclideanSpace` in `Mathlib`, companion `hansen_2022_econometrics :: Definition (A.4 scalar product vector inner product and orthogonality)`); on $ℂ^{k}$ the Hermitian inner product must use complex conjugation $𝒂^{\ast}𝒃 := \sum _ {j=1}^{k} \overline{a _ {j}} b _ {j}$ (`hansen_2022_econometrics :: Definition (A.2 complex vectors matrices and conjugate transpose)`; Horn and Johnson (2012, Section 0.2.5)). On $ℝ^{k}$, this symmetric bilinear positive-definite form induces the Euclidean norm $\Vert 𝒂\Vert = \Vert 𝒂\Vert _ {2} := (𝒂^{\prime}𝒂)^{1/2}$ (used earlier in `Definition A.12` and `Definition (4.18 Euclidean norm)`; `hansen_2022_econometrics :: Definition (A.22 Euclidean norm p-norm 1-norm and sup-norm)`), which satisfies the **Cauchy–Schwarz inequality** $\vert 𝒂^{\prime}𝒃\vert \le \Vert 𝒂\Vert\thinspace\Vert 𝒃\Vert$ (Horn and Johnson (2012, Theorem 5.1.4) and `hansen_2022_econometrics :: Result (Schwarz Inequality B.12)`: trivially ${0 \le 0}$ if $𝒃 = 𝟎$, and for $𝒃 \ne 𝟎$ from $0 \le \Vert 𝒂 - (𝒂^{\prime}𝒃/\Vert 𝒃\Vert^{2})𝒃\Vert^{2} = \Vert 𝒂\Vert^{2} - (𝒂^{\prime}𝒃)^{2}/\Vert 𝒃\Vert^{2}$) and the triangle inequality $\Vert 𝒂 + 𝒃\Vert = (\Vert 𝒂\Vert^{2} + 2𝒂^{\prime}𝒃 + \Vert 𝒃\Vert^{2})^{1/2} \le \Vert 𝒂\Vert + \Vert 𝒃\Vert$ (Horn and Johnson (2012, Corollary 5.1.7); `hansen_2022_econometrics :: Result (Minkowski's Inequality B.13)`). Moreover, all norms on finite-dimensional $ℝ^{k}$ are equivalent (Horn and Johnson (2012, Corollary 5.4.5)): for $\Vert 𝒂\Vert _ {1} := \sum _ {j=1}^{k} \vert a _ {j}\vert$ and $\Vert 𝒂\Vert _ {\infty} := \max _ {1 \le j \le k} \vert a _ {j}\vert$, Cauchy–Schwarz on $\sum _ {j=1}^{k} 1 \cdot \vert a _ {j}\vert$ yields $\Vert 𝒂\Vert _ {\infty} \le \Vert 𝒂\Vert _ {2} \le \Vert 𝒂\Vert _ {1} \le \sqrt{k}\Vert 𝒂\Vert _ {2} \le k\Vert 𝒂\Vert _ {\infty}$ (`hansen_2022_econometrics :: Result (Norm Equivalence B.20)`).

**Note.** Section A.11 Matrix Algebra. Source passage: Appendix_A/Appendix_A.md, lines 420-426; manuscript p. 380.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2
