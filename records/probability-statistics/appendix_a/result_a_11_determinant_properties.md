[Probability and Statistics: records](../README.md) / [`appendix_a`](README.md)

### Result (A.11 determinant properties)

**Depends on:** Definition (A.11 square matrix), Definition (A.11 nonsingular matrix), Definition (A.11 matrix inverse), Definition (A.11 determinant)

**Regime.** deterministic; square matrix A (non-singular in Item 2)

**Delivers.** singularity characterization det A = 0 and inverse determinant identity det A^{-1} = 1 / det A

**Statement.**
Useful properties are:

1. $\mathop{\mathrm{det}}\nolimits 𝑨=0$ if and only if $𝑨$ is singular.
2. $\mathop{\mathrm{det}}\nolimits 𝑨^{-1}=\frac{1}{\mathop{\mathrm{det}}\nolimits 𝑨}$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of determinant properties): In item 1, $𝑨 \in ℝ^{k \times k}$ is any square matrix (\"singular\" means not nonsingular in `Definition (A.11 nonsingular matrix)`, i.e., $\exists 𝒄 \in ℝ^{k} \setminus \lbrace 𝟎\rbrace$ with $𝑨𝒄 = 𝟎$); item 2 implicitly requires $𝑨 \in ℝ^{k \times k}$ to be nonsingular so $𝑨^{-1}$ exists and $\det 𝑨 \ne 0$ (`Matrix.det_mul`, `Matrix.isUnit_iff_isUnit_det`, and `Matrix.det_nonsing_inv` in `Mathlib`; Horn and Johnson (2012, Section 0.3) and companion `hansen_2022_econometrics :: Theorem A.1`). *Self-contained proofs* from `Definition (A.11 determinant)`: First establish multiplicativity $\det(𝑨𝑩) = (\det 𝑨)(\det 𝑩)$ for $𝑨, 𝑩 \in ℝ^{k \times k}$: writing column $j$ of $𝑨𝑩$ as $𝑨𝒃 _ {j} = \sum _ {\ell _ {j}=1}^{k} b _ {\ell _ {j},j}𝒂 _ {\ell _ {j}}$ and expanding by column multilinearity gives $\det[𝑨𝒃 _ {1}, \dots, 𝑨𝒃 _ {k}] = \sum _ {\ell _ {1}, \dots, \ell _ {k}=1}^{k}(\prod _ {j=1}^{k} b _ {\ell _ {j},j})\det[𝒂 _ {\ell _ {1}}, \dots, 𝒂 _ {\ell _ {k}}]$; by alternatingness every tuple with a repeated index vanishes, leaving permutations $\sigma : j \mapsto \ell _ {j}$ in $S _ {k}$ for which $\det[𝒂 _ {\sigma(1)}, \dots, 𝒂 _ {\sigma(k)}] = \mathop{\mathrm{sgn}}\nolimits(\sigma)\det 𝑨$, so $\det(𝑨𝑩) = (\det 𝑨)\sum _ {\sigma \in S _ {k}} \mathop{\mathrm{sgn}}\nolimits(\sigma)\prod _ {j=1}^{k} b _ {\sigma(j),j} = (\det 𝑨)(\det 𝑩^{\prime}) = (\det 𝑨)(\det 𝑩)$. (1) If $𝑨$ is singular, $\sum _ {j=1}^{k} c _ {j}𝒂 _ {j} = 𝟎$ with some $c _ {m} \ne 0$; substituting $𝒂 _ {m} = -\sum _ {j \ne m}(c _ {j}/c _ {m})𝒂 _ {j}$ into column $m$ expands into determinants with repeated columns, each equal to ${0}$, so $\det 𝑨 = 0$. Conversely, if $𝑨$ is nonsingular, $𝑨^{-1}$ exists (`Definition (A.11 matrix inverse)`) and multiplicativity on $𝑨𝑨^{-1} = 𝑰 _ {k}$ gives $(\det 𝑨)(\det 𝑨^{-1}) = \det 𝑰 _ {k} = 1$, forcing $\det 𝑨 \ne 0$. (2) Dividing $(\det 𝑨)(\det 𝑨^{-1}) = 1$ by $\det 𝑨 \ne 0$ immediately gives $\det 𝑨^{-1} = 1/\det 𝑨$. Furthermore, for a ${2 \times 2}$ block matrix $𝑴 = \bigl[\substack{𝑨 _ {11}\cr 𝑨 _ {21}}\mkern4mu \substack{𝑨 _ {12}\cr 𝑨 _ {22}}\bigr]$ with nonsingular pivot $𝑨 _ {11}$, factoring $𝑴 = \bigl[\substack{𝑰\cr 𝑨 _ {21}𝑨 _ {11}^{-1}}\mkern4mu \substack{𝟎\cr 𝑰}\bigr]\bigl[\substack{𝑨 _ {11}\cr 𝟎}\mkern4mu \substack{𝑨 _ {12}\cr 𝑨 _ {22} - 𝑨 _ {21}𝑨 _ {11}^{-1}𝑨 _ {12}}\bigr]$ and applying multiplicativity and block-triangularity (`Matrix.det_fromBlocks_one₁₁`; Horn and Johnson (2012, Section 0.8.5)) yields the **Schur block-determinant identity** $\det 𝑴 = (\det 𝑨 _ {11})\det(𝑨 _ {22} - 𝑨 _ {21}𝑨 _ {11}^{-1}𝑨 _ {12})$ (and at $𝑴 = \bigl[\substack{𝑰 _ {k}\cr 𝑽^{\prime}}\mkern4mu \substack{-𝑼\cr 𝑰 _ {r}}\bigr]$ yields Sylvester's determinant identity $\det(𝑰 _ {k} + 𝑼𝑽^{\prime}) = \det(𝑰 _ {r} + 𝑽^{\prime}𝑼){}$).

**Note.** Section A.11 Matrix Algebra. Source passage: Appendix_A/Appendix_A.md, lines 482-485; manuscript p. 381.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/AppA/MatrixAlgebra.lean#L132-L138)
