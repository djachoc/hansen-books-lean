[Econometrics: records](../README.md) / [`ch01`](README.md)

### Definition (1.3 scalar vector and matrix notation)

**Depends on:** none

**Statement.**
Real numbers (elements of the real line $ℝ$, also called **scalars**) are written using lower case italics such as $x$. Vectors (elements of $ℝ^{k}$) are typically also written using lower case italics such as $x$, or using lower case bold italics such as $𝒙$. We use bold in matrix algebraic expressions for compatibility with matrix notation.

Matrices are written using upper case bold italics such as $𝑿$. Our notation will not make a distinction between random and non-random matrices. Typically we use $𝑼, 𝑽, 𝑿, 𝒀, 𝒁$ to denote random matrices and use $𝑨, 𝑩, 𝑪, 𝑾$ to denote non-random matrices.

**Note (addendum).** Mathematical completion: Formalization in Lean 4 / `Mathlib` must disambiguate two overloaded conventions (`hansen_2022_probabilitystatistics :: Definition (notation: Notation)`): (1) vectors $x \in ℝ^{k}$ ($k \ge 1$) default to $k \times 1$ column vectors (`Matrix (Fin k) (Fin 1) ℝ`), while unbolded lowercase italics overload deterministic scalars in $ℝ$, deterministic column vectors in $ℝ^{k}$, and random equation errors; and (2) uppercase bold symbols do not distinguish fixed deterministic matrices $𝑨 \in ℝ^{r \times c}$ from random matrices $𝑿 : (\Omega, ℱ, ℙ) \to (ℝ^{n \times k}, ℬ(ℝ^{n \times k}))$ (measurable matrix-valued maps, equivalently matrices of $ℱ$-measurable scalar entries $X _ {ij} : \Omega \to ℝ$). Consequently, matrix algebraic operations on random matrices such as $(𝑿^{\prime}𝑿)^{-1}$ are pointwise partial operations on $\Omega$ requiring nonsingularity $\det(𝑿(\omega)^{\prime}𝑿(\omega)) \ne 0$ either $ℙ$-almost surely (for exact finite-sample properties) or on events whose probability converges to ${1}$ as $n \to \infty$ (for asymptotic theory).

**Note.** Section 1.3 Econometric Terms. Source passage: Ch_01/Ch_01.md, lines 53-55; manuscript p. 3.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
