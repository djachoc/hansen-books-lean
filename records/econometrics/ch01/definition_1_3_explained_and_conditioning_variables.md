[Econometrics: records](../README.md) / [`ch01`](README.md)

### Definition (1.3 explained and conditioning variables)

**Depends on:** none

**Statement.**
Economists typically denote variables by the italicized roman characters $Y, X$, and/or $Z$. The convention in econometrics is to use the character $Y$ to denote the variable to be explained, while the characters $X$ and $Z$ are used to denote the conditioning (explaining) variables. Following mathematical practice, random variables and vectors are denoted by upper case roman characters such as $Y$ and $X$. We make an exception for equation errors which we typically denote by the lower case letters $e, u$, or $v$.

**Note (addendum).** Mathematical completion: Measure-theoretically, $Y : \Omega \to ℝ^{m}$, $X : \Omega \to ℝ^{k}$, $Z : \Omega \to ℝ^{\ell}$, and the lowercase equation errors $e, u, v : \Omega \to ℝ^{m}$ are all $(ℱ, ℬ)$-measurable maps defined on a common underlying probability space $(\Omega, ℱ, ℙ)$; in Lean 4 / `Mathlib` type signatures, lowercase $e, u, v$ must therefore be typed as measurable functions on $\Omega$ rather than deterministic scalars in $ℝ^{m}$ (`hansen_2022_probabilitystatistics :: Definition (notation: Common Symbols)`). Furthermore, decomposing $Y$ into its conditional expectation given $X$ plus an equation error, $Y = 𝔼[Y \mid X] + e$ with $𝔼[e \mid X] = 0$ $ℙ$-almost surely, is well-posed only when $Y$ is integrable ($𝔼\Vert Y\Vert \lt \infty$, i.e. `Integrable Y P` in `Mathlib`), in which case $𝔼[Y \mid X]$ is $\sigma(X)$-measurable and unique up to $ℙ$-null sets.

**Note.** Section 1.3 Econometric Terms. Source passage: Ch_01/Ch_01.md, lines 51-51; manuscript p. 3.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
