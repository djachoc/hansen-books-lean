[Econometrics: records](../README.md) / [`appendix_a`](README.md)

### Definition (A.1 square symmetric diagonal and triangular matrices)

**Depends on:** Definition (A.1 scalars vectors and matrices), Definition (A.1 matrix transpose)

**Statement.**
A matrix is **square** if $k=r$. A square matrix is **symmetric** if $𝑨=𝑨^{\prime}$, which requires $a _ {i j}=a _ {j i}$. A square matrix is **diagonal** if the off-diagonal elements are all zero, so that $a _ {i j}=0$ if $i \neq j$. A square matrix is **upper (lower) diagonal** if all elements below (above) the diagonal equal zero.

**Note (addendum).** Mathematical completion: For $𝑨 = (a _ {ij}) \in ℝ^{k \times k}$ (`Matrix (Fin k) (Fin k) ℝ` in `Mathlib`), symmetry $𝑨 = 𝑨^{\prime}$ requires $a _ {i j} = a _ {j i}$ for all $1 \le i, j \le k$ (`Matrix.IsSymm`). What the text calls 'upper (lower) diagonal' is standardly termed **upper (lower) triangular** (matching `Theorem A.1` item 10 and Sections A.13, A.16, and A.17): $𝑨$ is upper triangular if $a _ {i j} = 0$ whenever $i \gt j$ (`Matrix.BlockTriangular`), lower triangular if $a _ {i j} = 0$ whenever $i \lt j$, and diagonal if and only if $𝑨$ is simultaneously upper and lower triangular ($a _ {i j} = 0$ for all $i \ne j$).

**Note.** Section A.1 Notation. Source passage: Appendix_A/Appendix_A.md, lines 84-84; manuscript p. 959.
