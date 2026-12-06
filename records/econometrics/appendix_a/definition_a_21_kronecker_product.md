[Econometrics: records](../README.md) / [`appendix_a`](README.md)

### Definition (A.21 Kronecker product)

**Depends on:** Definition (A.1 partitioned matrix), Definition (A.4 scalar product vector inner product and orthogonality)

**Statement.**
Let $𝑨=\left(a _ {i j}\right)$ be an $m \times n$ matrix and let $𝑩$ be any matrix. The **Kronecker product** of $𝑨$ and $𝑩$, denoted $𝑨 \otimes 𝑩$, is the matrix

$$
    𝑨 \otimes 𝑩=\left[\begin{array}{cccc}
    a _ {11} 𝑩 & a _ {12} 𝑩 & \cdots & a _ {1 n} 𝑩 \cr
    a _ {21} 𝑩 & a _ {22} 𝑩 & \cdots & a _ {2 n} 𝑩 \cr
    \vdots & \vdots & & \vdots \cr
    a _ {m 1} 𝑩 & a _ {m 2} 𝑩 & \cdots & a _ {m n} 𝑩
    \end{array}\right] .
$$

**Note (addendum).** Mathematical completion: Unlike ordinary matrix multiplication, $𝑨 \otimes 𝑩$ (`Matrix.kroneckerMap (*)` in `Mathlib`; Magnus and Neudecker (2019, Section 2.2) and Horn and Johnson (1991, Definition 4.2.1)) is defined for **all** matrix dimensions $𝑨 = (a _ {ij}) \in ℝ^{m \times n}$ and $𝑩 = (b _ {rs}) \in ℝ^{p \times q}$ without conformability restrictions, producing an $(mp) \times (nq)$ matrix with scalar entry $(𝑨 \otimes 𝑩) _ {(i-1)p+r,\thinspace(j-1)q+s} = a _ {ij}b _ {rs}$ ($1 \le i \le m, 1 \le j \le n, 1 \le r \le p, 1 \le s \le q$). It is bilinear in both arguments (so $𝑨 \otimes (𝑩 + 𝑪) = 𝑨 \otimes 𝑩 + 𝑨 \otimes 𝑪$ and $(c𝑨) \otimes 𝑩 = 𝑨 \otimes (c𝑩) = c(𝑨 \otimes 𝑩){}$) and non-commutative in general ($𝑨 \otimes 𝑩 \ne 𝑩 \otimes 𝑨$, though they are permutation-equivalent via commutation matrices; Horn and Johnson (1991, Corollary 4.3.10)).

**Note.** Section A.21 Kronecker Products and the Vec Operator. Source passage: Appendix_A/Appendix_A.md, lines 1035-1044; manuscript p. 976.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (1991). Topics in Matrix Analysis. Cambridge University Press. · [DOI 10.1017/CBO9780511840371](https://doi.org/10.1017/CBO9780511840371) · ISBN 0-521-30587-X (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)
