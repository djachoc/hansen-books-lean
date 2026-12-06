[Econometrics: records](../README.md) / [`appendix_a`](README.md)

### Definition (A.4 partitioned matrix multiplication)

**Depends on:** Definition (A.1 identity matrix), Definition (A.1 partitioned matrix), Definition (A.4 matrix multiplication)

**Statement.**
An alternative way to write the matrix product is to use matrix partitions. For example,

$$
    𝑨 𝑩=\left[\begin{array}{ll}
    𝑨 _ {11} & 𝑨 _ {12} \cr
    𝑨 _ {21} & 𝑨 _ {22}
    \end{array}\right]\left[\begin{array}{ll}
    𝑩 _ {11} & 𝑩 _ {12} \cr
    𝑩 _ {21} & 𝑩 _ {22}
    \end{array}\right]=\left[\begin{array}{ll}
    𝑨 _ {11} 𝑩 _ {11}+𝑨 _ {12} 𝑩 _ {21} & 𝑨 _ {11} 𝑩 _ {12}+𝑨 _ {12} 𝑩 _ {22} \cr
    𝑨 _ {21} 𝑩 _ {11}+𝑨 _ {22} 𝑩 _ {21} & 𝑨 _ {21} 𝑩 _ {12}+𝑨 _ {22} 𝑩 _ {22}
    \end{array}\right] .
$$

As another example,

$$
    \begin{aligned}
    𝑨𝑩 & =\left[\begin{array}{llll}
    𝑨 _ {1} & 𝑨 _ {2} & \cdots & 𝑨 _ {r}
    \end{array}\right]\left[\begin{array}{c}
    𝑩 _ {1} \cr
    𝑩 _ {2} \cr
    \vdots \cr
    𝑩 _ {r}
    \end{array}\right] \cr
    & =𝑨 _ {1} 𝑩 _ {1}+𝑨 _ {2} 𝑩 _ {2}+\cdots+𝑨 _ {r} 𝑩 _ {r} \cr
    & =\sum _ {j=1}^{r} 𝑨 _ {j} 𝑩 _ {j} .
    \end{aligned}
$$

An important property of the identity matrix is that if $𝑨$ is $k \times r$ then $𝑨 𝑰 _ {r}=𝑨$ and $𝑰 _ {k} 𝑨=𝑨$.

**Note (addendum).** Mathematical completion: Partitioned multiplication $(𝑨𝑩) _ {it} = \sum _ {\ell=1}^{q} 𝑨 _ {i\ell}𝑩 _ {\ell t}$ requires *conformal block partitioning* (`Matrix.fromBlocks_multiply` in `Mathlib`; Horn and Johnson (2012, Section 0.7.2)): if $𝑨 = (𝑨 _ {i\ell})$ has block dimensions $(m _ {1}, \dots, m _ {p}) \times (r _ {1}, \dots, r _ {q})$ and $𝑩 = (𝑩 _ {\ell t})$ has block dimensions $(r _ {1}^{\prime}, \dots, r _ {q^{\prime}}^{\prime}) \times (s _ {1}, \dots, s _ {u})$, then not only must the total inner dimension match ($\sum _ {\ell=1}^{q} r _ {\ell} = \sum _ {\ell=1}^{q^{\prime}} r _ {\ell}^{\prime}$), but the intermediate block partition must agree block-by-block ($q = q^{\prime}$ and $r _ {\ell} = r _ {\ell}^{\prime}$ for every $\ell = 1, \dots, q$) so each product $𝑨 _ {i\ell}𝑩 _ {\ell t} \in ℝ^{m _ {i} \times s _ {t}}$ is defined. Splitting the scalar sum $\sum _ {\nu=1}^{R} a _ {\alpha\nu}b _ {\nu\beta}$ along the contiguous index blocks of lengths $r _ {1}, \dots, r _ {q}$ then yields the block formula directly.

**Note.** Section A.4 Matrix Multiplication. Source passage: Appendix_A/Appendix_A.md, lines 178-210; manuscript p. 960-961.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2
