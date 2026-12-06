[Econometrics: records](../README.md) / [`appendix_a`](README.md)

### Definition (A.1 partitioned matrix)

**Depends on:** Definition (A.1 scalars vectors and matrices)

**Statement.**
A **partitioned matrix** takes the form

$$
    𝑨=\left[\begin{array}{cccc}
    𝑨 _ {11} & 𝑨 _ {12} & \cdots & 𝑨 _ {1 r} \cr
    𝑨 _ {21} & 𝑨 _ {22} & \cdots & 𝑨 _ {2 r} \cr
    \vdots & \vdots & & \vdots \cr
    𝑨 _ {k 1} & 𝑨 _ {k 2} & \cdots & 𝑨 _ {k r}
    \end{array}\right]
$$

where the $𝑨 _ {i j}$ denote matrices, vectors and/or scalars.

**Note (addendum).** Mathematical completion: Well-posedness of a $k \times r$ block-partitioned matrix $𝑨 = (𝑨 _ {ij}) _ {1 \le i \le k,\thinspace 1 \le j \le r}$ as a single rectangular matrix (`Matrix.fromBlocks` in `Mathlib`; Horn and Johnson (2012, Section 0.7.2)) requires conformal row and column block dimensions: there must exist row counts $m _ {1}, \dots, m _ {k} \ge 1$ and column counts $n _ {1}, \dots, n _ {r} \ge 1$ such that every block $𝑨 _ {i j}$ has exact dimensions $m _ {i} \times n _ {j}$, yielding total matrix dimensions $(\sum _ {i=1}^{k} m _ {i}) \times (\sum _ {j=1}^{r} n _ {j})$ and blockwise transpose $(𝑨^{\prime}) _ {ji} = 𝑨 _ {ij}^{\prime}$.

**Note.** Section A.1 Notation. Source passage: Appendix_A/Appendix_A.md, lines 97-108; manuscript p. 959.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2
