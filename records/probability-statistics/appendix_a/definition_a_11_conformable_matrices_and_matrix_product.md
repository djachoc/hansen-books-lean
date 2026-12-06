[Probability and Statistics: records](../README.md) / [`appendix_a`](README.md)

### Definition (A.11 conformable matrices and matrix product)

**Depends on:** Definition (A.11 vector), Definition (A.11 matrix), Definition (A.11 inner product)

**Statement.**
If $𝑨$ is $k \times r$ and $𝑩$ is $r \times s$, so that the number of columns of $𝑨$ equals the number of rows of $𝑩$, we say that $𝑨$ and $𝑩$ are **conformable**. In this event the matrix product $𝑨 𝑩$ is defined. Writing $𝑨$ as a set of row vectors and $𝑩$ as a set of column vectors (each of length $r$), then the **matrix product** is defined as

$$
    𝑨𝑩=\left[\begin{array}{cccc}
    𝒂 _ {1}^{\prime} 𝒃 _ {1} & 𝒂 _ {1}^{\prime} 𝒃 _ {2} & \cdots & 𝒂 _ {1}^{\prime} 𝒃 _ {s} \cr
    𝒂 _ {2}^{\prime} 𝒃 _ {1} & 𝒂 _ {2}^{\prime} 𝒃 _ {2} & \cdots & 𝒂 _ {2}^{\prime} 𝒃 _ {s} \cr
    \vdots & \vdots & & \vdots \cr
    𝒂 _ {k}^{\prime} 𝒃 _ {1} & 𝒂 _ {k}^{\prime} 𝒃 _ {2} & \cdots & 𝒂 _ {k}^{\prime} 𝒃 _ {s}
    \end{array}\right] .
$$

**Note (addendum).** Mathematical completion: In the displayed block array, $𝒂 _ {i} \in ℝ^{r}$ ($1 \le i \le k$) denotes the column-vector transpose of the $i$-th row of $𝑨 \in ℝ^{k \times r}$ and $𝒃 _ {j} \in ℝ^{r}$ ($1 \le j \le s$) denotes the $j$-th column of $𝑩 \in ℝ^{r \times s}$, so $(𝑨𝑩) _ {ij} = 𝒂 _ {i}^{\prime}𝒃 _ {j} = \sum _ {m=1}^{r} a _ {im}b _ {mj}$ defines $𝑨𝑩 \in ℝ^{k \times s}$ (`Matrix.mul_apply` in `Mathlib`; companion `hansen_2022_econometrics :: Definition (A.4 matrix multiplication)`). Exchanging finite sums establishes associativity $((𝑨𝑩)𝑪) _ {iq} = \sum _ {\ell=1}^{s}(\sum _ {m=1}^{r} a _ {im}b _ {m\ell})c _ {\ell q} = \sum _ {m=1}^{r} a _ {im}(\sum _ {\ell=1}^{s} b _ {m\ell}c _ {\ell q}) = (𝑨(𝑩𝑪)) _ {iq}$ for $𝑪 \in ℝ^{s \times p}$ (`Matrix.mul_assoc`), left/right distributivity (`Matrix.mul_add`, `Matrix.add_mul`), and reverse-order transposition $((𝑨𝑩)^{\prime}) _ {ji} = \sum _ {m=1}^{r} b _ {mj}a _ {im} = (𝑩^{\prime}𝑨^{\prime}) _ {ji}$ (`Matrix.transpose_mul`), whereas matrix multiplication is non-commutative in general even when $k = r = s \ge 2$. Furthermore, the rank of $𝑨𝑩$ satisfies **Sylvester's rank inequality** $\mathop{\mathrm{rank}}\nolimits(𝑨) + \mathop{\mathrm{rank}}\nolimits(𝑩) - r \le \mathop{\mathrm{rank}}\nolimits(𝑨𝑩) \le \min(\mathop{\mathrm{rank}}\nolimits(𝑨), \mathop{\mathrm{rank}}\nolimits(𝑩))$ (Horn and Johnson (2012, Section 0.4.5), by applying Rank–Nullity to $𝑨\vert _ {\mathop{\mathrm{col}}\nolimits(𝑩)}$), and both the spectral norm $\Vert 𝑨\Vert _ {2} := \sup _ {\Vert 𝒙\Vert _ {2}=1} \Vert{𝑨𝒙}\Vert _ {2} = (\lambda _ {\max}(𝑨^{\prime}𝑨))^{1/2}$ (`hansen_2022_econometrics :: Definition (A.23 spectral norm)`) and the Frobenius norm $\Vert 𝑨\Vert _ {F} := (\sum _ {i=1}^{k}\sum _ {m=1}^{r} a _ {im}^{2})^{1/2}$ (`hansen_2022_econometrics :: Definition (A.23 Frobenius norm)`) are sub-multiplicative: $\Vert{𝑨𝑩}\Vert _ {2} \le \Vert 𝑨\Vert _ {2}\Vert 𝑩\Vert _ {2}$ and $\Vert{𝑨𝑩}\Vert _ {F} \le \Vert 𝑨\Vert _ {F}\Vert 𝑩\Vert _ {F}$ (Horn and Johnson (2012, Theorem 5.6.2), Horn and Johnson (2012, Example 5.6.6), and `hansen_2022_econometrics :: Result (Schwarz Matrix Inequality B.15)`), with $\Vert 𝑨\Vert _ {2} \le \Vert 𝑨\Vert _ {F} \le \sqrt{\min(k, r)}\Vert 𝑨\Vert _ {2}$ (`hansen_2022_econometrics :: Result (A.23 equivalence of spectral and Frobenius norms)`).

**Note.** Section A.11 Matrix Algebra. Source passage: Appendix_A/Appendix_A.md, lines 429-438; manuscript p. 380.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2
