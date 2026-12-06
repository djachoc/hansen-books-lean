[Econometrics: records](../README.md) / [`appendix_a`](README.md)

### Definition (A.21 vec operator)

**Depends on:** Definition (A.1 scalars vectors and matrices)

**Statement.**
Let $𝑨=\left[𝒂 _ {1} \quad 𝒂 _ {2} \quad \cdots \quad 𝒂 _ {n}\right]$ be $m \times n$. The **vec** of $𝑨$, denoted by $\mathop{\mathrm{vec}}\nolimits(𝑨)$, is the $m n \times 1$ vector

$$
    \mathop{\mathrm{vec}}\nolimits(𝑨)=\left(\begin{array}{c}
    𝒂 _ {1} \cr
    𝒂 _ {2} \cr
    \vdots \cr
    𝒂 _ {n}
    \end{array}\right) .
$$

**Note (addendum).** Mathematical completion: For fixed dimensions $(m, n)$, $\mathop{\mathrm{vec}}\nolimits : ℝ^{m \times n} \to ℝ^{mn}$ is a linear vector-space isomorphism (`Matrix.vec` in `Mathlib`) with explicit coordinate index $(\mathop{\mathrm{vec}}\nolimits 𝑨) _ {(j-1)m+i} = a _ {ij}$ ($1 \le i \le m, 1 \le j \le n$) and Euclidean inner-product identity $(\mathop{\mathrm{vec}}\nolimits 𝑨)^{\prime}\mathop{\mathrm{vec}}\nolimits 𝑩 = \sum _ {j=1}^{n}\sum _ {i=1}^{m} a _ {ij}b _ {ij} = \mathop{\mathrm{tr}}\nolimits(𝑨^{\prime}𝑩)$ for $𝑨, 𝑩 \in ℝ^{m \times n}$ (Magnus and Neudecker (2019, Section 2.4)). Note that $\mathop{\mathrm{vec}}\nolimits(𝑨) = \mathop{\mathrm{vec}}\nolimits(𝑩)$ implies $𝑨 = 𝑩$ only when $𝑨$ and $𝑩$ have the same dimensions (for instance, $\mathop{\mathrm{vec}}\nolimits(𝒂^{\prime}) = \mathop{\mathrm{vec}}\nolimits(𝒂) = 𝒂$ for any column vector $𝒂 \in ℝ^{m}$, although $𝒂^{\prime}$ is $1 \times m$ and $𝒂$ is $m \times 1$).

**Note.** Section A.21 Kronecker Products and the Vec Operator. Source passage: Appendix_A/Appendix_A.md, lines 1024-1033; manuscript p. 976.

**Note (references).** (1) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)
