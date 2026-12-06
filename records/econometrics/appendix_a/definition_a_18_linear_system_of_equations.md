[Econometrics: records](../README.md) / [`appendix_a`](README.md)

### Definition (A.18 linear system of equations)

**Depends on:** Definition (A.4 matrix multiplication), Definition (A.6 matrix rank nonsingularity and inverse)

**Statement.**
A linear system of $k$ equations with $k$ unknowns is

$$
    \begin{aligned}
    a _ {11} b _ {1}+a _ {12} b _ {2}+\cdots+a _ {1 k} b _ {k} & =c _ {1} \cr
    a _ {21} b _ {1}+a _ {22} b _ {2}+\cdots+a _ {2 k} b _ {k} & =c _ {2} \cr
    \vdots & \cr
    a _ {k 1} b _ {1}+a _ {k 2} b _ {2}+\cdots+a _ {k k} b _ {k} & =c _ {k}
    \end{aligned}
$$

or in matrix notation

$$
    𝑨 𝒃=𝒄 \qquad (\text{A.13})
$$

where $𝑨$ is $k \times k$, and $𝒃$ and $𝒄$ are $k \times 1$. If $𝑨$ is full rank then the solution $𝒃=𝑨^{-1} 𝒄$ is unique. In this section we describe three algorithms to numerically find the solution $𝒃$. The first uses Gaussian elimination, the second uses the QR decomposition, and the third uses the Cholesky decomposition.

**Note (addendum).** Mathematical completion: Complete solvability trichotomy for $𝑨𝒃 = 𝒄$ with $𝑨 \in ℝ^{k \times k}$ and $𝒄 \in ℝ^{k}$ (Horn and Johnson (2012, Section 0.4.2); Magnus and Neudecker (2019, Theorem 2.11) and Magnus and Neudecker (2019, Theorem 2.12)): (i) if $\mathop{\mathrm{rank}}\nolimits(𝑨) = k$, `Definition (A.6 matrix rank nonsingularity and inverse)` gives a unique solution $𝒃 = 𝑨^{-1}𝒄$ for every $𝒄 \in ℝ^{k}$ (since $𝑨𝒃 = 𝒄 \iff 𝑨^{-1}𝑨𝒃 = 𝑨^{-1}𝒄$); (ii) if $\mathop{\mathrm{rank}}\nolimits(𝑨) \lt k$ and $𝒄 \notin \mathop{\mathrm{col}}\nolimits(𝑨)$ (equivalently $\mathop{\mathrm{rank}}\nolimits([𝑨\mid 𝒄]) = \mathop{\mathrm{rank}}\nolimits(𝑨) + 1$ or $𝑨𝑨^{-}𝒄 \ne 𝒄$), no solution exists; (iii) if $\mathop{\mathrm{rank}}\nolimits(𝑨) \lt k$ and $𝒄 \in \mathop{\mathrm{col}}\nolimits(𝑨)$ ($\mathop{\mathrm{rank}}\nolimits([𝑨\mid 𝒄]) = \mathop{\mathrm{rank}}\nolimits(𝑨)$, i.e., $𝑨𝑨^{-}𝒄 = 𝒄$), infinitely many solutions exist, parameterized by the affine subspace $𝒃 = 𝑨^{-}𝒄 + (𝑰 _ {k} - 𝑨^{-}𝑨)𝒒$ ($𝒒 \in ℝ^{k}$).

**Note.** Section A.18 Solving Linear Systems. Source passage: Appendix_A/Appendix_A.md, lines 823-840; manuscript p. 972.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)
