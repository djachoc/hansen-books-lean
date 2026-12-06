[Econometrics: records](../README.md) / [`appendix_a`](README.md)

### Procedure (A.18 Cholesky solution method for positive definite linear systems)

**Depends on:** Definition (A.10 positive semi-definite and positive definite matrices), Definition (A.16 Cholesky decomposition), Definition (A.18 linear system of equations), Procedure (A.18 QR solution method for linear systems)

**Statement.**
(3) Solving by **Cholesky Decomposition** for positive definite $𝑨$

First, compute the Cholesky decomposition $𝑨=𝑳 𝑹$ where $𝑳$ is $k \times k$ and lower triangular, and $𝑹=𝑳^{\prime}$ is upper triangular. This is is done numerically as described in Section A.16. This means that (A.13) can be written as $𝑳 𝑹 𝒃=𝒄$ or $𝑳 𝒅=𝒄$ where $𝒅=𝑹 𝒃$. The vector $𝒅$ can be solved from $𝑳$ and $𝒄$ using **forward recursion**. The equation $𝑹 𝒃=𝒅$ can then be solved for $𝒃$ by backwards recursion.

**Referenced equations:**

$$
    𝑨 𝒃=𝒄 \qquad (\text{A.13})
$$

**Note (addendum).** Mathematical completion: Assume $𝑨 \in ℝ^{k \times k}$ is symmetric positive definite ($𝑨 \gt 0$; if $𝑨$ is symmetric indefinite or singular, `Definition (A.16 Cholesky decomposition)` does not apply, e.g., $𝑨 = \mathop{\mathrm{diag}}\nolimits(1, -1)$ is nonsingular yet has no real $𝑳𝑳^{\prime}$ factorization). By `Definition (A.16 Cholesky decomposition)`, $𝑨 = 𝑳𝑳^{\prime}$ where $𝑳 = (L _ {ij}) \in ℝ^{k \times k}$ is lower triangular with strictly positive diagonal entries $L _ {jj} \gt 0$ for every $j = 1, \dots, k$ (and $𝑹 := 𝑳^{\prime}$ has $R _ {j m} = L _ {m j}$ and $R _ {jj} = L _ {jj} \gt 0$). Explicitly, *forward recursion* solves $𝑳𝒅 = 𝒄$ via $d _ {1} = c _ {1}/L _ {11}$ and $d _ {j} = (c _ {j} - \sum _ {m=1}^{j-1} L _ {jm}d _ {m})/L _ {jj}$ for $j = 2, \dots, k$, and *backward recursion* solves $𝑳^{\prime}𝒃 = 𝒅$ via $b _ {k} = d _ {k}/L _ {k k}$ and $b _ {j} = (d _ {j} - \sum _ {m=j+1}^{k} L _ {mj}b _ {m})/L _ {jj}$ for $j = k - 1, \dots, 1$; since every $L _ {jj} \gt 0$, neither recursion ever divides by zero, uniquely yielding $𝒃 = (𝑳^{\prime})^{-1}𝑳^{-1}𝒄 = 𝑨^{-1}𝒄$.

**Note.** The closing paragraph of Section A.18 compares the three algorithms: Cholesky is preferred when $𝑨\gt0$ (most efficient and stable), QR when $𝑨$ is not positive definite (most stable), and Gauss-Jordan is simplest to program. Section A.18 Solving Linear Systems. Source passage: Appendix_A/Appendix_A.md, lines 902-904; manuscript p. 973.
