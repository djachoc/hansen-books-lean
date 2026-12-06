[Econometrics: records](../README.md) / [`appendix_a`](README.md)

### Procedure (A.19 algorithmic matrix inversion)

**Depends on:** Definition (A.6 matrix rank nonsingularity and inverse), Definition (A.16 Cholesky decomposition), Result (A.17 existence of the QR decomposition), Procedure (A.18 Gauss-Jordan elimination), Procedure (A.18 QR solution method for linear systems), Procedure (A.18 Cholesky solution method for positive definite linear systems)

**Statement.**
Numerical methods for solving linear systems can be used to calculate the inverse of a full-rank $k \times k$ matrix $𝑨$. Let $𝑩=𝑨^{-1}$ be the inverse of $𝑨$. The matrices satisfy $𝑨 𝑩=𝑰 _ {k}$ which is a matrix generalization of (A.13). The goal is to solve this system to obtain $𝑩$. We describe three methods.

1. Solving by Gaussian elimination:
   Replace $𝒄$ in (A.14) with $𝑰 _ {k}$ and apply the Gauss-Jordan elimination algorithm. The solution is $𝑩$.
2. Solving by QR decomposition:
   Numerically compute the QR decomposition $𝑨=𝑸 𝑹$. This implies $𝑸 𝑹 𝑩=𝑰 _ {k}$. Premultiplying by $𝑸^{\prime}$ and observing $𝑸^{\prime} 𝑸=𝑰 _ {k}$ we obtain $𝑹 𝑩=𝑸^{\prime}$. Write $𝑩=\left[𝒃 _ {1}, \ldots, 𝒃 _ {k}\right]$ and $𝑸^{\prime}=\left[𝒒 _ {1}, \ldots, 𝒒 _ {k}\right]$. For $j=1, \ldots, k, 𝑹 𝒃 _ {j}=𝒒 _ {j}$. Since $𝑹$ is upper triangular the vector $𝒃 _ {j}$ can be found by backwards recursion as described in Section A.18.
3. Solving by Cholesky decomposition for positive definite $𝑨$:
   Compute the Cholesky decomposition $𝑨=𝑳 𝑹$ where $𝑳$ is $k \times k$ and lower triangular and $𝑹=𝑳^{\prime}$ is upper triangular. This implies $𝑳 𝑹 𝑩=𝑰 _ {k}$ or $𝑳 𝑪=𝑰 _ {k}$ where $𝑪=𝑹 𝑩$. Applying forward recursion one column at a time we can solve for $𝑪$. We then have $𝑹 𝑩=𝑪$. Applying backwards recursion one column at a time we can solve for $𝑩$.

**Referenced equations:**

$$
    𝑨 𝒃=𝒄 \qquad (\text{A.13})
$$

$$
    [𝑨 \mid 𝒄] . \qquad (\text{A.14})
$$

**Note (addendum).** Mathematical completion: Assume $𝑨 \in ℝ^{k \times k}$ has full rank $k$ (`Definition (A.6 matrix rank nonsingularity and inverse)`), so solving the $k$ linear systems $𝑨𝒃 _ {j} = 𝒆 _ {j}$ ($1 \le j \le k$) for $𝑩 = [𝒃 _ {1}, \dots, 𝒃 _ {k}]$ satisfies $𝑨𝑩 = 𝑰 _ {k}$, which automatically implies $𝑩𝑨 = 𝑰 _ {k}$ and $𝑩 = 𝑨^{-1}$ because left and right inverses coincide on finite-dimensional square matrices (`Definition (A.6 matrix rank nonsingularity and inverse)`). Method-specific preconditions: (1) Gauss–Jordan on $[𝑨\mid 𝑰 _ {k}]$ requires partial pivoting (row exchanges on the full $k \times 2k$ augmented matrix) whenever any leading principal minor $\mathop{\mathrm{det}}\nolimits(𝑨 _ {1:r,1:r}) = 0$ (`Procedure (A.18 Gauss-Jordan elimination)`); (2) QR inversion applies to every nonsingular $𝑨 \in ℝ^{k \times k}$ with $r _ {jj} \ne 0$ guaranteed (`Procedure (A.18 QR solution method for linear systems)`); (3) Cholesky inversion requires $𝑨 \gt 0$ (`Procedure (A.18 Cholesky solution method for positive definite linear systems)`), where $𝑳𝑪 = 𝑰 _ {k}$ yields lower-triangular $𝑪 = 𝑳^{-1}$ ($C _ {i j} = 0$ for $i \lt j$, $C _ {j j} = L _ {j j}^{-1}$) and $𝑩 = 𝑪^{\prime}𝑪 = (𝑳^{-1})^{\prime}𝑳^{-1}$.

**Note.** Section A.19 Algorithmic Matrix Inversion. Source passage: Appendix_A/Appendix_A.md, lines 910-917; manuscript p. 974.
