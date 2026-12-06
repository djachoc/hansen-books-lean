[Econometrics: records](../README.md) / [`appendix_a`](README.md)

### Definition (A.4 orthogonal and orthonormal matrices)

**Depends on:** Definition (A.1 identity matrix), Definition (A.4 matrix multiplication)

**Statement.**
We say two matrices $𝑨$ and $𝑩$ are **orthogonal** if $𝑨^{\prime} 𝑩=0$. This means that all columns of $𝑨$ are orthogonal with all columns of $𝑩$.

The $k \times r$ matrix $𝑯, r \leq k$, is called **orthonormal** if $𝑯^{\prime} 𝑯=𝑰 _ {r}$. This means that the columns of $𝑯$ are mutually orthogonal and each column is normalized to have unit length.

**Note (addendum).** Mathematical completion: Note the standard rectangular-versus-square distinction: in linear algebra and `Mathlib` (`Matrix.orthogonalGroup`), an *orthogonal matrix* is square ($r = k$) with $𝑯^{\prime}𝑯 = 𝑰 _ {k}$ (which then also satisfies $𝑯𝑯^{\prime} = 𝑰 _ {k}$), whereas a rectangular $k \times r$ matrix $𝑯$ with $r \lt k$ and $𝑯^{\prime}𝑯 = 𝑰 _ {r}$ is *semi-orthogonal* (has orthonormal columns, defining a linear isometry $ℝ^{r} \hookrightarrow ℝ^{k}$). When $r \lt k$, $𝑯𝑯^{\prime} \in ℝ^{k \times k}$ is **not** $𝑰 _ {k}$ (since $\mathop{\mathrm{rank}}\nolimits(𝑯𝑯^{\prime}) = r \lt k$; e.g., $𝑯 = (1, 0)^{\prime}$ gives $𝑯^{\prime}𝑯 = 1$ while $𝑯𝑯^{\prime} = \mathop{\mathrm{diag}}\nolimits(1, 0) \ne 𝑰 _ {2}$), but is instead the symmetric idempotent orthogonal projector onto $\mathop{\mathrm{col}}\nolimits(𝑯)$.

**Note.** Section A.4 Matrix Multiplication. Source passage: Appendix_A/Appendix_A.md, lines 212-214; manuscript p. 961.
