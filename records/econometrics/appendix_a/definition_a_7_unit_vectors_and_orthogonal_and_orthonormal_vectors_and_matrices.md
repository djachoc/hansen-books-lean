[Econometrics: records](../README.md) / [`appendix_a`](README.md)

### Definition (A.7 unit vectors and orthogonal and orthonormal vectors and matrices)

**Depends on:** Definition (A.4 scalar product vector inner product and orthogonality), Definition (A.4 orthogonal and orthonormal matrices), Definition (A.6 matrix rank nonsingularity and inverse)

**Statement.**
We say that two $k \times 1$ vectors $𝒉 _ {1}$ and $𝒉 _ {2}$ are **orthogonal** if $𝒉 _ {1}^{\prime} 𝒉 _ {2}=0$. This means that they are perpendicular.

We say that a $k \times 1$ vector $𝒉$ is a **unit vector** if $𝒉^{\prime} 𝒉=1$. This means that it has unit length in $ℝ^{k}$.

We say that two $k \times 1$ vectors $𝒉 _ {1}$ and $𝒉 _ {2}$ are **orthonormal** if they are orthogonal unit vectors.

We say that the $k \times m _ {1}$ and $k \times m _ {2}$ matrices $𝑯 _ {1}$ and $𝑯 _ {2}$ are **orthogonal** if $𝑯 _ {1}^{\prime} 𝑯 _ {2}=0$.

We say that the $k \times m$ $(k \geq m)$ matrix $𝑯$ is **orthonormal** if $𝑯^{\prime} 𝑯=𝑰 _ {m}$. This means that the columns of $𝑯$ are orthonormal. Some call $𝑯$ an orthogonal matrix.

Typically an orthonormal matrix is written as $𝑯$.

If $𝑯$ is a $k \times k$ orthogonal matrix then it has full rank $k, 𝑯^{\prime} 𝑯=𝑰 _ {k}, 𝑯 𝑯^{\prime}=𝑰 _ {k}$, and $𝑯^{-1}=𝑯^{\prime}$.

**Note (addendum).** Mathematical completion: Verification of the closing claim for square $𝑯 \in ℝ^{k \times k}$ satisfying $𝑯^{\prime}𝑯 = 𝑰 _ {k}$ (`Matrix.mem_orthogonalGroup_iff` in `Mathlib`): if $𝑯𝒄 = 𝟎$, then $𝒄 = 𝑰 _ {k}𝒄 = 𝑯^{\prime}𝑯𝒄 = 𝟎$, so $\ker(𝑯) = \lbrace 𝟎\rbrace$ and $\mathop{\mathrm{rank}}\nolimits(𝑯) = k$; hence $𝑯^{-1}$ exists (`Definition (A.6 matrix rank nonsingularity and inverse)`), right-multiplying $𝑯^{\prime}𝑯 = 𝑰 _ {k}$ by $𝑯^{-1}$ gives $𝑯^{-1} = 𝑯^{\prime}$, and $𝑯𝑯^{\prime} = 𝑯𝑯^{-1} = 𝑰 _ {k}$ (whereas for rectangular $k \times m$ $𝑯$ with $k \gt m$, $𝑯^{\prime}𝑯 = 𝑰 _ {m}$ implies $\mathop{\mathrm{rank}}\nolimits(𝑯) = m$, not $𝑯𝑯^{\prime} = 𝑰 _ {k}$).

**Note.** Section A.7 Orthogonal and Orthonormal Matrices. Source passage: Appendix_A/Appendix_A.md, lines 369-381; manuscript p. 963.
