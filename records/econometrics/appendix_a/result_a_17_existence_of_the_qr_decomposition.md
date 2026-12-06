[Econometrics: records](../README.md) / [`appendix_a`](README.md)

### Result (A.17 existence of the QR decomposition)

**Depends on:** Definition (A.1 square symmetric diagonal and triangular matrices), Definition (A.6 matrix rank nonsingularity and inverse), Definition (A.7 unit vectors and orthogonal and orthonormal vectors and matrices), Theorem A.4, Definition (A.16 Cholesky decomposition)

**Regime.** Deterministic; k x r real matrix A with k >= r and full column rank r.

**Delivers.** QR decomposition A = QR with k x r orthonormal Q and r x r full-rank upper-triangular (right-triangular) R.

**Statement.**
Let $𝑨$ be an $k \times r$ matrix, with $k \geq r$ and rank $r$. The QR decomposition of $𝑨$ is $𝑨=𝑸 𝑹$ where $𝑸$ is a $k \times r$ orthonormal matrix and $𝑹$ is a $r \times r$ full rank **upper triangular** matrix (also known as a **right triangular** matrix).

**Proof.**
To show that the QR decomposition exists, observe that $𝑨^{\prime} 𝑨$ is $r \times r$ and positive definite. Apply the Cholesky decomposition to find $𝑨^{\prime} 𝑨=𝑳 𝑳^{\prime}$ where $𝑳$ is lower triangular and full rank. We then set $𝑸=𝑨\left(𝑳^{\prime}\right)^{-1}$ and $𝑹=𝑳^{\prime}$. The matrix $𝑹$ is upper triangular by construction. Also,

$$
    𝑸^{\prime} 𝑸=\left(𝑳^{\prime}\right)^{-1 \prime} 𝑨^{\prime} 𝑨\left(𝑳^{\prime}\right)^{-1}=𝑳^{-1} 𝑳 𝑳^{\prime}\left(𝑳^{\prime}\right)^{-1}=𝑰 _ {k}
$$

so $𝑸$ is orthonormal as claimed.

**Note (printed slip).** The displayed verification of $𝑸^{\prime}𝑸$ prints $=𝑰 _ {k}$ at the right-hand end; since $𝑸$ is $k\times r$, read $=𝑰 _ {r}$.

**Note (addendum).** Mathematical completion (audit of Cholesky proof, uniqueness under $R _ {ii} \gt 0$, and Gram–Schmidt full-rank condition): Assume $1 \le r \le k$ and $𝑨 \in ℝ^{k \times r}$ has full column rank $\mathop{\mathrm{rank}}\nolimits(𝑨) = r$ (Horn and Johnson (2012, Theorem 2.1.14)). (1) *Audit of printed proof*: Because $\mathop{\mathrm{rank}}\nolimits(𝑨) = r$ and $𝑰 _ {k} \gt 0$, item 1 of `Theorem A.4` implies $𝑨^{\prime}𝑨 = 𝑨^{\prime}𝑰 _ {k}𝑨 \gt 0$, justifying `Definition (A.16 Cholesky decomposition)` ($𝑨^{\prime}𝑨 = 𝑳𝑳^{\prime}$ with lower-triangular $𝑳 \in ℝ^{r \times r}$ having $L _ {ii} \gt 0$); setting $𝑹 := 𝑳^{\prime}$ (upper triangular with $R _ {ii} = L _ {ii} \gt 0$, hence nonsingular) and $𝑸 := 𝑨𝑹^{-1} \in ℝ^{k \times r}$ gives $𝑸𝑹 = 𝑨$ and $𝑸^{\prime}𝑸 = (𝑳^{-1})𝑳𝑳^{\prime}(𝑳^{\prime})^{-1} = 𝑰 _ {r}$ (see printed-slip note). (2) *Uniqueness*: Requiring $R _ {ii} \gt 0$ ($1 \le i \le r$) makes $𝑨 = 𝑸𝑹$ **unique**: if $𝑨 = 𝑸 _ {1}𝑹 _ {1} = 𝑸 _ {2}𝑹 _ {2}$ with $𝑸 _ {m}^{\prime}𝑸 _ {m} = 𝑰 _ {r}$ and upper-triangular $𝑹 _ {m}$ having positive diagonals, then $𝑨^{\prime}𝑨 = 𝑹 _ {1}^{\prime}𝑹 _ {1} = 𝑹 _ {2}^{\prime}𝑹 _ {2}$ gives two Cholesky factorizations $(𝑹 _ {m}^{\prime})(𝑹 _ {m}^{\prime})^{\prime}$ with positive diagonals, so uniqueness in `Definition (A.16 Cholesky decomposition)` forces $𝑹 _ {1} = 𝑹 _ {2}$ and $𝑸 _ {1} = 𝑨𝑹 _ {1}^{-1} = 𝑸 _ {2}$ (without $R _ {ii} \gt 0$, $(𝑸𝑫, 𝑫𝑹)$ for $𝑫 = \mathop{\mathrm{diag}}\nolimits(\pm 1, \dots, \pm 1)$ yields $2^{r}$ factorizations). (3) *Gram–Schmidt well-posedness*: Sequentially setting $𝒖 _ {j} := 𝒂 _ {j} - \sum _ {i=1}^{j-1}(𝒒 _ {i}^{\prime}𝒂 _ {j})𝒒 _ {i}$, $r _ {jj} := \Vert 𝒖 _ {j}\Vert$, $𝒒 _ {j} := 𝒖 _ {j}/r _ {j j}$, and $r _ {ij} := 𝒒 _ {i}^{\prime}𝒂 _ {j}$ ($i \lt j$) avoids division by zero ($r _ {jj} \gt 0$ for all $j$) **if and only if** the columns $𝒂 _ {1}, \dots, 𝒂 _ {r}$ are linearly independent ($\mathop{\mathrm{rank}}\nolimits(𝑨) = r$), whereas Householder reflections construct a *full* factorization $𝑨 = \tilde{𝑸}\tilde{𝑹}$ ($\tilde{𝑸} \in ℝ^{k \times k}$ orthogonal, $\tilde{𝑹} \in ℝ^{k \times r}$ upper triangular, allowing zero diagonals) even when $\mathop{\mathrm{rank}}\nolimits(𝑨) \lt r$.

**Note.** The constructive existence proof ('To show that the QR decomposition exists, ...') immediately follows the defining statement. The closing paragraph of Section A.17 remarks that numerical implementations use the Gram-Schmidt or Householder algorithms rather than forming $𝑨^{\prime}𝑨$. Section A.17 QR Decomposition. Source passage: Appendix_A/Appendix_A.md, lines 809-809; proof lines 811-817; manuscript p. 971-972.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppA/FactorizationsExtremaAndNorms.lean#L1582-L1645)
