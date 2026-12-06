[Econometrics: records](../README.md) / [`ch20`](README.md)

### Definition (20.10 spectral norm)

**Depends on:** none

**Statement.**
The norm in (20.19) is the **spectral norm**

$$
    \Vert 𝑨\Vert=\left(\lambda _ {\max }\left(𝑨^{\prime} 𝑨\right)\right)^{1 / 2}
$$

where $\lambda _ {\text {max }}(𝑩)$ denotes the largest eigenvalue of the matrix $𝑩$. For a full description see Section A.23.

**Referenced equations:**

$$
    \left\Vert\widetilde{𝑸} _ {K}-𝑰 _ {K}\right\Vert \xrightarrow{p} 0 . \qquad (20.19)
$$

**Note (addendum).** Mathematical completion: On rectangular $m \times k$ real matrices $𝑨$, the operator ${2}$-norm $\Vert 𝑨\Vert := \sup _ {c \in ℝ^{k} \setminus \lbrace0\rbrace} \frac{\Vert 𝑨c\Vert _ {2}}{\Vert c\Vert _ {2}} = (\lambda _ {\max}(𝑨^{\prime}𝑨))^{1/2} = \sigma _ {\max}(𝑨)$ (`Definition (A.23 spectral norm)`) coincides with $\max _ {1 \le j \le K}\vert\lambda _ {j}(𝑨)\vert$ whenever $𝑨$ is $K \times K$ symmetric (by orthogonal diagonalization `Theorem A.3`). It is submultiplicative ($\Vert 𝑨𝑩\Vert \le \Vert 𝑨\Vert\Vert 𝑩\Vert$), satisfies $\Vert 𝑨c\Vert _ {2} \le \Vert 𝑨\Vert\Vert c\Vert _ {2}$, and relates to the Frobenius norm $\Vert 𝑨\Vert _ {F} = (\mathop{\mathrm{tr}}\nolimits(𝑨^{\prime}𝑨))^{1/2} = (\sum _ {j}\sigma _ {j}(𝑨)^{2})^{1/2}$ via $\Vert 𝑨\Vert \le \Vert 𝑨\Vert _ {F} \le \sqrt{\mathop{\mathrm{rank}}\nolimits(𝑨)}\thinspace\Vert 𝑨\Vert$ (`Result (Norm Equivalence B.20)`), which is why replacing $\Vert\cdot\Vert$ by $\Vert\cdot\Vert _ {F}$ on a full-rank $K \times K$ deviation $\widetilde{𝑸} _ {K} - 𝑰 _ {K}$ loses a $\sqrt{K}$ factor relative to $\sqrt{\log K}$ in `Theorem 20.4`.

**Note.** Defines the matrix spectral norm $\Vert 𝑨\Vert = (\lambda _ {\max}(𝑨^{\prime} 𝑨))^{1/2}$ used in Theorem 20.4 and subsequent matrix convergence results. Section 20.10 Matrix Convergence. Source passage: Ch_20/Ch_20.md, lines 443-449; manuscript p. 719-720.
