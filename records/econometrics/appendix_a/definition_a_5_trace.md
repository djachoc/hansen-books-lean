[Econometrics: records](../README.md) / [`appendix_a`](README.md)

### Definition (A.5 trace)

**Depends on:** Definition (A.1 square symmetric diagonal and triangular matrices), Definition (A.1 identity matrix), Definition (A.3 matrix addition), Definition (A.4 scalar product vector inner product and orthogonality)

**Statement.**
The **trace** of a $k \times k$ square matrix $𝑨$ is the sum of its diagonal elements

$$
    \mathop{\mathrm{tr}}\nolimits(𝑨)=\sum _ {i=1}^{k} a _ {i i} .
$$

Some straightforward properties for square matrices $𝑨$ and $𝑩$ and real $c$ are

$$
    \begin{aligned}
    \mathop{\mathrm{tr}}\nolimits(c 𝑨) & =c \mathop{\mathrm{tr}}\nolimits(𝑨) \cr
    \mathop{\mathrm{tr}}\nolimits\left(𝑨^{\prime}\right) & =\mathop{\mathrm{tr}}\nolimits(𝑨) \cr
    \mathop{\mathrm{tr}}\nolimits(𝑨+𝑩) & =\mathop{\mathrm{tr}}\nolimits(𝑨)+\mathop{\mathrm{tr}}\nolimits(𝑩) \cr
    \mathop{\mathrm{tr}}\nolimits\left(𝑰 _ {k}\right) & =k .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: For $𝑨 = (a _ {ij}), 𝑩 = (b _ {ij}) \in ℝ^{k \times k}$ and $c \in ℝ$ (`Matrix.trace` in `Mathlib`; note $\mathop{\mathrm{tr}}\nolimits(𝑨 + 𝑩)$ requires $𝑨$ and $𝑩$ to share the same square dimension $k \times k$), the four listed identities follow directly from finite-sum linearity and diagonal invariance under transposition: $\mathop{\mathrm{tr}}\nolimits(c𝑨) = \sum _ {i=1}^{k} (ca _ {ii}) = c\sum _ {i=1}^{k} a _ {ii} = c\mathop{\mathrm{tr}}\nolimits(𝑨)$, $\mathop{\mathrm{tr}}\nolimits(𝑨^{\prime}) = \sum _ {i=1}^{k} (𝑨^{\prime}) _ {ii} = \sum _ {i=1}^{k} a _ {ii} = \mathop{\mathrm{tr}}\nolimits(𝑨)$, $\mathop{\mathrm{tr}}\nolimits(𝑨 + 𝑩) = \sum _ {i=1}^{k} (a _ {ii} + b _ {ii}) = \mathop{\mathrm{tr}}\nolimits(𝑨) + \mathop{\mathrm{tr}}\nolimits(𝑩)$, and $\mathop{\mathrm{tr}}\nolimits(𝑰 _ {k}) = \sum _ {i=1}^{k} 1 = k$.

**Note.** Section A.5 Trace. Source passage: Appendix_A/Appendix_A.md, lines 218-233; manuscript p. 961.
