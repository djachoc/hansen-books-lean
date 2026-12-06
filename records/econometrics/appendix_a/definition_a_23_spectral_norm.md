[Econometrics: records](../README.md) / [`appendix_a`](README.md)

### Definition (A.23 spectral norm)

**Depends on:** Definition (A.9 characteristic equation eigenvalues and eigenvectors), Definition (A.12 singular values)

**Statement.**
The **spectral norm** of an $m \times k$ real matrix $𝑨$ is its largest singular value

$$
    \Vert 𝑨\Vert=\sigma _ {\max }(𝑨)=\left(\lambda _ {\max }\left(𝑨^{\prime} 𝑨\right)\right)^{1 / 2}
$$

where $\lambda _ {\max }(𝑩)$ denotes the largest eigenvalue of the matrix $𝑩$. Notice that

$$
    \lambda _ {\max }\left(𝑨^{\prime} 𝑨\right)=\left\Vert 𝑨^{\prime} 𝑨\right\Vert
$$

so

$$
    \Vert 𝑨\Vert=\left\Vert 𝑨^{\prime} 𝑨\right\Vert^{1 / 2} .
$$

If $𝑨$ is $m \times m$ and symmetric with eigenvalues $\lambda _ {j}$ then $\Vert 𝑨\Vert=\max _ {j \leq m}\left\vert\lambda _ {j}\right\vert$.

**Note (addendum).** Mathematical completion (verification of the three stated spectral-norm identities): Let $𝑨 \in ℝ^{m \times k}$ ($m, k \ge 1$; Horn and Johnson (2012, Example 5.6.6)). (1) Because $𝑨^{\prime}𝑨 \ge 0$ (`Theorem A.4` item 1), all its eigenvalues are real and non-negative (`Theorem A.4` item 4), so $\Vert 𝑨\Vert := (\lambda _ {\max}(𝑨^{\prime}𝑨))^{1/2} \ge 0$ is well-defined, and item 4 of `Theorem A.2` gives $\Vert 𝑨^{\prime}\Vert = (\lambda _ {\max}(𝑨𝑨^{\prime}))^{1/2} = \Vert 𝑨\Vert$. (2) *Proof of* $\lambda _ {\max}(𝑨^{\prime}𝑨) = \Vert 𝑨^{\prime}𝑨\Vert$ ($C^{\ast}$*-identity)*: Set $𝑴 := 𝑨^{\prime}𝑨 \ge 0$; by `Theorem A.3` and `Theorem A.4`, $𝑴 = 𝑯𝑫𝑯^{\prime}$ with $𝑯^{\prime}𝑯 = 𝑰 _ {k}$ and $d _ {j} \ge 0$, so $𝑴^{\prime}𝑴 = 𝑴^{2} = 𝑯𝑫^{2}𝑯^{\prime}$ has largest eigenvalue $\lambda _ {\max}(𝑴^{2}) = \max _ {1 \le j \le k} d _ {j}^{2} = (\max _ {1 \le j \le k} d _ {j})^{2} = (\lambda _ {\max}(𝑴))^{2}$, giving $\Vert 𝑨^{\prime}𝑨\Vert = \lambda _ {\max}(𝑴^{2})^{1/2} = \lambda _ {\max}(𝑨^{\prime}𝑨) = \Vert 𝑨\Vert^{2}$ and hence $\Vert 𝑨\Vert = \Vert 𝑨^{\prime}𝑨\Vert^{1/2}$. (3) *Symmetric case*: If $𝑨 = 𝑨^{\prime} \in ℝ^{m \times m}$ has real eigenvalues $\lambda _ {1}, \dots, \lambda _ {m}$ (`Theorem A.3`), then $𝑨^{\prime}𝑨 = 𝑨^{2} = \boldsymbol{H\Lambda}^{2}𝑯^{\prime}$ has eigenvalues $\lambda _ {1}^{2}, \dots, \lambda _ {m}^{2}$, so $\Vert 𝑨\Vert = (\max _ {1 \le j \le m} \lambda _ {j}^{2})^{1/2} = \max _ {1 \le j \le m} \vert\lambda _ {j}\vert$ (symmetry is essential: $𝑨 = \bigl[\substack{0\cr 0}\mkern4mu \substack{2\cr 0}\bigr]$ has $\max _ {j}\vert\lambda _ {j}\vert = 0 \lt 2 = \Vert 𝑨\Vert$).

**Note.** Section A.23 Matrix Norms. Source passage: Appendix_A/Appendix_A.md, lines 1132-1150; manuscript p. 977-978.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2
