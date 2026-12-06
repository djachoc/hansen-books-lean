[Econometrics: records](../README.md) / [`appendix_a`](README.md)

### Definition (A.23 Frobenius norm)

**Depends on:** Definition (A.5 trace), Definition (A.21 vec operator), Definition (A.22 Euclidean norm p-norm 1-norm and sup-norm)

**Statement.**
Two common norms used for matrix spaces are the **Frobenius norm** and the **spectral norm**. We will use $\Vert 𝑨\Vert _ {F}$ for the Frobenius and $\Vert 𝑨\Vert$ for the spectral norm. The spectral norm is more widely used.

The **Frobenius norm** of an $m \times k$ matrix $𝑨$ is the Euclidean norm applied to its elements

$$
    \Vert 𝑨\Vert _ {F}=\Vert\mathop{\mathrm{vec}}\nolimits(𝑨)\Vert=\left(\mathop{\mathrm{tr}}\nolimits\left(𝑨^{\prime} 𝑨\right)\right)^{1 / 2}=\left(\sum _ {i=1}^{m} \mkern0mu \sum _ {j=1}^{k} \mkern0mu a _ {i j}^{2}\right)^{1 / 2} .
$$

**Note (addendum).** Mathematical completion: For $𝑨 = (a _ {ij}) \in ℝ^{m \times k}$ ($m, k \ge 1$; over $ℂ^{m \times k}$, replace $𝑨^{\prime}𝑨$ by $𝑨^{\ast}𝑨$ and $a _ {i j}^{2}$ by $\vert a _ {ij}\vert^{2}$), the $j$-th diagonal entry of $𝑨^{\prime}𝑨$ is $\sum _ {i=1}^{m} a _ {ij}^{2}$, so $\mathop{\mathrm{tr}}\nolimits(𝑨^{\prime}𝑨) = \sum _ {j=1}^{k}\sum _ {i=1}^{m} a _ {ij}^{2} = \Vert\mathop{\mathrm{vec}}\nolimits(𝑨)\Vert^{2}$, confirming all three equalities in the display (`Matrix.frobenius_norm_def` in `Mathlib`; Horn and Johnson (2012, Section 5.6)). Because $\mathop{\mathrm{vec}}\nolimits : ℝ^{m \times k} \to ℝ^{mk}$ is a linear isomorphism (`Definition (A.21 vec operator)`), $\Vert\cdot\Vert _ {F}$ inherits all three norm axioms of `Definition (A.22 vector norm and seminorm)` directly from the Euclidean vector norm on $ℝ^{m k}$, is invariant under two-sided orthogonal multiplication ($\Vert{𝑼𝑨𝑽}^{\prime}\Vert _ {F} = \Vert 𝑨\Vert _ {F}$ for $𝑼^{\prime}𝑼 = 𝑰 _ {m}, 𝑽^{\prime}𝑽 = 𝑰 _ {k}$), and is sub-multiplicative ($\Vert{𝑨𝑩}\Vert _ {F} \le \Vert 𝑨\Vert _ {F}\Vert 𝑩\Vert _ {F}$; `Result (Schwarz Matrix Inequality B.15)`), although it is *not* an induced matrix norm whenever $\min(m, k) \ge 2$ since $\Vert 𝑰 _ {k}\Vert _ {F} = \sqrt{k} \ne 1$.

**Note.** Section A.23 Matrix Norms. Source passage: Appendix_A/Appendix_A.md, lines 1099-1105; manuscript p. 977.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2
