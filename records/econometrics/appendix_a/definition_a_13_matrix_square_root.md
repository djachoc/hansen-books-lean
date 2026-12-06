[Econometrics: records](../README.md) / [`appendix_a`](README.md)

### Definition (A.13 matrix square root)

**Depends on:** Definition (A.10 positive semi-definite and positive definite matrices)

**Statement.**
**Matrix Square Root**: If $𝑨$ is $k \times k$ and positive definite we can find a matrix $𝑩$ such that $𝑨=𝑩 𝑩^{\prime}$. We call $𝑩$ a **matrix square root** of $𝑨$ and is typically written as $𝑩=𝑨^{1 / 2}$.

The matrix $𝑩$ need not be unique. One matrix square root is obtained using the spectral decomposition $𝑨=𝑯 \Lambda 𝑯^{\prime}$. Then $𝑩=𝑯 \Lambda^{1 / 2} 𝑯^{\prime}$ is itself symmetric and positive definite and satisfies $𝑨=𝑩 𝑩$. Another matrix square root is the Cholesky decomposition, described in Section A.16.

**Note (addendum).** Mathematical completion: Distinguish general *Gram square-root factors* $𝑩 \in ℝ^{k \times k}$ satisfying $𝑨 = 𝑩𝑩^{\prime}$—which exist for every symmetric positive *semi-definite* $𝑨 \ge 0$ (Horn and Johnson (2012, Theorem 7.2.7)) and are non-unique up to right-multiplication by any $k \times k$ orthogonal matrix $𝑸$ ($𝑸^{\prime}𝑸 = 𝑰 _ {k} \implies (𝑩𝑸)(𝑩𝑸)^{\prime} = 𝑩𝑩^{\prime} = 𝑨$)— from the *principal symmetric positive semi-definite square root* $𝑨^{1/2} := \boldsymbol{H\Lambda}^{1/2}𝑯^{\prime}$ (`CFC.sqrt` in `Mathlib`), which is the **unique** symmetric matrix $𝑺 \ge 0$ satisfying $𝑺^{2} = 𝑨$ (Horn and Johnson (2012, Theorem 7.2.6)). *Uniqueness proof*: If $𝑺 \ge 0$ satisfies $𝑺^{2} = 𝑨$, write $𝑺 = 𝑼𝑫𝑼^{\prime}$ with $𝑼^{\prime}𝑼 = 𝑰 _ {k}$ and $d _ {i} \ge 0$ (`Theorem A.4` item 4), so $𝑨 = 𝑼𝑫^{2}𝑼^{\prime}$; for any $𝒗$ in the $\mu$-eigenspace of $𝑨$ (${\mu \ge 0}$), $0 = \Vert(𝑨 - \mu 𝑰 _ {k})𝒗\Vert^{2} = \sum _ {i=1}^{k}(d _ {i}^{2} - \mu)^{2}(𝑼^{\prime}𝒗) _ {i}^{2}$ forces $d _ {i} = \sqrt{\mu}$ wherever $(𝑼^{\prime}𝒗) _ {i} \ne 0$, whence $𝑺𝒗 = 𝑼𝑫𝑼^{\prime}𝒗 = \sqrt{\mu}\thinspace 𝒗 = \boldsymbol{H\Lambda}^{1/2}𝑯^{\prime}𝒗$ on every eigenspace of $𝑨$ and thus on all of $ℝ^{k}$ (whereas without requiring $𝑺 \ge 0$, even $𝑰 _ {2}$ has infinitely many symmetric square roots $\bigl[\substack{\cos\theta\cr \sin\theta}\mkern4mu \substack{\sin\theta\cr -\cos\theta}\bigr]$).

**Note.** Notes that a matrix square root $𝑩$ satisfying $𝑨=𝑩𝑩^{\prime}$ need not be unique, and exhibits both the symmetric positive definite spectral square root $𝑩=𝑯\Lambda^{1/2}𝑯^{\prime}$ and the Cholesky factor of Section A.16. Section A.13 Matrix Decompositions. Source passage: Appendix_A/Appendix_A.md, lines 573-575; manuscript p. 967.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2
