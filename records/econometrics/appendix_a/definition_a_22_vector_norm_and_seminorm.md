[Econometrics: records](../README.md) / [`appendix_a`](README.md)

### Definition (A.22 vector norm and seminorm)

**Depends on:** Definition (A.1 scalars vectors and matrices), Definition (A.2 complex vectors matrices and conjugate transpose), Definition (A.3 matrix addition), Definition (A.4 scalar product vector inner product and orthogonality)

**Statement.**
Given a vector space $V$ (such as Euclidean space $ℝ^{m}$ ) a **norm** is a function $\rho: V \rightarrow ℝ$ with the properties

1. $\rho(c 𝒂)=\vert c\vert \rho(𝒂)$ for any complex number $c$ and $𝒂 \in V$
2. $\rho(𝒂+𝒃) \leq \rho(𝒂)+\rho(𝒃)$
3. If $\rho(𝒂)=0$ then $𝒂=0$.

A seminorm on $V$ is a function which satisfies the first two properties. The second property is known as the triangle inequality. It is the one property which typically needs a careful demonstration (as the other two properties typically hold by inspection).

**Note (addendum).** Mathematical completion: Two structural remarks (`Seminorm` and `NormedAddCommGroup` in `Mathlib`; Horn and Johnson (2012, Definition 5.1.1)): (1) *Scalar field*: When $V$ is a *real* vector space (such as $ℝ^{m}$, where $c𝒂$ is defined only for $c \in ℝ$), property 1 quantifies over $c \in ℝ$, whereas on a complex vector space (such as $ℂ^{m}$) it quantifies over $c \in ℂ$. (2) *Automatic non-negativity and* $\rho(𝟎) = 0$: Every seminorm automatically satisfies $\rho(𝟎) = 0$ and $\rho(𝒂) \ge 0$ for all $𝒂 \in V$: setting $c = 0$ in property 1 gives $\rho(𝟎) = \rho(0\cdot 𝒂) = \vert0\vert\rho(𝒂) = 0$, and combining properties 2 and 1 ($c = -1$) gives $0 = \rho(𝟎) = \rho(𝒂 + (-𝒂)) \le \rho(𝒂) + \rho(-𝒂) = 2\rho(𝒂)$, forcing $\rho(𝒂) \ge 0$ (together with the reverse triangle inequality $\vert\rho(𝒂) - \rho(𝒃)\vert \le \rho(𝒂 - 𝒃)$ and, for norms, the equivalence $\rho(𝒂) = 0 \iff 𝒂 = 𝟎$).

**Note.** Section A.22 Vector Norms. Source passage: Appendix_A/Appendix_A.md, lines 1063-1069; manuscript p. 976-977.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2
