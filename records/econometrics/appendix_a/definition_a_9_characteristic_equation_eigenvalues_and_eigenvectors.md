[Econometrics: records](../README.md) / [`appendix_a`](README.md)

### Definition (A.9 characteristic equation eigenvalues and eigenvectors)

**Depends on:** Definition (A.1 identity matrix), Definition (A.6 matrix rank nonsingularity and inverse), Definition (A.8 determinant)

**Statement.**
The **characteristic equation** of a $k \times k$ square matrix $𝑨$ is

$$
    \mathop{\mathrm{det}}\nolimits\left(\lambda 𝑰 _ {k}-𝑨\right)=0 .
$$

The left side is a polynomial of degree $k$ in $\lambda$ so has exactly $k$ roots, which are not necessarily distinct and may be real or complex. They are called the **latent roots**, **characteristic roots**, or **eigenvalues** of $𝑨$. If $\lambda$ is an eigenvalue of $𝑨$ then $\lambda 𝑰 _ {k}-𝑨$ is singular so there exists a non-zero vector $𝒉$ such that $\left(\lambda 𝑰 _ {k}-𝑨\right) 𝒉=0$ or

$$
    𝑨 𝒉=𝒉 \lambda .
$$

The vector $𝒉$ is called a **latent vector**, **characteristic vector**, or **eigenvector** of $𝑨$ corresponding to $\lambda$. They are typically normalized so that $𝒉^{\prime} 𝒉=1$ and thus $\lambda=𝒉^{\prime} 𝑨 𝒉$.

Set $𝑯=\left[𝒉 _ {1} \cdots 𝒉 _ {k}\right]$ and $\Lambda=\mathop{\mathrm{diag}}\nolimits\left\lbrace\lambda _ {1}, \ldots, \lambda _ {k}\right\rbrace$. A matrix expression is

$$
    𝑨𝑯=𝑯 \Lambda
$$

**Note (addendum).** Mathematical completion: Three Lean-4 clarifications (`Matrix.charpoly` in `Mathlib`; Horn and Johnson (2012, Section 1.2)): (1) *Exact degree* $k$: In `Definition (A.8 determinant)` applied to $\lambda 𝑰 _ {k} - 𝑨$, the identity permutation $\pi = \mathrm{id}$ contributes $\prod _ {i=1}^{k}(\lambda - a _ {ii}) = \lambda^{k} - (\sum _ {i=1}^{k} a _ {ii})\lambda^{k-1} + \cdots$, whereas every $\pi \ne \mathrm{id}$ moves at least two indices and thus contains at most $k - 2$ diagonal factors, so $p _ {𝑨}(\lambda) := \mathop{\mathrm{det}}\nolimits(\lambda 𝑰 _ {k} - 𝑨)$ is a monic polynomial of exact degree $k$. (2) *Complex roots and normalization*: Over $ℂ$, the Fundamental Theorem of Algebra guarantees $p _ {𝑨}(\lambda) = \prod _ {i=1}^{k}(\lambda - \lambda _ {i})$ has $k$ roots counted with algebraic multiplicity, and by item 9 of `Theorem A.1` each root $\lambda$ makes $\lambda 𝑰 _ {k} - 𝑨$ singular over $ℂ$ so $\ker(\lambda 𝑰 _ {k} - 𝑨) \ne \lbrace 𝟎\rbrace$; when $\lambda \in ℂ \setminus ℝ$ (e.g., $𝑨 = \bigl[\substack{0\cr 1}\mkern4mu \substack{-1\cr 0}\bigr]$ has $\lambda = \pm\mathrm{i}$ and $𝒉 = (1, \mp\mathrm{i})^{\prime}$), eigenvector normalization must use $𝒉^{\ast}𝒉 = 1$ ($\lambda = 𝒉^{\ast}𝑨𝒉$) rather than $𝒉^{\prime}𝒉 = 1$ (since $(1, -\mathrm{i})^{\prime}(1, -\mathrm{i}) = 0$). (3) *Matrix relation* $𝑨𝑯 = \boldsymbol{H\Lambda}$: Choosing $𝑯 = [𝒉 _ {1} \cdots 𝒉 _ {k}]$ with *linearly independent* columns requires $𝑨$ to be non-defective (diagonalizable); for defective matrices such as $𝑨 = \bigl[\substack{0\cr 0}\mkern4mu \substack{1\cr 0}\bigr]$ ($\lambda _ {1} = \lambda _ {2} = 0$, $\dim\ker(𝑨) = 1$), $𝑨𝑯 = \boldsymbol{H\Lambda}$ holds only with repeated columns in singular $𝑯$.

**Note.** Section A.9 Eigenvalues. Source passage: Appendix_A/Appendix_A.md, lines 427-445; manuscript p. 964.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2
