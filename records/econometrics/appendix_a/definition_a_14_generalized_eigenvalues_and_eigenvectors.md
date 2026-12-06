[Econometrics: records](../README.md) / [`appendix_a`](README.md)

### Definition (A.14 generalized eigenvalues and eigenvectors)

**Depends on:** Definition (A.8 determinant), Definition (A.9 characteristic equation eigenvalues and eigenvectors)

**Statement.**
Let $𝑨$ and $𝑩$ be $k \times k$ matrices. The generalized characteristic equation is

$$
    \mathop{\mathrm{det}}\nolimits(\mu 𝑩-𝑨)=0 .
$$

The solutions $\mu$ are known as **generalized eigenvalues** of $𝑨$ with respect to $𝑩$. Associated with each generalized eigenvalue $\mu$ is a **generalized eigenvector** $𝒗$ which satisfies

$$
    𝑨 𝒗=𝑩 𝒗 \mu .
$$

They are typically normalized so that $𝒗^{\prime} 𝑩 𝒗=1$ and thus $\mu=𝒗^{\prime} 𝑨 𝒗$.

A matrix expression is $𝑨 𝑽=𝑩 𝑽 𝑴$ where $𝑴=\mathop{\mathrm{diag}}\nolimits\left\lbrace\mu _ {1}, \ldots, \mu _ {k}\right\rbrace$.

**Note (addendum).** Mathematical completion: Three well-posedness conditions for the matrix pencil $(𝑨, 𝑩)$ on $ℝ^{k \times k}$ (Horn and Johnson (2012, Section 7.6)): (1) When $𝑩$ is singular, $\mathop{\mathrm{det}}\nolimits(\mu 𝑩 - 𝑨)$ has degree $\lt k$ in $\mu$ and may have *no* finite roots (e.g., $k = 1, A = 1, B = 0$ gives $\mathop{\mathrm{det}}\nolimits(\mu\cdot 0 - 1) = -1 \ne 0$) or vanish identically for all $\mu \in ℂ$ when $\ker(𝑨) \cap \ker(𝑩) \ne \lbrace 𝟎\rbrace$; when $𝑩$ is nonsingular, $\mathop{\mathrm{det}}\nolimits(\mu 𝑩 - 𝑨) = \mathop{\mathrm{det}}\nolimits(𝑩)\mathop{\mathrm{det}}\nolimits(\mu 𝑰 _ {k} - 𝑩^{-1}𝑨)$ has exact degree $k$, and $\mu$ is a generalized eigenvalue iff $\ker(\mu 𝑩 - 𝑨) \ne \lbrace 𝟎\rbrace$ (requiring $𝒗 \ne 𝟎$). (2) Real normalization $𝒗^{\prime}𝑩𝒗 = 1$ requires $𝒗^{\prime}𝑩𝒗 \gt 0$, which is guaranteed for every $𝒗 \in ℝ^{k} \setminus \lbrace 𝟎\rbrace$ when $𝑩 \gt 0$ (`Definition (A.10 positive semi-definite and positive definite matrices)`), whereas indefinite $𝑩$ can give $𝒗^{\prime}𝑩𝒗 \le 0$. (3) Writing $𝑨𝑽 = 𝑩𝑽𝑴$ with nonsingular $k \times k$ $𝑽$ requires $k$ linearly independent generalized eigenvectors, which is guaranteed when $𝑨 = 𝑨^{\prime}$ and $𝑩 \gt 0$.

**Note.** Section A.14 Generalized Eigenvalues. Source passage: Appendix_A/Appendix_A.md, lines 597-611; manuscript p. 967-968.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2
