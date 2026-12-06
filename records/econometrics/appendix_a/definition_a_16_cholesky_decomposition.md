[Econometrics: records](../README.md) / [`appendix_a`](README.md)

### Definition (A.16 Cholesky decomposition)

**Depends on:** Definition (A.1 square symmetric diagonal and triangular matrices), Definition (A.6 matrix rank nonsingularity and inverse), Definition (A.8 determinant), Definition (A.10 positive semi-definite and positive definite matrices)

**Statement.**
For a $k \times k$ positive definite matrix $𝑨$ its **Cholesky decomposition** takes the form $𝑨=𝑳 𝑳^{\prime}$ where $𝑳$ is **lower triangular** and full rank. A lower triangular matrix (also known as a **left triangular** matrix) takes the form

$$
    𝑳=\left[\begin{array}{cccc}
    L _ {11} & 0 & \cdots & 0 \cr
    L _ {21} & L _ {22} & \cdots & 0 \cr
    \vdots & \vdots & \ddots & \vdots \cr
    L _ {k 1} & L _ {k 2} & \cdots & L _ {k k}
    \end{array}\right] .
$$

The diagonal elements of $𝑳$ are all strictly positive. The Cholesky decomposition is unique.

The decomposition is useful for a range of computations, especially when a matrix square root is required. Algorithms for computation are available in standard packages (for example, `chol` in either MATLAB or R).

Lower triangular matrices such as $𝑳$ have special properties. One is that its determinant equals the product of the diagonal elements.

**Note (addendum).** Mathematical completion (general inductive proof of existence and uniqueness of Cholesky factorization): Assume $k \ge 1$ and $𝑨 \gt 0$ in $ℝ^{k \times k}$ (Horn and Johnson (2012, Corollary 7.2.9)). Note first that **uniqueness requires the positive-diagonal normalization $L _ {ii} \gt 0$**: without $L _ {ii} \gt 0$, replacing $𝑳$ by $𝑳𝑫$ for any diagonal sign matrix $𝑫 = \mathop{\mathrm{diag}}\nolimits(s _ {1}, \dots, s _ {k})$ with $s _ {i} \in \lbrace-1, +1\rbrace$ gives $2^{k}$ distinct full-rank lower-triangular factors satisfying $(𝑳𝑫)(𝑳𝑫)^{\prime} = 𝑳𝑳^{\prime} = 𝑨$ (and if $𝑨 \ge 0$ is singular, $𝑨 = 𝑳𝑳^{\prime}$ with $L _ {ii} \ge 0$ still exists but need not be unique, e.g., $\mathop{\mathrm{diag}}\nolimits(0, 1) = \bigl[\substack{0\cr \cos\theta}\mkern4mu \substack{0\cr \sin\theta}\bigr]\bigl[\substack{0\cr 0}\mkern4mu \substack{\cos\theta\cr \sin\theta}\bigr]$ for $\theta \in (0, \pi){}$). *Proof of existence and uniqueness under* $L _ {ii} \gt 0$ (by induction on $k$): For $k = 1$, $A _ {11} = 𝒆 _ {1}^{\prime}𝑨𝒆 _ {1} \gt 0$, so $L _ {11}^{2} = A _ {11}$ with $L _ {11} \gt 0$ has the unique solution $L _ {11} = \sqrt{A _ {11}} \gt 0$. Suppose the claim holds for $k - 1 \ge 1$, and partition $𝑨 = \bigl[\substack{𝑨 _ {11}\cr 𝒂 _ {12}^{\prime}}\mkern4mu \substack{𝒂 _ {12}\cr a _ {kk}}\bigr]$ ($𝑨 _ {11} \in ℝ^{(k-1)\times(k-1)}$) and lower-triangular $𝑳 = \bigl[\substack{𝑳 _ {11}\cr \boldsymbol{\ell}^{\prime}}\mkern4mu \substack{𝟎\cr \ell _ {kk}}\bigr]$ with $(𝑳 _ {11}) _ {ii} \gt 0$ and $\ell _ {kk} \gt 0$. For every $𝒖 \in ℝ^{k-1} \setminus \lbrace 𝟎\rbrace$, $(𝒖^{\prime}, 0)𝑨(𝒖^{\prime}, 0)^{\prime} = 𝒖^{\prime}𝑨 _ {11}𝒖 \gt 0$, so $𝑨 _ {11} \gt 0$. Equating blocks in $𝑨 = 𝑳𝑳^{\prime} = \bigl[\substack{𝑳 _ {11}𝑳 _ {11}^{\prime}\cr \boldsymbol{\ell}^{\prime}𝑳 _ {11}^{\prime}}\mkern4mu \substack{𝑳 _ {11}\boldsymbol{\ell}\cr \boldsymbol{\ell}^{\prime}\boldsymbol{\ell} + \ell _ {kk}^{2}}\bigr]$ yields three forced equations: (i) $𝑳 _ {11}𝑳 _ {11}^{\prime} = 𝑨 _ {11}$ with $(𝑳 _ {11}) _ {ii} \gt 0$, which by the induction hypothesis has a unique lower-triangular solution $𝑳 _ {11}$ (nonsingular since $\mathop{\mathrm{det}}\nolimits 𝑳 _ {11} = \prod _ {i=1}^{k-1}(𝑳 _ {11}) _ {ii} \gt 0$ by `Theorem A.1` item 10); (ii) $𝑳 _ {11}\boldsymbol{\ell} = 𝒂 _ {12}$, uniquely solved by $\boldsymbol{\ell} = 𝑳 _ {11}^{-1}𝒂 _ {12}$; and (iii) $\ell _ {kk}^{2} = a _ {kk} - \boldsymbol{\ell}^{\prime}\boldsymbol{\ell} = a _ {kk} - 𝒂 _ {12}^{\prime}(𝑳 _ {11}𝑳 _ {11}^{\prime})^{-1}𝒂 _ {12} = a _ {kk} - 𝒂 _ {12}^{\prime}𝑨 _ {11}^{-1}𝒂 _ {12}$. Testing $𝑨 \gt 0$ at $𝒄 := (-𝒂 _ {12}^{\prime}𝑨 _ {11}^{-1}, 1)^{\prime} \ne 𝟎$ gives $0 \lt 𝒄^{\prime}𝑨𝒄 = a _ {kk} - 𝒂 _ {12}^{\prime}𝑨 _ {11}^{-1}𝒂 _ {12}$, so $\ell _ {kk} \gt 0$ is uniquely determined as $\ell _ {kk} = \sqrt{a _ {kk} - \boldsymbol{\ell}^{\prime}\boldsymbol{\ell}} \gt 0$ (and $\mathop{\mathrm{det}}\nolimits 𝑳 = \prod _ {i=1}^{k} L _ {ii} \gt 0$ ensures $\mathop{\mathrm{rank}}\nolimits(𝑳) = k$).

**Note.** States without general proof that $𝑳$ has strictly positive diagonal elements and that the Cholesky decomposition $𝑨=𝑳𝑳^{\prime}$ is unique; Example (A.16 Cholesky decomposition for k equal 3) works out the column-by-column algorithmic construction for $k=3$. Section A.16 Cholesky Decomposition. Source passage: Appendix_A/Appendix_A.md, lines 736-751; manuscript p. 970-971.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2
