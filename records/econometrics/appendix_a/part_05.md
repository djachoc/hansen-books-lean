[Econometrics: records](../README.md) / [`appendix_a`](../appendix_a.md) / part 5 of 6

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

---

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

---

### Definition (A.18 linear system of equations)

**Depends on:** Definition (A.4 matrix multiplication), Definition (A.6 matrix rank nonsingularity and inverse)

**Statement.**
A linear system of $k$ equations with $k$ unknowns is

$$
    \begin{aligned}
    a _ {11} b _ {1}+a _ {12} b _ {2}+\cdots+a _ {1 k} b _ {k} & =c _ {1} \cr
    a _ {21} b _ {1}+a _ {22} b _ {2}+\cdots+a _ {2 k} b _ {k} & =c _ {2} \cr
    \vdots & \cr
    a _ {k 1} b _ {1}+a _ {k 2} b _ {2}+\cdots+a _ {k k} b _ {k} & =c _ {k}
    \end{aligned}
$$

or in matrix notation

$$
    𝑨 𝒃=𝒄 \qquad (\text{A.13})
$$

where $𝑨$ is $k \times k$, and $𝒃$ and $𝒄$ are $k \times 1$. If $𝑨$ is full rank then the solution $𝒃=𝑨^{-1} 𝒄$ is unique. In this section we describe three algorithms to numerically find the solution $𝒃$. The first uses Gaussian elimination, the second uses the QR decomposition, and the third uses the Cholesky decomposition.

**Note (addendum).** Mathematical completion: Complete solvability trichotomy for $𝑨𝒃 = 𝒄$ with $𝑨 \in ℝ^{k \times k}$ and $𝒄 \in ℝ^{k}$ (Horn and Johnson (2012, Section 0.4.2); Magnus and Neudecker (2019, Theorem 2.11) and Magnus and Neudecker (2019, Theorem 2.12)): (i) if $\mathop{\mathrm{rank}}\nolimits(𝑨) = k$, `Definition (A.6 matrix rank nonsingularity and inverse)` gives a unique solution $𝒃 = 𝑨^{-1}𝒄$ for every $𝒄 \in ℝ^{k}$ (since $𝑨𝒃 = 𝒄 \iff 𝑨^{-1}𝑨𝒃 = 𝑨^{-1}𝒄$); (ii) if $\mathop{\mathrm{rank}}\nolimits(𝑨) \lt k$ and $𝒄 \notin \mathop{\mathrm{col}}\nolimits(𝑨)$ (equivalently $\mathop{\mathrm{rank}}\nolimits([𝑨\mid 𝒄]) = \mathop{\mathrm{rank}}\nolimits(𝑨) + 1$ or $𝑨𝑨^{-}𝒄 \ne 𝒄$), no solution exists; (iii) if $\mathop{\mathrm{rank}}\nolimits(𝑨) \lt k$ and $𝒄 \in \mathop{\mathrm{col}}\nolimits(𝑨)$ ($\mathop{\mathrm{rank}}\nolimits([𝑨\mid 𝒄]) = \mathop{\mathrm{rank}}\nolimits(𝑨)$, i.e., $𝑨𝑨^{-}𝒄 = 𝒄$), infinitely many solutions exist, parameterized by the affine subspace $𝒃 = 𝑨^{-}𝒄 + (𝑰 _ {k} - 𝑨^{-}𝑨)𝒒$ ($𝒒 \in ℝ^{k}$).

**Note.** Section A.18 Solving Linear Systems. Source passage: Appendix_A/Appendix_A.md, lines 823-840; manuscript p. 972.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

---

### Procedure (A.18 Gauss-Jordan elimination)

**Depends on:** Definition (A.1 identity matrix), Definition (A.1 partitioned matrix), Definition (A.18 linear system of equations)

**Statement.**
(1) Solving by **Gaussian elimination**

The solution $𝒃$ in (A.13) is invariant to row operations; including multiplying an equation by nonzero numbers, and adding and subtracting equations from one another. To exploit this insight combine the known constants $𝑨$ and $𝒄$ into a $k \times(k+1)$ augmented matrix

$$
    [𝑨 \mid 𝒄] . \qquad (\text{A.14})
$$

The row operations described above are the same as multiplying rows of $[𝑨 \mid 𝒄]$ by non-zero numbers and adding and subtracting rows of $[𝑨 \mid 𝒄]$ from one another. Such operations do not change the solution $𝒃$. Gaussian elimination works by applying row operations to $[𝑨 \mid 𝒄]$ until the left section equals the identity matrix $𝑰 _ {k}$ and thus equals

$$
    \left[𝑰 _ {k} \mid 𝒅\right] . \qquad (\text{A.15})
$$

Since row operations do not alter the solution, this means that the solution $𝒃$ in (A.13) also satisfies $𝑰 _ {k} 𝒃=𝒅$ which implies $𝒃=𝒅$. Thus the solution $𝒃$ can be found as the right-most vector $𝒅$ in (A.15).

The Gauss-Jordan algorithm implements a sequence of row operations which obtains the solution for any pair (A.14) such that $𝑨$ is full rank. The algorithm is as follows.

For $r=1, \ldots, k$ :

1. Divide the elements of row $r$ by $a _ {r r}$. Thus make the changes
    (a) $a _ {r i} \mapsto a _ {r i} / a _ {r r}$ for $i=1, \ldots, k$
    (b) $c _ {r} \mapsto c _ {r} / a _ {r r}$
2. For rows $j \neq r$, subtract $a _ {j r}$ times row $r$ from row $j$. Thus make the changes
    (a) $a _ {j i} \mapsto a _ {j i}-a _ {j r} a _ {r i}$ for $i=1, \ldots, k$
    (b) $c _ {j} \mapsto c _ {j}-a _ {j r} c _ {r}$

**Referenced equations:**

$$
    𝑨 𝒃=𝒄 \qquad (\text{A.13})
$$

**Proof.**
Each pair of operations transforms a column of the matrix $𝑨$ into an column of the identity matrix $𝑰 _ {k}$, starting with the first column and working sequentially to the right. The first operation (dividing by $a _ {r r}$ ) normalizes the $r^{t h}$ diagonal element to unity. The second set of operations makes row operations to transform the remaining elements of the $r^{t h}$ column to equal zero. Since the previous columns are unit vectors they are unaffected by these operations.

**Note (addendum).** The text states that the algorithm obtains the solution for any full-rank $𝑨$, but Step 1 divides row $r$ by $a _ {r r}$ without partial pivoting (row swapping); when a pivot $a _ {r r}=0$ occurs (for example, $𝑨=\bigl[\substack{0\cr 1}\mkern4mu \substack{1\cr 0}\bigr]$), a row exchange with some $j\gt r$ satisfying $a _ {jr}\neq 0$ is required before dividing.

**Note (addendum).** Mathematical completion (elementary-matrix invariance and partial-pivoting invariant): Each elementary row operation—scaling row $r$ by ${\alpha \ne 0}$, adding $\beta$ times row $r$ to row $j \ne r$, or swapping rows $r$ and $j$—equals left-multiplication of $[𝑨\mid 𝒄]$ by a nonsingular elementary matrix $𝑬 _ {m} \in ℝ^{k \times k}$ (Horn and Johnson (2012, Section 0.4.3)): $𝑫 _ {r}(\alpha) = 𝑰 _ {k} + (\alpha - 1)𝒆 _ {r}𝒆 _ {r}^{\prime}$ ($𝑫 _ {r}(\alpha)^{-1} = 𝑫 _ {r}(\alpha^{-1}){}$), $𝑻 _ {jr}(\beta) = 𝑰 _ {k} + \beta 𝒆 _ {j}𝒆 _ {r}^{\prime}$ ($𝑻 _ {jr}(\beta)^{-1} = 𝑻 _ {jr}(-\beta){}$), or $𝑷 _ {rj} = 𝑰 _ {k} - (𝒆 _ {r} - 𝒆 _ {j})(𝒆 _ {r} - 𝒆 _ {j})^{\prime}$ ($𝑷 _ {r j}^{-1} = 𝑷 _ {r j}$). Setting $𝑬 := 𝑬 _ {M}\cdots 𝑬 _ {1}$ (nonsingular), $𝑨𝒃 = 𝒄 \iff {𝑬𝑨𝒃} = 𝑬𝒄$, so reducing $[𝑨\mid 𝒄]$ to $[𝑰 _ {k}\mid 𝒅]$ forces $𝑬 = 𝑨^{-1}$ and $𝒅 = 𝑬𝒄 = 𝑨^{-1}𝒄$. Without row swaps (see addendum), unpivoted Gauss–Jordan executes without division by zero ($a _ {rr} \ne 0$ at every step $r = 1, \dots, k$) **if and only if** all leading principal minors of the original matrix satisfy $\mathop{\mathrm{det}}\nolimits(𝑨 _ {1:r,1:r}) \ne 0$ for $r = 1, \dots, k$ (since row operations within rows $1, \dots, r$ leave $\mathop{\mathrm{det}}\nolimits(𝑨 _ {1:r,1:r})$ non-zero up to scaling, making the unnormalized $r$-th pivot $\mathop{\mathrm{det}}\nolimits(𝑨 _ {1:r,1:r})/\mathop{\mathrm{det}}\nolimits(𝑨 _ {1:r-1,1:r-1}){}$). For arbitrary nonsingular $𝑨$, inserting *partial pivoting* before Step 1—pick $j _ {\ast} \in \arg\max _ {r \le j \le k} \vert a _ {jr}\vert$ and swap rows $r$ and $j _ {\ast}$—guarantees $\vert a _ {j _ {\ast}r}\vert \gt 0$ at every stage $r$: because columns $1, \dots, r - 1$ have already been reduced to $[𝒆 _ {1}, \dots, 𝒆 _ {r-1}]$, vanishing of $a _ {j r}$ for all $j \ge r$ would place column $r$ inside $\mathop{\mathrm{span}}\nolimits\lbrace 𝒆 _ {1}, \dots, 𝒆 _ {r-1}\rbrace$, contradicting $\mathop{\mathrm{rank}}\nolimits(𝑬𝑨) = \mathop{\mathrm{rank}}\nolimits(𝑨) = k$.

**Note.** The paragraph immediately following the loop explains how each step reduces column $r$ to the $r$-th unit vector without altering previous columns, complementing the row-operation invariance explanation in the statement. Section A.18 Solving Linear Systems. Source passage: Appendix_A/Appendix_A.md, lines 842-867; proof lines 869-869; manuscript p. 972-973.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

---

### Procedure (A.18 QR solution method for linear systems)

**Depends on:** Definition (A.7 unit vectors and orthogonal and orthonormal vectors and matrices), Result (A.17 existence of the QR decomposition), Definition (A.18 linear system of equations)

**Statement.**
(2) Solving by **QR Decomposition**

First, compute the QR decomposition $𝑨=𝑸 𝑹$ where $𝑸$ is a $k \times k$ orthogonal matrix, and $𝑹$ is $k \times k$ and upper triangular. This is is done numerically (typically by the Householder algorithm) as described in Section A.17. This means that (A.13) can be written as $𝑸 𝑹 𝒃=𝒄$. Premultiplying by $𝑸^{\prime}$ and observing $𝑸^{\prime} 𝑸=𝑰 _ {k}$ we obtain $𝑹 𝒃=𝑸^{\prime} 𝒄 \stackrel{\text { def }}{=} 𝒅$. This system can be written as

$$
    \begin{aligned}
    r _ {11} b _ {1}+r _ {12} b _ {2}+\cdots+r _ {1, k-1} b _ {k-2}+r _ {1 k} b _ {k} & =d _ {1} \cr
    r _ {22} b _ {2}+\cdots+r _ {2, k-1} b _ {k-2}+r _ {2 k} b _ {k} & =d _ {2} \cr
    \vdots & \cr
    r _ {k-1, k-1} b _ {k-2}+r _ {k-1, k} b _ {k} & =d _ {k-1} \cr
    r _ {k k} b _ {k} & =d _ {k} .
    \end{aligned}
$$

This can be solved by **backwards recursion**

$$
    \begin{aligned}
    b _ {k} & =d _ {k} / r _ {k k} \cr
    b _ {k-1} & =\left(d _ {k-1}-r _ {k-1, k} b _ {k}\right) / r _ {k-1, k-1} \cr
    & \vdots \cr
    b _ {1} & =\left(d _ {1}-r _ {12} b _ {2}-\cdots-r _ {1 k} b _ {k}\right) / r _ {11} .
    \end{aligned}
$$

To summarize, the **QR solution method** is

1. Numerically compute the QR decomposition $𝑨=𝑸 𝑹$.
2. Calculate $𝒅=𝑸^{\prime} 𝒄$.
3. Solve for $𝒃$ by backward recursion.

**Referenced equations:**

$$
    𝑨 𝒃=𝒄 \qquad (\text{A.13})
$$

**Note (printed slip).** In the expanded upper-triangular system $𝑹𝒃=𝒅$, the $(k-1)$-th column terms print $r _ {1,k-1}b _ {k-2}$, $r _ {2,k-1}b _ {k-2}$, and $r _ {k-1,k-1}b _ {k-2}$; read $b _ {k-1}$ in place of $b _ {k-2}$ in all three rows.

**Note (addendum).** Mathematical completion: Well-posedness of Step 3 (backward recursion without division by zero) requires $\mathop{\mathrm{rank}}\nolimits(𝑨) = k$: given nonsingular $𝑨 = 𝑸𝑹$ with orthogonal $𝑸 \in ℝ^{k \times k}$ ($𝑸^{\prime}𝑸 = 𝑰 _ {k}$, $\mathop{\mathrm{det}}\nolimits 𝑸 = \pm 1$) and upper-triangular $𝑹 = (r _ {ij}) \in ℝ^{k \times k}$, items 3, 9, 10, and 11 of `Theorem A.1` yield $0 \ne \mathop{\mathrm{det}}\nolimits 𝑨 = (\mathop{\mathrm{det}}\nolimits 𝑸)(\mathop{\mathrm{det}}\nolimits 𝑹) = (\pm 1)\prod _ {j=1}^{k} r _ {jj}$, which guarantees $r _ {jj} \ne 0$ for every $j = 1, \dots, k$. Consequently, setting $𝒅 := 𝑸^{\prime}𝒄$, the backward recursion $b _ {k} = d _ {k}/r _ {k k}$ and $b _ {j} = (d _ {j} - \sum _ {m=j+1}^{k} r _ {jm}b _ {m})/r _ {jj}$ for $j = k - 1, k - 2, \dots, 1$ (correcting the printed $b _ {k-2}$ typo noted in the printed-slip remark) is well-defined and uniquely computes $𝒃 = 𝑹^{-1}𝑸^{\prime}𝒄 = 𝑨^{-1}𝒄$.

**Note.** Section A.18 Solving Linear Systems. Source passage: Appendix_A/Appendix_A.md, lines 871-900; manuscript p. 973.

---

### Procedure (A.18 Cholesky solution method for positive definite linear systems)

**Depends on:** Definition (A.10 positive semi-definite and positive definite matrices), Definition (A.16 Cholesky decomposition), Definition (A.18 linear system of equations), Procedure (A.18 QR solution method for linear systems)

**Statement.**
(3) Solving by **Cholesky Decomposition** for positive definite $𝑨$

First, compute the Cholesky decomposition $𝑨=𝑳 𝑹$ where $𝑳$ is $k \times k$ and lower triangular, and $𝑹=𝑳^{\prime}$ is upper triangular. This is is done numerically as described in Section A.16. This means that (A.13) can be written as $𝑳 𝑹 𝒃=𝒄$ or $𝑳 𝒅=𝒄$ where $𝒅=𝑹 𝒃$. The vector $𝒅$ can be solved from $𝑳$ and $𝒄$ using **forward recursion**. The equation $𝑹 𝒃=𝒅$ can then be solved for $𝒃$ by backwards recursion.

**Referenced equations:**

$$
    𝑨 𝒃=𝒄 \qquad (\text{A.13})
$$

**Note (addendum).** Mathematical completion: Assume $𝑨 \in ℝ^{k \times k}$ is symmetric positive definite ($𝑨 \gt 0$; if $𝑨$ is symmetric indefinite or singular, `Definition (A.16 Cholesky decomposition)` does not apply, e.g., $𝑨 = \mathop{\mathrm{diag}}\nolimits(1, -1)$ is nonsingular yet has no real $𝑳𝑳^{\prime}$ factorization). By `Definition (A.16 Cholesky decomposition)`, $𝑨 = 𝑳𝑳^{\prime}$ where $𝑳 = (L _ {ij}) \in ℝ^{k \times k}$ is lower triangular with strictly positive diagonal entries $L _ {jj} \gt 0$ for every $j = 1, \dots, k$ (and $𝑹 := 𝑳^{\prime}$ has $R _ {j m} = L _ {m j}$ and $R _ {jj} = L _ {jj} \gt 0$). Explicitly, *forward recursion* solves $𝑳𝒅 = 𝒄$ via $d _ {1} = c _ {1}/L _ {11}$ and $d _ {j} = (c _ {j} - \sum _ {m=1}^{j-1} L _ {jm}d _ {m})/L _ {jj}$ for $j = 2, \dots, k$, and *backward recursion* solves $𝑳^{\prime}𝒃 = 𝒅$ via $b _ {k} = d _ {k}/L _ {k k}$ and $b _ {j} = (d _ {j} - \sum _ {m=j+1}^{k} L _ {mj}b _ {m})/L _ {jj}$ for $j = k - 1, \dots, 1$; since every $L _ {jj} \gt 0$, neither recursion ever divides by zero, uniquely yielding $𝒃 = (𝑳^{\prime})^{-1}𝑳^{-1}𝒄 = 𝑨^{-1}𝒄$.

**Note.** The closing paragraph of Section A.18 compares the three algorithms: Cholesky is preferred when $𝑨\gt0$ (most efficient and stable), QR when $𝑨$ is not positive definite (most stable), and Gauss-Jordan is simplest to program. Section A.18 Solving Linear Systems. Source passage: Appendix_A/Appendix_A.md, lines 902-904; manuscript p. 973.

---

### Procedure (A.19 algorithmic matrix inversion)

**Depends on:** Definition (A.6 matrix rank nonsingularity and inverse), Definition (A.16 Cholesky decomposition), Result (A.17 existence of the QR decomposition), Procedure (A.18 Gauss-Jordan elimination), Procedure (A.18 QR solution method for linear systems), Procedure (A.18 Cholesky solution method for positive definite linear systems)

**Statement.**
Numerical methods for solving linear systems can be used to calculate the inverse of a full-rank $k \times k$ matrix $𝑨$. Let $𝑩=𝑨^{-1}$ be the inverse of $𝑨$. The matrices satisfy $𝑨 𝑩=𝑰 _ {k}$ which is a matrix generalization of (A.13). The goal is to solve this system to obtain $𝑩$. We describe three methods.

1. Solving by Gaussian elimination:
   Replace $𝒄$ in (A.14) with $𝑰 _ {k}$ and apply the Gauss-Jordan elimination algorithm. The solution is $𝑩$.
2. Solving by QR decomposition:
   Numerically compute the QR decomposition $𝑨=𝑸 𝑹$. This implies $𝑸 𝑹 𝑩=𝑰 _ {k}$. Premultiplying by $𝑸^{\prime}$ and observing $𝑸^{\prime} 𝑸=𝑰 _ {k}$ we obtain $𝑹 𝑩=𝑸^{\prime}$. Write $𝑩=\left[𝒃 _ {1}, \ldots, 𝒃 _ {k}\right]$ and $𝑸^{\prime}=\left[𝒒 _ {1}, \ldots, 𝒒 _ {k}\right]$. For $j=1, \ldots, k, 𝑹 𝒃 _ {j}=𝒒 _ {j}$. Since $𝑹$ is upper triangular the vector $𝒃 _ {j}$ can be found by backwards recursion as described in Section A.18.
3. Solving by Cholesky decomposition for positive definite $𝑨$:
   Compute the Cholesky decomposition $𝑨=𝑳 𝑹$ where $𝑳$ is $k \times k$ and lower triangular and $𝑹=𝑳^{\prime}$ is upper triangular. This implies $𝑳 𝑹 𝑩=𝑰 _ {k}$ or $𝑳 𝑪=𝑰 _ {k}$ where $𝑪=𝑹 𝑩$. Applying forward recursion one column at a time we can solve for $𝑪$. We then have $𝑹 𝑩=𝑪$. Applying backwards recursion one column at a time we can solve for $𝑩$.

**Referenced equations:**

$$
    𝑨 𝒃=𝒄 \qquad (\text{A.13})
$$

$$
    [𝑨 \mid 𝒄] . \qquad (\text{A.14})
$$

**Note (addendum).** Mathematical completion: Assume $𝑨 \in ℝ^{k \times k}$ has full rank $k$ (`Definition (A.6 matrix rank nonsingularity and inverse)`), so solving the $k$ linear systems $𝑨𝒃 _ {j} = 𝒆 _ {j}$ ($1 \le j \le k$) for $𝑩 = [𝒃 _ {1}, \dots, 𝒃 _ {k}]$ satisfies $𝑨𝑩 = 𝑰 _ {k}$, which automatically implies $𝑩𝑨 = 𝑰 _ {k}$ and $𝑩 = 𝑨^{-1}$ because left and right inverses coincide on finite-dimensional square matrices (`Definition (A.6 matrix rank nonsingularity and inverse)`). Method-specific preconditions: (1) Gauss–Jordan on $[𝑨\mid 𝑰 _ {k}]$ requires partial pivoting (row exchanges on the full $k \times 2k$ augmented matrix) whenever any leading principal minor $\mathop{\mathrm{det}}\nolimits(𝑨 _ {1:r,1:r}) = 0$ (`Procedure (A.18 Gauss-Jordan elimination)`); (2) QR inversion applies to every nonsingular $𝑨 \in ℝ^{k \times k}$ with $r _ {jj} \ne 0$ guaranteed (`Procedure (A.18 QR solution method for linear systems)`); (3) Cholesky inversion requires $𝑨 \gt 0$ (`Procedure (A.18 Cholesky solution method for positive definite linear systems)`), where $𝑳𝑪 = 𝑰 _ {k}$ yields lower-triangular $𝑪 = 𝑳^{-1}$ ($C _ {i j} = 0$ for $i \lt j$, $C _ {j j} = L _ {j j}^{-1}$) and $𝑩 = 𝑪^{\prime}𝑪 = (𝑳^{-1})^{\prime}𝑳^{-1}$.

**Note.** Section A.19 Algorithmic Matrix Inversion. Source passage: Appendix_A/Appendix_A.md, lines 910-917; manuscript p. 974.

---

### Definition (A.20 vector derivative)

**Depends on:** Definition (A.1 scalars vectors and matrices), Definition (A.1 matrix transpose)

**Statement.**
Let $𝒙=\left(x _ {1}, \ldots, x _ {k}\right)^{\prime}$ be $k \times 1$ and $g(𝒙)=g\left(x _ {1}, \ldots, x _ {k}\right): ℝ^{k} \rightarrow ℝ$. The vector derivative is

$$
    \frac{\partial}{\partial 𝒙} g(𝒙)=\left(\begin{array}{c}
    \frac{\partial}{\partial x _ {1}} g(𝒙) \cr
    \vdots \cr
    \frac{\partial}{\partial x _ {k}} g(𝒙)
    \end{array}\right)
$$

and

$$
    \frac{\partial}{\partial 𝒙^{\prime}} g(𝒙)=\left(\begin{array}{lll}
    \frac{\partial}{\partial x _ {1}} g(𝒙) & \cdots & \frac{\partial}{\partial x _ {k}} g(𝒙)
    \end{array}\right) .
$$

**Note (addendum).** Mathematical completion: Well-posedness of $\frac{\partial}{\partial 𝒙}g(𝒙)$ and $\frac{\partial}{\partial 𝒙^{\prime}}g(𝒙)$ at $𝒙 \in ℝ^{k}$ requires $g : U \to ℝ$ to be defined on an open neighborhood $U \subseteq ℝ^{k}$ of $𝒙$ with all $k$ partial derivatives $\frac{\partial g}{\partial x _ {j}}(𝒙) = \lim _ {h \to 0}\frac{g(𝒙 + h𝒆 _ {j}) - g(𝒙)}{h}$ existing finitely in $ℝ$ (while multivariable chain/product rules additionally require total Fréchet differentiability $g(𝒙 + 𝒉) - g(𝒙) = (\frac{\partial}{\partial 𝒙^{\prime}}g(𝒙))𝒉 + o(\Vert 𝒉\Vert)$ as $𝒉 \to 𝟎$, guaranteed when all partials are continuous near $𝒙$; cf. `hansen_2022_probabilitystatistics :: Definition A.14`). Layout conventions used in `Theorem A.6`: $\frac{\partial}{\partial 𝒙}g(𝒙) \in ℝ^{k \times 1}$ is the column gradient, $\frac{\partial}{\partial 𝒙^{\prime}}g(𝒙) = (\frac{\partial}{\partial 𝒙}g(𝒙))^{\prime} \in ℝ^{1 \times k}$ is the row Jacobian $\mathrm{D}g(𝒙)$ of Magnus and Neudecker (2019, Definition 9.1), for $𝒇 : U \to ℝ^{m}$, $\frac{\partial}{\partial 𝒙}(𝒇(𝒙)^{\prime}) \in ℝ^{k \times m}$ has $(i, j)$ entry $\frac{\partial f _ {j}}{\partial x _ {i}}$ while $\frac{\partial}{\partial 𝒙^{\prime}}𝒇(𝒙) = (\frac{\partial}{\partial 𝒙}𝒇(𝒙)^{\prime})^{\prime} \in ℝ^{m \times k}$ is the Jacobian $(\frac{\partial f _ {i}}{\partial x _ {j}})$, and for a scalar function $\phi : W \to ℝ$ on an open set $W \subseteq ℝ^{k \times r}$ of *unconstrained* matrices $𝑨 = (a _ {i j})$, $\frac{\partial}{\partial 𝑨}\phi(𝑨) \in ℝ^{k \times r}$ denotes the matrix $(\frac{\partial\phi}{\partial a _ {ij}}) _ {1 \le i \le k,\thinspace 1 \le j \le r}$ (related to Magnus and Neudecker's vectorized derivative $\mathrm{D}\phi(𝑨) = \frac{\partial\phi(𝑨)}{\partial(\mathop{\mathrm{vec}}\nolimits 𝑨)^{\prime}}$ by $\mathrm{D}\phi(𝑨) = (\mathop{\mathrm{vec}}\nolimits\frac{\partial\phi}{\partial 𝑨})^{\prime}$).

**Note.** Section A.20 Matrix Calculus. Source passage: Appendix_A/Appendix_A.md, lines 921-937; manuscript p. 974.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

---

### Theorem A.6

**Depends on:** Definition (A.5 trace), Definition (A.6 matrix rank nonsingularity and inverse), Definition (A.8 determinant), Definition (A.8 minor cofactor and Laplace expansion), Theorem A.1, Definition (A.20 vector derivative), Result (A.5 trace of a matrix product)

**Regime.** Deterministic; conformable vectors x, a and matrices A, B (with A nonsingular and det(A) > 0 for log det(A) in part 6).

**Delivers.** Six vector and matrix derivative rules for linear forms, quadratic forms, tr(BA), and log det(A).

**Statement.**
**Theorem A.6** Properties of matrix derivatives

1. $\frac{\partial}{\partial 𝒙}\left(𝒂^{\prime} 𝒙\right)=\frac{\partial}{\partial 𝒙}\left(𝒙^{\prime} 𝒂\right)=𝒂$
2. $\frac{\partial}{\partial 𝒙}\left(𝒙^{\prime} 𝑨\right)=𝑨$ and $\frac{\partial}{\partial 𝒙^{\prime}}(𝑨 𝒙)=𝑨$
3. $\frac{\partial}{\partial 𝒙}\left(𝒙^{\prime} 𝑨 𝒙\right)=\left(𝑨+𝑨^{\prime}\right) 𝒙$
4. $\frac{\partial^{2}}{\partial 𝒙 \partial 𝒙^{\prime}}\left(𝒙^{\prime} 𝑨 𝒙\right)=𝑨+𝑨^{\prime}$
5. $\frac{\partial}{\partial 𝑨} \mathop{\mathrm{tr}}\nolimits(𝑩 𝑨)=𝑩^{\prime}$
6. $\frac{\partial}{\partial 𝑨} \log \mathop{\mathrm{det}}\nolimits(𝑨)=\left(𝑨^{-}\right)^{\prime}$

**Proof.**
To show part 1, note that

$$
    \frac{\partial}{\partial x _ {j}}\left(𝒂^{\prime} 𝒙\right)=\frac{\partial}{\partial x _ {j}}\left(a _ {1} x _ {1}+\cdots+a _ {k} x _ {k}\right)=a _ {j} .
$$

Thus

$$
    \frac{\partial}{\partial 𝒙}\left(𝒂^{\prime} 𝒙\right)=\left(\begin{array}{c}
    a _ {1} \cr
    \vdots \cr
    a _ {k}
    \end{array}\right)=𝒂
$$

as claimed.

For part 2, write $𝑨=\left[𝒂 _ {1}, \ldots, 𝒂 _ {m}\right]$ so that

$$
    \frac{\partial}{\partial 𝒙}\left(𝒙^{\prime} 𝑨\right)=\frac{\partial}{\partial 𝒙}\left[𝒙^{\prime} 𝒂 _ {1}, \ldots, 𝒙^{\prime} 𝒂 _ {m}\right]=\left[\frac{\partial}{\partial 𝒙}\left(𝒙^{\prime} 𝒂 _ {1}\right), \ldots, \frac{\partial}{\partial 𝒙}\left(𝒙^{\prime} 𝒂 _ {m}\right)\right]=\left[𝒂 _ {1}, \ldots, 𝒂 _ {m}\right]=𝑨
$$

using part 1. $\frac{\partial}{\partial 𝒙^{\prime}}(𝑨 𝒙)=𝑨$ follows by taking the transpose.

For part 3, notice $𝒙^{\prime} 𝑨 𝒙=𝒙^{\prime} 𝑨^{\prime} 𝒙$ and apply the product rule and then part 2,

$$
    \frac{\partial}{\partial 𝒙}\left(𝒙^{\prime} 𝑨 𝒙\right)=\frac{\partial}{\partial 𝒙}\left(𝒙^{\prime} 𝑰 _ {k}\right) 𝑨 𝒙+\frac{\partial}{\partial 𝒙}\left(𝒙^{\prime} 𝑨^{\prime}\right) 𝒙=𝑰 _ {k} 𝑨 𝒙+𝑨^{\prime} 𝒙=\left(𝑨+𝑨^{\prime}\right) 𝒙 .
$$

For part 4, applying part 3 we find

$$
    \frac{\partial^{2}}{\partial 𝒙 \partial 𝒙^{\prime}}\left(𝒙^{\prime} 𝑨𝒙\right)=\frac{\partial}{\partial 𝒙} \frac{\partial}{\partial 𝒙^{\prime}}\left(𝒙^{\prime} 𝑨𝒙\right)=\frac{\partial}{\partial 𝒙} 𝒙^{\prime}\left(𝑨+𝑨^{\prime}\right)=𝑨+𝑨^{\prime} .
$$

For part 5, recall from Section A.5 that we can write out explicitly

$$
    \mathop{\mathrm{tr}}\nolimits(𝑩 𝑨)=\sum _ {i} \sum _ {j} a _ {i j} b _ {j i} .
$$

Thus if we take the derivative with respect to $a _ {i j}$ we find

$$
    \frac{\partial}{\partial a _ {i j}} \mathop{\mathrm{tr}}\nolimits(𝑩 𝑨)=b _ {j i} .
$$

which is the $i j^{t h}$ element of $𝑩^{\prime}$, establishing part 5.

For part 6, recall Laplace's expansion

$$
    \mathop{\mathrm{det}}\nolimits 𝑨=\sum _ {j=1}^{k} a _ {i j} C _ {i j} .
$$

where $C _ {i j}$ is the $i j^{t h}$ cofactor of $𝑨$. Set $𝑪=\left(C _ {i j}\right)$. Observe that $C _ {i j}$ for $j=1, \ldots, k$ are not functions of $a _ {i j}$. Thus the derivative with respect to $a _ {i j}$ is

$$
    \frac{\partial}{\partial a _ {i j}} \log \mathop{\mathrm{det}}\nolimits(𝑨)=(\mathop{\mathrm{det}}\nolimits 𝑨)^{-1} \frac{\partial}{\partial a _ {i j}} \mathop{\mathrm{det}}\nolimits 𝑨=(\mathop{\mathrm{det}}\nolimits 𝑨)^{-1} C _ {i j} .
$$

Together this implies

$$
    \frac{\partial}{\partial 𝑨} \log \mathop{\mathrm{det}}\nolimits(𝑨)=(\mathop{\mathrm{det}}\nolimits 𝑨)^{-1} 𝑪=𝑨^{-1}
$$

where the second equality is Theorem A.1.12.

**Note (printed slip).** Part 6 of the statement prints $(𝑨^{-})^{\prime}$ with the generalized-inverse superscript; read $(𝑨^{-1})^{\prime}$ for nonsingular $𝑨$ with $\mathop{\mathrm{det}}\nolimits(𝑨)\gt0$.

**Note (addendum).** In the proof of part 6, the final display writes $(\mathop{\mathrm{det}}\nolimits 𝑨)^{-1}𝑪=𝑨^{-1}$ by invoking Theorem A.1.12. Because Theorem A.1.12 omits the transpose on the cofactor matrix $𝑪$, $(\mathop{\mathrm{det}}\nolimits 𝑨)^{-1}𝑪$ actually equals $(𝑨^{-1})^{\prime}$, matching the transpose in part 6 once $𝑨^{-}$ is read as $𝑨^{-1}$.

**Note (addendum).** Mathematical completion (exact dimensions, $\log\vert\mathop{\mathrm{det}}\nolimits 𝑨\vert$ domain, and symmetric-matrix differentiation caveat): Exact conformability and open-domain hypotheses (Magnus and Neudecker (2019, Section 9.9), Magnus and Neudecker (2019, Section 9.10), and Magnus and Neudecker (2019, Theorem 8.2)): (1) $𝒙, 𝒂 \in ℝ^{k}$ ($𝒂$ constant); (2) $𝒙 \in ℝ^{k}$ with constant $𝑨 \in ℝ^{k \times m}$ in $\frac{\partial}{\partial 𝒙}(𝒙^{\prime}𝑨) = 𝑨$ and constant $𝑨 \in ℝ^{m \times k}$ in $\frac{\partial}{\partial 𝒙^{\prime}}(𝑨𝒙) = (\frac{\partial}{\partial 𝒙}(𝒙^{\prime}𝑨^{\prime}))^{\prime} = (𝑨^{\prime})^{\prime} = 𝑨$; (3 & 4) $𝒙 \in ℝ^{k}$ and constant $𝑨 \in ℝ^{k \times k}$, where entrywise $\frac{\partial}{\partial x _ {\ell}}(\sum _ {i,j=1}^{k} a _ {ij}x _ {i}x _ {j}) = \sum _ {j=1}^{k} a _ {\ell j}x _ {j} + \sum _ {i=1}^{k} a _ {i\ell}x _ {i} = ((𝑨 + 𝑨^{\prime})𝒙) _ {\ell}$ (justifying the product-rule split in the printed proof) and $\frac{\partial^{2}}{\partial x _ {\ell}\partial x _ {m}}(𝒙^{\prime}𝑨𝒙) = a _ {\ell m} + a _ {m\ell}$ gives $𝑨 + 𝑨^{\prime}$ (reducing to ${2}𝑨𝒙$ and ${2}𝑨$ when $𝑨 = 𝑨^{\prime}$); (5) *unconstrained* $𝑨 \in ℝ^{k \times r}$ and constant $𝑩 \in ℝ^{r \times k}$ (equivalently $\frac{\partial}{\partial 𝑨}\mathop{\mathrm{tr}}\nolimits(𝑨𝑩) = 𝑩^{\prime}$ by `Result (A.5 trace of a matrix product)`); (6) *unconstrained* $𝑨 \in ℝ^{k \times k}$ on the open set $\lbrace 𝑨 \in ℝ^{k \times k} : \mathop{\mathrm{det}}\nolimits(𝑨) \gt 0\rbrace$ (continuous since $\mathop{\mathrm{det}}\nolimits$ is a polynomial), where the corrected formula is $\frac{\partial}{\partial 𝑨}\log\mathop{\mathrm{det}}\nolimits(𝑨) = (𝑨^{-1})^{\prime}$ via $(\mathop{\mathrm{det}}\nolimits 𝑨)^{-1}𝑪 = ((\mathop{\mathrm{det}}\nolimits 𝑨)^{-1}𝑪^{\prime})^{\prime} = (𝑨^{-1})^{\prime}$ (see printed-slip notes and addenda); more generally, on the full open set $\lbrace 𝑨 \in ℝ^{k \times k} : \mathop{\mathrm{det}}\nolimits(𝑨) \ne 0\rbrace$, $\frac{\partial}{\partial 𝑨}\log\vert\mathop{\mathrm{det}}\nolimits(𝑨)\vert = (𝑨^{-1})^{\prime}$ holds on both connected components $\mathop{\mathrm{det}}\nolimits 𝑨 \gt 0$ and $\mathop{\mathrm{det}}\nolimits 𝑨 \lt 0$ since $\frac{\partial}{\partial a _ {ij}}\log(-\mathop{\mathrm{det}}\nolimits 𝑨) = (-\mathop{\mathrm{det}}\nolimits 𝑨)^{-1}(-C _ {ij}) = (\mathop{\mathrm{det}}\nolimits 𝑨)^{-1}C _ {ij}$. **Symmetric-argument caveat** (Magnus and Neudecker (2019, Section 15.4)): Parts 5 and 6 treat all entries $a _ {i j}$ of $𝑨$ as independent variables; if $𝑨 = 𝑨^{\prime} \in ℝ^{k \times k}$ is *constrained to be symmetric* ($a _ {ji} \equiv a _ {ij}$, $k(k+1)/2$ free variables in $\mathop{\mathrm{vech}}\nolimits(𝑨)$ with $\mathop{\mathrm{vec}}\nolimits(𝑨) = 𝑫 _ {k}\mathop{\mathrm{vech}}\nolimits(𝑨){}$), chain-rule differentiation with respect to the distinct free coordinates $a _ {i j}$ ($i \le j$) doubles off-diagonal derivatives: $\frac{\partial}{\partial a _ {ii}}\mathop{\mathrm{tr}}\nolimits(𝑩𝑨) = b _ {ii}$ and $\frac{\partial}{\partial a _ {ij}}\mathop{\mathrm{tr}}\nolimits(𝑩𝑨) = b _ {ji} + b _ {ij}$ for $i \lt j$ (i.e., $𝑩 + 𝑩^{\prime} - \mathop{\mathrm{diag}}\nolimits(b _ {11}, \dots, b _ {kk}){}$), and $\frac{\partial}{\partial a _ {ii}}\log\vert\mathop{\mathrm{det}}\nolimits(𝑨)\vert = (𝑨^{-1}) _ {ii}$ while $\frac{\partial}{\partial a _ {ij}}\log\vert\mathop{\mathrm{det}}\nolimits(𝑨)\vert = 2(𝑨^{-1}) _ {ij}$ for $i \lt j$ (i.e., $2𝑨^{-1} - \mathop{\mathrm{diag}}\nolimits((𝑨^{-1}) _ {11}, \dots, (𝑨^{-1}) _ {kk})$, or in differential form $\mathrm{d}\log\vert\mathop{\mathrm{det}}\nolimits(𝑨)\vert = \mathop{\mathrm{tr}}\nolimits(𝑨^{-1}\mathrm{d}𝑨) = (\mathrm{d}\mathop{\mathrm{vech}}\nolimits 𝑨)^{\prime}𝑫 _ {k}^{\prime}\mathop{\mathrm{vec}}\nolimits(𝑨^{-1}){}$).

**Note.** The element-by-element derivations of parts 1 through 6 ('To show part 1, note that ...' through 'where the second equality is Theorem A.1.12.') immediately follow the theorem statement. Section A.20 Matrix Calculus. Source passage: Appendix_A/Appendix_A.md, lines 941-948; proof lines 950-1020; manuscript p. 974-975.

**Note (references).** (1) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppA/FactorizationsExtremaAndNorms.lean#L1796-L1882)

---

[Previous part](part_04.md) · [Next part](part_06.md)
