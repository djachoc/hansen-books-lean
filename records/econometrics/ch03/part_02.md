[Econometrics: records](../README.md) / [`ch03`](../ch03.md) / part 2 of 4

### Definition (3.10 stacked regression model)

**Depends on:** Definition (3.2 population linear projection)

**Statement.**
For many purposes, including computation, it is convenient to write the model and statistics in matrix notation. The $n$ linear equations $Y _ {i}=X _ {i}^{\prime} \beta+e _ {i}$ make a system of $n$ equations. We can stack these $n$ equations together as

$$
    \begin{aligned}
    & Y _ {1}=X _ {1}^{\prime} \beta+e _ {1} \cr
    & Y _ {2}=X _ {2}^{\prime} \beta+e _ {2} \cr
    & \quad \vdots \cr
    & Y _ {n}=X _ {n}^{\prime} \beta+e _ {n} .
    \end{aligned}
$$

Define

$$
    𝒀=\left(\begin{array}{c}
    Y _ {1} \cr
    Y _ {2} \cr
    \vdots \cr
    Y _ {n}
    \end{array}\right), \quad 𝑿=\left(\begin{array}{c}
    X _ {1}^{\prime} \cr
    X _ {2}^{\prime} \cr
    \vdots \cr
    X _ {n}^{\prime}
    \end{array}\right), \quad 𝒆=\left(\begin{array}{c}
    e _ {1} \cr
    e _ {2} \cr
    \vdots \cr
    e _ {n}
    \end{array}\right) .
$$

Observe that $𝒀$ and $𝒆$ are $n \times 1$ vectors and $𝑿$ is an $n \times k$ matrix. The system of $n$ equations can be compactly written in the single equation

$$
    𝒀=𝑿 \beta+𝒆 . \qquad (3.19)
$$

**Note.** Section 3.10 Model in Matrix Notation. Source passage: Ch_03/Ch_03.md, lines 433-469; manuscript p. 72.

---

### Theorem 3.2

**Depends on:** Definition (3.10 stacked regression model), Theorem 3.1, Definition (3.8 fitted value and residual), Result (3.8 residual orthogonality and zero mean)

**Regime.** Deterministic stacked linear regression with an invertible regressor cross-product matrix.

**Delivers.** Matrix expressions for the OLS coefficient, residual vector and its orthogonality to the regressors.

**Statement.**
**Theorem 3.2 Important Matrix Expressions**

$$
    \begin{aligned}
    \widehat{\beta} & =\left(𝑿^{\prime} 𝑿\right)^{-1}\left(𝑿^{\prime} 𝒀\right) \cr
    \widehat{𝒆} & =𝒀-𝑿 \widehat{\beta} \cr
    𝑿^{\prime} \widehat{𝒆} & =0 .
    \end{aligned}
$$

**Referenced equations:**

$$
    Y _ {i}=X _ {i}^{\prime} \widehat{\beta}+\widehat{e} _ {i} . \qquad (3.15)
$$

$$
    𝒀=𝑿 \beta+𝒆 . \qquad (3.19)
$$

$$
    \sum _ {i=1}^{n} X _ {i} \widehat{e} _ {i}=0 . \qquad (3.16)
$$

**Proof.**
Sample sums can be written in matrix notation. For example

$$
    \begin{aligned}
    & \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}=𝑿^{\prime} 𝑿 \cr
    & \sum _ {i=1}^{n} X _ {i} Y _ {i}=𝑿^{\prime} 𝒀 .
    \end{aligned}
$$

Therefore the least squares estimator can be written as

$$
    \widehat{\beta}=\left(𝑿^{\prime} 𝑿\right)^{-1}\left(𝑿^{\prime} 𝒀\right) .
$$

The matrix version of (3.15) and estimated version of (3.19) is

$$
    𝒀=𝑿 \widehat{\beta}+\widehat{𝒆} .
$$

Equivalently the residual vector is

$$
    \widehat{𝒆}=𝒀-𝑿 \widehat{\beta} .
$$

Using the residual vector we can write (3.16) as

$$
    𝑿^{\prime} \widehat{𝒆}=0 .
$$

**Note (addendum).** Mathematical completion: Assume $n \ge k \ge 1$, $𝒀 \in ℝ^{n}$, and $𝑿 \in ℝ^{n \times k}$ with full column rank $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ (equivalently $𝑿^{\prime}𝑿 \gt 0$ by `Theorem 3.1`, ensuring $(𝑿^{\prime}𝑿)^{-1}$ exists). Partitioning $𝑿^{\prime} = [X _ {1} \cdots X _ {n}] \in ℝ^{k \times n}$ by columns and $𝑿 = [X _ {1}^{\prime}; \dots; X _ {n}^{\prime}] \in ℝ^{n \times k}$ by rows (`Definition (A.4 partitioned matrix multiplication)`) gives $𝑿^{\prime}𝑿 = \sum _ {i=1}^{n} X _ {i}X _ {i}^{\prime}$ and $𝑿^{\prime}𝒀 = \sum _ {i=1}^{n} X _ {i}Y _ {i}$, while associativity of matrix multiplication (`Definition (A.4 matrix multiplication)`) yields $𝑿^{\prime}\widehat{𝒆} = 𝑿^{\prime}(𝒀 - 𝑿\widehat{\beta}) = 𝑿^{\prime}𝒀 - (𝑿^{\prime}𝑿)(𝑿^{\prime}𝑿)^{-1}(𝑿^{\prime}𝒀) = 𝟎 _ {k}$.

**Note.** Section 3.10 rewrites the sample sums, the fitted equation and the normal equations in matrix form before the theorem box. Section 3.10 Model in Matrix Notation. Source passage: Ch_03/Ch_03.md, lines 512-520; proof lines 471-502; manuscript p. 73.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch03/LeastSquaresAlgebra.lean#L472-L478)

---

### Definition (3.11 projection and hat matrix)

**Depends on:** Definition (3.10 stacked regression model), Definition (3.8 fitted value and residual)

**Statement.**
Define the matrix

$$
    𝑷=𝑿\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} .
$$

The projection matrix $𝑷$ has the algebraic property that it is **idempotent**: $𝑷 𝑷=𝑷$. See Theorem 3.3.2 below. For the general properties of projection matrices see Section A.11.

The matrix $𝑷$ creates the fitted values in a least squares regression:

$$
    𝑷 𝒀=𝑿\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝒀=𝑿 \widehat{\beta}=\widehat{𝒀} .
$$

Because of this property $𝑷$ is also known as the **hat matrix**.

**Note (addendum).** Mathematical completion: Well-posedness of $𝑷 = 𝑿(𝑿^{\prime}𝑿)^{-1}𝑿^{\prime} \in ℝ^{n \times n}$ as displayed requires $n \ge k \ge 1$ and $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$. For any nonsingular reparameterization $𝒁 = 𝑿𝑪$ ($𝑪 \in ℝ^{k \times k}$, $\det 𝑪 \ne 0$), `Result (A.6 basic properties of matrix inverses)` gives $𝒁(𝒁^{\prime}𝒁)^{-1}𝒁^{\prime} = 𝑿𝑪(𝑪^{\prime}𝑿^{\prime}𝑿𝑪)^{-1}𝑪^{\prime}𝑿^{\prime} = 𝑿𝑪𝑪^{-1}(𝑿^{\prime}𝑿)^{-1}(𝑪^{\prime})^{-1}𝑪^{\prime}𝑿^{\prime} = 𝑷$, so $𝑷$ depends only on the subspace $\mathop{\mathrm{col}}\nolimits(𝑿) \subseteq ℝ^{n}$ rather than the basis of columns (and when $\mathop{\mathrm{rank}}\nolimits(𝑿) \lt k$, the orthogonal projector onto $\mathop{\mathrm{col}}\nolimits(𝑿)$ generalizes uniquely to $𝑷 = 𝑿𝑿^{-}$ via `Definition (A.6 Moore-Penrose generalized inverse)`; Magnus and Neudecker (2019, Theorem 2.7)).

**Note.** Section 3.11 Projection Matrix. Source passage: Ch_03/Ch_03.md, lines 528-532, 549-557; manuscript p. 73.

**Note (references).** (1) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

---

### Result (3.11 projection fixes the regressor space)

**Depends on:** Definition (3.11 projection and hat matrix)

**Regime.** Deterministic full-column-rank design and a matrix in its column space.

**Delivers.** Projection leaves every linear combination of regressor columns unchanged.

**Statement.**
More generally, for any matrix $𝒁$ which can be written as $𝒁=𝑿 \boldsymbol{\Gamma}$ for some matrix $\boldsymbol{\Gamma}$ (we say that $𝒁$ lies in the **range space** of $𝑿$ ), then

$$
    𝑷 𝒁=𝑷 𝑿 \boldsymbol{\Gamma}=𝑿\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝑿 \boldsymbol{\Gamma}=𝑿 \boldsymbol{\Gamma}=𝒁 .
$$

As an important example, if we partition the matrix $𝑿$ into two matrices $𝑿 _ {1}$ and $𝑿 _ {2}$ so that $𝑿=$ $\left[𝑿 _ {1} \quad 𝑿 _ {2}\right]$ then $𝑷 𝑿 _ {1}=𝑿 _ {1}$. (See Exercise 3.7.)

**Proof.**
Observe that

$$
    𝑷 𝑿=𝑿\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝑿=𝑿 .
$$

This is a property of a **projection matrix**.

**Note (addendum).** Mathematical completion: Assume $n \ge k \ge 1$, $𝑿 \in ℝ^{n \times k}$ with $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, and $𝒁 \in ℝ^{n \times m}$ ($m \ge 1$). In fact, $𝑷𝒁 = 𝒁$ holds **if and only if** $\mathop{\mathrm{col}}\nolimits(𝒁) \subseteq \mathop{\mathrm{col}}\nolimits(𝑿)$ (i.e., $𝒁 = 𝑿\boldsymbol{\Gamma}$ for some $\boldsymbol{\Gamma} \in ℝ^{k \times m}$): sufficiency is the printed chain $𝑷(𝑿\boldsymbol{\Gamma}) = (𝑷𝑿)\boldsymbol{\Gamma} = 𝑿\boldsymbol{\Gamma}$, while conversely $𝑷𝒁 = 𝒁$ explicitly exhibits $𝒁 = 𝑿\boldsymbol{\Gamma}$ with $\boldsymbol{\Gamma} := (𝑿^{\prime}𝑿)^{-1}𝑿^{\prime}𝒁$. For a conformal column partition $𝑿 = [𝑿 _ {1}\mkern5mu 𝑿 _ {2}]$ ($𝑿 _ {1} \in ℝ^{n \times k _ {1}}$, $𝑿 _ {2} \in ℝ^{n \times k _ {2}}$, $k _ {1} + k _ {2} = k$), taking $\boldsymbol{\Gamma} = \bigl[\substack{𝑰 _ {k _ {1}}\cr 𝟎 _ {k _ {2} \times k _ {1}}}\bigr]$ gives $𝑿\boldsymbol{\Gamma} = 𝑿 _ {1}$ and thus $𝑷𝑿 _ {1} = 𝑿 _ {1}$ (and similarly $𝑷𝑿 _ {2} = 𝑿 _ {2}$).

**Note.** The first displayed product in Section 3.11 proves the identity on the design matrix. The statement extends it to a matrix in the range space. Section 3.11 Projection Matrix. Source passage: Ch_03/Ch_03.md, lines 541-547; proof lines 534-540; manuscript p. 73.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch03/LeastSquaresAlgebra.lean#L511-L542). Also: [`result_3_11_projection_fixes_regressor_space_iff`](../../../lean/Hansen_METRICS/Ch03/LeastSquaresAlgebra.lean#L544-L554)

---

### Theorem 3.3

**Depends on:** Definition (3.11 projection and hat matrix), Result (3.11 projection fixes the regressor space), Theorem A.4, Result (A.11 spectral decomposition and trace of symmetric idempotent matrices)

**Regime.** Deterministic n by k design with n at least k and the inverse appearing in the displayed projection.

**Delivers.** Symmetry, idempotence, trace, eigenvalue multiplicities and rank of the projection matrix.

**Statement.**
**Theorem 3.3** The projection matrix $𝑷=𝑿\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime}$ for any $n \times k 𝑿$ with $n \geq$ $k$ has the following algebraic properties.

1. $𝑷$ is symmetric $\left(𝑷^{\prime}=𝑷\right)$.
2. $𝑷$ is idempotent $(𝑷 𝑷=𝑷)$.
3. $\mathop{\mathrm{tr}}\nolimits 𝑷=k$.
4. The eigenvalues of $𝑷$ are 1 and 0.
5. $𝑷$ has $k$ eigenvalues equalling 1 and $n-k$ equalling 0.
6. $\mathop{\mathrm{rank}}\nolimits(𝑷)=k$.

**Proof.**
We close this section by proving the claims in Theorem 3.3. Part 1 holds because

$$
    \begin{aligned}
    𝑷^{\prime} & =\left(𝑿\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime}\right)^{\prime} \cr
    & =\left(𝑿^{\prime}\right)^{\prime}\left(\left(𝑿^{\prime} 𝑿\right)^{-1}\right)^{\prime}(𝑿)^{\prime} \cr
    & =𝑿\left(\left(𝑿^{\prime} 𝑿\right)^{\prime}\right)^{-1} 𝑿^{\prime} \cr
    & =𝑿\left((𝑿)^{\prime}\left(𝑿^{\prime}\right)^{\prime}\right)^{-1} 𝑿^{\prime}=𝑷 .
    \end{aligned}
$$

To establish part 2, the fact that $𝑷 𝑿=𝑿$ implies that

$$
    𝑷 𝑷=𝑷 𝑿\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime}=𝑿\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime}=𝑷
$$

as claimed. For part 3,

$$
    \mathop{\mathrm{tr}}\nolimits 𝑷=\mathop{\mathrm{tr}}\nolimits\left(𝑿\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime}\right)=\mathop{\mathrm{tr}}\nolimits\left(\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝑿\right)=\mathop{\mathrm{tr}}\nolimits\left(𝑰 _ {k}\right)=k .
$$

See Appendix A.5 for definition and properties of the trace operator.

Appendix A.11 shows that part 4 holds for any idempotent matrix. For part 5, since $\mathop{\mathrm{tr}}\nolimits 𝑷$ equals the sum of the $n$ eigenvalues and $\mathop{\mathrm{tr}}\nolimits 𝑷=k$ by part 3, it follows that there are $k$ eigenvalues equalling 1 and the remainder $n-k$ equalling 0.

For part 6, observe that $𝑷$ is positive semi-definite because its eigenvalues are all non-negative. By Theorem A.4.5 its rank equals the number of positive eigenvalues, which is $k$ as claimed.

**Note (addendum).** Mathematical completion (full-rank hypothesis, $n = k$ eigenvalue boundary case, and self-contained proofs of Parts 4–6): Two hypotheses/refinements are needed for Lean-4 exactness: (i) $n \ge k \ge 1$ alone does not make $(𝑿^{\prime}𝑿)^{-1}$ exist—one must assume full column rank $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ (counterexample: $n = 2, k = 1, 𝑿 = (0, 0)^{\prime}$ satisfies $n \ge k$ yet $𝑿^{\prime}𝑿 = 0$ is singular); (ii) in Part 4, every eigenvalue $\lambda$ of $𝑷$ lies in ${\lbrace0, 1\rbrace}$, **but** at the square full-rank boundary $n = k$, $𝑷 = 𝑿𝑿^{-1}(𝑿^{\prime})^{-1}𝑿^{\prime} = 𝑰 _ {n}$ has eigenvalue ${1}$ of multiplicity $n$ and **no** eigenvalue equal to ${0}$ (so ${0}$ is an eigenvalue of $𝑷$ if and only if $n \gt k$, consistent with Part 5's count $n - k$). Self-contained proofs of Parts 4–6 (Horn and Johnson (2012, Problem 1.1.P5); Magnus and Neudecker (2019, Theorem 1.21)): for Part 4, if $𝑷v = \lambda v$ with $v \ne 𝟎 _ {n}$, Part 2 gives $\lambda v = 𝑷v = 𝑷^{2}v = \lambda 𝑷v = \lambda^{2}v$, so $\lambda(\lambda - 1)v = 𝟎 _ {n}$ and $v \ne 𝟎 _ {n}$ force ${\lambda \in \lbrace0, 1\rbrace}$; for Part 5, since $𝑷$ is real symmetric (Part 1), `Theorem A.3` gives $𝑷 = 𝑯\boldsymbol{\Lambda}𝑯^{\prime}$ with orthogonal $𝑯 \in ℝ^{n \times n}$ and diagonal $\boldsymbol{\Lambda} = \mathop{\mathrm{diag}}\nolimits(\lambda _ {1}, \dots, \lambda _ {n})$ where $\lambda _ {i} \in \lbrace0, 1\rbrace$ by Part 4, so the multiplicity $m$ of eigenvalue ${1}$ equals $\sum _ {i=1}^{n}\lambda _ {i} = \mathop{\mathrm{tr}}\nolimits(𝑷) = k$ (Part 3 and item 2 of `Theorem A.2`), leaving $n - k$ eigenvalues equal to ${0}$; for Part 6, `Result (A.11 spectral decomposition and trace of symmetric idempotent matrices)` and item 5 of `Theorem A.4` give $𝑷 \ge 0$ and $\mathop{\mathrm{rank}}\nolimits(𝑷) = \mathop{\mathrm{rank}}\nolimits(\boldsymbol{\Lambda}) = k$ (or directly without eigenvalues: $𝑷v = 𝑿((𝑿^{\prime}𝑿)^{-1}𝑿^{\prime}v) \implies \mathop{\mathrm{col}}\nolimits(𝑷) \subseteq \mathop{\mathrm{col}}\nolimits(𝑿)$, while $𝑷𝑿 = 𝑿 \implies \mathop{\mathrm{col}}\nolimits(𝑿) \subseteq \mathop{\mathrm{col}}\nolimits(𝑷)$, so $\mathop{\mathrm{col}}\nolimits(𝑷) = \mathop{\mathrm{col}}\nolimits(𝑿)$ and $\mathop{\mathrm{rank}}\nolimits(𝑷) = \mathop{\mathrm{rank}}\nolimits(𝑿) = k$).

**Note.** Section 3.11 proves all six items in order immediately following the box. Section 3.11 Projection Matrix. Source passage: Ch_03/Ch_03.md, lines 575-582; proof lines 584-611; manuscript p. 74.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch03/LeastSquaresAlgebra.lean#L620-L642)

---

### Definition (3.12 annihilator matrix)

**Depends on:** Definition (3.11 projection and hat matrix)

**Statement.**
Define

$$
    𝑴=𝑰 _ {n}-𝑷=𝑰 _ {n}-𝑿\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime}
$$

where $𝑰 _ {n}$ is the $n \times n$ identity matrix.
Note that

$$
    𝑴 𝑿=\left(𝑰 _ {n}-𝑷\right) 𝑿=𝑿-𝑷 𝑿=𝑿-𝑿=0 . \qquad (3.21)
$$

Thus $𝑴$ and $𝑿$ are orthogonal.
We call $𝑴$ the **annihilator matrix** due to the property that for any matrix $𝒁$ in the range space of $𝑿$ then

$$
    𝑴 𝒁=𝒁-𝑷 𝒁=0 .
$$

For example, $𝑴 𝑿 _ {1}=0$ for any subcomponent $𝑿 _ {1}$ of $𝑿$, and $𝑴 𝑷=0$ (see Exercise 3.7).

**Note (addendum).** Mathematical completion: Well-posedness of $𝑴 = 𝑰 _ {n} - 𝑿(𝑿^{\prime}𝑿)^{-1}𝑿^{\prime} \in ℝ^{n \times n}$ requires $n \ge k \ge 1$ and $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ (extending to arbitrary rank via $𝑴 = 𝑰 _ {n} - 𝑿𝑿^{-}$). Moreover, $𝑴$ annihilates $𝒁 \in ℝ^{n \times m}$ ($𝑴𝒁 = 𝟎 _ {n \times m}$) **if and only if** $\mathop{\mathrm{col}}\nolimits(𝒁) \subseteq \mathop{\mathrm{col}}\nolimits(𝑿)$ (since $𝑴𝒁 = 𝟎 \iff 𝒁 = 𝑷𝒁$ by `Result (3.11 projection fixes the regressor space)`), and in particular $𝑴𝑷 = (𝑰 _ {n} - 𝑷)𝑷 = 𝑷 - 𝑷^{2} = 𝟎 _ {n \times n} = 𝑷𝑴$.

**Note.** Section 3.12 Annihilator Matrix. Source passage: Ch_03/Ch_03.md, lines 615-635; manuscript p. 74-75.

---

### Result (3.12 annihilator properties and trace)

**Depends on:** Definition (3.12 annihilator matrix), Theorem 3.3, Exercise 3.9

**Regime.** Deterministic least squares with the projection onto k linearly independent regressor columns.

**Delivers.** Symmetry, idempotence and rank and trace equal to n minus k for the annihilator.

**Statement.**
The annihilator matrix $𝑴$ has similar properties with $𝑷$, including that $𝑴$ is symmetric $\left(𝑴^{\prime}=𝑴\right)$ and idempotent $(𝑴 𝑴=𝑴)$. It is thus a projection matrix. Similarly to Theorem 3.3.3 we can calculate

$$
    \mathop{\mathrm{tr}}\nolimits 𝑴=n-k . \qquad (3.22)
$$

(See Exercise 3.9.) One implication is that the rank of $𝑴$ is $n-k$.

**Proof.** Not proved in source. The book says: "(See Exercise 3.9.)"

**Note (addendum).** Mathematical completion (omitted proof of annihilator symmetry, idempotence, trace, spectrum, and rank): Assume $n \ge k \ge 1$ and $𝑿 \in ℝ^{n \times k}$ with $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$. Using `Theorem 3.3` ($𝑷^{\prime} = 𝑷$, $𝑷^{2} = 𝑷$, $\mathop{\mathrm{tr}}\nolimits 𝑷 = k$): (1) *Symmetry*: $𝑴^{\prime} = (𝑰 _ {n} - 𝑷)^{\prime} = 𝑰 _ {n}^{\prime} - 𝑷^{\prime} = 𝑰 _ {n} - 𝑷 = 𝑴$; (2) *Mutual orthogonality and idempotence*: $𝑷𝑴 = 𝑷(𝑰 _ {n} - 𝑷) = 𝑷 - 𝑷^{2} = 𝟎 _ {n \times n} = 𝑴𝑷$, so $𝑴𝑴 = (𝑰 _ {n} - 𝑷)(𝑰 _ {n} - 𝑷) = 𝑰 _ {n} - 2𝑷 + 𝑷^{2} = 𝑰 _ {n} - 𝑷 = 𝑴$; (3) *Trace*: by linearity of trace (`Definition (A.5 trace)`), $\mathop{\mathrm{tr}}\nolimits(𝑴) = \mathop{\mathrm{tr}}\nolimits(𝑰 _ {n}) - \mathop{\mathrm{tr}}\nolimits(𝑷) = n - k$, proving (3.22); (4) *Eigenvalues, positive semi-definiteness, and rank*: since $𝑴$ is real symmetric and idempotent, `Result (A.11 spectral decomposition and trace of symmetric idempotent matrices)` (Magnus and Neudecker (2019, Theorem 1.21)) implies $𝑴 \ge 0$, every eigenvalue of $𝑴$ lies in ${\lbrace0, 1\rbrace}$, and $\mathop{\mathrm{rank}}\nolimits(𝑴) = \mathop{\mathrm{tr}}\nolimits(𝑴) = n - k$ (with $n - k$ eigenvalues equal to ${1}$ and $k$ equal to ${0}$; at $n = k$, $𝑴 = 𝟎 _ {n \times n}$ has rank ${0}$). Geometrically, $𝑴v = v \iff 𝑷v = 𝟎 _ {n} \iff 𝑿^{\prime}v = 𝟎 _ {k}$ (since $𝑷v = 𝟎 _ {n} \implies 𝑿^{\prime}v = 𝑿^{\prime}𝑷v = 𝟎 _ {k}$), so $𝑴$ is the orthogonal projector onto $\mathop{\mathrm{col}}\nolimits(𝑿)^{\perp} = \ker(𝑿^{\prime})$ (Horn and Johnson (2012, Section 0.6.6)).

**Note.** The book defers the trace calculation to Exercise 3.9, which is marked UNVERIFIED (an exercise posed without a solution). The section states symmetry and idempotence and draws the rank implication. Section 3.12 Annihilator Matrix. Source passage: Ch_03/Ch_03.md, lines 637-643; manuscript p. 75.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch03/LeastSquaresAlgebra.lean#L684-L707)

---

### Result (3.12 residuals as transformed errors)

**Depends on:** Definition (3.12 annihilator matrix), Theorem 3.2, Definition (3.8 fitted value and residual)

**Regime.** Deterministic linear regression with the annihilator for the regressor matrix.

**Delivers.** The annihilator applied to either the response or the model error gives the OLS residual vector.

**Statement.**
While $𝑷$ creates fitted values, $𝑴$ creates least squares residuals:

$$
    𝑴 𝒀=𝒀-𝑷 𝒀=𝒀-𝑿 \widehat{\beta}=\widehat{𝒆} . \qquad (3.23)
$$

**Proof.**
We can also use (3.23) to write an alternative expression for the residual vector. Substituting $𝒀=$ $𝑿 \beta+𝒆$ into $\widehat{𝒆}=𝑴 𝒀$ and using $𝑴 𝑿=𝟎$ we find

$$
    \widehat{𝒆}=𝑴 𝒀=𝑴(𝑿 \beta+𝒆)=𝑴 𝒆 \qquad (3.24)
$$

which is free of dependence on the regression coefficient $\beta$.

**Note (addendum).** Mathematical completion: Assume $n \ge k \ge 1$ and $𝑿 \in ℝ^{n \times k}$ with $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$. Identity (3.24) holds algebraically for **every** decomposition $𝒀 = 𝑿\beta + 𝒆$ ($\beta \in ℝ^{k}$, $𝒆 := 𝒀 - 𝑿\beta \in ℝ^{n}$), expressing exact regression-shift invariance $\widehat{𝒆}(𝒀 + 𝑿\delta) = 𝑴(𝒀 + 𝑿\delta) = 𝑴𝒀 = \widehat{𝒆}(𝒀)$ for all $\delta \in ℝ^{k}$; moreover, since $𝒆 = 𝑴𝒆 + 𝑷𝒆 = \widehat{𝒆} + 𝑿(\widehat{\beta} - \beta)$, one has $\widehat{𝒆} = 𝒆$ if and only if $𝑷𝒆 = 𝟎 _ {n}$ (equivalently $𝑿^{\prime}𝒆 = 𝟎 _ {k}$, i.e., $\widehat{\beta} = \beta$).

**Note.** Section 3.12 substitutes the stacked model and uses the fact that the annihilator kills the design. Section 3.12 Annihilator Matrix. Source passage: Ch_03/Ch_03.md, lines 645-649; proof lines 665-671; manuscript p. 75.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch03/LeastSquaresAlgebra.lean#L709-L722). Also: [`result_3_12_residuals_transformed_errors_eq_iff`](../../../lean/Hansen_METRICS/Ch03/LeastSquaresAlgebra.lean#L724-L751)

---

### Definition (3.13 moment estimator of error variance)

**Depends on:** Definition (3.3 moment estimator), Definition (3.8 fitted value and residual)

**Statement.**
The error variance $\sigma^{2}=𝔼\left[e^{2}\right]$ is a moment, so a natural estimator is a moment estimator. If $e _ {i}$ were observed we would estimate $\sigma^{2}$ by

$$
    \widetilde{\sigma}^{2}=\frac{1}{n} \sum _ {i=1}^{n} e _ {i}^{2} . \qquad (3.25)
$$

However, this is infeasible as $e _ {i}$ is not observed. In this case it is common to take a two-step approach to estimation. The residuals $\widehat{e} _ {i}$ are calculated in the first step, and then we substitute $\widehat{e} _ {i}$ for $e _ {i}$ in expression (3.25) to obtain the feasible estimator

$$
    \widehat{\sigma}^{2}=\frac{1}{n} \sum _ {i=1}^{n} \widehat{e} _ {i}^{2} . \qquad (3.26)
$$

In matrix notation, we can write (3.25) and (3.26) as $\widetilde{\sigma}^{2}=n^{-1} 𝒆^{\prime} 𝒆$ and

$$
    \widehat{\sigma}^{2}=n^{-1} \widehat{𝒆}^{\prime} \widehat{𝒆} . \qquad (3.27)
$$

**Note (addendum).** Mathematical completion: Requires $n \ge k \ge 1$ and $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ for $\widehat{\beta}$ as written (though $\widehat{𝒆} = (𝑰 _ {n} - 𝑿𝑿^{-})𝒀$ and $\widehat{\sigma}^{2} = n^{-1}\Vert\widehat{𝒆}\Vert _ {2}^{2} \ge 0$ are uniquely defined for any rank). Note that at the saturated boundary $n = k$ with $\mathop{\mathrm{rank}}\nolimits(𝑿) = n$, $𝑴 = 𝟎 _ {n \times n}$ forces $\widehat{𝒆} = 𝟎 _ {n}$ and $\widehat{\sigma}^{2} = 0$ identically regardless of $𝒀$, so degrees-of-freedom bias correction $s^{2} = (n - k)^{-1}\widehat{𝒆}^{\prime}\widehat{𝒆}$ (`Definition (4.11 bias-corrected error variance estimator)`) strictly requires $n \gt k$.

**Note.** Section 3.13 Estimation of Error Variance. Source passage: Ch_03/Ch_03.md, lines 675-691; manuscript p. 75.

---

### Result (3.13 feasible and infeasible error variance comparison)

**Depends on:** Definition (3.13 moment estimator of error variance), Result (3.12 residuals as transformed errors), Definition (3.12 annihilator matrix), Theorem 3.3, Result (3.12 annihilator properties and trace)

**Regime.** Algebra for a realized linear projection sample. The error variance is the second moment of the error.

**Delivers.** The feasible residual variance is bounded above by the infeasible mean squared error computed from the model errors.

**Statement.**
An interesting implication is that

$$
    \widetilde{\sigma}^{2}-\widehat{\sigma}^{2}=n^{-1} 𝒆^{\prime} 𝒆-n^{-1} 𝒆^{\prime} 𝑴 𝒆=n^{-1} 𝒆^{\prime} 𝑷 𝒆 \geq 0 .
$$

This shows that the feasible estimator $\widehat{\sigma}^{2}$ is numerically smaller than the idealized estimator (3.25).

**Referenced equations:**

$$
    \widetilde{\sigma}^{2}=\frac{1}{n} \sum _ {i=1}^{n} e _ {i}^{2} . \qquad (3.25)
$$

$$
    𝑴 𝒀=𝒀-𝑷 𝒀=𝒀-𝑿 \widehat{\beta}=\widehat{𝒆} . \qquad (3.23)
$$

$$
    \widehat{𝒆}=𝑴 𝒀=𝑴(𝑿 \beta+𝒆)=𝑴 𝒆 \qquad (3.24)
$$

$$
    \widehat{\sigma}^{2}=n^{-1} \widehat{𝒆}^{\prime} \widehat{𝒆} . \qquad (3.27)
$$

**Proof.**
Recall the expressions $\widehat{𝒆}=𝑴 𝒀=𝑴 𝒆$ from (3.23) and (3.24). Applied to (3.27) we find

$$
    \widehat{\sigma}^{2}=n^{-1} \widehat{𝒆}^{\prime} \widehat{𝒆}=n^{-1} 𝒆^{\prime} 𝑴 𝑴 𝒆=n^{-1} 𝒆^{\prime} 𝑴 𝒆 \qquad (3.28)
$$

the third equality because $𝑴 𝑴=𝑴$.

The final inequality holds because $𝑷$ is positive semi-definite and $𝒆^{\prime} 𝑷 𝒆$ is a quadratic form.

**Note (addendum).** Mathematical completion: Assume $n \ge k \ge 1$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, and $𝒀 = 𝑿\beta + 𝒆$ ($𝒆 \in ℝ^{n}$). In (3.28), $\widehat{𝒆}^{\prime}\widehat{𝒆} = (𝑴𝒆)^{\prime}(𝑴𝒆) = 𝒆^{\prime}𝑴^{\prime}𝑴𝒆 = 𝒆^{\prime}𝑴𝒆$ uses both $𝑴^{\prime} = 𝑴$ and $𝑴^{2} = 𝑴$ (`Result (3.12 annihilator properties and trace)`). Using $𝑷 = 𝑰 _ {n} - 𝑴 = 𝑷^{\prime}𝑷$ (`Theorem 3.3`), the exact discrepancy is $\widetilde{\sigma}^{2} - \widehat{\sigma}^{2} = n^{-1}𝒆^{\prime}𝑷𝒆 = n^{-1}\Vert 𝑷𝒆\Vert _ {2}^{2} = n^{-1}(\widehat{\beta} - \beta)^{\prime}(𝑿^{\prime}𝑿)(\widehat{\beta} - \beta) \ge 0$, with equality $\widetilde{\sigma}^{2} = \widehat{\sigma}^{2}$ **if and only if** $𝑷𝒆 = 𝟎 _ {n} \iff 𝑿^{\prime}𝒆 = 𝟎 _ {k} \iff \widehat{\beta} = \beta$. (Variationally, $n\widehat{\sigma}^{2} = \min _ {b \in ℝ^{k}}\Vert 𝒀 - 𝑿b\Vert _ {2}^{2} \le \Vert 𝒀 - 𝑿\beta\Vert _ {2}^{2} = n\widetilde{\sigma}^{2}$ holds even when $\mathop{\mathrm{rank}}\nolimits(𝑿) \lt k$.)

**Note.** The preceding calculation uses symmetry and idempotence of the annihilator. The sentence after the comparison invokes positive semidefiniteness of the projection. Section 3.13 Estimation of Error Variance. Source passage: Ch_03/Ch_03.md, lines 701-705, 708-708; proof lines 693-699, 707-707; manuscript p. 76.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch03/LeastSquaresAlgebra.lean#L1082-L1103). Also: [`result_3_13_feasible_infeasible_error_variance_eq_iff`](../../../lean/Hansen_METRICS/Ch03/LeastSquaresAlgebra.lean#L1105-L1133)

---

### Result (3.14 analysis of variance)

**Depends on:** Definition (3.8 fitted value and residual), Result (3.8 residual orthogonality and zero mean), Definition (3.12 annihilator matrix), Definition (3.11 projection and hat matrix), Result (3.12 residuals as transformed errors)

**Regime.** Deterministic least squares with a constant for the centered decomposition.

**Delivers.** The centered total sum of squares equals the explained sum of squares plus the residual sum of squares.

**Statement.**

$$
    \sum _ {i=1}^{n}\left(Y _ {i}-\bar{Y}\right)^{2}=\sum _ {i=1}^{n}\left(\widehat{Y} _ {i}-\bar{Y}\right)^{2}+\sum _ {i=1}^{n} \widehat{e} _ {i}^{2} .
$$

This is commonly called the **analysis-of-variance** formula for least squares regression.

**Referenced equations:**

$$
    𝑴 𝒀=𝒀-𝑷 𝒀=𝒀-𝑿 \widehat{\beta}=\widehat{𝒆} . \qquad (3.23)
$$

$$
    \frac{1}{n} \sum _ {i=1}^{n} \widehat{e} _ {i}=0 . \qquad (3.17)
$$

**Proof.**
Another way of writing (3.23) is

$$
    𝒀=𝑷 𝒀+𝑴 𝒀=\widehat{𝒀}+\widehat{𝒆} . \qquad (3.29)
$$

This decomposition is **orthogonal**, that is

$$
    \widehat{𝒀}^{\prime} \widehat{𝒆}=(𝑷 𝒀)^{\prime}(𝑴 𝒀)=𝒀^{\prime} 𝑷 𝑴 𝒀=0 . \qquad (3.30)
$$

It follows that

$$
    𝒀^{\prime} 𝒀=\widehat{𝒀}^{\prime} \widehat{𝒀}+2 \widehat{𝒀}^{\prime} \widehat{𝒆}+\widehat{𝒆}^{\prime} \widehat{𝒆}=\widehat{𝒀}^{\prime} \widehat{𝒀}+\widehat{𝒆}^{\prime} \widehat{𝒆}
$$

or

$$
    \sum _ {i=1}^{n} Y _ {i}^{2}=\sum _ {i=1}^{n} \widehat{Y} _ {i}^{2}+\sum _ {i=1}^{n} \widehat{e} _ {i}^{2} .
$$

Subtracting $\bar{Y}$ from both sides of (3.29) we obtain

$$
    𝒀-𝟏 _ {n} \bar{Y}=\widehat{𝒀}-𝟏 _ {n} \bar{Y}+\widehat{𝒆} .
$$

This decomposition is also orthogonal when $𝑿$ contains a constant, as

$$
    \left(\widehat{𝒀}-𝟏 _ {n} \bar{Y}\right)^{\prime} \widehat{𝒆}=\widehat{𝒀}^{\prime} \widehat{𝒆}-\bar{Y} 𝟏 _ {n}^{\prime} \widehat{𝒆}=0
$$

under (3.17). It follows that

$$
    \left(𝒀-𝟏 _ {n} \bar{Y}\right)^{\prime}\left(𝒀-𝟏 _ {n} \bar{Y}\right)=\left(\widehat{𝒀}-𝟏 _ {n} \bar{Y}\right)^{\prime}\left(\widehat{𝒀}-𝟏 _ {n} \bar{Y}\right)+\widehat{𝒆}^{\prime} \widehat{𝒆}
$$

**Note (addendum).** Mathematical completion: Assume $n \ge k \ge 1$ and $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$. In (3.30), $(𝑷𝒀)^{\prime}(𝑴𝒀) = 𝒀^{\prime}𝑷^{\prime}𝑴𝒀 = 𝒀^{\prime}𝑷(𝑰 _ {n} - 𝑷)𝒀 = 𝒀^{\prime}(𝑷 - 𝑷^{2})𝒀 = 0$ uses both symmetry $𝑷^{\prime} = 𝑷$ and idempotence $𝑷^{2} = 𝑷$ (`Theorem 3.3`), so the uncentered Pythagorean identity $\sum _ {i=1}^{n} Y _ {i}^{2} = \sum _ {i=1}^{n} \widehat{Y} _ {i}^{2} + \sum _ {i=1}^{n} \widehat{e} _ {i}^{2}$ holds for every design $𝑿$ (with or without an intercept). By contrast, the centered ANOVA decomposition holds whenever $𝟏 _ {n} \in \mathop{\mathrm{col}}\nolimits(𝑿)$ (which implies $𝟏 _ {n}^{\prime}\widehat{𝒆} = 0$ and $n^{-1}\sum _ {i=1}^{n} \widehat{Y} _ {i} = \bar{Y}$ by `Result (3.8 residual orthogonality and zero mean)`, so $(\widehat{𝒀} - 𝟏 _ {n}\bar{Y})^{\prime}\widehat{𝒆} = 0$), and **fails** in general when $𝟏 _ {n} \notin \mathop{\mathrm{col}}\nolimits(𝑿)$: for $n = 2, k = 1, 𝑿 = (1, 2)^{\prime}, 𝒀 = (1, 1)^{\prime}$ ($\bar{Y} = 1$), $\widehat{\beta} = 3/5$, $\widehat{𝒀} = (3/5, 6/5)^{\prime}$, and $\widehat{𝒆} = (2/5, -1/5)^{\prime}$ give $\sum _ {i=1}^{2}(Y _ {i} - \bar{Y})^{2} = 0 \ne \frac{2}{5} = \sum _ {i=1}^{2}(\widehat{Y} _ {i} - \bar{Y})^{2} + \sum _ {i=1}^{2} \widehat{e} _ {i}^{2}$ because $2(\widehat{𝒀} - 𝟏 _ {2}\bar{Y})^{\prime}\widehat{𝒆} = -2/5 \ne 0$.

**Note.** Section 3.14 first establishes orthogonality, then subtracts the mean and expands the centered quadratic form. Section 3.14 Analysis of Variance. Source passage: Ch_03/Ch_03.md, lines 756-760; proof lines 712-752; manuscript p. 76.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch03/LeastSquaresAlgebra.lean#L1153-L1177)

---

### Definition (3.14 coefficient of determination)

**Depends on:** Definition (3.8 fitted value and residual), Definition (3.3 sample mean)

**Statement.**
A commonly reported statistic is the **coefficient of determination** or **R-squared**:

$$
    R^{2}=\frac{\sum _ {i=1}^{n}\left(\widehat{Y} _ {i}-\bar{Y}\right)^{2}}{\sum _ {i=1}^{n}\left(Y _ {i}-\bar{Y}\right)^{2}}=1-\frac{\sum _ {i=1}^{n} \widehat{e} _ {i}^{2}}{\sum _ {i=1}^{n}\left(Y _ {i}-\bar{Y}\right)^{2}} .
$$

It is often described as "the fraction of the sample variance of $Y$ which is explained by the least squares fit". $R^{2}$ is a crude measure of regression fit. We have better measures of fit, but these require a statistical (not just algebraic) analysis and we will return to these issues later.

The coefficient of determination was introduced by Wright (1921).

**Note (addendum).** Mathematical completion: Two exact hypotheses govern the well-posedness, equivalence, and $[0, 1]$ range of the two displayed expressions for $R^{2}$: (1) *Non-constant outcome*: $\mathop{\mathrm{SST}}\nolimits := \sum _ {i=1}^{n}(Y _ {i} - \bar{Y})^{2} = n s _ {Y}^{2} \gt 0$ (requiring $n \ge 2$ and $𝒀 \notin \mathop{\mathrm{span}}\nolimits\lbrace 𝟏 _ {n}\rbrace$ so the denominator is nonzero); (2) *Intercept in column space*: $𝟏 _ {n} \in \mathop{\mathrm{col}}\nolimits(𝑿)$, which ensures $𝟏 _ {n}^{\prime}\widehat{𝒆} = 0$, $n^{-1}\sum _ {i=1}^{n}\widehat{Y} _ {i} = \bar{Y}$, and $\sum _ {i=1}^{n}(\widehat{Y} _ {i} - \bar{Y})\widehat{e} _ {i} = 0$, so `Result (3.14 analysis of variance)` gives $\mathop{\mathrm{SST}}\nolimits = \mathop{\mathrm{ESS}}\nolimits + \mathop{\mathrm{SSE}}\nolimits$ with $\mathop{\mathrm{ESS}}\nolimits := \sum _ {i=1}^{n}(\widehat{Y} _ {i} - \bar{Y})^{2} \ge 0$ and $\mathop{\mathrm{SSE}}\nolimits := \sum _ {i=1}^{n}\widehat{e} _ {i}^{2} \ge 0$; dividing by $\mathop{\mathrm{SST}}\nolimits \gt 0$ makes $\mathop{\mathrm{ESS}}\nolimits/\mathop{\mathrm{SST}}\nolimits = 1 - \mathop{\mathrm{SSE}}\nolimits/\mathop{\mathrm{SST}}\nolimits$ identical and guarantees $0 \le R^{2} \le 1$ (with $R^{2} = 0 \iff \widehat{𝒀} = 𝟏 _ {n}\bar{Y}$ and $R^{2} = 1 \iff \widehat{𝒆} = 𝟎 _ {n}$). Dropping $𝟏 _ {n} \in \mathop{\mathrm{col}}\nolimits(𝑿)$ breaks equality of the two formulas and allows centered $1 - \mathop{\mathrm{SSE}}\nolimits/\mathop{\mathrm{SST}}\nolimits \lt 0$: for $n = 2, k = 1, 𝑿 = (1, -1)^{\prime}, 𝒀 = (1, 2)^{\prime}$ ($\bar{Y} = 3/2$, $\mathop{\mathrm{SST}}\nolimits = 1/2$), OLS gives $\widehat{\beta} = -1/2$, $\widehat{𝒀} = (-1/2, 1/2)^{\prime}$, and $\widehat{𝒆} = (3/2, 3/2)^{\prime}$, so $1 - \mathop{\mathrm{SSE}}\nolimits/\mathop{\mathrm{SST}}\nolimits = 1 - (9/2)/(1/2) = -8 \lt 0$ while $\mathop{\mathrm{ESS}}\nolimits/\mathop{\mathrm{SST}}\nolimits = 5/(1/2) = 10 \gt 1$. When $𝟏 _ {n} \notin \mathop{\mathrm{col}}\nolimits(𝑿)$ and $𝒀 \ne 𝟎 _ {n}$, only the **uncentered** $R _ {\text{unc}}^{2} := (\sum _ {i=1}^{n}\widehat{Y} _ {i}^{2})/(\sum _ {i=1}^{n} Y _ {i}^{2}) = 1 - (\sum _ {i=1}^{n}\widehat{e} _ {i}^{2})/(\sum _ {i=1}^{n} Y _ {i}^{2})$ satisfies $0 \le R _ {\text{unc}}^{2} \le 1$ unconditionally via $\widehat{𝒀}^{\prime}\widehat{𝒆} = 0$.

**Note.** Section 3.14 Analysis of Variance. Source passage: Ch_03/Ch_03.md, lines 762-768, 771-771; manuscript p. 76.

**Note (references).** (1) Wright, Sewell (1921): “Correlation and causation,” *Journal of Agricultural Research*, 20, 557-585.

---

### Result (3.14 R-squared in nested regressions)

**Depends on:** Definition (3.14 coefficient of determination), Exercise 3.16

**Regime.** Deterministic nested least squares fits to the same response, using the centered R-squared defined in the section.

**Delivers.** Adding regressors cannot reduce R-squared.

**Statement.**
One deficiency with $R^{2}$ is that it increases when regressors are added to a regression (see Exercise 3.16) so the "fit" can be always increased by increasing the number of regressors.

**Proof.** Not proved in source. The book says: "(see Exercise 3.16)"

**Note (addendum).** Mathematical completion (omitted proof of nested $R^{2}$ monotonicity and $\vert t _ {k+1}\vert \gt 1$ criterion for $\bar{R}^{2}$): Let $𝑿 = [𝑿 _ {1}\mkern5mu 𝑿 _ {2}] \in ℝ^{n \times (k _ {1}+k _ {2})}$ ($n \ge k _ {1} + k _ {2}$, $k _ {1}, k _ {2} \ge 1$) have $\mathop{\mathrm{rank}}\nolimits(𝑿) = k _ {1} + k _ {2}$ with $𝟏 _ {n} \in \mathop{\mathrm{col}}\nolimits(𝑿 _ {1})$ and $\mathop{\mathrm{SST}}\nolimits := \sum _ {i=1}^{n}(Y _ {i} - \bar{Y})^{2} \gt 0$. (1) *Weak monotonicity of* $R^{2}$: Let $\widetilde{𝒆} _ {1} = 𝑴 _ {1}𝒀$ and $\widehat{𝒆} = 𝑴𝒀$ be the residual vectors from regressing $𝒀$ on $𝑿 _ {1}$ and on $[𝑿 _ {1}\mkern5mu 𝑿 _ {2}]$, respectively, with $\widetilde{𝑿} _ {2} := 𝑴 _ {1}𝑿 _ {2}$ ($\widetilde{𝑿} _ {2}^{\prime}\widetilde{𝑿} _ {2} \gt 0$ by `Theorem 3.4`). By `Theorem 3.5`, $\widetilde{𝒆} _ {1} = \widetilde{𝑿} _ {2}\widehat{\beta} _ {2} + \widehat{𝒆}$ with $\widetilde{𝑿} _ {2}^{\prime}\widehat{𝒆} = 𝟎 _ {k _ {2}}$, so Pythagorean orthogonality gives $\mathop{\mathrm{SSE}}\nolimits _ {1} := \Vert\widetilde{𝒆} _ {1}\Vert _ {2}^{2} = \Vert\widehat{𝒆}\Vert _ {2}^{2} + \widehat{\beta} _ {2}^{\prime}(\widetilde{𝑿} _ {2}^{\prime}\widetilde{𝑿} _ {2})\widehat{\beta} _ {2} = \mathop{\mathrm{SSE}}\nolimits _ {2} + \widehat{\beta} _ {2}^{\prime}(𝑿 _ {2}^{\prime}𝑴 _ {1}𝑿 _ {2})\widehat{\beta} _ {2} \ge \mathop{\mathrm{SSE}}\nolimits _ {2}$; dividing by $\mathop{\mathrm{SST}}\nolimits \gt 0$ yields $R _ {2}^{2} - R _ {1}^{2} = (\mathop{\mathrm{SSE}}\nolimits _ {1} - \mathop{\mathrm{SSE}}\nolimits _ {2})/\mathop{\mathrm{SST}}\nolimits = \widehat{\beta} _ {2}^{\prime}(𝑿 _ {2}^{\prime}𝑴 _ {1}𝑿 _ {2})\widehat{\beta} _ {2}/\mathop{\mathrm{SST}}\nolimits \ge 0$ (so $R^{2}$ *weakly* increases: $R _ {2}^{2} \ge R _ {1}^{2}$, with equality $R _ {2}^{2} = R _ {1}^{2} \iff \widehat{\beta} _ {2} = 𝟎 _ {k _ {2}} \iff 𝑿 _ {2}^{\prime}\widetilde{𝒆} _ {1} = 𝟎 _ {k _ {2}}$). (2) *Comparison with adjusted R-squared* $\bar{R}^{2}$ *(`Definition (4.18 adjusted R-squared)`, Theil (1961))*: When adding a single non-redundant regressor $X _ {k+1}$ ($k _ {1} = k$, $k _ {2} = 1$, $n \gt k + 1$, and $s _ {k+1}^{2} := \mathop{\mathrm{SSE}}\nolimits _ {k+1}/(n - k - 1) \gt 0$), $\bar{R} _ {m}^{2} := 1 - \frac{n-1}{\mathop{\mathrm{SST}}\nolimits}s _ {m}^{2}$ ($s _ {m}^{2} := \mathop{\mathrm{SSE}}\nolimits _ {m}/(n - m){}$) satisfies $\bar{R} _ {k+1}^{2} \gt \bar{R} _ {k}^{2} \iff s _ {k+1}^{2} \lt s _ {k}^{2}$. By `Theorem 3.4` (`Result (A.6 partitioned matrix inverse)`) and `Result (4.15 coefficient standard errors)`, $[(𝑿^{\prime}𝑿)^{-1}] _ {k+1,k+1} = (\widetilde{𝑿} _ {k+1}^{\prime}\widetilde{𝑿} _ {k+1})^{-1}$, so the classical homoskedastic $t$-statistic $t _ {k+1} := \widehat{\beta} _ {k+1}/(s _ {k+1}\sqrt{[(𝑿^{\prime}𝑿)^{-1}] _ {k+1,k+1}})$ satisfies $t _ {k+1}^{2} = \widehat{\beta} _ {k+1}^{2}(\widetilde{𝑿} _ {k+1}^{\prime}\widetilde{𝑿} _ {k+1})/s _ {k+1}^{2} = (\mathop{\mathrm{SSE}}\nolimits _ {k} - \mathop{\mathrm{SSE}}\nolimits _ {k+1})/s _ {k+1}^{2}$. Substituting $\mathop{\mathrm{SSE}}\nolimits _ {k} = \mathop{\mathrm{SSE}}\nolimits _ {k+1} + s _ {k+1}^{2}t _ {k+1}^{2} = (n - k - 1 + t _ {k+1}^{2})s _ {k+1}^{2}$ gives $s _ {k}^{2} = \frac{n - k - 1 + t _ {k+1}^{2}}{n - k}s _ {k+1}^{2} = s _ {k+1}^{2} + \frac{t _ {k+1}^{2} - 1}{n - k}s _ {k+1}^{2}$; hence (since $n - k \gt 1$ and $s _ {k+1}^{2} \gt 0$) $\bar{R} _ {k+1}^{2} \gt \bar{R} _ {k}^{2} \iff \vert t _ {k+1}\vert \gt 1$ (with equality $\bar{R} _ {k+1}^{2} = \bar{R} _ {k}^{2} \iff \vert t _ {k+1}\vert = 1$).

**Note.** The book defers the proof to Exercise 3.16, which is marked UNVERIFIED (an exercise posed without a solution). The exercise explicitly allows equality. Section 3.14 Analysis of Variance. Source passage: Ch_03/Ch_03.md, lines 769-769; manuscript p. 76.

**Note (references).** (1) Theil, Henri (1961): *Economic Forecasts and Policy*, North Holland. · [ISBN 978-0-7204-3128-5](https://books.google.com/books?id=7XgnAQAAMAAJ) (1965 printing of the second edition)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch03/LeastSquaresAlgebra.lean#L1211-L1231). Also: [`result_3_14_r_squared_nested_regressions_eq_iff`](../../../lean/Hansen_METRICS/Ch03/LeastSquaresAlgebra.lean#L1233-L1298)

---

[Previous part](part_01.md) · [Next part](part_03.md)
