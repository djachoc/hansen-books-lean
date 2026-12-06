[Econometrics: records](../README.md) / [`ch03`](README.md)

### Theorem 3.1

**Depends on:** Definition 3.1, Definition (3.4 sum of squared errors)

**Regime.** Deterministic least squares with positive definite regressor cross-product matrix.

**Delivers.** Uniqueness and an explicit algebraic solution for the OLS coefficient.

**Statement.**
**Theorem 3.1** If $\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}\gt0$, the least squares estimator is unique and equals

$$
    \widehat{\beta}=\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i} Y _ {i}\right) .
$$

**Referenced equations:**

$$
    \beta=\underset{b \in ℝ^{k}}{\mathop{\mathrm{argmin}}\nolimits} S(b), \qquad (3.3)
$$

**Proof.**
The sum of squared errors can be written as

$$
    \mathop{\mathrm{SSE}}\nolimits(\beta)=\sum _ {i=1}^{n} Y _ {i}^{2}-2 \beta^{\prime} \sum _ {i=1}^{n} X _ {i} Y _ {i}+\beta^{\prime} \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \beta .
$$

The least squares estimator $\widehat{\beta}$ minimizes $\mathop{\mathrm{SSE}}\nolimits(\beta)$. A simple way to find the minimum is by solving the first-order conditions. The latter are

$$
    0=\frac{\partial}{\partial \beta} \mathop{\mathrm{SSE}}\nolimits(\widehat{\beta})=-2 \sum _ {i=1}^{n} X _ {i} Y _ {i}+2 \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \widehat{\beta} . \qquad (3.9)
$$

We have written this using a single expression, but it is actually a system of $k$ equations with $k$ unknowns (the elements of $\widehat{\beta}$ ).

The solution for $\widehat{\beta}$ may be found by solving the system of $k$ equations in (3.9). We can write this solution compactly using matrix algebra. Dividing (3.9) by 2 we obtain

$$
    \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \widehat{\beta}=\sum _ {i=1}^{n} X _ {i} Y _ {i} . \qquad (3.10)
$$

This is a system of equations of the form $𝑨 𝒃=𝒄$ where $𝑨$ is $k \times k$ and $𝒃$ and $𝒄$ are $k \times 1$. The solution is $𝒃=𝑨^{-1} 𝒄$, and can be obtained by pre-multiplying $𝑨 𝒃=𝒄$ by $𝑨^{-1}$ and using the matrix inverse property $𝑨^{-1} 𝑨=𝑰 _ {k}$. Applied to (3.10) we find an explicit formula for the least squares estimator

$$
    \widehat{\beta}=\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i} Y _ {i}\right) . \qquad (3.11)
$$

This is the natural estimator of the best linear projection coefficient $\beta$ defined in (3.3), and could also be called the **linear projection estimator**.

Recall that we claimed that $\widehat{\beta}$ in (3.11) is the minimizer of $\mathop{\mathrm{SSE}}\nolimits(\beta)$, and found it by solving the first-order conditions. To be complete we should verify the second-order conditions. We calculate that

$$
    \frac{\partial^{2}}{\partial \beta \partial \beta^{\prime}} \mathop{\mathrm{SSE}}\nolimits(\beta)=2 \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}
$$

which is a positive semi-definite matrix. If actually positive definite, then the second-order condition for minimization is satisfied, in which case $\widehat{\beta}$ is the unique minimizer of $\mathop{\mathrm{SSE}}\nolimits(\beta)$.

Technically, the estimator $\widehat{\beta}$ is unique and equals (3.11) only if the inverted matrix is actually invertible, which holds if (and only if) this matrix is positive definite. This excludes the case that $X _ {i}$ contains redundant regressors. This will be discussed further in Section 3.24.

**Note (addendum).** Mathematical completion (rank equivalence, calculus-free global minimization, and rank-deficient characterization): Let $n, k \ge 1$, $𝒀 = (Y _ {1}, \dots, Y _ {n})^{\prime} \in ℝ^{n}$, and $𝑿 = [X _ {1} \cdots X _ {n}]^{\prime} \in ℝ^{n \times k}$, so $\sum _ {i=1}^{n} X _ {i}X _ {i}^{\prime} = 𝑿^{\prime}𝑿$ and $\sum _ {i=1}^{n} X _ {i}Y _ {i} = 𝑿^{\prime}𝒀$. (1) *Exact rank equivalence*: For any $v \in ℝ^{k}$, $v^{\prime}(𝑿^{\prime}𝑿)v = \Vert 𝑿v\Vert _ {2}^{2} \ge 0$, so $𝑿^{\prime}𝑿v = 𝟎 _ {k} \implies v^{\prime}𝑿^{\prime}𝑿v = \Vert 𝑿v\Vert _ {2}^{2} = 0 \implies 𝑿v = 𝟎 _ {n} \implies 𝑿^{\prime}𝑿v = 𝟎 _ {k}$; hence $\ker(𝑿^{\prime}𝑿) = \ker(𝑿)$, rank-nullity gives $\mathop{\mathrm{rank}}\nolimits(𝑿^{\prime}𝑿) = \mathop{\mathrm{rank}}\nolimits(𝑿) \le \min(n, k)$ (Horn and Johnson (2012, Section 0.4.6)), and $𝑿^{\prime}𝑿 \gt 0 \iff (\forall v \ne 𝟎 _ {k},\thinspace \Vert 𝑿v\Vert _ {2}^{2} \gt 0) \iff \ker(𝑿) = \lbrace 𝟎 _ {k}\rbrace \iff \mathop{\mathrm{rank}}\nolimits(𝑿) = k$ (which requires $n \ge k$ and makes $(𝑿^{\prime}𝑿)^{-1}$ exist by item 2 of `Theorem A.4`). (2) *Algebraic global unique minimization without calculus*: Set $\widehat{\beta} := (𝑿^{\prime}𝑿)^{-1}𝑿^{\prime}𝒀$ and $\widehat{𝒆} := 𝒀 - 𝑿\widehat{\beta}$, which satisfies Pythagorean orthogonality $𝑿^{\prime}\widehat{𝒆} = 𝑿^{\prime}𝒀 - (𝑿^{\prime}𝑿)(𝑿^{\prime}𝑿)^{-1}𝑿^{\prime}𝒀 = 𝟎 _ {k}$. For every $\beta \in ℝ^{k}$, writing $𝒀 - 𝑿\beta = \widehat{𝒆} - 𝑿(\beta - \widehat{\beta})$ expands $\mathop{\mathrm{SSE}}\nolimits(\beta) = \Vert\widehat{𝒆} - 𝑿(\beta - \widehat{\beta})\Vert _ {2}^{2} = \Vert\widehat{𝒆}\Vert _ {2}^{2} - 2(\beta - \widehat{\beta})^{\prime}𝑿^{\prime}\widehat{𝒆} + (\beta - \widehat{\beta})^{\prime}(𝑿^{\prime}𝑿)(\beta - \widehat{\beta}) = \Vert 𝒀 - 𝑿\widehat{\beta}\Vert _ {2}^{2} + (\beta - \widehat{\beta})^{\prime}(𝑿^{\prime}𝑿)(\beta - \widehat{\beta})$. Because $𝑿^{\prime}𝑿 \gt 0$, the quadratic form $(\beta - \widehat{\beta})^{\prime}(𝑿^{\prime}𝑿)(\beta - \widehat{\beta}) \gt 0$ for every $\beta \ne \widehat{\beta}$, proving directly that $\widehat{\beta}$ is the unique **global** minimizer of $\mathop{\mathrm{SSE}}\nolimits(\beta)$ and $\widehat{S}(\beta) = n^{-1}\mathop{\mathrm{SSE}}\nolimits(\beta)$ over $ℝ^{k}$ (in the printed calculus proof, local positivity of the constant Hessian $2𝑿^{\prime}𝑿 \gt 0$ upgrades to global strict convexity via exact second-order Taylor expansion using items 1, 3, and 4 of `Theorem A.6`). (3) *Rank-deficient regime (*$\mathop{\mathrm{rank}}\nolimits(𝑿) \lt k$): Since $\mathop{\mathrm{col}}\nolimits(𝑿^{\prime}) = \mathop{\mathrm{col}}\nolimits(𝑿^{\prime}𝑿)$, the normal equations $𝑿^{\prime}𝑿b = 𝑿^{\prime}𝒀$ remain consistent for every $(𝒀, 𝑿)$, and $\mathop{\mathrm{argmin}}\nolimits _ {b \in ℝ^{k}} \mathop{\mathrm{SSE}}\nolimits(b) = \lbrace b \in ℝ^{k} : 𝑿^{\prime}𝑿b = 𝑿^{\prime}𝒀\rbrace = \lbrace 𝑿^{-}𝒀 + (𝑰 _ {k} - 𝑿^{-}𝑿)q : q \in ℝ^{k}\rbrace$ (`Definition (A.6 Moore-Penrose generalized inverse)`; Magnus and Neudecker (2019, Theorem 11.34)) is an infinite affine subspace of dimension $k - \mathop{\mathrm{rank}}\nolimits(𝑿) \ge 1$, yet every solution $b$ yields the **same unique fitted vector** $\widehat{𝒀} = 𝑿b = 𝑿𝑿^{-}𝒀$ (Magnus and Neudecker (2019, Theorem 2.6); e.g., at $n = 1, k = 2, X _ {1} = (1, 1)^{\prime}, Y _ {1} = 2$, every $b = (t, 2 - t)^{\prime}$ minimizes $\mathop{\mathrm{SSE}}\nolimits(b) = 0$ and gives $\widehat{Y} _ {1} = 2$).

**Note.** Section 3.6 uses the first-order conditions and the Hessian. The paragraph before the box states the invertibility condition. The author also calls this the linear projection estimator. Section 3.6 Solving for Least Squares with Multiple Regressors. Source passage: Ch_03/Ch_03.md, lines 242-246; proof lines 170-174, 181-201, 207-213, 240-240; manuscript p. 68.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch03/LeastSquaresAlgebra.lean#L345-L362). Also: [`theorem_3_1_rank_free`](../../../lean/Hansen_METRICS/Ch03/LeastSquaresAlgebra.lean#L398-L468)
