[Econometrics: records](../README.md) / [`ch03`](README.md)

### Result (3.24 collinearity and nonuniqueness)

**Depends on:** Theorem 3.1, Definition (3.10 stacked regression model)

**Regime.** Deterministic design with linearly dependent regressor columns.

**Delivers.** Singularity of the regressor cross-product and nonuniqueness of the least squares coefficient.

**Statement.**
For the least squares estimator to be uniquely defined the regressors cannot be linearly dependent. However, it is quite easy to *attempt* to calculate a regression with linearly dependent regressors. This can occur for many reasons, including the following.

1. Including the same regressor twice.
2. Including regressors which are a linear combination of one another, such as *education*, *experience* and *age* in the CPS data set example (recall, *experience* is defined as *age*-*education*-6).
3. Including a dummy variable and its square.
4. Estimating a regression on a sub-sample for which a dummy variable is either all zeros or all ones.
5. Including a dummy variable interaction which yields all zeros.
6. Including more regressors than observations.

In any of the above cases the regressors are linearly dependent so $𝑿^{\prime} 𝑿$ is singular and the least squares estimator is not unique.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of all six collinearity cases, singularity of $𝑿^{\prime}𝑿$, and Moore–Penrose solution set): Let $𝑿 = [𝒙 _ {1} \cdots 𝒙 _ {k}] \in ℝ^{n \times k}$ ($n, k \ge 1$). (1) *Verification of linear dependence (*$\exists c \in ℝ^{k} \setminus \lbrace 𝟎 _ {k}\rbrace,\thinspace 𝑿c = 𝟎 _ {n}$*) in items 1–6*: In item 1, $𝒙 _ {j} = 𝒙 _ {\ell}$ ($j \ne \ell$) gives $𝑿(e _ {j} - e _ {\ell}) = 𝟎 _ {n}$; in item 2, $\textit{experience} _ {i} = \textit{age} _ {i} - \textit{education} _ {i} - 6$ gives $𝑿c = 𝟎 _ {n}$ **when an intercept column $𝟏 _ {n}$ is also included** (without $𝟏 _ {n}$ in $\mathop{\mathrm{col}}\nolimits(𝑿)$, the constant shift $-6$ prevents exact linear dependence unless the other three columns already span $𝟏 _ {n}$); in item 3, $D _ {i} \in \lbrace0, 1\rbrace \implies D _ {i}^{2} = D _ {i}$, reducing to item 1; in item 4, $D = 𝟎 _ {n}$ gives $𝑿e _ {j} = 𝟎 _ {n}$ directly, while $D = 𝟏 _ {n}$ gives linear dependence **provided an intercept (or $𝟏 _ {n}$ in the span of the other regressors) is present** so $D - 𝟏 _ {n} = 𝟎 _ {n}$; in item 5, a zero interaction column gives $𝑿e _ {j} = 𝟎 _ {n}$; in item 6 ($k \gt n$), $\mathop{\mathrm{rank}}\nolimits(𝑿) \le \min(n, k) = n \lt k$, so rank-nullity $\dim\ker(𝑿) = k - \mathop{\mathrm{rank}}\nolimits(𝑿) \ge k - n \ge 1$ guarantees $c \ne 𝟎 _ {k}$ with $𝑿c = 𝟎 _ {n}$ (Horn and Johnson (2012, Section 0.4.4)). (2) *Singularity and non-uniqueness*: Whenever $𝑿c = 𝟎 _ {n}$ with $c \ne 𝟎 _ {k}$, $(𝑿^{\prime}𝑿)c = 𝑿^{\prime}(𝑿c) = 𝟎 _ {k}$, so $𝑿^{\prime}𝑿$ is singular (`Definition (A.6 matrix rank nonsingularity and inverse)`). Moreover, by `Definition (A.6 Moore-Penrose generalized inverse)` and Magnus and Neudecker (2019, Theorem 11.34), $\mathop{\mathrm{SSE}}\nolimits(\beta) = \Vert(𝑰 _ {n} - 𝑿𝑿^{-})𝒀\Vert _ {2}^{2} + \Vert 𝑿(\beta - 𝑿^{-}𝒀)\Vert _ {2}^{2}$ always attains its global minimum on the infinite affine subspace $\mathop{\mathrm{argmin}}\nolimits _ {\beta \in ℝ^{k}} \mathop{\mathrm{SSE}}\nolimits(\beta) = \lbrace 𝑿^{-}𝒀 + (𝑰 _ {k} - 𝑿^{-}𝑿)q : q \in ℝ^{k}\rbrace$ (in particular, $\widehat{\beta} + tc$ minimizes $\mathop{\mathrm{SSE}}\nolimits$ for every $t \in ℝ$), while every minimizer produces the same unique fitted vector $\widehat{𝒀} = 𝑿𝑿^{-}𝒀$.

**Note.** Section 3.24 Collinearity Errors. Source passage: Ch_03/Ch_03.md, lines 1262-1271; manuscript p. 88.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch03/LeastSquaresAlgebra.lean#L1593-L1654). Also: [`result_3_24_collinearity_nonuniqueness_exists`](../../../lean/Hansen_METRICS/Ch03/LeastSquaresAlgebra.lean#L1656-L1667)
