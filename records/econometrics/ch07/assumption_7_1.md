[Econometrics: records](../README.md) / [`ch07`](README.md)

### Assumption 7.1

**Depends on:** none

**Regime.** i.i.d. observations, finite second moments of Y and X, positive definite regressor moment matrix.

**Statement.**
**Assumption 7.1**

1. The variables $\left(Y _ {i}, X _ {i}\right), i=1, \ldots, n$, are i.i.d.
2. $𝔼\left[Y^{2}\right]\lt\infty$.
3. $𝔼\Vert X\Vert^{2}\lt\infty$.
4. $𝑸 _ {X X}=𝔼\left[X X^{\prime}\right]$ is positive definite.

**Note (addendum).** Mathematical completion: Formally, $(Y _ {i}, X _ {i}) _ {i=1}^{n}$ are mutually independent, identically distributed Borel-measurable random elements on $(\Omega, ℱ, ℙ)$ with common law matching $(Y, X) \in L^{2}(ℙ; ℝ) \times L^{2}(ℙ; ℝ^{k})$, where $\Vert X\Vert = (\sum _ {j=1}^{k} X _ {j}^{2})^{1/2}$ is the Euclidean norm (`Assumption 2.1`). Because $𝑸 _ {X X} = 𝔼[X X']$ is automatically symmetric positive semidefinite ($v'𝑸 _ {XX}v = 𝔼[(v'X)^{2}] \ge 0$ for all $v \in ℝ^{k}$), Condition 4 ($𝑸 _ {XX} \gt 0$, equivalently $\lambda _ {\min}(𝑸 _ {XX}) \gt 0$) holds if and only if $ℙ(v'X = 0) \lt 1$ for every nonzero $v \in ℝ^{k} \setminus \lbrace0\rbrace$ (no almost-sure linear dependence among the coordinates of $X$). Note that while Condition 2 ($𝔼[Y^{2}] \lt \infty$) is required for $\sigma^{2} = 𝔼[e^{2}] \lt \infty$ in `Theorem 7.4`, consistency $\widehat{\beta} \xrightarrow{p} \beta$ via $\widehat{\beta} - \beta = \widehat{𝑸} _ {XX}^{-1}\widehat{𝑸} _ {Xe}$ in `Theorem 7.1` requires only $𝔼\Vert X\Vert^{2} \lt \infty$, $𝑸 _ {XX} \gt 0$, and $𝔼\Vert Xe\Vert \lt \infty$ with $𝔼[X e] = 0$.

**Note.** Section 7.1 restates random sampling and finite second moments from Assumptions 1.2 and 2.1. Section 7.1 Introduction. Source passage: Ch_07/Ch_07.md, lines 11-16; manuscript p. 162.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch07/ConsistencyAndCLT.lean#L243-L252)
