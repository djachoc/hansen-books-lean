[Econometrics: records](../README.md) / [`ch03`](README.md)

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
