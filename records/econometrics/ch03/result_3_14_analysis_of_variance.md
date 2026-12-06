[Econometrics: records](../README.md) / [`ch03`](README.md)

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
