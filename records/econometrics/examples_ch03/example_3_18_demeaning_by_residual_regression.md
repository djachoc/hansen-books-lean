[Econometrics: records](../README.md) / [`examples_ch03`](README.md)

### Example (3.18 demeaning by residual regression)

**Depends on:** Theorem 3.5, Definition (3.3 sample mean)

**Statement.**
A common application of the FWL theorem is the demeaning formula for regression obtained in (3.18). Partition $𝑿=\left[𝑿 _ {1} 𝑿 _ {2}\right]$ where $𝑿 _ {1}=𝟏 _ {n}$ is a vector of ones and $𝑿 _ {2}$ is a matrix of observed regressors. In this case $𝑴 _ {1}=𝑰 _ {n}-𝟏 _ {n}\left(𝟏 _ {n}^{\prime} 𝟏 _ {n}\right)^{-1} 𝟏 _ {n}^{\prime}$. Observe that $\widetilde{𝑿} _ {2}=𝑴 _ {1} 𝑿 _ {2}=𝑿 _ {2}-\overline{𝑿} _ {2}$ and $𝑴 _ {1} 𝒀=𝒀-\overline{𝒀}$ are the "demeaned" variables. The FWL theorem says that $\widehat{\beta} _ {2}$ is the OLS estimate from a regression of $Y _ {i}-\bar{Y}$ on $X _ {2 i}-\bar{X} _ {2}$ :

$$
    \widehat{\beta} _ {2}=\left(\sum _ {i=1}^{n}\left(X _ {2 i}-\bar{X} _ {2}\right)\left(X _ {2 i}-\bar{X} _ {2}\right)^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n}\left(X _ {2 i}-\bar{X} _ {2}\right)\left(Y _ {i}-\bar{Y}\right)\right) .
$$

This is (3.18).

**Referenced equations:**

$$
    \begin{aligned}
    \widehat{\beta} & =\left(\sum _ {i=1}^{n} X _ {i}\left(X _ {i}-\bar{X}\right)^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i}\left(Y _ {i}-\bar{Y}\right)\right) \cr
    & =\left(\sum _ {i=1}^{n}\left(X _ {i}-\bar{X}\right)\left(X _ {i}-\bar{X}\right)^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n}\left(X _ {i}-\bar{X}\right)\left(Y _ {i}-\bar{Y}\right)\right) . \qquad (3.18)
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: In matrix notation, $\overline{𝑿} _ {2}$ and $\overline{𝒀}$ denote the rank-one mean matrices $𝟏 _ {n}\bar{X} _ {2}^{\prime} \in ℝ^{n \times k _ {2}}$ ($\bar{X} _ {2} := n^{-1}𝑿 _ {2}^{\prime}𝟏 _ {n}$) and $𝟏 _ {n}\bar{Y} \in ℝ^{n}$, respectively, and invertibility in the displayed formula requires $n \ge k _ {2} + 1$ and $\sum _ {i=1}^{n}(X _ {2i} - \bar{X} _ {2})(X _ {2i} - \bar{X} _ {2})^{\prime} \gt 0$ (`Result (3.9 least squares with demeaned regressors)`). By `Theorem 3.5`, this demeaned regression without an intercept also returns the exact full-regression residual vector $\widehat{𝒆}$, although $k _ {1} = 1$ intercept degree of freedom was absorbed in demeaning (so homoskedastic variance estimation divides $\widehat{𝒆}^{\prime}\widehat{𝒆}$ by $n - k _ {2} - 1$, not $n - k _ {2}$).

**Note.** Section 3.18 Residual Regression. Source passage: Ch_03/Ch_03.md, lines 1004-1010; manuscript p. 81.
