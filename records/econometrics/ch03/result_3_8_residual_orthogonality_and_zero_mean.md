[Econometrics: records](../README.md) / [`ch03`](README.md)

### Result (3.8 residual orthogonality and zero mean)

**Depends on:** Definition (3.8 fitted value and residual), Theorem 3.1

**Regime.** Deterministic least squares under the normal equations. A constant is included for the zero-mean conclusion.

**Delivers.** The regressor-residual sample cross-product vanishes and residuals sum to zero with an intercept.

**Statement.**
Equation (3.9) implies that

$$
    \sum _ {i=1}^{n} X _ {i} \widehat{e} _ {i}=0 . \qquad (3.16)
$$

When $X _ {i}$ contains a constant an implication of (3.16) is

$$
    \frac{1}{n} \sum _ {i=1}^{n} \widehat{e} _ {i}=0 . \qquad (3.17)
$$

Thus the residuals have a sample mean of zero and the sample correlation between the regressors and the residual is zero. These are algebraic results and hold true for all linear regression estimates.

**Referenced equations:**

$$
    0=\frac{\partial}{\partial \beta} \mathop{\mathrm{SSE}}\nolimits(\widehat{\beta})=-2 \sum _ {i=1}^{n} X _ {i} Y _ {i}+2 \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \widehat{\beta} . \qquad (3.9)
$$

$$
    \widehat{e} _ {i}=Y _ {i}-\widehat{Y} _ {i}=Y _ {i}-X _ {i}^{\prime} \widehat{\beta} . \qquad (3.14)
$$

$$
    \widehat{\beta}=\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i} Y _ {i}\right) . \qquad (3.11)
$$

**Proof.**
To see this by a direct calculation, using (3.14) and (3.11),

$$
    \begin{aligned}
    \sum _ {i=1}^{n} X _ {i} \widehat{e} _ {i} & =\sum _ {i=1}^{n} X _ {i}\left(Y _ {i}-X _ {i}^{\prime} \widehat{\beta}\right) \cr
    & =\sum _ {i=1}^{n} X _ {i} Y _ {i}-\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \widehat{\beta} \cr
    & =\sum _ {i=1}^{n} X _ {i} Y _ {i}-\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i} Y _ {i}\right) \cr
    & =\sum _ {i=1}^{n} X _ {i} Y _ {i}-\sum _ {i=1}^{n} X _ {i} Y _ {i}=0.
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Assume $n \ge 1$ and $(Y _ {i}, X _ {i}) \in ℝ \times ℝ^{k}$ ($1 \le i \le n$). (1) *Normal-equation generality*: Because $\sum _ {i=1}^{n} X _ {i}(Y _ {i} - X _ {i}^{\prime}\widehat{\beta}) = 𝟎 _ {k}$ is identical to (3.10), residual orthogonality (3.16) holds for **every** least squares minimizer $\widehat{\beta} \in \mathop{\mathrm{argmin}}\nolimits _ {b \in ℝ^{k}} \mathop{\mathrm{SSE}}\nolimits(b)$ even when $\sum _ {i=1}^{n} X _ {i}X _ {i}^{\prime}$ is singular (whereas the printed substitution of (3.11) additionally uses $\sum _ {i=1}^{n} X _ {i}X _ {i}^{\prime} \gt 0$). (2) *Constant-in-span condition for (3.17)*: More generally than having a literal column of ones, whenever $𝟏 _ {n} \in \mathop{\mathrm{col}}\nolimits(𝑿)$—i.e., there exists $c \in ℝ^{k}$ such that $c^{\prime}X _ {i} = 1$ for all $i = 1, \dots, n$ (e.g., an intercept or a complete set of mutually exclusive and exhaustive dummy indicators)—pre-multiplying (3.16) by $c^{\prime}$ gives $\sum _ {i=1}^{n} \widehat{e} _ {i} = \sum _ {i=1}^{n}(c^{\prime}X _ {i})\widehat{e} _ {i} = c^{\prime}\sum _ {i=1}^{n} X _ {i}\widehat{e} _ {i} = 0$, proving (3.17). Dropping $𝟏 _ {n} \in \mathop{\mathrm{col}}\nolimits(𝑿)$ falsifies (3.17): for $n = 2, k = 1, X = (1, 2)^{\prime}, Y = (1, 1)^{\prime}$, $\widehat{\beta} = 3/5$ and $\widehat{e} = (2/5, -1/5)^{\prime}$ give $n^{-1}\sum _ {i=1}^{2}\widehat{e} _ {i} = 1/10 \ne 0$. (3) *Zero sample correlation conditions*: For the $j$-th regressor $X _ {j i}$, the centered sample covariance $n^{-1}\sum _ {i=1}^{n}(X _ {ji} - \bar{X} _ {j})(\widehat{e} _ {i} - \bar{\widehat{e}}) = n^{-1}\sum _ {i=1}^{n} X _ {ji}\widehat{e} _ {i} - \bar{X} _ {j}\bar{\widehat{e}}$ vanishes whenever $𝟏 _ {n} \in \mathop{\mathrm{col}}\nolimits(𝑿)$ (since $\bar{\widehat{e}} = 0$), whereas the **sample correlation** $\sum _ {i=1}^{n}(X _ {ji} - \bar{X} _ {j})(\widehat{e} _ {i} - \bar{\widehat{e}})/\sqrt{\sum _ {i=1}^{n}(X _ {ji} - \bar{X} _ {j})^{2}\sum _ {i=1}^{n}(\widehat{e} _ {i} - \bar{\widehat{e}})^{2}}$ is well-defined and equal to ${0}$ only if $\sum _ {i=1}^{n}(X _ {ji} - \bar{X} _ {j})^{2} \gt 0$ (excluding the constant regressor itself, for which ${0}/0$ is undefined) and $\sum _ {i=1}^{n}(\widehat{e} _ {i} - \bar{\widehat{e}})^{2} \gt 0$; moreover, when $𝟏 _ {n} \notin \mathop{\mathrm{col}}\nolimits(𝑿)$, centered sample correlation can be nonzero (in the $n = 2$ example above, $\sum _ {i=1}^{2}(X _ {i} - \bar{X})(\widehat{e} _ {i} - \bar{\widehat{e}}) = -3/10 \ne 0$).

**Note.** Section 3.8 substitutes the fitted residual and coefficient. The constant-regressor consequence follows directly after the cancellation. Section 3.8 Least Squares Residuals. Source passage: Ch_03/Ch_03.md, lines 364-368, 381-387; proof lines 370-379; manuscript p. 71.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch03/LeastSquaresAlgebra.lean#L376-L396)
