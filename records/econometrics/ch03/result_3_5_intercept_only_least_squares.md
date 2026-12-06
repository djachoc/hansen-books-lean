[Econometrics: records](../README.md) / [`ch03`](README.md)

### Result (3.5 intercept-only least squares)

**Depends on:** Result (3.5 scalar least squares coefficient), Definition (3.3 sample mean)

**Regime.** Deterministic regression with the sole regressor equal to one.

**Delivers.** The OLS intercept equals the sample mean of the outcome.

**Statement.**
This shows that the OLS estimator in the intercept-only model is the sample mean.

**Proof.**
The intercept-only model is the special case $X _ {i}=1$. In this case we find

$$
    \widehat{\beta}=\frac{\sum _ {i=1}^{n} 1 Y _ {i}}{\sum _ {i=1}^{n} 1^{2}}=\frac{1}{n} \sum _ {i=1}^{n} Y _ {i}=\bar{Y}, \qquad (3.8)
$$

the sample mean of $Y _ {i}$. Here, as is common, we put a bar $\text{"}-$" over $Y$ to indicate that the quantity is a sample mean.

**Note (addendum).** Mathematical completion: Assume $n \ge 1$ and $Y _ {1}, \dots, Y _ {n} \in ℝ$. Setting $X _ {i} = 1$ ($1 \le i \le n$) gives $\sum _ {i=1}^{n} X _ {i}^{2} = n \gt 0$, satisfying the positivity hypothesis of `Result (3.5 scalar least squares coefficient)` and yielding $\widehat{\beta} = \bar{Y}$ with global uniqueness via $\sum _ {i=1}^{n}(Y _ {i} - \beta)^{2} = \sum _ {i=1}^{n}((Y _ {i} - \bar{Y}) + (\bar{Y} - \beta))^{2} = \sum _ {i=1}^{n}(Y _ {i} - \bar{Y})^{2} + n(\beta - \bar{Y})^{2}$ since $\sum _ {i=1}^{n}(Y _ {i} - \bar{Y}) = 0$.

**Note.** The text substitutes ones into the scalar coefficient formula and simplifies the ratio in (3.8). Section 3.5 Solving for Least Squares with One Regressor. Source passage: Ch_03/Ch_03.md, lines 154-154; proof lines 147-153; manuscript p. 65.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch03/LeastSquaresAlgebra.lean#L186-L216)
