[Econometrics: records](../README.md) / [`ch03`](README.md)

### Result (3.9 least squares with demeaned regressors)

**Depends on:** Result (3.8 residual orthogonality and zero mean), Definition (3.3 sample mean)

**Regime.** Deterministic least squares with a separate intercept and an invertible centered regressor cross-product.

**Delivers.** The slope equals the no-intercept coefficient from centered data.

**Statement.**
Solving for $\widehat{\beta}$ we find

$$
    \begin{aligned}
    \widehat{\beta} & =\left(\sum _ {i=1}^{n} X _ {i}\left(X _ {i}-\bar{X}\right)^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i}\left(Y _ {i}-\bar{Y}\right)\right) \cr
    & =\left(\sum _ {i=1}^{n}\left(X _ {i}-\bar{X}\right)\left(X _ {i}-\bar{X}\right)^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n}\left(X _ {i}-\bar{X}\right)\left(Y _ {i}-\bar{Y}\right)\right) . \qquad (3.18)
    \end{aligned}
$$

Thus the OLS estimator for the slope coefficients is OLS with demeaned data and no intercept. The representation (3.18) is known as the demeaned formula for the least squares estimator.

**Referenced equations:**

$$
    \sum _ {i=1}^{n} X _ {i} \widehat{e} _ {i}=0 . \qquad (3.16)
$$

**Proof.**
Sometimes it is useful to separate the constant from the other regressors and write the linear projection equation in the format

$$
    Y _ {i}=X _ {i}^{\prime} \beta+\alpha+e _ {i}
$$

where $\alpha$ is the intercept and $X _ {i}$ does not contain a constant. The least squares estimates and residuals can be written as $Y _ {i}=X _ {i}^{\prime} \widehat{\beta}+\widehat{\alpha}+\widehat{e} _ {i}$.

In this case (3.16) can be written as the equation system

$$
    \begin{aligned}
    \sum _ {i=1}^{n}\left(Y _ {i}-X _ {i}^{\prime} \widehat{\beta}-\widehat{\alpha}\right) & =0 \cr
    \sum _ {i=1}^{n} X _ {i}\left(Y _ {i}-X _ {i}^{\prime} \widehat{\beta}-\widehat{\alpha}\right) & =0 .
    \end{aligned}
$$

The first equation implies

$$
    \widehat{\alpha}=\bar{Y}-\bar{X}^{\prime} \widehat{\beta} .
$$

Subtracting from the second we obtain

$$
    \sum _ {i=1}^{n} X _ {i}\left(\left(Y _ {i}-\bar{Y}\right)-\left(X _ {i}-\bar{X}\right)^{\prime} \widehat{\beta}\right)=0.
$$

**Note (addendum).** Mathematical completion: Let $n \ge k + 1$ ($k \ge 1$) and write the augmented design as $\widetilde{𝑿} := [𝟏 _ {n}\mkern5mu 𝑿] \in ℝ^{n \times (k+1)}$ where $X _ {i} \in ℝ^{k}$ ($1 \le i \le n$). (1) *Exact Schur-complement invertibility equivalence*: By block Gaussian elimination (`Result (A.6 partitioned matrix inverse)`; Horn and Johnson (2012, Section 0.8.5)), $\widetilde{𝑿}^{\prime}\widetilde{𝑿} = \bigl[\substack{n\cr n\bar{X}}\mkern4mu \substack{n\bar{X}^{\prime}\cr \sum _ {i=1}^{n} X _ {i}X _ {i}^{\prime}}\bigr]$ has Schur complement of $n \gt 0$ equal to $\sum _ {i=1}^{n} X _ {i}X _ {i}^{\prime} - n\bar{X}\bar{X}^{\prime} = \sum _ {i=1}^{n}(X _ {i} - \bar{X})(X _ {i} - \bar{X})^{\prime}$, so $\mathop{\mathrm{rank}}\nolimits([𝟏 _ {n}\mkern5mu 𝑿]) = k + 1 \iff \widetilde{𝑿}^{\prime}\widetilde{𝑿} \gt 0 \iff \sum _ {i=1}^{n}(X _ {i} - \bar{X})(X _ {i} - \bar{X})^{\prime} \gt 0$ (no non-trivial linear combination $c^{\prime}X _ {i}$ with $c \ne 𝟎 _ {k}$ is constant across $i = 1, \dots, n$). (2) *Verification of intermediate steps in (3.18)*: Substituting $\widehat{\alpha} = \bar{Y} - \bar{X}^{\prime}\widehat{\beta}$ directly into $Y _ {i} - X _ {i}^{\prime}\widehat{\beta} - \widehat{\alpha}$ gives $(Y _ {i} - \bar{Y}) - (X _ {i} - \bar{X})^{\prime}\widehat{\beta}$, yielding $\sum _ {i=1}^{n} X _ {i}(X _ {i} - \bar{X})^{\prime}\widehat{\beta} = \sum _ {i=1}^{n} X _ {i}(Y _ {i} - \bar{Y})$; then using $\sum _ {i=1}^{n}(X _ {i} - \bar{X}) = 𝟎 _ {k}$ and $\sum _ {i=1}^{n}(Y _ {i} - \bar{Y}) = 0$ establishes $\sum _ {i=1}^{n}(X _ {i} - \bar{X})(X _ {i} - \bar{X})^{\prime} = \sum _ {i=1}^{n} X _ {i}(X _ {i} - \bar{X})^{\prime} - \bar{X}\sum _ {i=1}^{n}(X _ {i} - \bar{X})^{\prime} = \sum _ {i=1}^{n} X _ {i}(X _ {i} - \bar{X})^{\prime}$ and $\sum _ {i=1}^{n}(X _ {i} - \bar{X})(Y _ {i} - \bar{Y}) = \sum _ {i=1}^{n} X _ {i}(Y _ {i} - \bar{Y}) - \bar{X}\sum _ {i=1}^{n}(Y _ {i} - \bar{Y}) = \sum _ {i=1}^{n} X _ {i}(Y _ {i} - \bar{Y})$, justifying both lines of (3.18).

**Note.** The preceding system separates the intercept condition and substitutes its solution into the slope condition. Section 3.9 Demeaned Regressors. Source passage: Ch_03/Ch_03.md, lines 420-429; proof lines 391-418; manuscript p. 71-72.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch03/LeastSquaresAlgebra.lean#L993-L1078)
