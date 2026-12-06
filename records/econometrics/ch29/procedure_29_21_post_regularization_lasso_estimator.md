[Econometrics: records](../README.md) / [`ch29`](README.md)

### Procedure (29.21 post-regularization Lasso estimator)

**Depends on:** Definition (29.8 Lasso estimator), Definition (29.14 Post-Lasso estimator), Definition (29.20 high-dimensional treatment model and auxiliary reduced forms), Definition (29.21 partialing-out equation)

**Statement.**
The estimator recommended by Chernozhukov, Hansen, and Spindler (2015) is:

1. Estimate (29.23) by Lasso or post-Lasso with Lasso parameter $\lambda _ {1}$. Let $\widehat{\gamma}$ be the coefficient estimator and $\widehat{V} _ {i}=D _ {i}-X _ {i}^{\prime} \widehat{\gamma}$ the residual.
2. Estimate (29.24) by Lasso or post-Lasso with Lasso parameter $\lambda _ {2}$. Let $\widehat{\eta}$ be the coefficient estimator and $\widehat{U} _ {i}=Y _ {i}-X _ {i}^{\prime} \widehat{\eta}$ the residual.
3. Let $\widehat{\theta} _ {\mathrm{PR}}$ be the OLS coefficient from the regression of $\widehat{U}$ on $\widehat{V}$.
4. Calculate a conventional (heteroskedastic) standard error for $\widehat{\theta} _ {\mathrm{PR}}$.

**Referenced equations:**

$$
    \begin{aligned}
    D & =X^{\prime} \gamma+V  \qquad (29.23)\cr
    𝔼[V \mid X] & =0 .
    \end{aligned}
$$

$$
    \begin{aligned}
    Y & =X^{\prime} \eta+U  \qquad (29.24)\cr
    𝔼[U \mid X] & =0
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Explicitly, Step 3 computes the no-intercept OLS estimator $\widehat{\theta} _ {\mathrm{PR}} = (\widehat{𝑽}^{\prime}\widehat{𝑽})^{-1}(\widehat{𝑽}^{\prime}\widehat{𝑼}) = (\sum _ {i=1}^{n}\widehat{V} _ {i}^{2})^{-1}\sum _ {i=1}^{n}\widehat{V} _ {i}\widehat{U} _ {i}$ (well-defined whenever $\widehat{𝑽} \ne 𝟎$, which holds w.p.a. 1 when $𝔼[V^{2}] \gt 0$), and Step 4 forms the heteroskedasticity-robust variance estimator $\widehat{V}(\widehat{\theta} _ {\mathrm{PR}}) = n^{-1}(n^{-1}\sum _ {i=1}^{n}\widehat{V} _ {i}^{2})^{-2}(n^{-1}\sum _ {i=1}^{n}\widehat{V} _ {i}^{2}\widehat{e} _ {i}^{2})$ with residuals $\widehat{e} _ {i} := \widehat{U} _ {i} - \widehat{V} _ {i}\widehat{\theta} _ {\mathrm{PR}}$ (Chernozhukov, Hansen, and Spindler (2015)). Note that if both Steps 1 and 2 were estimated by unpenalized OLS on the *same* union support $\widetilde{X} = X _ {1} \cup X _ {2}$, Frisch–Waugh–Lovell (`Theorem 3.4`) would make $\widehat{\theta} _ {\mathrm{PR}}$ algebraically identical to $\widehat{\theta} _ {\mathrm{DS}}$, whereas separate Lasso or Post-Lasso fits use distinct sparse approximations $\widehat{S} _ {1}$ and $\widehat{S} _ {2}$ for $D$ and $Y$.

**Note.** Section 29.21 Post-Regularization Lasso. Source passage: Ch_29/Ch_29.md, lines 840-845; manuscript p. 947.

**Note (references).** (1) Chernozhukov, Victor, Christian B. Hansen, and Martin Spindler (2015): “Post-selection and post-regularization inference in linear models with many controls and instruments,” *American Economic Review Papers and Proceedings*, 105, 486-490. · [DOI 10.1257/aer.p20151022](https://doi.org/10.1257/aer.p20151022)
