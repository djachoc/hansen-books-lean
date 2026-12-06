[Econometrics: records](../README.md) / [`ch10`](README.md)

### Definition (10.29 residual bootstrap)

**Depends on:** Definition (10.1 bootstrap)

**Statement.**
Take the linear regression model

$$
    \begin{aligned}
    Y & =X^{\prime} \beta+e \cr
    𝔼[e \mid X] & =0 .
    \end{aligned}
$$

What is special about this model is the conditional mean restriction. The nonparametric bootstrap (which samples the pairs $\left(Y _ {i}^{\ast}, X _ {i}^{\ast}\right)$ i.i.d. from the original observations) does not make use of this restriction. Consequently the bootstrap distribution for $\left(Y^{\ast}, X^{\ast}\right)$ does not satisfy the conditional mean restriction and therefore does not satisfy the linear regression assumption. To improve precision it seems reasonable to impose the conditional mean restriction on the bootstrap distribution.

A natural approach is to hold the regressors $X _ {i}$ fixed and then draw the errors $e _ {i}^{\ast}$ in some way which imposes a conditional mean of zero. The simplest approach is to draw the errors independent from the regressors, perhaps from the empirical distribution of the residuals. This procedure is known as the **residual bootstrap**. However, this imposes independence of the errors from the regressors which is much stronger than the conditional mean assumption. This is generally undesirable.

**Note (addendum).** Mathematical completion: Two critical caveats govern the residual bootstrap (Freedman (1981, Section 2)): (i) if the regression design $X _ i$ does **not** include an intercept (or variables spanning the constant vector $𝟏 _ n$), the raw OLS residuals $\widehat{e} _ i = Y _ i - X _ i'\widehat{\beta}$ need *not* satisfy $\frac{1}{n}\sum _ {i=1}^n \widehat{e} _ i = 0$, so drawing $e _ i^\ast$ from $\lbrace\widehat{e} _ 1, \dots, \widehat{e} _ n\rbrace$ violates $𝔼^\ast[e _ i^\ast \mid 𝑿] = 0$ unless one first recenters $\widetilde{e} _ i = \widehat{e} _ i - \bar{\widehat{e}}$ (and optionally rescales by $(1 - k/n)^{-1/2}$); and (ii) because $e _ 1^\ast, \dots, e _ n^\ast$ are drawn i.i.d. *independently* of $𝑿$ with common variance $\widetilde{\sigma}^2 = \frac{1}{n}\sum _ {j=1}^n (\widehat{e} _ j - \bar{\widehat{e}})^2 \xrightarrow{p} 𝔼[e _ 1^2] = \sigma^2$, the conditional covariance of $\sqrt{n}(\widehat{\beta} _ {\mathrm{res}}^\ast - \widehat{\beta})$ equals $\widetilde{\sigma}^2 (n^{-1}𝑿'𝑿)^{-1} \xrightarrow{p} \sigma^2 𝑸 _ {XX}^{-1}$, which is **first-order inconsistent** whenever $𝔼[e _ i^2 \mid X _ i]$ is heteroskedastic ($\sigma^2 𝑸 _ {XX}^{-1} \neq 𝑸 _ {XX}^{-1}\boldsymbol{\Omega}𝑸 _ {XX}^{-1}$)!

**Note.** Section 10.29 Wild Bootstrap. Source passage: Ch_10/Ch_10.md, lines 1537-1548; manuscript p. 295-296.

**Note (references).** (1) Freedman, David A. (1981): “Bootstrapping regression models,” *The Annals of Statistics*, 9, 1218-1228. · [DOI 10.1214/aos/1176345638](https://doi.org/10.1214/aos/1176345638)
