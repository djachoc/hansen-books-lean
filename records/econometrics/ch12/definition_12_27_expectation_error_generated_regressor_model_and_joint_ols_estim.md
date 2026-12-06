[Econometrics: records](../README.md) / [`ch12`](README.md)

### Definition (12.27 expectation-error generated regressor model and joint OLS estimator)

**Depends on:** Definition (12.26 generated regressors model and two-step OLS estimator)

**Statement.**
In this section we examine a generated regressor model which includes expectation errors in the regression. This is an important class of generated regressor models and is relatively straightforward to characterize. The model is

$$
    \begin{aligned}
    Y & =X^{\prime} \beta+u^{\prime} \alpha+\nu \cr
    W & =𝑨^{\prime} Z \cr
    X & =W+u \cr
    𝔼[Z \nu] & =0 \cr
    𝔼[u \nu] & =0 \cr
    𝔼\left[Z u^{\prime}\right] & =0 .
    \end{aligned}
$$

The observables are $(Y, X, Z)$. This model states that $W$ is the expectation of $X$ (or more generally, the projection of $X$ on $Z$ ) and $u$ is its expectation error. The model allows for exogenous regressors as in the standard IV model if they are listed in $W, X$, and $Z$. This model is used, for example, to decompose the effect of expectations from expectation errors. In some cases it is desired to include only the expectation error $u$, not the expectation $W$. This does not change the results described here.

The model is estimated as follows. First, $𝑨$ is estimated by multivariate least squares of $X$ on $Z$, $\widehat{𝑨}=\left(𝒁^{\prime} 𝒁\right)^{-1}\left(𝒁^{\prime} 𝑿\right)$, which yields as by-products the fitted values $\widehat{W} _ {i}=\widehat{𝑨}^{\prime} Z _ {i}$ and residuals $\widehat{u} _ {i}=\widehat{X} _ {i}-\widehat{W} _ {i}$. Second, the coefficients are estimated by least squares of $Y$ on the fitted values $\widehat{W}$ and residuals $\widehat{u}$

$$
    Y _ {i}=\widehat{W} _ {i}^{\prime} \widehat{\beta}+\widehat{u} _ {i}^{\prime} \widehat{\alpha}+\widehat{\nu} _ {i} .
$$

**Note (printed slip).** The first-step residual formula prints $\widehat{u} _ i = \widehat{X} _ i - \widehat{W} _ i$ with an extraneous hat on the observed regressor $X _ i$; read $\widehat{u} _ i = X _ i - \widehat{W} _ i$.

**Note (addendum).** Mathematical completion: **Critical structural-equation correction**: The first line of the displayed model prints $Y = X^{\prime}\beta + u^{\prime}\alpha + \nu$, which is a typographical slip for **$Y = W^{\prime}\beta + u^{\prime}\alpha + \nu$** (Pagan (1984, Section 3, Model (25)))! Indeed, since $X = W + u$, writing $Y = X^{\prime}\beta + u^{\prime}\alpha + \nu$ would equal $W^{\prime}\beta + u^{\prime}(\beta + \alpha) + \nu$, so second-step OLS of $Y$ on $(\widehat{W}, \widehat{u})$ would estimate $(\beta, \beta + \alpha)$ rather than $(\beta, \alpha)$; by contrast, the Section 12.27 proof explicitly writes $𝒀 = \widehat{𝑾}\beta + 𝑼\alpha + (𝑾 - \widehat{𝑾})\beta + \boldsymbol{\nu}$ and $e _ {i} = \nu _ {i} + u _ {i}^{\prime}(\alpha - \beta) = Y _ {i} - X _ {i}^{\prime}\beta$, and Section 12.28 (`Theorem 12.13`) explicitly maps $Y = X^{\prime}\beta + u _ {2}^{\prime}\alpha + \nu$ into Section 12.27 via $Y = W^{\prime}\beta + u _ {2}^{\prime}\gamma + \nu$ with $\gamma = \alpha + \beta _ {2}$—all of which hold if and only if Section 12.27's structural equation is $Y = W^{\prime}\beta + u^{\prime}\alpha + \nu$! Second, note a rank caveat when exogenous regressors $X _ {1} = Z _ {1}$ are listed in $W, X$, and $Z$: for those $k _ {1}$ coordinates, $W _ {1} = X _ {1}$ and the expectation error vanishes identically ($u _ {1} \equiv 0$, $\widehat{u} _ {1} = 𝑴 _ {𝒁}Z _ {1} \equiv 0$), violating $𝔼[uu^{\prime}] \gt 0$ and $\widehat{𝑼}^{\prime}\widehat{𝑼} \gt 0$ unless $\widehat{u}$ in the second-step regression includes *only* the non-degenerate $k _ {2}$-dimensional expectation-error subvector $\widehat{u} _ {2}$ (as done explicitly in Section 12.28). In finite samples (with $u$ purely non-degenerate), the joint OLS estimator $(\widehat{\beta}, \widehat{\alpha})$ exists and is unique if and only if $𝒁^{\prime}𝒁 \gt 0$, $\mathop{\mathrm{rank}}\nolimits(𝑷 _ {𝒁}𝑿) = k$, and $\widehat{𝑼}^{\prime}\widehat{𝑼} = 𝑿^{\prime}𝑴 _ {𝒁}𝑿 \gt 0$ (requiring $n \ge \ell + k$), in which case block orthogonality $\widehat{𝑾}^{\prime}\widehat{𝑼} = 𝑿^{\prime}𝑷 _ {𝒁}𝑴 _ {𝒁}𝑿 = 0$ decouples $\widehat{\beta} = (\widehat{𝑾}^{\prime}\widehat{𝑾})^{-1}\widehat{𝑾}^{\prime}𝒀$ and $\widehat{\alpha} = (\widehat{𝑼}^{\prime}\widehat{𝑼})^{-1}\widehat{𝑼}^{\prime}𝒀$ identically.

**Note.** Section 12.27 Regression with Expectation Errors. Source passage: Ch_12/Ch_12.md, lines 1708-1727; manuscript p. 367-368.

**Note (references).** (1) Pagan, Adrian (1984): “Econometric issues in the analysis of regressions with generated regressors,” *International Economic Review*, 25, 221-247. · [DOI 10.2307/2648877](https://doi.org/10.2307/2648877)
