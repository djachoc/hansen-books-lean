[Econometrics: records](../README.md) / [`ch12`](README.md)

### Definition (12.28 control function regression)

**Depends on:** Definition (12.4 exogenous regressor and partitioned structural equation), Definition (12.7 linear reduced form and least squares estimators)

**Statement.**
The structural and reduced form equations for the standard IV model are

$$
    \begin{gathered}
    Y=X _ {1}^{\prime} \beta _ {1}+X _ {2}^{\prime} \beta _ {2}+e \cr
    X _ {2}=\Gamma _ {12}^{\prime} Z _ {1}+\Gamma _ {22}^{\prime} Z _ {2}+u _ {2} .
    \end{gathered}
$$

Since the instrumental variable assumption specifies that $𝔼[Z e]=0, X _ {2}$ is endogenous (correlated with $e)$ if $u _ {2}$ and $e$ are correlated. We can therefore consider the linear projection of $e$ on $u _ {2}$

$$
    \begin{aligned}
    e & =u _ {2}^{\prime} \alpha+\nu \cr
    \alpha & =\left(𝔼\left[u _ {2} u _ {2}^{\prime}\right]\right)^{-1} 𝔼\left[u _ {2} e\right] \cr
    𝔼\left[u _ {2} \nu\right] & =0 .
    \end{aligned}
$$

Substituting this into the structural form equation we find

$$
    \begin{aligned}
    Y & =X _ {1}^{\prime} \beta _ {1}+X _ {2}^{\prime} \beta _ {2}+u _ {2}^{\prime} \alpha+\nu  \qquad (12.59)\cr
    𝔼\left[X _ {1} \nu\right] & =0 \cr
    𝔼\left[X _ {2} \nu\right] & =0 \cr
    𝔼\left[u _ {2} \nu\right] & =0 .
    \end{aligned}
$$

Notice that $X _ {2}$ is uncorrelated with $\nu$. This is because $X _ {2}$ is correlated with $e$ only through $u _ {2}$, and $\nu$ is the error after $e$ has been projected orthogonal to $u _ {2}$.

If $u _ {2}$ were observed we could then estimate (12.59) by least squares. Since it is not observed we estimate it by the reduced-form residual $\widehat{u} _ {2 i}=X _ {2 i}-\widehat{\Gamma} _ {12}^{\prime} Z _ {1 i}-\widehat{\Gamma} _ {22}^{\prime} Z _ {2 i}$. Then the coefficients $\left(\beta _ {1}, \beta _ {2}, \alpha\right)$ can be estimated by least squares of $Y$ on $\left(X _ {1}, X _ {2}, \widehat{u} _ {2}\right)$. We can write this as

$$
    Y _ {i}=X _ {i}^{\prime} \widehat{\beta}+\widehat{u} _ {2 i}^{\prime} \widehat{\alpha}+\widehat{\nu} _ {i} \qquad (12.60)
$$

or in matrix notation as

$$
    𝒀=𝑿 \widehat{\beta}+\widehat{𝑼} _ {2} \widehat{\alpha}+\widehat{\boldsymbol{\nu}} .
$$

This turns out to be an alternative algebraic expression for the 2SLS estimator.

**Note (addendum).** Mathematical completion: Under `Assumption 12.1` together with $\Sigma _ {22} := 𝔼[u _ {2}u _ {2}^{\prime}] \gt 0$ (ruling out exact linear predictability of any component of $X _ {2}$ from $Z$), the population control-function coefficient $\alpha = \Sigma _ {22}^{-1}𝔼[u _ {2}e]$ in (12.59) is uniquely defined (`Theorem 2.9`), and the orthogonality conditions $𝔼[X _ {1}\nu] = 0$ and $𝔼[X _ {2}\nu] = 0$ follow purely from linear projection algebra without any conditional-distribution assumptions: since $X _ {1} = Z _ {1}$ is a subvector of $Z$ and $\nu = e - u _ {2}^{\prime}\alpha$, we have $𝔼[Z\nu] = 𝔼[Ze] - 𝔼[Zu _ {2}^{\prime}]\alpha = 0 - 0 = 0$ (hence $𝔼[X _ {1}\nu] = 0$) and $𝔼[X _ {2}\nu] = \Gamma _ {12}^{\prime}𝔼[Z _ {1}\nu] + \Gamma _ {22}^{\prime}𝔼[Z _ {2}\nu] + 𝔼[u _ {2}\nu] = 0 + 0 + 0 = 0$! Importantly, this pure-projection equivalence holds *specifically because (12.59) is linear in* $(X _ {1}, X _ {2}, u _ {2})$; in nonlinear or limited-dependent-variable control-function models (Rivers and Vuong (1988, Section 2); Imbens and Newey (2009, Theorem 1); Wooldridge (2015, Section 2)), replacing IV with a control function requires the much stronger conditional mean/independence assumptions $𝔼[e \mid X, Z] = 𝔼[e \mid u _ {2}]$ (or $e \perp Z \mid u _ {2}$) and functional-form linearity of $𝔼[e \mid u _ {2}] = u _ {2}^{\prime}\alpha$.

**Note.** Defines the population control function projection $e = u _ 2'\alpha + \nu$ in (12.59) and the two-step control function OLS regression $Y _ i = X _ i'\widehat{\beta} + \widehat{u} _ {2i}'\widehat{\alpha} + \widehat{\nu} _ i$ in (12.60). Section 12.28 Control Function Regression. Source passage: Ch_12/Ch_12.md, lines 1855-1899; manuscript p. 370.

**Note (references).** (1) Imbens, Guido W. and Whitney K. Newey (2009): “Identification and estimation of triangular simultaneous equations models without additivity,” *Econometrica*, 77, 1481-1512. · [DOI 10.3982/ecta7108](https://doi.org/10.3982/ecta7108) (2) Rivers, Douglas and Quang H. Vuong (1988): “Limited information estimators and exogeneity tests for simultaneous probit models,” *Journal of Econometrics*, 39, 347-366. · [DOI 10.1016/0304-4076(88)90063-2](https://doi.org/10.1016/0304-4076%2888%2990063-2) (3) Wooldridge, Jeffrey M. (2015): “Control function methods in applied econometrics,” *Journal of Human Resources*, 50, 420-445. · [DOI 10.3368/jhr.50.2.420](https://doi.org/10.3368/jhr.50.2.420)
