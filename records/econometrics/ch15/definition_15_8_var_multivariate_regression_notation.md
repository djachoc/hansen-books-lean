[Econometrics: records](../README.md) / [`ch15`](README.md)

### Definition (15.8 VAR multivariate regression notation)

**Depends on:** Definition (15.2 vector autoregressive model)

**Statement.**
Define the $(m p+1) \times 1$ vector

$$
    X _ {t}=\left(\begin{array}{c}
    1 \cr
    Y _ {t-1} \cr
    Y _ {t-2} \cr
    \vdots \cr
    Y _ {t-p}
    \end{array}\right)
$$

and the $m \times(m p+1)$ matrix $𝑨^{\prime}=\left(a _ {0} \quad 𝑨 _ {1} \quad 𝑨 _ {2} \quad \cdots \quad 𝑨 _ {p}\right)$. Then the VAR system of equations can be written as

$$
    Y _ {t}=𝑨^{\prime} X _ {t}+e _ {t} . \qquad (15.5)
$$

This is a multivariate regression model. The error has covariance matrix

$$
    \Sigma=𝔼\left[e _ {t} e _ {t}^{\prime}\right] . \qquad (15.6)
$$

We can also write the coefficient matrix as $𝑨=\left(a _ {1} \quad a _ {2} \quad \cdots \quad a _ {m}\right)$ where $a _ {j}$ is the vector of coefficients for the $j^{t h}$ equation. Thus $Y _ {j t}=a _ {j}^{\prime} X _ {t}+e _ {j t}$.

In general, if $Y _ {t}$ is strictly stationary we can define the coefficient matrix $𝑨$ by linear projection.

$$
    𝑨=\left(𝔼\left[X _ {t} X _ {t}^{\prime}\right]\right)^{-1} 𝔼\left[X _ {t} Y _ {t}^{\prime}\right] .
$$

This holds whether or not $Y _ {t}$ is actually a VAR(p) process. By the properties of projection errors

$$
    𝔼\left[X _ {t} e _ {t}^{\prime}\right]=0 . \qquad (15.7)
$$

The projection coefficient matrix $𝑨$ is identified if $𝔼\left[X _ {t} X _ {t}^{\prime}\right]$ is invertible.

**Note (addendum).** Mathematical completion: Defining the linear projection matrix $𝑨 = (𝔼[X _ t X _ t^{\prime}])^{-1}𝔼[X _ t Y _ t^{\prime}]$ on a strictly stationary sequence $(Y _ t) _ {t \in ℤ}$ additionally requires finite second moments $𝔼\Vert Y _ t\Vert^2 \lt \infty$ (strict stationarity alone does not imply $𝔼\Vert X _ t X _ t^{\prime}\Vert \lt \infty$) and strict positive definiteness $𝑸 := 𝔼[X _ t X _ t^{\prime}] \gt 0$ (`Theorem 15.8`). Because each equation $j \in \lbrace1, \dots, m\rbrace$ shares the identical $(mp + 1) \times 1$ regressor vector $X _ t$, stacking $Y _ t = \bar{𝑿} _ t a + e _ t$ with $\bar{𝑿} _ t := 𝑰 _ m \otimes X _ t^{\prime}$ and $a := \mathop{\mathrm{vec}}\nolimits(𝑨)$ places (15.5) in the common-regressor systems framework of Chapter 11, and under covariance stationarity the centered slope blocks $[𝑨 _ 1, \dots, 𝑨 _ p]$ solve the multivariate Yule-Walker equations $\sum _ {\ell=1}^p 𝑨 _ {\ell}\boldsymbol{\Gamma} _ {k-\ell}^{\prime} = \boldsymbol{\Gamma} _ k$ ($k = 1, \dots, p$, where $\boldsymbol{\Gamma} _ h = \mathop{\mathrm{cov}}\nolimits(Y _ t, Y _ {t-h}){}$) with $a _ 0 = (𝑰 _ m - \sum _ {\ell=1}^p 𝑨 _ {\ell})𝔼[Y _ t]$ (Lütkepohl (2005, Section 2.1.4)).

**Note.** Section 15.8 Regression Notation. Source passage: Ch_15/Ch_15.md, lines 268-306; manuscript p. 518.

**Note (references).** (1) Lütkepohl, Helmut (2005): *New Introduction to Multiple Time Series Analysis*, Springer. · [DOI 10.1007/978-3-540-27752-1](https://doi.org/10.1007/978-3-540-27752-1)
