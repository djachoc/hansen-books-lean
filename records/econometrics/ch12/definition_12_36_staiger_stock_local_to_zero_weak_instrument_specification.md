[Econometrics: records](../README.md) / [`ch12`](README.md)

### Definition (12.36 Staiger-Stock local-to-zero weak instrument specification)

**Depends on:** Definition (12.2 structural equation and endogeneity), Definition (12.7 linear reduced form and least squares estimators)

**Statement.**
To simplify the exposition we assume that there are no included exogenous variables (no $X _ {1}$ ) so we write $X _ {2}, Z _ {2}$, and $\beta _ {2}$ simply as $X, Z$, and $\beta$. The model is

$$
    \begin{aligned}
    & Y=X^{\prime} \beta+e \cr
    & X=\Gamma^{\prime} Z+u _ {2} .
    \end{aligned}
$$

Recall the reduced form error vector $u=\left(u _ {1}, u _ {2}\right)$ and its covariance matrix

$$
    𝔼\left[u u^{\prime}\right]=\Sigma=\left[\begin{array}{ll}
    \Sigma _ {11} & \Sigma _ {12} \cr
    \Sigma _ {21} & \Sigma _ {22}
    \end{array}\right] .
$$

Recall that the structural error is $e=u _ {1}-\beta^{\prime} u _ {2}=\gamma^{\prime} u$ where $\gamma=(1,-\beta)$ which has variance $𝔼\left[e^{2} \mid Z\right]=$ $\gamma^{\prime} \Sigma \gamma$. Also define the covariance $\Sigma _ {2 e}=𝔼\left[u _ {2} e \mid Z\right]=\Sigma _ {21}-\Sigma _ {22} \beta$.

In Section 12.35 we assumed complete identification failure in the sense that $\Gamma=0$. We now want to assume that identification does not completely fail but is weak in the sense that $\Gamma$ is small. A rich asymptotic distribution theory has been developed to understand this setting by modeling $\Gamma$ as "local-to-zero". The seminal contribution is Staiger and Stock (1997). The theory was extended to nonlinear GMM estimation by Stock and Wright (2000).

The technical device introduced by Staiger and Stock (1997) is to assume that the reduced form parameter is **local-to-zero**, specifically

$$
    \Gamma=n^{-1 / 2} 𝑪 \qquad (12.71)
$$

where $𝑪$ is a free matrix. The $n^{-1 / 2}$ scaling is picked because it provides just the right balance to allow a useful distribution theory. The local-to-zero assumption (12.71) is not meant to be taken literally but rather is meant to be a useful distributional approximation. The parameter $𝑪$ indexes the degree of identification. Larger $\Vert 𝑪\Vert$ implies stronger identification; smaller $\Vert 𝑪\Vert$ implies weaker identification.

**Note (addendum).** Mathematical completion: Rigorously, because $\Gamma = \Gamma _ {n} = n^{-1/2}𝑪$ in (12.71) depends on the sample size $n$, the Staiger and Stock (1997, Section 2.B) weak-instrument model is a **triangular array** of observables $(Y _ {ni}, X _ {ni}, Z _ {i}) _ {1 \le i \le n,\thinspace n \ge 1}$ generated from an $n$-invariant i.i.d. sequence $(u _ {1i}, u _ {2i}, Z _ {i}) _ {i \ge 1}$ (with $e _ {i} = u _ {1i} - u _ {2i}^{\prime}\beta$ also $n$-invariant!) via $X _ {ni} := n^{-1/2}𝑪^{\prime}Z _ {i} + u _ {2i} \in ℝ^{k}$ and $Y _ {ni} := X _ {ni}^{\prime}\beta + e _ {i} \in ℝ$, where $𝑪 \in ℝ^{\ell \times k}$ is a fixed matrix. Two minor notation points in the middle paragraph: write the column vector $\gamma := (1, -\beta^{\prime})^{\prime} \in ℝ^{1 + k}$ (printed $\gamma = (1, -\beta){}$), and note that writing $𝔼[e^{2} \mid Z] = \gamma^{\prime}\Sigma\gamma$ and $\Sigma _ {2e} = 𝔼[u _ {2}e \mid Z]$ implicitly assumes conditional homoskedasticity $𝔼[uu^{\prime} \mid Z] = \Sigma$, whereas `Theorem 12.18` actually holds under unconditional $\Sigma := 𝔼[uu^{\prime}] \gt 0$ and $\Sigma _ {2e} := 𝔼[u _ {2}e] = \Sigma _ {21} - \Sigma _ {22}\beta$ with general heteroskedastic score covariance $𝔼[uu^{\prime} \otimes ZZ^{\prime}]$!

**Note.** Defines the Staiger-Stock (1997) weak-instrument drift $\Gamma = n^{-1/2}𝑪$ in (12.71) for the model without included exogenous regressors, with reduced-form error covariance $\Sigma$ and $\Sigma _ {2e} = \Sigma _ {21} - \Sigma _ {22}\beta$. Section 12.36 Weak Instruments. Source passage: Ch_12/Ch_12.md, lines 2631-2659; manuscript p. 387.

**Note (references).** (1) Staiger, Douglas and James H. Stock (1997): “Instrumental variables regression with weak instruments,” *Econometrica,* 65, 557-586. · [DOI 10.2307/2171753](https://doi.org/10.2307/2171753) (2) Stock, James H. and Jonathan H. Wright (2000): “GMM with weak identification,” *Econometrica,* 68, 1055-1096. · [DOI 10.1111/1468-0262.00151](https://doi.org/10.1111/1468-0262.00151)
