[Econometrics: records](../README.md) / [`ch16`](README.md)

### Definition (16.19 cointegrating regression and Engle-Granger statistic)

**Depends on:** Definition 16.5, Definition (16.13 Augmented Dickey-Fuller statistic), Definition (16.18 VECM trend specifications)

**Statement.**
Partition $Y _ {t}=\left(Y _ {1 t}, Y _ {2 t}\right)$ and reparameterize $\beta$ as $(1,-\beta)$. Thus the first component of the cointegrating vector has been normalized to one (this requires that the true value is non-zero) and the remainder multiplied by -1. The coefficient of interest is $\beta$. Least squares is fit either to the equation

$$
    Y _ {1 t}=\mu+\beta^{\prime} Y _ {2 t}+u _ {1 t} \qquad (16.21)
$$

(for Trend Models 1 or 2) or to the equation

$$
    Y _ {1 t}=\mu+\theta t+\beta^{\prime} Y _ {2 t}+u _ {1 t} \qquad (16.22)
$$

(for Trend Models 3 or 4).

Define $u _ {2 t}=\Delta Y _ {2 t}, u _ {t}=\left(u _ {1 t}, u _ {2 t}^{\prime}\right)^{\prime}$, and the long-run covariance matrix $\Omega=\Sigma+\Lambda+\Lambda^{\prime}$ where $\Sigma=$ $𝔼\left[u _ {t} u _ {t-\ell}^{\prime}\right]$ and $\Lambda=\sum _ {\ell=1}^{\infty} 𝔼\left[u _ {t-\ell} u _ {t}^{\prime}\right]$. Partition the covariance matrices conformably with $Y$, e.g.

$$
    \Omega=\left[\begin{array}{ll}
    \Omega _ {11} & \Omega _ {12} \cr
    \Omega _ {21} & \Omega _ {22}
    \end{array}\right] .
$$

We are often interested in testing the hypothesis of no cointegration:

$$
    \begin{aligned}
    & ℍ _ {0}: r=0 \cr
    & ℍ _ {1}: r\gt0 .
    \end{aligned}
$$

When $\beta$ is unknown, Engle and Granger (1987) proposed testing the null hypothesis of no cointegration by applying the ADF test to the least squares residual $\widehat{u} _ {1 t}$ from either (16.21) or (16.22). The asymptotic null distribution is different from the Dickey-Fuller distribution since under $ℍ _ {0}$ the estimated regression is spurious so the least squares estimator is inconsistent. The asymptotic distribution of the statistic was worked out by Phillips and Ouliaris (1990) by combining the theory of spurious regression with Dickey-Fuller distribution theory. Let $\mathrm{EG} _ {p}$ denote the Engle-Granger ADF statistic with $p$ autoregressive lags in the ADF regression.

**Note (printed slip).** The variance definition before Theorem 16.19 prints $\Sigma = 𝔼[u _ t u _ {t-\ell}']$ with an unbound lag subscript $\ell$; read $\Sigma = 𝔼[u _ t u _ t']$.

**Note (addendum).** Mathematical completion: Here $Y _ {1t} \in ℝ$ is scalar and $Y _ {2t} \in ℝ^{m-1}$ ($m \ge 2$), so $\beta \in ℝ^{m-1}$ in (16.21)–(16.22) has $m - 1$ slope parameters (normalizing the first entry of the $m \times 1$ cointegrating vector $\widetilde{\beta} = (1, -\beta^{\prime})^{\prime}$ to ${1}$, which is valid *only* if the true cointegrating space has $\widetilde{\beta} _ {1} \ne 0$ and cointegrating rank $r = 1$; if $r \ge 2$, $\beta$ in (16.21) is under-identified without $r - 1$ further restrictions on $Y _ {2t}$!). For the partitioned long-run covariance $\Omega = \Sigma + \Lambda + \Lambda^{\prime}$ of $u _ {t} = (u _ {1t}, \Delta Y _ {2t}^{\prime})^{\prime}$ to be well-defined and finite under $ℍ _ {1}$, assume $u _ {t}$ is weakly stationary with $𝔼[u _ {t}] = 0$ (in (16.22), $\Delta Y _ {2t}$ is centered around its drift $𝔼[\Delta Y _ {2t}]$ so $u _ {2t} := \Delta Y _ {2t} - 𝔼[\Delta Y _ {2t}]$) and $\sum _ {\ell=-\infty}^{\infty}\Vert 𝔼[u _ {t}u _ {t-\ell}^{\prime}]\Vert \lt \infty$. In the Engle–Granger test, because $\widehat{u} _ {1t}$ from (16.21) or (16.22) already has zero sample mean (and zero sample trend in (16.22)), the second-stage ADF regression on $\widehat{u} _ {1t}$ is estimated *without* an intercept or time trend: $\Delta\widehat{u} _ {1t} = (\rho - 1)\widehat{u} _ {1,t-1} + \sum _ {j=1}^{p-1}\gamma _ {j}\Delta\widehat{u} _ {1,t-j} + \widehat{v} _ {t}$ (note $\mathrm{EG} _ {p}$ denotes the t-ratio on $\widehat{u} _ {1,t-1}$ in an $\mathop{\mathrm{AR}}\nolimits(p)$ residual model, i.e. $p - 1$ lagged differences $\Delta\widehat{u} _ {1,t-j}$).

**Note.** Defines the normalized single-equation cointegrating regressions $Y _ {1t} = \mu + \beta' Y _ {2t} + u _ {1t}$ (16.21) and $Y _ {1t} = \mu + \theta t + \beta' Y _ {2t} + u _ {1t}$ (16.22) for $r = 1$, the partitioned long-run covariance matrix $\Omega = \Sigma + \Lambda + \Lambda'$ of $u _ t = (u _ {1t}, \Delta Y _ {2t}')'$, the no-cointegration null $ℍ _ 0: r = 0$, and the residual-based Engle-Granger statistic $\mathrm{EG} _ p$. Section 16.19 Cointegrating Regression. Source passage: Ch_16/Ch_16.md, lines 1084-1105, 1125-1132, 1136-1136; manuscript p. 583-584.

**Note (references).** (1) Engle, Robert F. and Clive W. J. Granger (1987): “Co-integration and error correction: Representation, estimation and testing,” *Econometrica*, 55, 251-276. · [DOI 10.2307/1913236](https://doi.org/10.2307/1913236) (2) Phillips, Peter C. B. and Sam Ouliaris (1990): “Asymptotic properties of residual based tests for cointegration,” *Econometrica*, 58, 165-193. · [DOI 10.2307/2938339](https://doi.org/10.2307/2938339)
