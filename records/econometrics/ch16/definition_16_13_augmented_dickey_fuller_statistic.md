[Econometrics: records](../README.md) / [`ch16`](README.md)

### Definition (16.13 Augmented Dickey-Fuller statistic)

**Depends on:** Definition (16.12 unit root AR(p) reparameterization)

**Statement.**
The asymptotic properties of the time series process change discontinuously at the unit root $\rho=$ $a _ {1}+\cdots+a _ {p}=1$. It is therefore of standard interest to test the hypothesis of a unit root. We typically express this as the test of $ℍ _ {0}: \rho=1$ against $ℍ _ {1}: \rho\lt1$. We typically view the test as one-sided as we are interested in the alternative hypothesis that the series is stationary (not that it is explosive).

The test for $ℍ _ {0}$ vs. $ℍ _ {1}$ is the t-statistic for $a _ {1}+\cdots+a _ {p}=1$ in the AR(p) model (16.6). This is identical to the t-statistic for $\rho=1$ in reparameterized form (16.7). Since the latter is a simple t-ratio this is the most convenient implementation. It is typically called the **Augmented Dickey-Fuller** statistic. It equals

$$
    \mathrm{ADF}=\frac{\widehat{\rho}-1}{s(\widehat{\rho})}
$$

where $s(\widehat{\rho})$ is a standard error for $\widehat{\rho}$. This t-ratio is typically calculated using a classical (homoskedastic) standard error, perhaps for historical reasons, and perhaps because the asymptotic distribution of ADF is invariant to conditional heteroskedasticity. The statistic is called the ADF statistic when the estimated model is an AR(p) model with $p\gt1$; it is typically called the Dickey-Fuller statistic if the estimated model is an AR(1).

**Referenced equations:**

$$
    Y _ {t}=a _ {1} Y _ {t-1}+\cdots+a _ {p} Y _ {t-p}+e _ {t} \qquad (16.6)
$$

$$
    Y _ {t}=\rho Y _ {t-1}+\beta^{\prime} X _ {t-1}+e _ {t} \qquad (16.7)
$$

**Note (addendum).** Mathematical completion: Because (16.7) is obtained from (16.6) by the invertible linear regressor transformation $W _ {t-1} = B^{\prime}Z _ {t-1}$ (augmented identically by deterministic regressors $d _ {t} \in \lbrace\emptyset, 1, (1, t)^{\prime}\rbrace$), OLS fitted values, residuals $\widehat{e} _ {t}$ ($t = p + 1, \dots, n$), residual variance $\widehat{\sigma}^{2} = \frac{1}{n - p - k _ {d}}\sum _ {t=p+1}^{n}\widehat{e} _ {t}^{2}$ ($k _ {d} = \dim(d _ {t}) \in \lbrace0, 1, 2\rbrace$), and the linear combination $\widehat{\rho} = \sum _ {j=1}^{p}\widehat{a} _ {j}$ together with its classical homoskedastic standard error $s(\widehat{\rho}) = \widehat{\sigma}\bigl[\bigl(\sum _ {t=p+1}^{n}\widetilde{Y} _ {t-1}^{2}\bigr)^{-1}\bigr]^{1/2}$ (where $\widetilde{Y} _ {t-1}$ is the sample projection residual of $Y _ {t-1}$ orthogonal to $(X _ {t-1}^{\prime}, d _ {t}^{\prime})^{\prime}$ by `Theorem 3.5`) are algebraically identical in (16.6) and (16.7) whenever the regressor Gram matrix is nonsingular ($n \gt 2p + k _ {d}$ and $\sigma^{2} \gt 0$ ensure nonsingularity w.p.a. 1). Notice that the alternative $ℍ _ {1} : \rho \lt 1$ is necessary for stationarity of (16.6) (since $1 - \sum _ {j=1}^{p}a _ {j} = 1 - \rho \gt 0$ is required for $1 - \sum _ {j=1}^{p}a _ {j}z^{j} \ne 0$ on $[0, 1]$), though full causal stationarity under $ℍ _ {1}$ requires all $p$ roots of $1 - \sum _ {j=1}^{p}a _ {j}z^{j} = 0$ to lie strictly outside the unit circle $\vert z\vert \le 1$.

**Note.** Defines the left-tailed unit root hypothesis test $ℍ _ 0: \rho = 1$ against $ℍ _ 1: \rho \lt 1$ and the Augmented Dickey-Fuller t-statistic $\mathrm{ADF} = (\widehat{\rho} - 1) / s(\widehat{\rho})$ computed with the classical homoskedastic standard error in regression (16.7) (with or without deterministic trend terms). Section 16.13 Testing for a Unit Root. Source passage: Ch_16/Ch_16.md, lines 649-657; manuscript p. 566-567.
