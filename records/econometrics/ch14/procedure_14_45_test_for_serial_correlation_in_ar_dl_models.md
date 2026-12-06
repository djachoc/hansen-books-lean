[Econometrics: records](../README.md) / [`ch14`](README.md)

### Procedure (14.45 test for serial correlation in AR-DL models)

**Depends on:** Definition 14.7, Definition (14.41 static distributed lag and AR-DL models)

**Statement.**
Consider the problem of testing for omitted serial correlation in an AR-DL model such as

$$
    Y _ {t}=\alpha _ {0}+\alpha _ {1} Y _ {t-1}+\cdots+\alpha _ {p} Y _ {t-p}+\beta _ {1} Z _ {t-1}+\cdots+\beta _ {q} Z _ {t-q}+u _ {t} . \qquad (14.61)
$$

The null hypothesis is that $u _ {t}$ is serially uncorrelated and the alternative hypothesis is that it is serially correlated. We can model the latter as a mean-zero autoregressive process

$$
    u _ {t}=\theta _ {1} u _ {t-1}+\cdots+\theta _ {r} u _ {t-r}+e _ {t} . \qquad (14.62)
$$

The hypothesis is

$$
    \begin{aligned}
    & ℍ _ {0}: \theta _ {1}=\cdots=\theta _ {r}=0 \cr
    & ℍ _ {1}: \theta _ {j} \neq 0 \text { for some } j \geq 1 .
    \end{aligned}
$$

Thus we can implement a test of $ℍ _ {0}$ against $ℍ _ {1}$ by estimating an AR-DL model with $p+r$ and $q+r$ lags, and testing the exclusion of the final $r$ lags of $Y _ {t}$ and $Z _ {t}$. This test has a conventional asymptotic distribution so is simple to implement.

**Proof.**
The second approach is to combine equations (14.61)-(14.62) into a single model and execute the test as a restriction within this model. One way to make this combination is by using lag operator notation. Write (14.61)-(14.62) as

$$
    \begin{aligned}
    & \alpha(\mathrm{L}) Y _ {t}=\alpha _ {0}+\beta(\mathrm{L}) Z _ {t-1}+u _ {t} \cr
    & \theta(\mathrm{\nobreakspace L}) u _ {t}=e _ {t}
    \end{aligned}
$$

Applying the operator $\theta(\mathrm{L})$ to the first equation we obtain

$$
    \theta(\mathrm{L}) \alpha(\mathrm{L}) Y _ {t}=\theta(\mathrm{L}) \alpha _ {0}+\theta(\mathrm{L}) \beta(\mathrm{L}) Z _ {t-1}+\theta(\mathrm{L}) u _ {t}
$$

or

$$
    \alpha^{\ast}(\mathrm{\nobreakspace L}) Y _ {t}=\alpha _ {0}^{\ast}+\beta^{\ast}(\mathrm{\nobreakspace L}) Z _ {t-1}+e _ {t}
$$

where $\alpha^{\ast}(\mathrm{\nobreakspace L})$ is a $p+r$ order polynomial and $\beta^{\ast}(\mathrm{\nobreakspace L})$ is a $q+r$ order polynomial. The restriction $ℍ _ {0}$ is that these are $p$ and $q$ order polynomials.

**Note (addendum).** Mathematical completion: This auxiliary regression is a heteroskedasticity-robust version of the Breusch (1978) and Godfrey (1978) score / Lagrange-multiplier test (for robust regression-based versions see Wooldridge (1991) and Godfrey (1996)). Under $ℍ _ 0 : 𝔼[e _ t \mid ℱ _ {t-1}] = 0$ (where $ℱ _ {t-1}$ contains $X _ t = (1, Y _ {t-1}, \dots, Y _ {t-p}, Z _ {t-1}', \dots)$ and $e _ {t-1}, \dots$), write the OLS residual as $\widehat{e} _ t = e _ t - X _ t'(\widehat{\beta} - \beta)$. Expanding the auxiliary regression of $Y _ t$ on $(X _ t', \widehat{e} _ {t-1}, \dots, \widehat{e} _ {t-m})'$ (equivalently regressing $\widehat{e} _ t$ on $(X _ t', \widehat{e} _ {t-1}, \dots, \widehat{e} _ {t-m})'$ since $\widehat{e} _ t = Y _ t - X _ t'\widehat{\beta}$ differs only by shifting the $X _ t$-coefficient by $\widehat{\beta}$ without changing $\widehat{\gamma} = (\widehat{\gamma} _ 1, \dots, \widehat{\gamma} _ m)'$ or the residuals!), because $\sqrt{n}(\widehat{\beta} - \beta) = O _ p(1)$ and $(X _ t, e _ {t-1}, \dots, e _ {t-m})$ is stationary and ergodic with finite fourth moments, replacing $\widehat{e} _ {t-j}$ by $e _ {t-j}$ in the regressor matrix is $O _ p(n^{-1/2})$-negligible in the partitioned Gram matrix EXCEPT in the numerator $\frac{1}{\sqrt{n}}\sum _ t \widehat{e} _ {t-j}\widehat{e} _ t = \frac{1}{\sqrt{n}}\sum _ t e _ {t-j}e _ t - \big(\frac{1}{n}\sum _ t e _ {t-j}X _ t'\big)\sqrt{n}(\widehat{\beta} - \beta) + o _ p(1)$, where $𝔼[e _ {t-j}X _ t'] \ne 𝟎$ whenever $X _ t$ includes lagged dependent variables $Y _ {t-1}, \dots, Y _ {t-p}$ ($\mathop{\mathrm{cov}}\nolimits(e _ {t-1}, Y _ {t-1}) = \sigma^2 \ne 0$)! Including $X _ t$ in the auxiliary regression projects out $\frac{1}{n}\sum _ t \widehat{e} _ {t-j}X _ t'$ via FWL (`Theorem 3.4`) and makes the heteroskedasticity-robust Wald statistic for $\gamma _ 1 = \cdots = \gamma _ m = 0$ asymptotically $\chi _ m^2$ under conditional heteroskedasticity (`Theorem 14.35`, `Theorem 14.33`), provided $\mathop{\mathrm{var}}\nolimits _ {\mathrm{asym}}\big(n^{-1/2}\sum _ t (e _ {t,1:m} - \boldsymbol{\Pi}X _ t)e _ t\big) \gt 0$.

**Note.** Derived in Section 14.45 by applying the error lag polynomial theta(L) to the AR-DL equation (14.61) to obtain an AR-DL(p+r, q+r) specification. Section 14.45 Testing for Serial Correlation in Regression Models. Source passage: Ch_14/Ch_14.md, lines 2078-2097, 2123-2123; proof lines 2101-2122; manuscript p. 497.

**Note (references).** (1) Breusch, Trevor S. (1978): “Testing for autocorrelation in dynamic linear models,” *Australian Economic Papers*, 17, 334-355. · [DOI 10.1111/j.1467-8454.1978.tb00635.x](https://doi.org/10.1111/j.1467-8454.1978.tb00635.x) (2) Godfrey, Leslie G. (1978): “Testing for higher order serial correlation in regression equations when the regressors include lagged dependent variables,” *Econometrica*, 46, 1303-1310. · [DOI 10.2307/1913830](https://doi.org/10.2307/1913830) (3) Godfrey, Leslie G. (1996): “Misspecification tests and their uses in econometrics,” *Journal of Statistical Planning and Inference*, 49, 241-260. · [DOI 10.1016/0378-3758(95)00039-9](https://doi.org/10.1016/0378-3758%2895%2900039-9) (4) Wooldridge, Jeffrey M. (1991): “On the application of robust, regression-based diagnostics to models of conditional means and conditional variances,” *Journal of Econometrics*, 47, 5-46. · [DOI 10.1016/0304-4076(91)90076-P](https://doi.org/10.1016/0304-4076%2891%2990076-P)
