[Econometrics: records](../README.md) / [`ch14`](README.md)

### Procedure (14.37 test for omitted serial correlation in AR(p))

**Depends on:** Definition 14.7, Definition (14.25 AR(p) process and companion matrix), Definition (14.30 least squares estimator of AR(p) model), Definition (14.34 covariance matrix estimators for AR(p))

**Statement.**
Take the AR(p) model

$$
    Y _ {t}=\alpha _ {0}+\alpha _ {1} Y _ {t-1}+\alpha _ {2} Y _ {t-2}+\cdots+\alpha _ {p} Y _ {t-p}+u _ {t} . \qquad (14.52)
$$

The null hypothesis is that $u _ {t}$ is serially uncorrelated and the alternative hypothesis is that it is serially correlated. We can model the latter as a mean-zero autoregressive process

$$
    u _ {t}=\theta _ {1} u _ {t-1}+\cdots+\theta _ {q} u _ {t-q}+e _ {t} . \qquad (14.53)
$$

The hypothesis is

$$
    \begin{aligned}
    & ℍ _ {0}: \theta _ {1}=\cdots=\theta _ {q}=0 \cr
    & ℍ _ {1}: \theta _ {j} \neq 0 \text { for some } j \geq 1 .
    \end{aligned}
$$

Thus testing the null hypothesis of an AR(p) (14.52) against the alternative that the error is an AR(1) is equivalent to testing an AR(p) against an AR(p+1). The latter test is implemented as a t test on the coefficient on $Y _ {t-p-1}$.

More generally, testing the null hypothesis of an AR(p) (14.52) against the alternative that the error is an AR(q) is equivalent to testing that $Y _ {t}$ is an AR(p) against the alternative that $Y _ {t}$ is an AR(p+q). The latter test is implemented as a Wald (or F) test on the coefficients on $Y _ {t-p-1}, \ldots, Y _ {t-p-q}$. If the statistic is smaller than the critical values (or the p-value is larger than the significance level) then we reject the hypothesis that the AR(p) is correctly specified in favor of the alternative that there is omitted serial correlation. Otherwise we accept the hypothesis that the AR(p) model is correctly specified.

**Proof.**
An easier solution is to re-write (14.52)-(14.53) as a higher-order autoregression so that we can use a standard test statistic. To illustrate how this works take the case $q=1$. Take (14.52) and lag the equation once:

$$
    Y _ {t-1}=\alpha _ {0}+\alpha _ {1} Y _ {t-2}+\alpha _ {2} Y _ {t-3}+\cdots+\alpha _ {p} Y _ {t-p-1}+u _ {t-1} .
$$

Multiply this by $\theta _ {1}$ and subtract from (14.52) to find

$$
    \begin{aligned}
    Y _ {t}-\theta _ {1} Y _ {t-1} & =\alpha _ {0}+\alpha _ {1} Y _ {t-1}+\alpha _ {2} Y _ {t-2}+\cdots+\alpha _ {p} Y _ {t-p}+u _ {t} \cr
    & -\theta _ {1} \alpha _ {0}-\theta _ {1} \alpha _ {1} Y _ {t-2}-\theta _ {1} \alpha _ {2} Y _ {t-3}-\cdots-\theta _ {1} \alpha _ {p} Y _ {t-p-1}-\theta _ {1} u _ {t-1}
    \end{aligned}
$$

or

$$
    Y _ {t}=\alpha _ {0}\left(1-\theta _ {1}\right)+\left(\alpha _ {1}+\theta _ {1}\right) Y _ {t-1}+\left(\alpha _ {2}-\theta _ {1} \alpha _ {1}\right) Y _ {t-2}+\cdots-\theta _ {1} \alpha _ {p} Y _ {t-p-1}+e _ {t} .
$$

This is an AR(p+1). It simplifies to an AR(p) when $\theta _ {1}=0$. Thus $ℍ _ {0}$ is equivalent to the restriction that the coefficient on $Y _ {t-p-1}$ is zero.

Another way of deriving the test is as follows. Write (14.52) and (14.53) using lag operator notation $\alpha(\mathrm{L}) Y _ {t}=\alpha _ {0}+u _ {t}$ with $\theta(\mathrm{L}) u _ {t}=e _ {t}$. Applying the operator $\theta(\mathrm{L})$ to the first equation we obtain $\theta(\mathrm{L}) \alpha(\mathrm{L}) Y _ {t}=$ $\alpha _ {0}^{\ast}+e _ {t}$ where $\alpha _ {0}^{\ast}=\theta(1) \alpha _ {0}$. The product $\theta(\mathrm{L}) \alpha(\mathrm{L})$ is a polynomial of order $p+q$ so $Y _ {t}$ is an AR(p+q).

**Note (printed slip).** The decision rule prints 'If the statistic is smaller than the critical values (or the p-value is larger than the significance level) then we reject the hypothesis ... Otherwise we accept'; reverse 'reject' and 'accept' (reject the null hypothesis of correct AR(p) specification when the Wald or F statistic exceeds the critical value, or equivalently when the p-value is smaller than the significance level).

**Note (addendum).** Mathematical completion: Augmenting the $\mathop{\mathrm{AR}}\nolimits(p)$ model to an $\mathop{\mathrm{AR}}\nolimits(p + m)$ regression $Y _ t = \alpha _ 0 + \sum _ {j=1}^{p+m} \alpha _ j Y _ {t-j} + u _ t$ and computing the heteroskedasticity-robust Wald statistic $W$ (or $F = W/m$) for $ℍ _ 0 : \alpha _ {p+1} = \cdots = \alpha _ {p+m} = 0$ has an exact asymptotic $\chi _ m^2$ null distribution by `Theorem 14.30` and `Theorem 14.33` whenever $(Y _ t)$ is a causal stationary ergodic $\mathop{\mathrm{AR}}\nolimits(p)$ process with MDS innovations $𝔼[e _ t \mid ℱ _ {t-1}] = 0$, $𝔼[Y _ t^4] \lt \infty$, and $𝔼[X _ {t,p+m}X _ {t,p+m}' e _ t^2] \gt 0$ (where $X _ {t,p+m} := (1, Y _ {t-1}, \dots, Y _ {t-p-m})'$). Crucially, as proved by Durbin (1970), Breusch (1978), and Godfrey (1978), one CANNOT validly test serial correlation in $\mathop{\mathrm{AR}}\nolimits(p)$ residuals $\widehat{e} _ t$ by regressing $\widehat{e} _ t$ on $(\widehat{e} _ {t-1}, \dots, \widehat{e} _ {t-m})$ alone without also including the $\mathop{\mathrm{AR}}\nolimits(p)$ regressors $(1, Y _ {t-1}, \dots, Y _ {t-p})$, because $\widehat{e} _ t = e _ t - X _ t'(\widehat{\alpha} - \alpha)$ contains estimation error $\sqrt{n}(\widehat{\alpha} - \alpha)$ that is correlated with lagged residuals $\widehat{e} _ {t-j}$ ($X _ {t-j}$ is not orthogonal to $Y _ {t-1}, \dots, Y _ {t-p}$!), shrinking the asymptotic variance of $n^{-1/2}\sum _ t \widehat{e} _ t \widehat{e} _ {t-1}$ strictly below $\sigma^4$ (e.g., to $\sigma^4(1 - \alpha _ 1^2)$ in homoskedastic $\mathop{\mathrm{AR}}\nolimits(1){}$); lag augmentation (or the auxiliary regression in `Procedure (14.45 test for serial correlation in AR-DL models)`) automatically accounts for $\widehat{\alpha}$'s projection effect.

**Note.** Equivalence of the AR(p) model with AR(q) errors (14.52)-(14.53) to an AR(p+q) model with zero restrictions on the last q lags is derived in Section 14.37 both by lagging and subtracting (for q=1) and by multiplying lag polynomials. Section 14.37 Testing for Omitted Serial Correlation. Source passage: Ch_14/Ch_14.md, lines 1605-1624, 1651-1653; proof lines 1628-1649, 1655-1655; manuscript p. 485-487.

**Note (references).** (1) Breusch, Trevor S. (1978): “Testing for autocorrelation in dynamic linear models,” *Australian Economic Papers*, 17, 334-355. · [DOI 10.1111/j.1467-8454.1978.tb00635.x](https://doi.org/10.1111/j.1467-8454.1978.tb00635.x) (2) Durbin, James (1970): “Testing for serial correlation in least-squares regression when some of the regressors are lagged dependent variables,” *Econometrica*, 38, 410-421. · [DOI 10.2307/1909547](https://doi.org/10.2307/1909547) (3) Godfrey, Leslie G. (1978): “Testing for higher order serial correlation in regression equations when the regressors include lagged dependent variables,” *Econometrica*, 46, 1303-1310. · [DOI 10.2307/1913830](https://doi.org/10.2307/1913830)
