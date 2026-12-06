[Econometrics: records](../README.md) / [`ch12`](README.md)

### Definition (12.30 subset endogeneity Durbin-Wu-Hausman test)

**Depends on:** Definition (12.12 two-stage least squares estimator), Definition (12.29 control function Wald and F endogeneity tests)

**Statement.**
In some cases we may only wish to test the endogeneity of a subset of the variables. In the Card proximity example we may wish test the exogeneity of education separately from experience and its square. To execute a subset endogeneity test it is useful to partition the regressors into three groups so that the structural model is

$$
    \begin{aligned}
    Y & =X _ {1}^{\prime} \beta _ {1}+X _ {2}^{\prime} \beta _ {2}+X _ {3}^{\prime} \beta _ {3}+e \cr
    𝔼[Z e] & =0 .
    \end{aligned}
$$

As before, the instrument vector $Z$ includes $X _ {1}$. The vector $X _ {3}$ is treated as endogenous and $X _ {2}$ is treated as potentially endogenous. The hypothesis to test is that $X _ {2}$ is exogenous, or $ℍ _ {0}: 𝔼\left[X _ {2} e\right]=0$ against $ℍ _ {1}: 𝔼\left[X _ {2} e\right] \neq 0$.

Under homoskedasticity a straightfoward test can be constructed by the Durbin-Wu-Hausman principle. Under $ℍ _ {0}$ the appropriate estimator is 2SLS using the instruments $\left(Z, X _ {2}\right)$. Let this estimator of $\beta _ {2}$
be denoted $\widehat{\beta} _ {2}$. Under $ℍ _ {1}$ the appropriate estimator is 2SLS using the smaller instrument set $Z$. Let this estimator of $\beta _ {2}$ be denoted $\widetilde{\beta} _ {2}$. A Durbin-Wu-Hausman statistic for $ℍ _ {0}$ against $ℍ _ {1}$ is

$$
    T=\left(\widehat{\beta} _ {2}-\widetilde{\beta} _ {2}\right)^{\prime}\left(\widehat{\mathop{\mathrm{var}}\nolimits}\left[\widetilde{\beta} _ {2}\right]-\widehat{\mathop{\mathrm{var}}\nolimits}\left[\widehat{\beta} _ {2}\right]\right)^{-1}\left(\widehat{\beta} _ {2}-\widetilde{\beta} _ {2}\right) .
$$

The asymptotic distribution under $ℍ _ {0}$ is $\chi _ {k _ {2}}^{2}$ where $k _ {2}=\mathop{\mathrm{dim}}\nolimits\left(X _ {2}\right)$, so we reject the hypothesis that the variables $X _ {2}$ are exogenous if $T$ exceeds an upper critical value from the $\chi _ {k _ {2}}^{2}$ distribution.

Instead of using the Wald statistic one could use the $F$ version of the test by dividing by $k _ {2}$ and using the $F$ distribution for critical values. There is no finite sample justification for this modification, however, since $X _ {3}$ is endogenous under the null hypothesis.

**Note (addendum).** Mathematical completion: Precise asymptotic hypotheses for $T \xrightarrow{d} \chi _ {k _ {2}}^{2}$ under $ℍ _ {0} : 𝔼[X _ {2}e] = 0$ (with maintained $𝔼[Z e] = 0$) are i.i.d. observations satisfying finite fourth moments of $(Y, X _ {1}, X _ {2}, X _ {3}, Z)$, positive-definite expanded instrument covariance $𝔼[Z _ {+}Z _ {+}^{\prime}] \gt 0$ for $Z _ {+} := (Z^{\prime}, X _ {2}^{\prime})^{\prime}$ (ruling out exact linear predictability of any component of $X _ {2}$ from $Z$, i.e., $\Sigma _ {u _ {2}u _ {2}} \gt 0$), full-rank identification under the *smaller* instrument set $Z$ ($\mathop{\mathrm{rank}}\nolimits(𝔼[ZX^{\prime}]) = k _ {1} + k _ {2} + k _ {3}$, requiring $\ell \ge k _ {1} + k _ {2} + k _ {3}$; note this automatically implies $\mathop{\mathrm{rank}}\nolimits(𝔼[Z _ {+}X^{\prime}]) = k$ under $Z _ {+}$!), conditional homoskedasticity $𝔼[e^{2} \mid Z, X _ {2}] = \sigma^{2} \gt 0$, nonsingularity of the population $\beta _ {2}$-block of the asymptotic variance difference ($\mathop{\mathrm{plim}}\nolimits _ {n \to \infty} n\big([(𝑿^{\prime}𝑷 _ {𝒁}𝑿)^{-1}] _ {22} - [(𝑿^{\prime}𝑷 _ {𝒁 _ {+}}𝑿)^{-1}] _ {22}\big) \gt 0$), and use of a common consistent variance estimator $\widehat{\sigma}^{2}$ (e.g., from the unrestricted 2SLS residuals $\widetilde{e} _ {i} = Y _ {i} - X _ {i}^{\prime}\widetilde{\beta}$ or augmented control-function residuals) so that $\widehat{\mathop{\mathrm{var}}\nolimits}[\widetilde{\beta} _ {2}] - \widehat{\mathop{\mathrm{var}}\nolimits}[\widehat{\beta} _ {2}] = \widehat{\sigma}^{2}\big([(𝑿^{\prime}𝑷 _ {𝒁}𝑿)^{-1}] _ {22} - [(𝑿^{\prime}𝑷 _ {𝒁 _ {+}}𝑿)^{-1}] _ {22}\big)$ is guaranteed positive semidefinite in finite samples and strictly positive definite w.p.a. 1 (Hausman (1978, Section 2); Newey and McFadden (1994, Theorem 5.3)). **Heteroskedasticity-robust regression formulation** (Wooldridge (1995, Section 3)): Without homoskedasticity, regress $X _ {2}$ on $Z$ by OLS to obtain $\widehat{u} _ {2i} = X _ {2i} - \widehat{\Gamma} _ {2}^{\prime}Z _ {i}$, estimate the augmented equation $Y _ {i} = X _ {1i}^{\prime}\beta _ {1} + X _ {2i}^{\prime}\beta _ {2} + X _ {3i}^{\prime}\beta _ {3} + \widehat{u} _ {2i}^{\prime}\alpha _ {2} + \eta _ {i}$ by **2SLS** using the instrument vector $(Z _ {i}^{\prime}, X _ {2i}^{\prime})^{\prime}$ (equivalently $(Z _ {i}^{\prime}, X _ {2i}^{\prime}, \widehat{u} _ {2i}^{\prime})^{\prime}$), and compute the standard heteroskedasticity-robust 2SLS Wald statistic for $ℍ _ {0} : \alpha _ {2} = 0$ (under $\alpha _ {2} = 0$, first-step estimation of $\widehat{u} _ {2i}$ has zero asymptotic effect on $\sqrt{n}\widehat{\alpha} _ {2}$, yielding an asymptotically $\chi _ {k _ {2}}^{2}$ test under general heteroskedasticity!).

**Note.** Defines the homoskedastic Durbin-Wu-Hausman test (extending Result (12.29 Durbin-Wu-Hausman endogeneity statistic and equivalence to control function Wald statistic)) for exogeneity of a regressor subset $X _ 2$ while maintaining endogeneity of $X _ 3$, with asymptotic $\chi^2 _ {k _ 2}$ null distribution. Section 12.30 Subset Endogeneity Tests. Source passage: Ch_12/Ch_12.md, lines 2163-2183; manuscript p. 375-376.

**Note (references).** (1) Hausman, Jerry A. (1978): “Specification tests in econometrics,” *Econometrica*, 46, 1251-1271. · [DOI 10.2307/1913827](https://doi.org/10.2307/1913827) (2) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4) (3) Wooldridge, Jeffrey M. (1995): “Score diagnostics for linear models estimated by two stage least squares,” in *Advances in Econometrics and Quantitative Economics: Essays in Honor of Professor C. R. Rao*, G. S. Maddala, Peter C. B. Phillips, and T. N. Srinivasan (editors), 66-87. Blackwell. · [ISBN 1-55786-382-2](https://openlibrary.org/isbn/1557863822)
