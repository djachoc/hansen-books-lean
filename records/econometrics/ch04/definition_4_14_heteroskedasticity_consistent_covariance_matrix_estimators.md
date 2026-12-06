[Econometrics: records](../README.md) / [`ch04`](README.md)

### Definition (4.14 heteroskedasticity-consistent covariance matrix estimators)

**Depends on:** Definition (4.10 standardized residuals), Definition (4.11 bias-corrected error variance estimator)

**Statement.**
Since the errors $e _ {i}^{2}$ are unobserved $\widehat{𝑽} _ {\widehat{\beta}}^{\text {ideal }}$ is not a feasible estimator. However, we can replace $e _ {i}^{2}$ with the squared residuals $\widehat{e} _ {i}^{2}$. Making this substitution we obtain the estimator

$$
    \widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC} 0}=\left(𝑿^{\prime} 𝑿\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \mkern0mu \widehat{e} _ {i}^{2}\right)\left(𝑿^{\prime} 𝑿\right)^{-1} . \qquad (4.36)
$$

The label "HC" refers to "heteroskedasticity-consistent". The label "HC0" refers to this being the baseline heteroskedasticity-consistent covariance matrix estimator.

We know, however, that $\widehat{e} _ {i}^{2}$ is biased towards zero (recall equation (4.27)). To estimate the variance $\sigma^{2}$ the unbiased estimator $s^{2}$ scales the moment estimator $\widehat{\sigma}^{2}$ by $n /(n-k)$. Making the same adjustment we obtain the estimator

$$
    \widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC} 1}=\left(\frac{n}{n-k}\right)\left(𝑿^{\prime} 𝑿\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \mkern0mu \widehat{e} _ {i}^{2}\right)\left(𝑿^{\prime} 𝑿\right)^{-1} . \qquad (4.37)
$$

While the scaling by $n /(n-k)$ is *ad hoc*, HC1 is often recommended over the unscaled HC0 estimator.

Alternatively, we could use the standardized residuals $\bar{e} _ {i}$ or the prediction errors $\widetilde{e} _ {i}$, yielding the "HC2" and "HC3" estimators

$$
    \begin{aligned}
    \widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC} 2} & =\left(𝑿^{\prime} 𝑿\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \mkern0mu \bar{e} _ {i}^{2}\right)\left(𝑿^{\prime} 𝑿\right)^{-1} \cr
    & =\left(𝑿^{\prime} 𝑿\right)^{-1}\left(\sum _ {i=1}^{n}\left(1-h _ {i i}\right)^{-1} X _ {i} X _ {i}^{\prime} \mkern0mu \widehat{e} _ {i}^{2}\right)\left(𝑿^{\prime} 𝑿\right)^{-1} \qquad (4.38)
    \end{aligned}
$$

and

$$
    \begin{aligned}
    \widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC} 3} & =\left(𝑿^{\prime} 𝑿\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \mkern0mu \widetilde{e} _ {i}^{2}\right)\left(𝑿^{\prime} 𝑿\right)^{-1} \cr
    & =\left(𝑿^{\prime} 𝑿\right)^{-1}\left(\sum _ {i=1}^{n}\left(1-h _ {i i}\right)^{-2} X _ {i} X _ {i}^{\prime} \mkern0mu \widehat{e} _ {i}^{2}\right)\left(𝑿^{\prime} 𝑿\right)^{-1} . \qquad (4.39)
    \end{aligned}
$$

The four estimators HC0, HC1, HC2, and HC3 are collectively called **robust**, **heteroskedasticity-consistent**, or **heteroskedasticity-robust** covariance matrix estimators. The HC0 estimator was first developed by Eicker (1963) and introduced to econometrics by White (1980) and is sometimes called the **Eicker-White** or **White** covariance matrix estimator. The degree-of-freedom adjustment in HC1 was recommended by Hinkley (1977) and is the default robust covariance matrix estimator implemented in Stata. It is implement by the ", `r`" option. In current applied econometric practice this is the most popular covariance matrix estimator. The HC2 estimator was introduced by Horn, Horn and Duncan (1975) and is implemented using the `vce(hc2)` option in Stata. The HC3 estimator was derived by MacKinnon and White (1985) from the jackknife principle (see Section 10.3), and by Andrews (1991a) based on the principle of leave-one-out cross-validation, and is implemented using the `vce(hc3)` option in Stata.

**Referenced equations:**

$$
    \mathop{\mathrm{var}}\nolimits\left[\widehat{e} _ {i} \mid 𝑿\right]=𝔼\left[\widehat{e} _ {i}^{2} \mid 𝑿\right]=\left(1-h _ {i i}\right) \sigma^{2} . \qquad (4.27)
$$

**Note (addendum).** Mathematical completion (existence conditions, jackknife equivalence of HC3, and high-dimensional leverage caveats): Exact domain hypotheses are: $\mathrm{HC0}$ (4.36) requires $n \ge k \ge 1$ and $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$; $\mathrm{HC1}$ (4.37) requires $n \gt k \ge 1$ and $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$; and $\mathrm{HC2}$ (4.38) and $\mathrm{HC3}$ (4.39) require $n \gt k \ge 1$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, and $\bar{h} = \max _ {1 \le i \le n} h _ {ii} \lt 1$ (equivalently $\mathop{\mathrm{rank}}\nolimits(𝑿 _ {(-i)}) = k$ for all $i$). All four estimators are symmetric positive semidefinite ($\ge 𝟎$) with rank equal to $\mathop{\mathrm{rank}}\nolimits(\sum _ {i : \widehat{e} _ {i} \ne 0} X _ {i}X _ {i}') \le \min(k, \vert\lbrace i : \widehat{e} _ {i} \ne 0\rbrace\vert)$. *Exact jackknife connection for* $\mathrm{HC3}$: By `Theorem 3.7` (3.43), $\widehat{\beta} - \widehat{\beta} _ {(-i)} = (𝑿'𝑿)^{-1}X _ {i}\widetilde{e} _ {i}$, so $\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC3}} = \sum _ {i=1}^{n}(\widehat{\beta} - \widehat{\beta} _ {(-i)})(\widehat{\beta} - \widehat{\beta} _ {(-i)})'$ is **algebraically identical** to the uncentered leave-one-out jackknife sum of outer products (Chesher and Jewitt (1987)), whereas the centered jackknife estimator of MacKinnon and White (1985) and Efron and Stein (1981, Section 1) is $\widehat{𝑽} _ {\mathrm{JK}} = \frac{n-1}{n}\sum _ {i=1}^{n}(\widehat{\beta} _ {(-i)} - \bar{\beta} _ {(\cdot)})(\widehat{\beta} _ {(-i)} - \bar{\beta} _ {(\cdot)})' = \frac{n-1}{n}\bigl[\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC3}} - n^{-1}(𝑿'𝑿)^{-1}(\sum _ {i=1}^{n}X _ {i}\widetilde{e} _ {i})(\sum _ {i=1}^{n}X _ {i}\widetilde{e} _ {i})'(𝑿'𝑿)^{-1}\bigr] \le \frac{n-1}{n}\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC3}}$. *High-dimensional leverage caveat*: Because $𝔼[\widehat{e} _ {i}^{2} \mid 𝑿] = (1 - 2h _ {ii})\sigma _ {i}^{2} + \sum _ {j=1}^{n}P _ {ij}^{2}\sigma _ {j}^{2}$ (`Result (4.10 conditional moments of residuals)`) and $n^{-1}\sum _ {i=1}^{n}h _ {ii} = k/n$ (`Theorem 3.6`), when $k/n$ is non-negligible and errors are heteroskedastic, all four estimators $\mathrm{HC0}\text{–}\mathrm{HC3}$ can be substantially biased and even inconsistent unless the Hadamard-square matrix $𝑴 \odot 𝑴 = (M _ {ij}^{2})$ is inverted directly via the $\mathrm{HCK}$ weights of Cattaneo, Jansson, and Newey (2018, Theorem 2) (requiring $\bar{h} \lt 1/2$ for guaranteed invertibility).

**Note.** The ideal estimator mentioned in the opening sentence uses the squared errors as described in the preceding paragraph of Section 4.14. The prediction errors come from (3.44)–(3.45). Section 4.14 Covariance Matrix Estimation Under Heteroskedasticity. Source passage: Ch_04/Ch_04.md, lines 860-894; manuscript p. 114.

**Note (references).** (1) Andrews, Donald W. K. (1991a): “Asymptotic normality of series estimators for nonparametric and semiparametric regression models,” *Econometrica*, 59, 307-345. · [DOI 10.2307/2938259](https://doi.org/10.2307/2938259) (2) Cattaneo, Matias D., Michael Jansson, and Whitney K. Newey (2018): “Inference in linear regression models with many covariates and heteroscedasticity,” *Journal of the American Statistical Association*, 113, 1350-1361. · [DOI 10.1080/01621459.2017.1328360](https://doi.org/10.1080/01621459.2017.1328360) (3) Chesher, Andrew and Ian Jewitt (1987): “The bias of a heteroskedasticity consistent covariance matrix estimator,” *Econometrica*, 55, 1217-1222. · [DOI 10.2307/1911269](https://doi.org/10.2307/1911269) (4) Efron, B. and Stein, C. (1981). "The Jackknife Estimate of Variance." The Annals of Statistics, 9(3), 586-596. · [DOI 10.1214/aos/1176345462](https://doi.org/10.1214/aos/1176345462) (5) Eicker, Friedhelm (1963): “Asymptotic normality and consistency of the least squares estimators for families of linear regressions,” *Annals of Mathematical Statistics*, 34, 447-456. · [DOI 10.1214/aoms/1177704156](https://doi.org/10.1214/aoms/1177704156) (6) Hinkley, David V. (1977): “Jackknifing in unbalanced situations,” *Technometrics*, 19, 285-292. · [DOI 10.1080/00401706.1977.10489550](https://doi.org/10.1080/00401706.1977.10489550) (7) Horn, S. D., R. A. Horn, and D. B. Duncan. (1975): “Estimating heteroscedastic variances in linear model,” *Journal of the American Statistical Association*, 70, 380-385. · [DOI 10.1080/01621459.1975.10479877](https://doi.org/10.1080/01621459.1975.10479877) (8) MacKinnon, James G. and Halbert White (1985): “Some heteroskedasticity-consistent covariance matrix estimators with improved finite sample properties,” *Journal of Econometrics*, 29, 305-325. · [DOI 10.1016/0304-4076(85)90158-7](https://doi.org/10.1016/0304-4076%2885%2990158-7) (9) White, Halbert (1980): “A heteroskedasticity-consistent covariance matrix estimator and a direct test for heteroskedasticity,” *Econometrica*, 48, 817-838. · [DOI 10.2307/1912934](https://doi.org/10.2307/1912934)
