[Econometrics: records](../README.md) / [`ch10`](README.md)

### Definition (10.1 bootstrap)

**Depends on:** Definition (10.1 resampling)

**Statement.**
The **bootstrap** is the distribution obtained by estimation on samples created by i.i.d. sampling with replacement from the dataset. (There are other variants of bootstrap sampling, including parametric sampling and residual sampling.) The bootstrap is commonly used for variance estimation, confidence interval construction, and hypothesis testing.

**Note (addendum).** Mathematical completion: Well-posedness of the i.i.d. nonparametric bootstrap requires that the sampling units resampled with replacement are at least approximately independent and identically distributed (or independent clusters resampled at the cluster level); if $(Y _ 1, \dots, Y _ n)$ is a strictly stationary dependent time series with nonzero autocovariances $\gamma _ j = \mathop{\mathrm{cov}}\nolimits(Y _ t, Y _ {t-j})$ for $j \ge 1$, naive i.i.d. observation resampling makes $Y _ 1^\ast, \dots, Y _ n^\ast$ conditionally independent with $\mathop{\mathrm{cov}}\nolimits^\ast(Y _ t^\ast, Y _ {t-j}^\ast) = 0$ for $j \neq 0$, so $n\mathop{\mathrm{var}}\nolimits^\ast(\bar{Y}^\ast) = \widehat{\gamma} _ 0 \xrightarrow{p} \gamma _ 0$ fails to capture the long-run variance $\omega^2 = \gamma _ 0 + 2\sum _ {j=1}^\infty \gamma _ j$ whenever $\sum _ {j=1}^\infty \gamma _ j \neq 0$; for weakly dependent time series one must instead use block resampling schemes such as the moving block bootstrap (Künsch (1989, Section 2)) or stationary bootstrap (Politis and Romano (1994, Theorem 1)) with block length $\ell _ n \to \infty$ and $\ell _ n / n \to 0$ (with MSE-optimal variance block rate $\ell _ n \asymp n^{1/3}$).

**Note.** Section 10.1 Introduction. Source passage: Ch_10/Ch_10.md, lines 16-16; manuscript p. 257.

**Note (references).** (1) Künsch, Hans R. (1989): “The jackknife and the bootstrap for general stationary observations,” *The Annals of Statistics*, 17, 1217-1241. · [DOI 10.1214/aos/1176347265](https://doi.org/10.1214/aos/1176347265) (2) Politis, Dimitris N. and Joseph P. Romano (1994): “The stationary bootstrap,” *Journal of the American Statistical Association*, 89, 1303-1313. · [DOI 10.1080/01621459.1994.10476870](https://doi.org/10.1080/01621459.1994.10476870)
