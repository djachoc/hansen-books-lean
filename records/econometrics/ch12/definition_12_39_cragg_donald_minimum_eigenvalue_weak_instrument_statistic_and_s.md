[Econometrics: records](../README.md) / [`ch12`](README.md)

### Definition (12.39 Cragg-Donald minimum-eigenvalue weak-instrument statistic and Stock-Yogo test)

**Depends on:** Definition (12.12 two-stage least squares estimator), Definition (12.12 projection-matrix and fitted-value representations of 2SLS), Definition (12.13 limited information maximum likelihood estimator), Definition (12.36 Staiger-Stock local-to-zero weak instrument specification)

**Statement.**
When there is more than one endogenous regressor $\left(k _ {2}\gt1\right)$ it is better to examine the reduced form as a system. Staiger and Stock (1997) and Stock and Yogo (2005) provided an analysis of this case and constructed a test for weak instruments. The theory is considerably more involved than the $k _ {2}=1$ case so we briefly summarize it here excluding many details, emphasizing their suggested methods.

The structural equation and reduced form equations are

$$
    \begin{aligned}
    & Y _ {1}=Z _ {1}^{\prime} \beta _ {1}+Y _ {2}^{\prime} \beta _ {2}+e \cr
    & Y _ {2}=\Gamma _ {12}^{\prime} Z _ {1}+\Gamma _ {22}^{\prime} Z _ {2}+u _ {2} .
    \end{aligned}
$$

As in the previous section we assume that the errors are conditionally homoskedastic.

Identification of $\beta _ {2}$ requires the matrix $\Gamma _ {22}$ to be full rank. A necessary condition is that each row of $\Gamma _ {22}^{\prime}$ is non-zero but this is not sufficient.

We focus on the size performance of the homoskedastic Wald statistic for the 2SLS estimator of $\beta _ {2}$. For simplicity assume that the variance of $e$ is known and normalized to one. Using representation (12.32), the Wald statistic can be written as

$$
    W=𝒆^{\prime} \widetilde{𝒁} _ {2}\left(\widetilde{𝒁} _ {2}^{\prime} \widetilde{𝒁} _ {2}\right)^{-1} \widetilde{𝒁} _ {2}^{\prime} 𝒀 _ {2}\left(𝒀 _ {2}^{\prime} \widetilde{𝒁} _ {2}\left(\widetilde{𝒁} _ {2}^{\prime} \widetilde{𝒁} _ {2}\right)^{-1} \widetilde{𝒁} _ {2}^{\prime} 𝒀 _ {2}\right)^{-1}\left(𝒀 _ {2}^{\prime} \widetilde{𝒁} _ {2}\left(\widetilde{𝒁} _ {2}^{\prime} \widetilde{𝒁} _ {2}\right)^{-1} \widetilde{𝒁} _ {2}^{\prime} 𝒆\right)
$$

where $\widetilde{𝒁} _ {2}=\left(𝑰 _ {n}-𝑷 _ {1}\right) 𝒁 _ {2}$ and $𝑷 _ {1}=𝒁 _ {1}\left(𝒁 _ {1}^{\prime} 𝒁 _ {1}\right)^{-1} 𝒁 _ {1}^{\prime}$.

Recall from Section 12.36 that Stock and Staiger model the excluded instruments $Z _ {2}$ as weak by setting $\Gamma _ {22}=n^{-1 / 2} 𝑪$ for some matrix $𝑪$. In this framework we have the asymptotic distribution results

$$
    \frac{1}{n} \widetilde{𝒁} _ {2}^{\prime} \widetilde{𝒁} _ {2} \xrightarrow[p]{ } 𝑸=𝔼\left[Z _ {2} Z _ {2}^{\prime}\right]-𝔼\left[Z _ {2} Z _ {1}^{\prime}\right]\left(𝔼\left[Z _ {1} Z _ {1}^{\prime}\right]\right)^{-1} 𝔼\left[Z _ {1} Z _ {2}^{\prime}\right]
$$

and

$$
    \frac{1}{\sqrt{n}} \widetilde{𝒁} _ {2}^{\prime} 𝒆 \underset{d}{\longrightarrow} 𝑸^{1 / 2} \xi _ {0}
$$

where $\xi _ {0}$ is a matrix normal variate whose columns are independent $\mathrm{N}(0, 𝑰)$. Furthermore, setting $\Sigma=$ $𝔼\left[u _ {2} u _ {2}^{\prime}\right]$ and $\overline{𝑪}=𝑸^{1 / 2} 𝑪 \Sigma^{-1 / 2}$,

$$
    \frac{1}{\sqrt{n}} \widetilde{𝒁} _ {2}^{\prime} 𝒀 _ {2}=\frac{1}{n} \widetilde{𝒁} _ {2}^{\prime} \widetilde{𝒁} _ {2} 𝑪+\frac{1}{\sqrt{n}} \widetilde{𝒁} _ {2}^{\prime} 𝑼 _ {2} \underset{d}{\longrightarrow} 𝑸^{1 / 2} \overline{𝑪} \Sigma^{1 / 2}+𝑸^{1 / 2} \xi _ {2} \Sigma^{1 / 2}
$$

where $\xi _ {2}$ is a matrix normal variate whose columns are independent $\mathrm{N}(0, 𝑰)$. The variables $\xi _ {0}$ and $\xi _ {2}$ are correlated. Together we obtain the asymptotic distribution of the Wald statistic

$$
    W \underset{d}{\longrightarrow} S=\boldsymbol{\xi} _ {0}^{\prime}\left(\overline{𝑪}+\xi _ {2}\right)\left(\overline{𝑪}^{\prime} \overline{𝑪}\right)^{-1}\left(\overline{𝑪}+\xi _ {2}\right)^{\prime} \xi _ {0} .
$$

Using the spectral decomposition, $\overline{𝑪}^{\prime} \overline{𝑪}=𝑯^{\prime} \Lambda 𝑯$ where $𝑯^{\prime} 𝑯=𝑰$ and $\Lambda$ is diagonal. Thus we can write $S=\xi _ {0}^{\prime} \bar{\xi} _ {2} \Lambda^{-1} \bar{\xi} _ {2}^{\prime} \xi _ {0}$ where $\bar{\xi} _ {2}=\overline{𝑪} 𝑯^{\prime}+\xi _ {2} 𝑯^{\prime}$. The matrix $\xi^{\ast}=\left(\xi _ {0}, \bar{\xi} _ {2}\right)$ is multivariate normal, so $\xi^{\ast \prime} \xi^{\ast}$ has what is called a non-central Wishart distribution. It only depends on the matrix $\overline{𝑪}$ through $𝑯 \overline{𝑪}^{\prime} \overline{𝑪} 𝑯^{\prime}=\Lambda$ which are the eigenvalues of $\overline{𝑪}^{\prime} \overline{𝑪}$. Since $S$ is a function of $\xi^{\ast}$ only through $\bar{\xi} _ {2}^{\prime} \xi _ {0}$ we conclude that $S$ is a function of $\overline{𝑪}$ only through these eigenvalues.

This is a very quick derivation of a rather involved derivation but the conclusion drawn by Stock and Yogo is that the asymptotic distribution of the Wald statistic is non-standard and a function of the model parameters only through the eigenvalues of $\overline{𝑪}^{\prime} \overline{𝑪}$ and the correlations between the normal variates $\xi _ {0}$ and $\bar{\xi} _ {2}$. The worst-case can be summarized by the maximal correlation between $\xi _ {0}$ and $\bar{\xi} _ {2}$ and the smallest eigenvalue of $\overline{𝑪}^{\prime} \overline{𝑪}$. For convenience they rescale the latter by dividing by the number of endogenous variables. Define

$$
    𝑮=\overline{𝑪}^{\prime} \overline{𝑪} / k _ {2}=\Sigma^{-1 / 2} 𝑪^{\prime} 𝑸 𝑪 \Sigma^{-1 / 2} / k _ {2}
$$

and

$$
    g=\lambda _ {\min }(𝑮)=\lambda _ {\min }\left(\Sigma^{-1 / 2} 𝑪^{\prime} 𝑸 𝑪 \Sigma^{-1 / 2}\right) / k _ {2} .
$$

This can be estimated from the reduced-form regression

$$
    X _ {2 i}=\widehat{\Gamma} _ {12}^{\prime} Z _ {1 i}+\widehat{\Gamma} _ {22}^{\prime} Z _ {2 i}+\widehat{u} _ {2 i} .
$$

The estimator is

$$
    \begin{aligned}
    & \widehat{𝑮}=\widehat{\Sigma}^{-1 / 2} \widehat{\Gamma} _ {22}^{\prime}\left(\widetilde{𝒁} _ {2}^{\prime} \widetilde{𝒁} _ {2}\right) \widehat{\Gamma} _ {22} \widehat{\Sigma}^{-1 / 2} / k _ {2}=\widehat{\Sigma}^{-1 / 2}\left(𝑿 _ {2}^{\prime} \widetilde{𝒁} _ {2}\left(\widetilde{𝒁} _ {2}^{\prime} \widetilde{𝒁} _ {2}\right)^{-1} \widetilde{𝒁} _ {2}^{\prime} 𝑿 _ {2}\right) \widehat{\Sigma}^{-1 / 2} / k _ {2} \cr
    & \widehat{\Sigma}=\frac{1}{n-k} \sum _ {i=1}^{n} \widehat{u} _ {2 i} \widehat{u} _ {2 i}^{\prime} \cr
    & \widehat{g}=\lambda _ {\min }(\widehat{𝑮}) .
    \end{aligned}
$$

$\widehat{𝑮}$ is a matrix $F$-type statistic for the coefficient matrix $\widehat{\Gamma} _ {22}$.

The statistic $\widehat{g}$ was proposed by Cragg and Donald (1993) as a test for underidentification. Stock and Yogo (2005) use it as a test for weak instruments. Using simulation methods they determined critical values for $\widehat{g}$ similar to those for $k _ {2}=1$. For given size $r\gt0.05$ there is a critical value $c$ (reported in the table below) such that if $\widehat{g}\gt c$ then the 2SLS (or LIML) Wald statistic $W$ for $\widehat{\beta} _ {2}$ has asymptotic size bounded below $r$. On the other hand, if $\widehat{g} \leq c$ then we cannot bound the asymptotic size below $r$ and we cannot reject the hypothesis of weak instruments.

Critical values (calculated by simulation) are reported in their paper and posted on Motohiro Yogo's webpage. We report a subset for the case $k _ {2}=2$ in Table 12.5. The methods and theory applies to the cases $k _ {2}\gt2$ as well but those critical values have not been calculated. As for the $k _ {2}=1$ case the critical values for 2SLS are dramatically increasing in $\ell _ {2}$. Thus when the model is over-identified, we need a large value of $\widehat{g}$ to reject the hypothesis of weak instruments. This is a strong cautionary message to check the $\widehat{g}$ statistic in applications. Furthermore, the critical values for LIML are generally decreasing in $\ell _ {2}$ (except for $r=0.10$ where the critical values are increasing for large $\ell _ {2}$ ). This means that for over-identified models LIML inference is less sensitive to weak instruments than 2SLS and may be the preferred estimation method.

The Stock-Yogo test can be implemented in Stata using the command `estat firststage` after `ivregress 2sls` or `ivregres liml` if a standard (non-robust) covariance matrix has been specified (that is, without the '`,r`' option). Critical values which control for size are only available for $k _ {2} \leq 2$. For for $k _ {2}\gt2$ critical values which control for relative bias are reported.

Robust versions of the test have been proposed by Kleibergen and Paap (2006). These can be implemented in Stata using the downloadable command `ivreg2`.

Table 12.5: 5\% Critical Value for Weak Instruments, $k _ {2}=2$

| &nbsp; | Maximal Size $r$ | &nbsp; | &nbsp; | &nbsp; | &nbsp; | &nbsp; | &nbsp; | &nbsp; |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| &nbsp; | 2SLS | &nbsp; | &nbsp; | &nbsp; | LIML | &nbsp; | &nbsp; | &nbsp; |
| $\ell _ {2}$ | 0.10 | 0.15 | 0.20 | 0.25 | 0.10 | 0.15 | 0.20 | 0.25 |
| 2 | 7.0 | 4.6 | 3.9 | 3.6 | 7.0 | 4.6 | 3.9 | 3.6 |
| 3 | 13.4 | 8.2 | 6.4 | 5.4 | 5.4 | 3.8 | 3.3 | 3.1 |
| 4 | 16.9 | 9.9 | 7.5 | 6.3 | 4.7 | 3.4 | 3.0 | 2.8 |
| 5 | 19.4 | 11.2 | 8.4 | 6.9 | 4.3 | 3.1 | 2.8 | 2.6 |
| 6 | 21.7 | 12.3 | 9.1 | 7.4 | 4.1 | 2.9 | 2.6 | 2.5 |
| 7 | 23.7 | 13.3 | 9.8 | 7.9 | 3.9 | 2.8 | 2.5 | 2.4 |
| 8 | 25.6 | 14.3 | 10.4 | 8.4 | 3.8 | 2.7 | 2.4 | 2.3 |
| 9 | 27.5 | 15.2 | 11.0 | 8.8 | 3.7 | 2.7 | 2.4 | 2.2 |
| 10 | 29.3 | 16.2 | 11.6 | 9.3 | 3.6 | 2.6 | 2.3 | 2.1 |
| 15 | 38.0 | 20.6 | 14.6 | 11.6 | 3.5 | 2.4 | 2.1 | 2.0 |
| 20 | 46.6 | 25.0 | 17.6 | 13.8 | 3.6 | 2.4 | 2.0 | 1.9 |
| 25 | 55.1 | 29.3 | 20.6 | 16.1 | 3.6 | 2.4 | 1.97 | 1.8 |
| 30 | 63.5 | 33.6 | 23.5 | 18.3 | 4.1 | 2.4 | 1.95 | 1.7 |

Source: `https://sites.google.com/site/motohiroyogo/research/econometrics`.

**Referenced equations:**

$$
    \begin{aligned}
    \widehat{\beta} _ {2} & =\left(𝒀 _ {2}^{\prime} 𝑷 _ {2} 𝒀 _ {2}\right)^{-1}\left(𝒀 _ {2}^{\prime} 𝑷 _ {2} 𝒀 _ {1}\right) \cr
    & =\left(𝒀 _ {2}^{\prime} \widetilde{𝒁} _ {2}\left(\widetilde{𝒁} _ {2}^{\prime} \widetilde{𝒁} _ {2}\right)^{-1} \widetilde{𝒁} _ {2}^{\prime} 𝒀 _ {2}\right)^{-1}\left(𝒀 _ {2}^{\prime} \widetilde{𝒁} _ {2}\left(\widetilde{𝒁} _ {2}^{\prime} \widetilde{𝒁} _ {2}\right)^{-1} \widetilde{𝒁} _ {2}^{\prime} 𝒀 _ {1}\right) . \qquad (12.32)
    \end{aligned}
$$

**Note (printed slip).** In the motivational Wald-statistic display $W \xrightarrow{d} S$, the middle inverse prints $(\overline{𝑪}'\overline{𝑪})^{-1}$ (and $\Lambda^{-1}$ in the following paragraph) in place of $((\overline{𝑪} + \xi _ 2)'(\overline{𝑪} + \xi _ 2))^{-1}$ (and $(\bar{\xi} _ 2'\bar{\xi} _ 2)^{-1}$).

**Note (printed slip).** The Stata implementation paragraph prints `ivregres liml` (missing the final `s`); read `ivregress liml`.

**Note (addendum).** Mathematical completion: Three matrix-analytic details complete Section 12.39 (Cragg and Donald (1993, Section 3); Stock and Yogo (2005, Theorem 1)): (1) *Why individual first-stage* $F$ *statistics fail when* $k _ {2} \ge 2$: Identification requires $\mathop{\mathrm{rank}}\nolimits(\Gamma _ {22}) = k _ {2}$, i.e., $\lambda _ {\min}(\Sigma^{-1/2}\Gamma _ {22}^{\prime}𝑸\Gamma _ {22}\Sigma^{-1/2}) \gt 0$. Counterexample: for $k _ {2} = \ell _ {2} = 2$ with $𝑸 = 𝑰 _ {2}$, $\Sigma = 𝑰 _ {2}$, and $\Gamma _ {22} = \bigl(\substack{1\cr 1}\mkern4mu \substack{1\cr 1}\bigr)$ of rank ${1 \lt 2}$, each endogenous regressor has a strong individual first-stage $F$ statistic of order $O _ {p}(n) \to \infty$, yet $\beta _ {2}$ is completely unidentified because both endogenous regressors respond to the exact same linear combination $Z _ {21} + Z _ {22}$, which the Cragg–Donald minimum eigenvalue $g = \lambda _ {\min}(𝑮) = 0$ ($\widehat{g} = \lambda _ {\min}(\widehat{𝑮}) = O _ {p}(1)$ rather than $O _ {p}(n)$!) immediately detects (Sanderson and Windmeijer (2016, Section 2)). (2) *SVD invariance proof for the corrected Wald limit*: With the corrected middle inverse $((\overline{𝑪} + \xi _ {2})^{\prime}(\overline{𝑪} + \xi _ {2}))^{-1}$ in $S$ (see printed-slip note above), take the singular value decomposition $\overline{𝑪} = 𝑼𝑫𝑽^{\prime}$ (`Result (A.13 singular value decomposition)`; Horn and Johnson (2012, Theorem 2.6.3)) where $𝑼 \in O(\ell _ {2})$, $𝑽 \in O(k _ {2})$, and $𝑫 \in ℝ^{\ell _ {2} \times k _ {2}}$ has diagonal singular values $\sigma _ {1} \ge \dots \ge \sigma _ {k _ {2}} \ge 0$ ($\sigma _ {j}^{2} = \lambda _ {j}(\overline{𝑪}^{\prime}\overline{𝑪}){}$). Rotating $\widetilde{\xi} _ {0} := 𝑼^{\prime}\xi _ {0}$ and $\widetilde{\xi} _ {2} := 𝑼^{\prime}\xi _ {2}𝑽$ preserves the joint matrix-normal law (with correlation depending only on $𝑽^{\prime}\Sigma^{-1/2}\Sigma _ {2e}/\sigma _ {e}$) while transforming $S = \widetilde{\xi} _ {0}^{\prime}(𝑫 + \widetilde{\xi} _ {2})\big((𝑫 + \widetilde{\xi} _ {2})^{\prime}(𝑫 + \widetilde{\xi} _ {2})\big)^{-1}(𝑫 + \widetilde{\xi} _ {2})^{\prime}\widetilde{\xi} _ {0}$, which depends on $\overline{𝑪}$ *exclusively* through the eigenvalues $(\sigma _ {1}^{2}, \dots, \sigma _ {k _ {2}}^{2})$ of $\overline{𝑪}^{\prime}\overline{𝑪}$! (3) *Heteroskedasticity/clustering*: Like `Table 12.4`, `Table 12.5` requires conditional homoskedasticity; under heteroskedasticity or clustering, Kleibergen and Paap (2006, Theorem 1) construct a robust rank-test statistic (`rk` statistic) for underidentification $\mathop{\mathrm{rank}}\nolimits(\Gamma _ {22}) = k _ {2} - 1$, though Stock–Yogo weak-IV size critical values do not carry over without homoskedasticity.

**Note.** Defines the multivariate concentration matrix $𝑮$, minimum-eigenvalue strength parameter $g = \lambda _ {\min}(𝑮)$, Cragg-Donald (1993) minimum-eigenvalue statistic $\widehat{g} = \lambda _ {\min}(\widehat{𝑮})$, and Table 12.5 Stock-Yogo 5% critical values for $k _ 2 = 2$ (using $Y _ 2$ and $X _ 2$ interchangeably for the $k _ 2$ endogenous regressors). Section 12.39 Weak Instruments with $k _ {2}\gt1$. Source passage: Ch_12/Ch_12.md, lines 3205-3312; manuscript p. 399-401.

**Note (references).** (1) Cragg, John G. and Stephen G. Donald (1993): “Testing identifiability and specification in instrumental variable models,” *Econometric Theory*, 9, 222-240. · [DOI 10.1017/s0266466600007519](https://doi.org/10.1017/s0266466600007519) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (3) Kleibergen, Frank and Richard Paap (2006): “Generalized reduced rank tests using the singular value decomposition,” *Journal of Econometrics*, 133, 97-126. · [DOI 10.1016/j.jeconom.2005.02.011](https://doi.org/10.1016/j.jeconom.2005.02.011) (4) Sanderson, Eleanor and Frank Windmeijer (2016): “A weak instrument F-test in linear IV models with multiple endogenous variables,” *Journal of Econometrics*, 190, 212-221. · [DOI 10.1016/j.jeconom.2015.06.004](https://doi.org/10.1016/j.jeconom.2015.06.004) (5) Staiger, Douglas and James H. Stock (1997): “Instrumental variables regression with weak instruments,” *Econometrica,* 65, 557-586. · [DOI 10.2307/2171753](https://doi.org/10.2307/2171753) (6) Stock, James H. and Motohiro Yogo (2005): “Testing for weak instruments in linear IV regression,” in Donald W. K. Andrews and James H. Stock (editors), *Identification and Inference for Econometric Models: Essays in Honor of Thomas Rothenberg*, 80-108, Cambridge University Press. · [DOI 10.1017/cbo9780511614491.006](https://doi.org/10.1017/cbo9780511614491.006)
