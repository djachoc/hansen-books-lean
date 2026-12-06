[Econometrics: records](../README.md) / [`ch12`](README.md)

### Procedure (12.38 Stock-Yogo first-stage F test for weak instruments)

**Depends on:** Definition (12.12 two-stage least squares estimator), Definition (12.13 limited information maximum likelihood estimator), Result (12.38 worst-case local-to-zero t-statistic distribution and noncentral chi-square tail probability)

**Statement.**
Table 12.4: 5\% Critical Value for Weak Instruments, $k _ {2}=1$

| &nbsp; | Maximal Size $r$ | &nbsp; | &nbsp; | &nbsp; | &nbsp; | &nbsp; | &nbsp; | &nbsp; |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| &nbsp; | 2SLS | &nbsp; | &nbsp; | &nbsp; | LIML | &nbsp; | &nbsp; | &nbsp; |
| $\ell _ {2}$ | 0.10 | 0.15 | 0.20 | 0.25 | 0.10 | 0.15 | 0.20 | 0.25 |
| 1 | 16.4 | 9.0 | 6.7 | 5.5 | 16.4 | 9.0 | 6.7 | 5.5 |
| 2 | 19.9 | 11.6 | 8.7 | 7.2 | 8.7 | 5.3 | 4.4 | 3.9 |
| 3 | 22.3 | 12.8 | 9.5 | 7.8 | 6.5 | 4.4 | 3.7 | 3.3 |
| 4 | 24.6 | 14.0 | 10.3 | 8.3 | 5.4 | 3.9 | 3.3 | 3.0 |
| 5 | 26.9 | 15.1 | 11.0 | 8.8 | 4.8 | 3.6 | 3.0 | 2.8 |
| 6 | 29.2 | 16.2 | 11.7 | 9.4 | 4.4 | 3.3 | 2.9 | 2.6 |
| 7 | 31.5 | 17.4 | 12.5 | 9.9 | 4.2 | 3.2 | 2.7 | 2.5 |
| 8 | 33.8 | 18.5 | 13.2 | 10.5 | 4.0 | 3.0 | 2.6 | 2.4 |
| 9 | 36.2 | 19.7 | 14.0 | 11.1 | 3.8 | 2.9 | 2.5 | 2.3 |
| 10 | 38.5 | 20.9 | 14.8 | 11.6 | 3.7 | 2.8 | 2.5 | 2.2 |
| 15 | 50.4 | 26.8 | 18.7 | 12.2 | 3.3 | 2.5 | 2.2 | 2.0 |
| 20 | 62.3 | 32.8 | 22.7 | 17.6 | 3.2 | 2.3 | 2.1 | 1.9 |
| 25 | 74.2 | 38.8 | 26.7 | 20.6 | 3.8 | 2.2 | 2.0 | 1.8 |
| 30 | 86.2 | 44.8 | 30.7 | 23.6 | 3.9 | 2.2 | 1.9 | 1.7 |

Source: `https://sites.google.com/site/motohiroyogo/research/econometrics`.

One striking feature about these critical values is that those for the 2SLS estimator are strongly increasing in $\ell _ {2}$ while those for the LIML estimator are decreasing in $\ell _ {2}$. This means that when the number of instruments $\ell _ {2}$ is large, 2SLS requires a much stronger reduced form (larger $\mu^{2}$ ) in order for inference to be reliable, but this is not the case for LIML. This is direct evidence that LIML inference is less sensitive to weak instruments than 2SLS. This makes a strong case for LIML over 2SLS, especially when $\ell _ {2}$ is large or the instruments are potentially weak.

We now summarize the recommended Staiger-Stock/Stock-Yogo procedure for $k _ {1} \geq 1, k _ {2}=1$, and $\ell _ {2} \geq 1$. The structural equation and reduced form equations are

$$
    \begin{aligned}
    & Y _ {1}=Z _ {1}^{\prime} \beta _ {1}+Y _ {2} \beta _ {2}+e \cr
    & Y _ {2}=Z _ {1}^{\prime} \gamma _ {1}+Z _ {2}^{\prime} \gamma _ {2}+u .
    \end{aligned}
$$

The structural equation is estimated by either 2SLS or LIML. Let F be the $F$ statistic for $ℍ _ {0}: \gamma _ {2}=0$ in the reduced form equation. Let $s\left(\widehat{\beta} _ {2}\right)$ be a standard error for $\beta _ {2}$ in the structural equation. The procedure is:

1. Compare F with the critical values $c$ in Table 12.4 with the row selected to match the number of excluded instruments $\ell _ {2}$ and the columns to match the estimation method (2SLS or LIML) and the desired size $r$.
2. If $\mathrm{F}\gt c$ then report the 2SLS or LIML estimates with conventional inference.

The Stock-Yogo test can be implemented in Stata using the command `estat firststage` after `ivregress 2sls` or `ivregres liml` if a standard (non-robust) covariance matrix has been specified (that is, without the '`,r`' option).

**Proof.**
The Stock-Yogo second step is to find a critical value for the first-stage $F$ statistic sufficient to reject the hypothesis that $ℍ _ {0}: \mu^{2}=\tau^{2}$ against $ℍ _ {1}: \mu^{2}\gt\tau^{2}$. We now describe this procedure.

They suggest testing $ℍ _ {0}: \mu^{2}=\tau^{2}$ at the 5\% size using the first stage $F$ statistic. If the $F$ statistic is small so that the test does not reject then we should be worried that the true value of $\mu^{2}$ is small and there is a weak instrument problem. On the other hand if the $F$ statistic is large so that the test rejects then we can have some confidence that the true value of $\mu^{2}$ is sufficiently large that the weak instrument problem is not too severe.

To implement the test we need to calculate an appropriate critical value. It should be calculated under the null hypothesis $ℍ _ {0}: \mu^{2}=\tau^{2}$. This is different from a conventional $F$ test which is calculated under $ℍ _ {0}: \mu^{2}=0$.

We start by calculating the asymptotic distribution of F. Since there is one regressor and one instrument in our simplified setting the first-stage $F$ statistic is the squared t-statistic from the reduced form. Given our previous calculations it has the asymptotic distribution

$$
    \mathrm{F}=\frac{\widehat{\gamma}^{2}}{s(\widehat{\gamma})^{2}}=\frac{\left(\sum _ {i=1}^{n} Z _ {i} X _ {i}\right)^{2}}{\left(\sum _ {i=1}^{n} \mkern0mu X _ {i}^{2}\right) \widehat{\sigma} _ {u}^{2}} \xrightarrow[d]{ }\left(\mu+\xi _ {2}\right)^{2} \sim \chi _ {1}^{2}\left(\mu^{2}\right) .
$$

This is a non-central chi-square distribution $G\left(u, \mu^{2}\right)$ with one degree of freedom and non-centrality parameter $\mu^{2}$.

To test $ℍ _ {0}: \mu^{2}=\tau^{2}$ against $ℍ _ {1}: \mu^{2}\gt\tau^{2}$ we reject for $\mathrm{F} \geq c$ where $c$ is selected so that the asymptotic rejection probability satisfies

$$
    ℙ\left[\mathrm{F} \geq c \mid \mu^{2}=\tau^{2}\right] \rightarrow ℙ\left[\chi _ {1}^{2}\left(\tau^{2}\right) \geq c\right]=1-G\left(c, \tau^{2}\right)=0.05
$$

for $\tau^{2}=1.70$, or equivalently $G(c, 1.7)=0.95$. This is found by inverting the non-central chi-square quantile function, e.g. the function $Q(p, d)$ which solves $G(Q(p, d), d)=p$. We find that $c=Q(0.95,1.7)=8.7$. In MATLAB, this can be computed by `ncx2inv(.95,1.7)`. Stock and Yogo (2005) report $c=9.0$ because they used $\tau^{2}=1.82$.

This means that if $\mathrm{F}\gt8.7$ we can reject $ℍ _ {0}: \mu^{2}=1.7$ against $ℍ _ {1}: \mu^{2}\gt1.7$ with an asymptotic 5\% test. In this context we should expect the IV estimator and tests to be reasonably well behaved. However, if $\mathrm{F}\lt8.7$ then we should be cautious about the IV estimator, confidence intervals, and tests. This finding led Staiger and Stock (1997) to propose the informal "rule of thumb" that the first stage $F$ statistic should exceed 10. Notice that F exceeding 8.7 (or 10) is equivalent to the reduced form t-statistic exceeding 2.94 (or 3.16), which is considerably larger than a conventional check if the t-statistic is "significant". Equivalently, the recommended rule-of-thumb for the case of a single instrument is to estimate the reduced form and verify that the t-statistic for exclusion of the instrumental variable exceeds 3 in absolute value.

Does the proposed procedure control the asymptotic size of a 2SLS test? The first step has asymptotic size bounded below $r$ (e.g. 15\%). The second step has asymptotic size 5\%. By the Bonferroni bound (see Section 9.20) the two steps together have asymptotic size bounded below $r+0.05$ (e.g. 20\%). We can thus call the Stock-Yogo procedure a rigorous test with asymptotic size $r+0.05$ (or 20\%).

**Note (printed slip).** In the proof, the first-stage $\mathrm{F}$ display prints $\sum _ {i=1}^n X _ i^2$ in the denominator instead of $\sum _ {i=1}^n Z _ i^2$, and the MATLAB quantile call `ncx2inv(.95,1.7)` omits the degrees-of-freedom argument `1` (read `ncx2inv(.95,1,1.7)`).

**Note (printed slip).** In the Stata implementation note at the end of the procedure, `ivregres liml` omits the final `s`; read `ivregress liml`.

**Note (addendum).** Mathematical completion: Three mathematical clarifications are essential when formalizing or applying the Stock and Yogo (2005) pretest (`Table 12.4`): (1) *General* $\ell _ {2} \ge 1$ *concentration limit*: In the partitioned model $Y _ {1} = Z _ {1}^{\prime}\beta _ {1} + Y _ {2}\beta _ {2} + e$, $Y _ {2} = Z _ {1}^{\prime}\gamma _ {1} + Z _ {2}^{\prime}\gamma _ {2n} + u$ with $\gamma _ {2n} = n^{-1/2}c$ ($c \in ℝ^{\ell _ {2}}$) and conditional homoskedasticity $𝔼[u^{2} \mid Z] = \sigma _ {u}^{2} \gt 0$, the homoskedastic first-stage $F$ statistic $\mathrm{F} := \frac{\widehat{\gamma} _ {2}^{\prime}(𝒁 _ {2}^{\prime}𝑴 _ {1}𝒁 _ {2})\widehat{\gamma} _ {2}/\ell _ {2}}{\widehat{\sigma} _ {u}^{2}}$ satisfies $\ell _ {2}\mathrm{F} \xrightarrow{d} \chi _ {\ell _ {2}}^{2}(\mu^{2})$ where $\mu^{2} := c^{\prime}𝑸 _ {\widetilde{Z} _ {2}\widetilde{Z} _ {2}}c/\sigma _ {u}^{2}$ is the total concentration parameter (Stock and Yogo (2005, Theorem 2); when $\ell _ {2} = 1$, $\mathrm{F} \xrightarrow{d} \chi _ {1}^{2}(\mu^{2})$ has asymptotic mean $1 + \mu^{2}$). (2) *Asymptotic size accounting and post-pretest conditioning caveat*: For a fixed parameter sequence $\mu^{2} \ge 0$, the combined event $\lbrace\mathrm{F} \gt c\rbrace \cap \lbrace\vert T\vert \gt 1.96\rbrace$ actually has unconditional asymptotic probability $\le \min\big(ℙ(\chi _ {\ell _ {2}}^{2}(\mu^{2})/\ell _ {2} \gt c),\thinspace \sup _ {\rho}ℙ(\vert S(\rho, \mu)\vert \gt 1.96)\big) \le \max(0.05, r) = r$ (since $\mu^{2} \mapsto ℙ(\chi _ {\ell _ {2}}^{2}(\mu^{2}) \gt \ell _ {2}c)$ is strictly increasing by stochastic dominance of noncentral $\chi^{2}$!); the Bonferroni bound $r + 0.05$ (`Section 9.20`, Stock and Yogo (2005, Section 2.4)) bounds the unconditional rejection rate of a *switching* rule that uses $\vert T\vert \gt 1.96$ when $\mathrm{F} \gt c$ and switches to a valid $\text{level-}r$ weak-IV-robust test when $\mathrm{F} \le c$ (whereas *conditional* on passing the pretest $\mathrm{F} \gt c$, $\mathrm{F}$ and $T$ are dependent when ${\rho \neq 0}$, so conditional size given $\lbrace\mathrm{F} \gt c\rbrace$ can still exceed $r$, Hall, Rudebusch, and Wilcox (1996, Section 3)!). (3) *Failure under heteroskedasticity/clustering and modern alternatives*: Stock–Yogo `Table 12.4` critical values strictly require **conditional homoskedasticity and serial/cluster independence** of $(e, u)$! Under heteroskedasticity or clustering (`Section 12.25`), comparing a robust Wald $F$ statistic to `Table 12.4` is invalid; for $k _ {2} = 1$, Montiel Olea and Pflueger (2013, Proposition 1) replace $\mathrm{F}$ with the *effective* $F$ *statistic* $F _ {\mathrm{eff}} := \widehat{\gamma} _ {2}^{\prime}\widehat{𝑸} _ {\widetilde{Z} _ {2}\widetilde{Z} _ {2}}\widehat{\gamma} _ {2}/\mathop{\mathrm{tr}}\nolimits(\widehat{𝑾} _ {\gamma _ {2}})$ (which equals the heteroskedasticity/cluster-robust first-stage $F$ when $\ell _ {2} = 1$), and for fully weak-IV-robust inference without pretesting one inverts the Anderson and Rubin (1949, Section 3) statistic $AR(\beta _ {2,0})$ (exact size $\alpha$ for any $\mu^{2} \ge 0$), Kleibergen (2002, Theorem 1) $K$-statistic, or Moreira (2003, Theorem 1) conditional likelihood ratio (CLR) test when $\ell _ {2} \gt 1$ (Andrews, Stock, and Sun (2019, Section 4)).

**Note.** The derivation of the noncentral $\chi _ 1^2(\mu^2)$ asymptotic distribution of the first-stage $\mathrm{F}$ statistic, its 95% quantile critical value, and the Bonferroni asymptotic size bound $r + 0.05$ precedes Table 12.4. Section 12.38 Testing for Weak Instruments. Source passage: Ch_12/Ch_12.md, lines 3095-3134; proof lines 3067-3091; manuscript p. 396-397.

**Note (references).** (1) Anderson, Theodore W. and H. Rubin (1949): “Estimation of the parameters of a single equation in a complete system of stochastic equations,” *The Annals of Mathematical Statistics*, 20, 46-63. · [DOI 10.1214/aoms/1177730090](https://doi.org/10.1214/aoms/1177730090) (2) Andrews, Isaiah, James H. Stock, and Liyang Sun (2019): “Weak instruments in instrumental variables regression: Theory and practice,” *Annual Review of Economics*, 11, 727-753. · [DOI 10.1146/annurev-economics-080218-025643](https://doi.org/10.1146/annurev-economics-080218-025643) (3) Hall, Alastair R., Glenn D. Rudebusch, and David W. Wilcox (1996): “Judging instrument relevance in instrumental variables estimation,” *International Economic Review*, 37, 283-298. · [DOI 10.2307/2527324](https://doi.org/10.2307/2527324) (4) Kleibergen, Frank (2002): “Pivotal statistics for testing structural parameters in instrumental variables regression,” *Econometrica*, 70, 1781-1803. · [DOI 10.1111/1468-0262.00353](https://doi.org/10.1111/1468-0262.00353) (5) Montiel Olea, José Luis and Carolin Pflueger (2013): “A robust test for weak instruments,” *Journal of Business and Economic Statistics*, 31, 358-369. · [DOI 10.1080/00401706.2013.806694](https://doi.org/10.1080/00401706.2013.806694) (6) Moreira, Marcelo J. (2003): “A conditional likelihood ratio test for structural models,” *Econometrica*, 71, 1027-1048. · [DOI 10.1111/1468-0262.00438](https://doi.org/10.1111/1468-0262.00438) (7) Staiger, Douglas and James H. Stock (1997): “Instrumental variables regression with weak instruments,” *Econometrica,* 65, 557-586. · [DOI 10.2307/2171753](https://doi.org/10.2307/2171753) (8) Stock, James H. and Motohiro Yogo (2005): “Testing for weak instruments in linear IV regression,” in Donald W. K. Andrews and James H. Stock (editors), *Identification and Inference for Econometric Models: Essays in Honor of Thomas Rothenberg*, 80-108, Cambridge University Press. · [DOI 10.1017/cbo9780511614491.006](https://doi.org/10.1017/cbo9780511614491.006)
