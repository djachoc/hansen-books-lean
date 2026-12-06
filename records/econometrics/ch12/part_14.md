[Econometrics: records](../README.md) / [`ch12`](../ch12.md) / part 14 of 14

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

---

### Procedure (12.38 two-step confidence interval and p-value under a single weak instrument)

**Depends on:** Result (12.38 worst-case local-to-zero t-statistic distribution and noncentral chi-square tail probability), Procedure (12.38 Stock-Yogo first-stage F test for weak instruments)

**Statement.**
The augmented procedure suggested here, only for the $\ell _ {2}=1$ case, is

1. Find $\mu _ {L}^{2}$ which solves $G\left(\mathrm{\nobreakspace F}, \mu _ {L}^{2}\right)=0.95$. In MATLAB, the solution is `mu2` when `ncx2cdf(F,1,mu2)` returns `0.95`.
2. Find $c$ which solves $G\left(\mu _ {L}^{2} / 4+c \mu _ {L}, \mu _ {L}^{2} / 4\right)=0.95$. In MATLAB, the command is `c=(ncx2inv(.95,1,mu2/4)-mu2/4)/sqrt(mu2)`
3. Report the confidence interval $\widehat{\beta} _ {2} \pm c s\left(\widehat{\beta} _ {2}\right)$ for $\beta _ {2}$.
4. For the t statistic $T=\left(\widehat{\beta} _ {2}-\beta _ {2}\right) / s\left(\widehat{\beta} _ {2}\right)$ the asymptotic p-value is

$$
    p=1-G\left(\frac{\mu _ {L}^{2}}{4}+\vert T\vert \mu _ {L}, \frac{\mu _ {L}^{2}}{4}\right)+G\left(\frac{\mu _ {L}^{2}}{4}-\vert T\vert \mu _ {L}, \frac{\mu _ {L}^{2}}{4}\right)
$$

which is computed in MATLAB by `T1=mu2/4+abs(T)*sqrt(mu2); T2=mu2/4-abs(T)*sqrt(mu2);` and `p=1-ncx2cdf(T1,1,mu2/4)+ncx2cdf(T2,1,mu2/4)`.

**Referenced equations:**

$$
    \begin{aligned}
    ℙ\left[\left\vert S _ {1}\right\vert \geq x\right] & =ℙ\left[\chi _ {1}^{2}\left(\frac{\mu^{2}}{4}\right) \geq \frac{\mu^{2}}{4}+x \mu\right]+ℙ\left[\chi _ {1}^{2}\left(\frac{\mu^{2}}{4}\right) \leq \frac{\mu^{2}}{4}-x \mu\right] \cr
    & =1-G\left(\frac{\mu^{2}}{4}+x \mu, \frac{\mu^{2}}{4}\right)+G\left(\frac{\mu^{2}}{4}-x \mu, \frac{\mu^{2}}{4}\right) \qquad (12.84)
    \end{aligned}
$$

**Proof.**
A more substantive extension, which we now discuss, reverses the steps. Unfortunately this discussion will be limited to the case $\ell _ {2}=1$. First, use the reduced form $F$ statistic to find a one-sided confidence interval for $\mu^{2}$ of the form $\left[\mu _ {L}^{2}, \infty\right)$. Second, use the lower bound $\mu _ {L}^{2}$ to calculate a critical value $c$ for $S _ {1}$ such that the 2SLS test has asymptotic size bounded below 0.05. This produces better size control than the Stock-Yogo procedure and produces more informative confidence intervals for $\beta _ {2}$. We now describe the steps in detail.

The first goal is to find a one-sided confidence interval for $\mu^{2}$. This is found by test inversion. As we described earlier, for any $\tau^{2}$ we reject $ℍ _ {0}: \mu^{2}=\tau^{2}$ in favor of $ℍ _ {1}: \mu^{2}\gt\tau^{2}$ if $\mathrm{F}\gt c$ where $G\left(c, \tau^{2}\right)=0.95$. Equivalently, we reject if $G\left(\mathrm{\nobreakspace F}, \tau^{2}\right)\gt0.95$. By the test inversion principle an asymptotic 95\% confidence interval $\left[\mu _ {L}^{2}, \infty\right)$ is the set of all values of $\tau^{2}$ which are not rejected. Since $G\left(\mathrm{\nobreakspace F}, \tau^{2}\right) \geq 0.95$ for all $\tau^{2}$ in this set, the lower bound $\mu _ {L}^{2}$ satisfies $G\left(\mathrm{\nobreakspace F}, \mu _ {L}^{2}\right)=0.95$, and is found numerically. In MATLAB, the solution is `mu2` when `ncx2cdf(F,1,mu2)` returns `0.95`.

The second goal is to find the critical value $c$ such that $ℙ\left(\left\vert S _ {1}\right\vert \geq c\right)=0.05$ when $\mu^{2}=\mu _ {L}^{2}$. From (12.84) this is achieved when

$$
    1-G\left(\frac{\mu _ {L}^{2}}{4}+c \mu _ {L}, \frac{\mu _ {L}^{2}}{4}\right)+G\left(\frac{\mu _ {L}^{2}}{4}-c \mu _ {L}, \frac{\mu _ {L}^{2}}{4}\right)=0.05 . \qquad (12.85)
$$

This can be solved as

$$
    G\left(\frac{\mu _ {L}^{2}}{4}+c \mu _ {L}, \frac{\mu _ {L}^{2}}{4}\right)=0.95 .
$$

(The third term on the left-hand-side of (12.85) is zero for all solutions so can be ignored.) Using the non-central chi-square quantile function $Q(p, d)$, this $C$ equals

$$
    c=\frac{Q\left(0.95, \frac{\mu _ {L}^{2}}{4}\right)-\frac{\mu _ {L}^{2}}{4}}{\mu _ {L}} .
$$

For example, in MATLAB this is found as `c=(ncx2inv(.95,1,mu2/4)-mu2/4)/sqrt(mu2)`. 95\% confidence intervals for $\beta _ {2}$ are then calculated as $\widehat{\beta} _ {\mathrm{iv}} \pm c s\left(\widehat{\beta} _ {\mathrm{iv}}\right)$.

We can also calculate a p-value for the t-statistic $T$ for $\beta _ {2}$. This is

$$
    p=1-G\left(\frac{\mu _ {L}^{2}}{4}+\vert T\vert \mu _ {L}, \frac{\mu _ {L}^{2}}{4}\right)+G\left(\frac{\mu _ {L}^{2}}{4}-\vert T\vert \mu _ {L}, \frac{\mu _ {L}^{2}}{4}\right)
$$

where the third term equals zero if $\vert T\vert \geq \mu _ {L} / 4$. In MATLAB, for example, this can be calculated by the commands

```matlab
T1 = mu2/4 + abs(T) * sqrt(mu2);
T2 = mu2/4 - abs(T) * sqrt(mu2);
p = -ncx2cdf(T1,1,mu2/4) + ncx2cdf(T2,1,mu2/4);
```

These confidence intervals and p-values will be larger than the conventional intervals and p-values, reflecting the incorporation of information about the strength of the instruments through the first-stage $F$ statistic. Also, by the Bonferroni bound these tests have asymptotic size bounded below 10\% and the confidence intervals have asymptotic converage exceeding 90\%, unlike the Stock-Yogo method which has size of 20\% and coverage of 80\%.

**Note (printed slip).** In the proof, the third line of the standalone MATLAB block prints `p = -ncx2cdf(T1,1,mu2/4) + ncx2cdf(T2,1,mu2/4);`, omitting the leading `1` before `-ncx2cdf(...)` (step 4 of the procedure prints `p=1-ncx2cdf(T1,1,mu2/4)+ncx2cdf(T2,1,mu2/4)`).

**Note (addendum).** Mathematical completion: **Two critical boundary regimes** in Steps 1–2 must be specified explicitly for mathematical correctness and Lean 4 formalization: (1) *Small-*$F$ *regime* $\mathrm{F} \le \chi _ {1, 0.95}^{2} \approx 3.8415$: Because $\mu^{2} \mapsto G(\mathrm{F}, \mu^{2})$ is continuous and strictly decreasing from $G(\mathrm{F}, 0) = F _ {\chi _ {1}^{2}}(\mathrm{F})$ to ${0}$ as $\mu^{2} \to \infty$, Step 1's equation $G(\mathrm{F}, \mu _ {L}^{2}) = 0.95$ admits a positive root $\mu _ {L}^{2} \gt 0$ **if and only if $\mathrm{F} \gt \chi _ {1, 0.95}^{2} \approx 3.8415$**! Whenever $\mathrm{F} \le 3.8415$, $G(\mathrm{F}, \tau^{2}) \le G(\mathrm{F}, 0) \le 0.95$ for all $\tau^{2} \ge 0$, so $\tau^{2} = 0$ is not rejected ($\mu _ {L}^{2} = 0$), $c = +\infty$, Step 3 MUST return the entire real line $(-\infty, \infty)$, and Step 4 returns $p = 1$—consistent with the Gleser and Hwang (1987, Theorem 1) and Dufour (1997, Theorem 3.1) impossibility theorem proving that any confidence set with uniform asymptotic coverage $1 - \alpha$ across $\mu \in ℝ$ must have infinite length with probability at least $1 - \alpha$ at $\mu = 0$! (2) *Large-*$F$ *regime* $\mathrm{F} \gt 91.908$ ($\mu _ {L}^{2} \gt 63.084$*) where the third term of (12.85) is NON-ZERO*: Contrary to the parenthetical remark in the proof that 'The third term on the left-hand-side of (12.85) is zero for all solutions so can be ignored', $G(\frac{\mu _ {L}^{2}}{4} - c\mu _ {L}, \frac{\mu _ {L}^{2}}{4}) = 0$ holds if and only if $\frac{\mu _ {L}^{2}}{4} - c\mu _ {L} \le 0 \iff Q(0.95, \frac{\mu _ {L}^{2}}{4}) \le \frac{\mu _ {L}^{2}}{2}$, which holds **if and only if $0 \lt \mu _ {L}^{2} \le 63.084$ (equivalently $3.8415 \lt \mathrm{F} \le 91.908$)**! For strong instruments with $\mu _ {L}^{2} \gt 63.084$ ($\mathrm{F} \gt 91.908$), $\frac{\mu _ {L}^{2}}{4} - c\mu _ {L} \gt 0$, and solving Step 2's truncated equation $G(\frac{\mu _ {L}^{2}}{4} + c\mu _ {L}, \frac{\mu _ {L}^{2}}{4}) = 0.95$ yields $c = \frac{(\mu _ {L}/2 + z _ {0.95} + o(1))^{2} - \mu _ {L}^{2}/4}{\mu _ {L}} \to z _ {0.95} \approx 1.6449$ as $\mu _ {L} \to \infty$ (a *90%* two-sided normal interval!) rather than solving the full two-tailed equation (12.85), whose root converges properly to $z _ {0.975} \approx 1.9600$! (3) *Rigorous Bonferroni coverage proof*: With $\mu _ {L}^{2} := 0$ ($c := +\infty$) for $\mathrm{F} \le 3.8415$ and $c = c(\mu _ {L}^{2})$ solving the full equation (12.85) for $\mathrm{F} \gt 3.8415$, note that $\mu^{2} \mapsto c(\mu^{2})$ is strictly decreasing (since $\vert S _ {1}(\mu)\vert$ is stochastically decreasing in $\vert\mu\vert$); on the asymptotic $\text{probability-}{0.95}$ event $E _ {n} := \lbrace\mu _ {L}^{2} \le \mu^{2}\rbrace$, we have $c(\mu _ {L}^{2}) \ge c(\mu^{2})$, so $\limsup _ {n \to \infty}ℙ _ {\rho, \mu}(\beta _ {2} \notin \widehat{\beta} _ {2} \pm c(\mu _ {L}^{2})s(\widehat{\beta} _ {2})) \le \lim _ {n \to \infty}ℙ _ {\mu}(E _ {n}^{c}) + \lim _ {n \to \infty}ℙ _ {\rho, \mu}(\vert T\vert \gt c(\mu^{2})) \le 0.05 + 0.05 = 0.10$ (asymptotic coverage $\ge 90{\char"25}$; Lee, McCrary, Moreira, and Porter (2022, Theorem 1) eliminate the $5{\char"25}$ Bonferroni loss via their exact single-step $t F$ critical-value function!).

**Note.** The derivation inverting the first-stage noncentral chi-square CDF for $\mu _ L^2$ and solving (12.85) for the adjusted critical value and p-value precedes the four-step summary. Section 12.38 Testing for Weak Instruments. Source passage: Ch_12/Ch_12.md, lines 3180-3191; proof lines 3140-3178; manuscript p. 398.

**Note (references).** (1) Dufour, Jean-Marie (1997): “Some impossibility theorems in econometrics with applications to structural and dynamic models,” *Econometrica*, 65, 1365-1387. · [DOI 10.2307/2171740](https://doi.org/10.2307/2171740) (2) Gleser, Leon Jay and Jiunn Tzon Hwang (1987): “The nonexistence of 100(1 − α)% confidence sets of finite expected diameter in errors-in-variables and related models,” *The Annals of Statistics*, 15, 1351-1362. · [DOI 10.1214/aos/1176350597](https://doi.org/10.1214/aos/1176350597) (3) Lee, David S., Justin McCrary, Marcelo J. Moreira, and Jack Porter (2022): “Valid t-ratio inference for IV,” *American Economic Review*, 112, 3260-3290. · [DOI 10.1257/aer.20211063](https://doi.org/10.1257/aer.20211063)

---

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

---

[Previous part](part_13.md) · End of [`ch12`](../ch12.md)
