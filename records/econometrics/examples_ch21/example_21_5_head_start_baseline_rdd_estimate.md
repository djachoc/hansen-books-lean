[Econometrics: records](../README.md) / [`examples_ch21`](README.md)

### Example (21.5 Head Start baseline RDD estimate)

**Depends on:** Example (21.2 Head Start application), Example (21.4 Head Start local linear CEF plot), Definition (21.5 asymptotic variance estimator and standard error for sharp RDD)

**Statement.**
Table 21.1: RDD Estimates of the Effect of Head Start Assistance on Childhood Mortality
| &nbsp; | Baseline | Covariates |
| :--- | :---: | :---: |
| $\widehat{\theta}$ | -1.51 | -1.56 |
| $s(\widehat{\theta})$ | (0.71) | (0.71) |
| \% Black | &nbsp; | 0.027 |
| $s\left(\widehat{\beta} _ {1}\right)$ | &nbsp; | (0.007) |
| \% Urban | &nbsp; | -0.0094 |
| $s\left(\widehat{\beta} _ {2}\right)$ | &nbsp; | (0.0046) |

To illustrate, Table 21.1 presents the RDD estimate of the Head Start treatment effect (the effect of grant-writing assistance on a county with poverty rate at the policy cut-off). This equals the vertical distance between the estimated CEFs from Figure 21.1(b). The point estimate is -1.51 with a standard error of 0.71. The t-statistic for a test of no effect has a p-value of 3\%, consistent with statistical significance at conventional levels. The estimated policy impact is large. It states that federal grant-writing assistance, and the resulting surge in spending on the Head Start program, led to a long-term decrease in targeted mortality by about 1.5 children per 100,000. Given that the estimated untreated mortality rate is 3.3 children per 100,000 at the cut-off this is a near 50\% decrease in the mortality rate.

**Note (addendum).** Mathematical completion: From $\widehat{\theta} = -1.51$ and $s(\widehat{\theta}) = 0.71$, the Wald $t$-ratio for $ℍ _ {0} : \bar{\theta} = 0$ is $T = -1.51/0.71 \approx -2.1268$, giving two-sided normal $p$-value $2(1 - \Phi(\vert T\vert)) \approx 0.0334$ ($\approx 3{\char"25}$). For the reported relative mortality reduction $\widehat{\theta}/\widehat{m}(c-) \approx -1.51/3.3 \approx -45.8{\char"25}$ (requiring $m(c-) \gt 0$), note that because $\widehat{m}(c+)$ and $\widehat{m}(c-)$ are asymptotically independent across the cut-off (`Result (21.5 asymptotic bias and variance of sharp RDD estimator)`), the Delta Method (`Theorem 6.8`) gives $\mathop{\mathrm{avar}}\nolimits(\widehat{\theta}/\widehat{m}(c-)) = \frac{\mathop{\mathrm{avar}}\nolimits(\widehat{m}(c+))}{m(c-)^{2}} + \frac{m(c+)^{2}\mathop{\mathrm{avar}}\nolimits(\widehat{m}(c-))}{m(c-)^{4}}$ rather than $s(\widehat{\theta})^{2}/m(c-)^{2}$, and asymptotic validity of the $p$-value at $h = 8$ relies on smoothing bias $\frac{h^{2}\sigma _ {K^{\ast}}^{2}}{2}(m^{\prime\prime}(c+) - m^{\prime\prime}(c-))$ being negligible relative to $s(\widehat{\theta})$.

**Note.** Table 21.1 also reports the Covariates column discussed in Section 21.7. Section 21.5 Inference. Source passage: Ch_21/Ch_21.md, lines 142-150, 153-153; manuscript p. 751.
