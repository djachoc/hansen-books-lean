[Econometrics: records](../README.md) / [`examples_ch10`](README.md)

### Example (Section 10.4 jackknife standard errors)

**Depends on:** Example (Section 10.2 CPS wage regression), Definition (10.3 jackknife variance estimator)

**Statement.**
We illustrate by reporting the asymptotic and jackknife standard errors for the four parameter estimates given earlier. In Table 10.1 we report the actual values of the leave-one-out estimates for each of the twenty observations in the sample. The jackknife standard errors are calculated as the scaled square roots of the sample variances of these leave-one-out estimates and are reported in the second-to-last row. For comparison the asymptotic standard errors are reported in the final row.

For all estimates the jackknife and asymptotic standard errors are quite similar. This reinforces the credibility of both standard error estimates. The largest differences arise for $\widehat{\beta} _ {2}$ and $\widehat{\mu}$, whose jackknife standard errors are about 5\% larger than the asymptotic standard errors.

The take-away from our presentation is that the jackknife is a simple and flexible method for variance and standard error calculation. Circumventing technical asymptotic and exact calculations, the jackknife produces estimates which in many cases are similar to asymptotic delta-method counterparts. The jackknife is especially appealing in cases where asymptotic standard errors are not available or are difficult to calculate. They can also be used as a double-check on the reasonableness of asymptotic delta-method calculations.

In Stata, jackknife standard errors for coefficient estimates in many models are obtained by the `vce(jackknife)` option. For nonlinear functions of the coefficients or other estimators the `jackknife` command can be combined with any other command to obtain jackknife standard errors.

To illustrate, below we list the Stata commands which calculate the jackknife standard errors listed above. The first line is least squares estimation with standard errors calculated by the jackknife. The second line calculates the error variance estimate $\widehat{\sigma}^{2}$ with a jackknife standard error. The third line does the same for the estimate $\widehat{\mu}$.

**Stata Commands**

```stata
reg wage education if mbf12 == 1, vce(jackknife)
jackknife (e(rss)/e(N)): reg wage education if mbf12 == 1
jackknife exp(16*_b[education]+_b[_cons]+e(rss)/e(N)/2): ///
    reg wage education if mbf12 == 1
```

Table 10.1: Leave-one-out Estimators and Jackknife Standard Errors
| Observation | $\widehat{\beta} _ {1(-i)}$ | $\widehat{\beta} _ {2(-i)}$ | $\widehat{\sigma} _ {(-i)}^{2}$ | $\widehat{\mu} _ {(-i)}$ |
| :--- | :--- | :--- | :--- | :--- |
| 1 | 0.150 | 0.764 | 0.150 | 25.63 |
| 2 | 0.148 | 0.798 | 0.149 | 25.48 |
| 3 | 0.153 | 0.739 | 0.151 | 25.97 |
| 4 | 0.156 | 0.695 | 0.144 | 26.31 |
| 5 | 0.154 | 0.701 | 0.146 | 25.38 |
| 6 | 0.158 | 0.655 | 0.151 | 26.05 |
| 7 | 0.152 | 0.705 | 0.114 | 24.32 |
| 8 | 0.146 | 0.822 | 0.147 | 25.37 |
| 9 | 0.162 | 0.588 | 0.151 | 25.75 |
| 10 | 0.157 | 0.693 | 0.139 | 26.40 |
| 11 | 0.168 | 0.510 | 0.141 | 26.40 |
| 12 | 0.158 | 0.691 | 0.118 | 26.48 |
| 13 | 0.139 | 0.974 | 0.141 | 26.56 |
| 14 | 0.169 | 0.451 | 0.131 | 26.26 |
| 15 | 0.146 | 0.852 | 0.150 | 24.93 |
| 16 | 0.156 | 0.696 | 0.148 | 26.06 |
| 17 | 0.165 | 0.513 | 0.140 | 25.22 |
| 18 | 0.155 | 0.698 | 0.151 | 25.90 |
| 19 | 0.152 | 0.742 | 0.151 | 25.73 |
| 20 | 0.155 | 0.697 | 0.151 | 25.95 |
| $s^{\text {jack }}$ | 0.032 | 0.514 | 0.046 | 2.39 |
| $s^{\text {asy }}$ | 0.031 | 0.493 | 0.043 | 2.29 |

**Note (addendum).** Mathematical completion: Direct verification from the 20 leave-one-out rows of Table 10.1 via $s^{\mathrm{jack}}(\widehat{\theta}) = \left(\frac{19}{20}\sum _ {i=1}^{20}(\widehat{\theta} _ {(-i)} - \bar{\theta})^2\right)^{1/2}$ gives $s^{\mathrm{jack}}(\widehat{\beta} _ 1) = 0.0316 \simeq 0.032$, $s^{\mathrm{jack}}(\widehat{\beta} _ 2) = 0.5138 \simeq 0.514$, $s^{\mathrm{jack}}(\widehat{\sigma}^2) = 0.0458 \simeq 0.046$, and ${2.43}$ from the rounded 2-decimal $\widehat{\mu} _ {(-i)}$ column (${2.39}$ at machine precision), with the uniform ordering $s^{\mathrm{jack}} \gt s^{\mathrm{asy}}$ reflecting the $(1 - h _ {i i})^{-1}$ leverage inflation in `Result (10.3 jackknife and HC3)` and the Efron–Stein upward variance bias (Efron and Stein (1981, Theorem 2)). Note also that in the illustrative Stata code, the dependent variable `wage` stands for log wage ($\log(\mathit{wage})$ in Section 10.2), and `e(rss)/e(N)` computes the MLE divisor $n^{-1}\sum \widehat{e} _ i^2$ (`n-1` on each leave-one-out sample).

**Note.** Section 10.4 Example. Source passage: Ch_10/Ch_10.md, lines 181-224; manuscript p. 261-262.

**Note (references).** (1) Efron, B. and Stein, C. (1981). "The Jackknife Estimate of Variance." The Annals of Statistics, 9(3), 586-596. · [DOI 10.1214/aos/1176345462](https://doi.org/10.1214/aos/1176345462)
