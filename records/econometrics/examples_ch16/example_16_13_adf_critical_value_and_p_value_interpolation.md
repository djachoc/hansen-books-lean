[Econometrics: records](../README.md) / [`examples_ch16`](README.md)

### Example (16.13 ADF critical value and p-value interpolation)

**Depends on:** Definition (16.13 Augmented Dickey-Fuller statistic), Theorem 16.14

**Statement.**
Asymptotic critical values are displayed in the first three columns of Table 16.1. The ADF is a one-sided hypothesis test so rejections occur when the test statistic is less than (more negative than) the critical value. For example, the 5\% critical value for the case of a fitted intercept is -2.86. This means that if the ADF t-ratio is more negative than -2.86 (for example $\mathrm{ADF}=-3.0$ ) then the test rejects the hypothesis of no unit root. But if the ADF t-ratio is greater than -2.86 (for example $\mathrm{ADF}=-2.0$ ) then the the test does not reject the hypothesis of a unit root.

We have argued that it is better to report asymptotic p-values rather than "accept/reject". For this calculation we need the asymptotic distribution function but this is not available in closed form. A simple approximation is interpolation of the critical values. For example, suppose $\mathrm{ADF}=-3.0$ with a fitted intercept. The two closest critical values are the 10\% (-3.13) and 15\% (-2.94). Linear interpolation between these values yields

$$
    p=\frac{0.10 \times(3.0-2.94)+0.15 \times(3.13-3.0)}{3.13-2.94}=0.13 .
$$

Thus the asymptotic p-value is approximately 13\%. Reporting a p-value instead of the "decision" of a test improves interpretation and communication.

Table 16.1: Unit Root Testing Critical Values
| &nbsp; | ADF | &nbsp; | &nbsp; | KPSS | &nbsp; |
| :--- | :--- | :--- | :--- | :--- | :--- |
| &nbsp; | No Intercept | Intercept | Trend | Intercept | Trend |
| 0.01\% | -3.92 | -4.69 | -5.21 | 1.598 | 0.430 |
| 0.1\% | -3.28 | -4.08 | -4.58 | 1.176 | 0.324 |
| 1\% | -2.56 | -3.43 | -3.95 | 0.744 | 0.218 |
| 2\% | -2.31 | -3.20 | -3.73 | 0.621 | 0.187 |
| 3\% | -2.15 | -3.06 | -3.60 | 0.550 | 0.169 |
| 4\% | -2.03 | -2.95 | -3.50 | 0.500 | 0.157 |
| 5\% | -1.94 | -2.86 | -3.41 | 0.462 | 0.148 |
| 7\% | -1.79 | -2.72 | -3.28 | 0.406 | 0.134 |
| 10\% | -1.62 | -2.57 | -3.13 | 0.348 | 0.119 |
| 15\% | -1.40 | -2.37 | -2.94 | 0.284 | 0.103 |
| 20\% | -1.23 | -2.22 | -2.79 | 0.241 | 0.091 |
| 30\% | -0.96 | -1.97 | -2.56 | 0.185 | 0.076 |
| 50\% | -0.50 | -1.57 | -2.18 | 0.119 | 0.056 |
| 70\% | 0.05 | -1.15 | -1.81 | 0.079 | 0.041 |
| 90\% | 0.89 | -0.44 | -1.24 | 0.046 | 0.028 |
| 99\% | 2.02 | 0.60 | -0.32 | 0.025 | 0.017 |

Source: Calculated by simulation from one million replications of samples of size $n=10,000$.

The ADF test with a fitted intercept can be implemented in Stata by the command `dfuller y, lags(q) regress`. For a fitted intercept and trend add the option `trend`. The number of lags "`q`" in the command is the number of first differences in (16.7), hence $q=p-1$ where $p$ is the autoregressive order. The `dfuller` command reports the estimated regression, the ADF statistic, asymptotic critical values, and approximate asymptotic p-value.

**Referenced equations:**

$$
    Y _ {t}=\rho Y _ {t-1}+\beta^{\prime} X _ {t-1}+e _ {t} \qquad (16.7)
$$

**Note (printed slip).** The critical-value illustration prints 'then the test rejects the hypothesis of no unit root'; since $ℍ _ 0$ is the unit root hypothesis ($\rho = 1$), read 'rejects the hypothesis of a unit root'.

**Note (printed slip).** The p-value interpolation example states 'suppose $\mathrm{ADF} = -3.0$ with a fitted intercept' while interpolating between the $10{\char"25}$ ($-3.13$) and $15{\char"25}$ ($-2.94$) critical values; in Table 16.1, $-3.13$ and $-2.94$ are the critical values for the Trend column (fitted intercept and linear trend), whereas the Intercept critical values bracketing $-3.0$ are $-3.06$ ($3{\char"25}$) and $-2.95$ ($4{\char"25}$).

**Note (addendum).** Mathematical completion: Writing $F _ {\xi}(x) := ℙ(\xi \le x)$ for the strictly increasing continuous CDF of the `Theorem 16.14` limit $\xi$ on $ℝ$, given adjacent tabulated quantiles $q _ {1} \lt x \lt q _ {2}$ with $F _ {\xi}(q _ {1}) = \alpha _ {1}$ and $F _ {\xi}(q _ {2}) = \alpha _ {2}$, affine secant interpolation of $F _ {\xi}$ on $[q _ {1}, q _ {2}]$ gives $\widehat{p}(x) = \alpha _ {1} + (\alpha _ {2} - \alpha _ {1})\frac{x - q _ {1}}{q _ {2} - q _ {1}} = \frac{\alpha _ {1}(q _ {2} - x) + \alpha _ {2}(x - q _ {1})}{q _ {2} - q _ {1}} = \frac{\alpha _ {1}(\vert x\vert - \vert q _ {2}\vert) + \alpha _ {2}(\vert q _ {1}\vert - \vert x\vert)}{\vert q _ {1}\vert - \vert q _ {2}\vert}$ when $q _ {1} \lt x \lt q _ {2} \lt 0$. Evaluating the displayed Trend-column numbers gives $\frac{0.10(0.06) + 0.15(0.13)}{0.19} = \frac{0.0255}{0.19} \approx 0.1342$ (rounded to ${0.13}$), whereas for $\mathrm{ADF} = -3.0$ in the *Intercept* column ($q _ {1} = -3.06$ at $\alpha _ {1} = 0.03$, $q _ {2} = -2.95$ at $\alpha _ {2} = 0.04$), the same formula yields $\widehat{p}(-3.0) = \frac{0.03(3.00 - 2.95) + 0.04(3.06 - 3.00)}{3.06 - 2.95} = \frac{0.0039}{0.11} \approx 0.0355$ ($3.5{\char"25}$, rejecting $ℍ _ {0}$ at the $5{\char"25}$ level!). Note that Stata's `dfuller` reports MacKinnon (1994, 1996) response-surface p-values rather than coarse table secants, and when comparing lags $q = p - 1$, all candidate $\mathop{\mathrm{AR}}\nolimits(p)$ regressions should be estimated on a common effective sample $t = p _ {\max} + 1, \dots, n$.

**Note.** Presents Table 16.1 (asymptotic ADF and KPSS critical values), linear p-value interpolation, and Stata implementation via `dfuller`. Section 16.13 Testing for a Unit Root. Source passage: Ch_16/Ch_16.md, lines 675-675, 681-687, 697-718, 732-732; manuscript p. 567-570.

**Note (references).** (1) MacKinnon, James G. (1994): “Approximate asymptotic distribution functions for unit-root and cointegration tests,” *Journal of Business and Economic Statistics*, 12, 167-176. · [DOI 10.1080/07350015.1994.10510005](https://doi.org/10.1080/07350015.1994.10510005) (2) MacKinnon, James G. (1996): “Numerical distribution functions for unit root and cointegration tests,” *Journal of Applied Econometrics*, 11, 601-618. · [DOI 10.1002/(sici)1099-1255(199611)11:6<601::aid-jae417>3.0.co;2-t](https://doi.org/10.1002/%28sici%291099-1255%28199611%2911:6%3C601::aid-jae417%3E3.0.co;2-t)
