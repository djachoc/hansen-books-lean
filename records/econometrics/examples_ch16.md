<!-- Source: Hansen, Bruce E. (2022). Econometrics. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23589-9 — examples_ch16.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 12 entries (12 Example); 0 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xxiv + 1019 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Example (16.3 Beveridge-Nelson decomposition of MA(1) differences)

**Depends on:** Theorem 16.2

**Statement.**
As an example, take the MA(1) case $\Delta Y _ {t}=e _ {t}+\Theta _ {1} e _ {t-1}$. This has decomposition $\Delta Y _ {t}=\left(𝑰 _ {m}+\Theta _ {1}\right) e _ {t}-$ $\Theta _ {1}\left(e _ {t}-e _ {t-1}\right)$. In this case $U _ {t}=-\Theta _ {1} e _ {t}$.

**Note (addendum).** Mathematical completion: For $\Theta(z) = 𝑰 _ {m} + \Theta _ {1}z$ ($\Theta _ {0} = 𝑰 _ {m}$, $\Theta _ {\ell} = 0$ for ${\ell \ge 2}$), the Beveridge–Nelson formula (16.3)–(16.4) gives $\Theta(1) = 𝑰 _ {m} + \Theta _ {1}$, $\Theta _ {0}^{\ast} = -\sum _ {\ell=1}^{\infty}\Theta _ {\ell} = -\Theta _ {1}$, and $\Theta _ {j}^{\ast} = 0$ for all $j \ge 1$, trivially satisfying (16.1) ($\sum _ {j=0}^{\infty}\Vert\Theta _ {j}^{\ast}\Vert = \Vert\Theta _ {1}\Vert \lt \infty$). Summing $\Delta Y _ {t} = (𝑰 _ {m} + \Theta _ {1})e _ {t} - \Theta _ {1}(e _ {t} - e _ {t-1})$ from ${1}$ to $t$ yields the explicit levels decomposition $Y _ {t} = (𝑰 _ {m} + \Theta _ {1})\sum _ {i=1}^{t}e _ {i} - \Theta _ {1}e _ {t} + (Y _ {0} + \Theta _ {1}e _ {0})$ ($V _ {0} = Y _ {0} - U _ {0} = Y _ {0} + \Theta _ {1}e _ {0}$). Note that $Y _ {t}$ has a genuine non-degenerate permanent random-walk component if and only if $(𝑰 _ {m} + \Theta _ {1})\Sigma(𝑰 _ {m} + \Theta _ {1})^{\prime} \ne 0$ (in the scalar case with $\sigma^{2} \gt 0$, $\Theta _ {1} \ne -1$; at the non-invertible unit MA root $\Theta _ {1} = -1$, $\Theta(1) = 0$ so $S _ {t} \equiv 0$ and $\Delta Y _ {t} = \Delta e _ {t}$ is over-differenced `Definition (16.5 over-differenced process)`).

**Note.** Illustrates the Beveridge-Nelson decomposition explicitly for an $\mathop{\mathrm{MA}}\nolimits(1)$ difference process $\Delta Y _ t = e _ t + \Theta _ 1 e _ {t-1}$. Section 16.3 Beveridge-Nelson Decomposition. Source passage: Ch_16/Ch_16.md, lines 160-160; manuscript p. 553.

---

### Example (16.6 simulated random walk means and fitted trend)

**Depends on:** Result (16.6 sample mean and linear trend regression under a unit root)

**Statement.**
*[Figure 16.1: image not reproduced; see manuscript p. 556.]*

Figure 16.1: Random Walk with Fitted Mean, Sub-Sample Means, and Trend

To illustrate, Figure 16.1(a) displays a simulated random walk with $n=240$ observations. Also plotted is the sample mean $\bar{Y} _ {n}=-2.98$, along with the sub-sample means $\bar{Y} _ {1 n}=-0.75$ and $\bar{Y} _ {2 n}=-5.21$. As predicted, the mean and sub-sample means are large, variable, and uninformative regarding the population mean.

To illustrate, Figure 16.1(b) displays the random walk from panel (a) along with a fitted trend line. The fitted trend appears large and substantial. However it is purely random, a feature only of this specific realization, is uninformative about the underlying parameters, and is dangerously misleading for prediction.

**Note (addendum).** Mathematical completion: Notice the exact finite-sample identity $\bar{Y} _ {n} = \frac{1}{2}(\bar{Y} _ {1n} + \bar{Y} _ {2n})$ for even $n = 240$, which holds numerically here as $-2.98 = \frac{1}{2}(-0.75 + (-5.21))$. Under a zero-drift unit-variance random walk $Y _ {t} = \sum _ {i=1}^{t}e _ {i}$ ($e _ {i} \stackrel{\text{i.i.d.}}{\sim} (0, 1)$, $Y _ {0} = 0$), `Result (16.6 sample mean and linear trend regression under a unit root)` implies $\bar{Y} _ {n} \approx \sqrt{n}\int _ {0}^{1}W(r)\thinspace dr \sim \mathrm{N}(0, n/3)$ (for $n = 240$, $\mathop{\mathrm{sd}}\nolimits(\bar{Y} _ {n}) \approx \sqrt{80} \approx 8.94$, so $\bar{Y} _ {n} = -2.98$ is well within one standard deviation!), $\bar{Y} _ {2n} - \bar{Y} _ {1n} \approx \sqrt{n}\bigl(2\int _ {1/2}^{1}W - 2\int _ {0}^{1/2}W\bigr) \sim \mathrm{N}(0, 2n/3)$ ($\mathop{\mathrm{sd}}\nolimits(\bar{Y} _ {2n} - \bar{Y} _ {1n}) \approx \sqrt{160} \approx 12.65$, vs observed $-5.21 - (-0.75) = -4.46$), and the OLS slope $\widehat{\beta} _ {1}$ satisfies $n^{1/2}\widehat{\beta} _ {1} \xrightarrow{d} -6\int _ {0}^{1}W(r)\thinspace dr + 12\int _ {0}^{1}rW(r)\thinspace dr = \int _ {0}^{1}[-6(1 - u) + 6(1 - u^{2})]\thinspace dW(u) = 6\int _ {0}^{1}u(1 - u)\thinspace dW(u) \sim \mathrm{N}(0, 6/5)$, so $\widehat{\beta} _ {1} = O _ {p}(n^{-1/2})$ while the total fitted trend change $n\widehat{\beta} _ {1} \approx \mathrm{N}(0, \frac{6}{5}n)$ has standard deviation $\sqrt{288} \approx 16.97$ over $n = 240$ periods despite $\beta _ {1} = 0$!

**Note.** Illustrates on a simulated $n = 240$ random walk (Figure 16.1) how full-sample and half-sample means ($\bar{Y} _ n = -2.98$, $\bar{Y} _ {1n} = -0.75$, $\bar{Y} _ {2n} = -5.21$) and OLS linear trend lines appear large and variable despite zero drift. Section 16.6 Means, Local Means, and Trends. Source passage: Ch_16/Ch_16.md, lines 274-278, 327-327; manuscript p. 556-557.

---

### Example (16.7 detrended random walk)

**Depends on:** Definition (16.7 demeaned and detrended Brownian motions and Brownian bridge), Theorem 16.5, Example (16.6 simulated random walk means and fitted trend)

**Statement.**
To illustrate, Figure 16.2 displays two detrended versions of the series from Figure 16.1. Panel (a) shows the linear detrended series $Y _ {t}^{\ast}$. Panel (b) shows the first-difference detrended series $\widetilde{Y} _ {t}$. They are visually similar to one another and to Figure 16.1 except that the strong linear trend has been removed.

*[Figure 16.2: image not reproduced; see manuscript p. 559.]*

Figure 16.2: Detrended Random Walk

**Note (printed slip).** The description of Figure 16.2(a) prints 'linear detrended series $Y _ t^\ast$'; read $Y _ t^{\ast\ast}$, since $Y _ t^\ast$ denotes the demeaned series.

**Note (addendum).** Mathematical completion: Both detrended processes remain non-stationary $O _ {p}(n^{1/2})$ processes—neither detrending method converts a unit-root process into an $I(0)$ series! By `Theorem 16.5` and `Definition (16.7 demeaned and detrended Brownian motions and Brownian bridge)`, for unit-variance innovations ($n^{-1/2}Y _ {\lfloor nr \rfloor}^{\ast\ast} \xrightarrow{d} W^{\ast\ast}(r)$ and $n^{-1/2}\widetilde{Y} _ {\lfloor nr \rfloor} \xrightarrow{d} V(r){}$), the two limits differ at the sample boundaries and in integrated variance: $V(0) = V(1) = 0$ a.s. with $𝔼[\int _ {0}^{1}V(r)^{2}\thinspace dr] = \int _ {0}^{1}r(1 - r)\thinspace dr = \frac{1}{6}$, whereas OLS linear detrending minimizes the sample sum of squared residuals over all affine functions of $t$, achieving strictly smaller expected integrated squared residual $𝔼[\int _ {0}^{1}W^{\ast\ast}(r)^{2}\thinspace dr] = \frac{1}{15} \lt \frac{1}{6}$ while leaving nonzero boundary variances $\mathop{\mathrm{var}}\nolimits(W^{\ast\ast}(0)) = \mathop{\mathrm{var}}\nolimits(W^{\ast\ast}(1)) = \frac{2}{15}$.

**Note.** Compares OLS linear detrending and first-difference detrending visually on the simulated random walk from Figure 16.1. Section 16.7 Demeaning and Detrending. Source passage: Ch_16/Ch_16.md, lines 377-377, 383-385; manuscript p. 558-559.

---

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

---

### Example (16.13 macroeconomic unit root test applications)

**Depends on:** Definition (16.13 Augmented Dickey-Fuller statistic), Theorem 16.14, Example (16.13 ADF critical value and p-value interpolation)

**Statement.**
To illustrate application of the ADF test let's take the eight series displayed in Figures 14.1-14.2 using the variables measured in levels or log-levels. The variables and transformations are listed in Table 16.2. For six of the eight series (all but the interest and unemployment rates) we took the log transformation. We included an intercept and linear time trend in each regression and selected the autoregressive order by minimizing the AIC across AR(p) models with a linear time trend. For the quarterly series we examined AR(p) models up to $p=8$, for the monthly series up to $p=12$. The selected values of $p$ are shown in the table. The point estimate $\widehat{\rho}-1$, its standard error, the ADF t statistic, and its asymptotic p-value are shown. What we see is for for seven of the eight series (all but the unemployment rate) the p-values are far from the critical region indicating failure to reject the null hypothesis of a unit root. The p-value for the unemployment rate is 0.01, however, indicating rejection of a unit root. Overall, the results are consistent with the hypotheses that the unemployment rate is stationary and that the other seven variables are possibly (but not decisively) unit root processes.

The ADF test came into popularity in economics with a seminar paper by Nelson and Plosser (1982). These authors applied the ADF to a set of standard macroeconomic variables (similar to those in Table 16.2) and found that the unit root hypothesis could not be rejected in most series. This empirical finding had a substantial effect on applied economic time series. Before this paper the conventional wisdom was that economic series were stationary (possibly about linear time trends). After their work it became more accepted to assume that economic time series are better described as autoregressive unit root processes. Nelson and Plosser (1982) used this empirical finding to make a further and stronger claim. They argued that Keynesian macroeconomic models (which were standard at the time) imply that economic time series are stationary while real business cycle (RBC) models (which were new at the time) imply that economic time series are unit root processes. Nelson-Plosser argued that the empirical finding that the unit root tests do not reject was strong support for the RBC research program. Their argument was influential and was a factor motivating the rise of the RBC literature. With hindsight we can see that Nelson and Plosser (1982) made a fundamental error in this latter argument. The unit root behavior in RBC models is not inherent to their structure; rather it is a by-product of the assumptions on the technology process. (If exogenous technology is a unit root process or a stationary process then macroeconomic variables will also be unit root processes or stationary processes, respectively.) Similarly the stationary behavior of 1970s Keynesian models was not inherent to their structure but rather a by-product of assumptions about unobservables. Fundamentally, the unit root/stationary distinction says little about the RBC/Keynesian debate.

Table 16.2: Unit Root and KPSS Test Applications
| &nbsp; | $p$ | $\widehat{\rho}-1$ | ADF | p-value | $M$ | $\mathrm{KPSS} _ {2}$ | p-value |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| log(real GDP) | 3 | -0.017 (.009) | -1.8 | 0.71 | 18 | 0.23 | 0.01 |
| log(real consumption) | 4 | -0.029 (.012) | -2.4 | 0.37 | 18 | 0.113 | 0.12 |
| log(exchange rate) | 11 | -0.009 (.004) | -2.2 | 0.49 | 26 | 0.31 | ${\lt.01}$ |
| interest rate | 12 | -0.005 (.004) | -1.5 | 0.52 | 26 | 0.56 | ${\lt.01}$ |
| log(oil price) | 2 | -0.013 (.005) | -2.4 | 0.35 | 26 | 0.23 | ${\lt.01}$ |
| unemployment rate | 7 | -0.014 (.004) | -3.4 | 0.01 | 26 | 0.14 | 0.06 |
| $\log (\mathrm{CPI})$ | 11 | -0.001 (.001) | -1.0 | 0.95 | 26 | 0.55 | ${\lt.01}$ |
| log(stock price) | 6 | -0.010 (.004) | -2.2 | 0.47 | 26 | 0.30 | ${\lt.01}$ |

**Note (addendum).** Mathematical completion: Two econometric subtleties apply to AIC-selected ADF testing in Table 16.2: (1) *Information-criterion lag selection under a unit root*: When $Y _ {t} \sim I(1)$ follows a true $\mathop{\mathrm{AR}}\nolimits(p _ {0})$ ($p _ {0} \le p _ {\max}$, estimated on a common sample $t = p _ {\max} + 1, \dots, n$), Lütkepohl (2005, Proposition 8.1) and Paulsen (1984) prove that the unit root does *not* alter the penalty threshold for lag-order consistency—BIC and Hannan–Quinn remain consistent ($ℙ(\widehat{p} = p _ {0}) \to 1$), whereas AIC satisfies $\lim _ {n \to \infty}ℙ(\widehat{p} \lt p _ {0}) = 0$ and $\lim _ {n \to \infty}ℙ(\widehat{p} \gt p _ {0}) \gt 0$ (asymptotic upward overfitting within $[p _ {0}, p _ {\max}]$). Because overfitting finite extra lags $p \gt p _ {0}$ sets $\beta _ {p _ {0}+1} = \dots = \beta _ {p-1} = 0$ while preserving `Theorem 16.14`'s exact pivotal null distribution $\xi$, AIC's conservative lag choice avoids the severe size distortion caused by under-selecting $p \lt p _ {0}$ (though when $\Delta Y _ {t}$ has a strong negative MA root near $-1$, Ng and Perron (2001) recommend Modified AIC to prevent excessive size distortion). (2) *Table rounding*: Reported $\mathrm{ADF} = (\widehat{\rho} - 1)/s(\widehat{\rho})$ values reflect unrounded estimates (e.g., for interest rate, $-0.005/0.004 = -1.25$ vs $\mathrm{ADF} = -1.5$ from unrounded $\widehat{\rho} - 1 \approx -0.0054$, $s(\widehat{\rho}) \approx 0.0036$; also $-1.5$ in the Trend column of Table 16.1 lies between the $70{\char"25}$ ($-1.81$) and $90{\char"25}$ ($-1.24$) quantiles, so the printed p-value ${0.52}$ corresponds either to the Intercept distribution or a finite-sample/different lag specification).

**Note.** Applies AIC-selected ADF tests with intercept and linear trend to eight U.S. macroeconomic time series (Table 16.2), rejecting a unit root only for the unemployment rate ($p = 0.01$), and discusses the Nelson and Plosser (1982) debate. Section 16.13 Testing for a Unit Root. Source passage: Ch_16/Ch_16.md, lines 693-695, 720-730; manuscript p. 568-570.

**Note (references).** (1) Lütkepohl, Helmut (2005): *New Introduction to Multiple Time Series Analysis*, Springer. · [DOI 10.1007/978-3-540-27752-1](https://doi.org/10.1007/978-3-540-27752-1) (2) Nelson, Charles R, and Charles I. Plosser (1982): “Trends and random walks in macroeconomic time series: Some evidence and implications,” *Journal of Monetary Economics*, 10, 139-162. · [DOI 10.1016/0304-3932(82)90012-5](https://doi.org/10.1016/0304-3932%2882%2990012-5) (3) Ng, Serena and Pierre Perron (2001): “Lag length selection and the construction of unit root tests with good size and power,” *Econometrica*, 69, 1519-1554. · [DOI 10.1111/1468-0262.00256](https://doi.org/10.1111/1468-0262.00256) (4) Paulsen, Jostein (1984): “Order determination of multivariate autoregressive time series with unit roots,” *Journal of Time Series Analysis*, 5, 115-127. · [DOI 10.1111/j.1467-9892.1984.tb00381.x](https://doi.org/10.1111/j.1467-9892.1984.tb00381.x)

---

### Example (16.14 KPSS p-value interpolation and bandwidth rule)

**Depends on:** Definition (16.14 local level model and KPSS statistics), Theorem 16.15, Example (16.13 ADF critical value and p-value interpolation)

**Statement.**
Asymptotic critical values are displayed in the final two columns of Table 16.1. Rejections occur when the test statistic exceeds the critical value. For example, for a regression with fitted intercept and time trend, suppose that the statistic equals $\mathrm{KPSS} _ {2}=0.163$. This exceeds the 4\% critical value 0.157 but not the $3 {\char"25}$ critical value 0.169 . Thus the test rejects at the $4 {\char"25}$ but not the $3 {\char"25}$ level. An interpolated p-value is $3.5 {\char"25}$. This would be moderate evidence against the hypothesis of stationarity in favor of the alternative hypothesis of nonstationarity.

The KPSS statistic depends on the lag order $M$ used to estimate the long-run variance $\omega^{2}$. This is a challenge for test implementation. If $Y _ {t}$ is stationary but highly persistent (for example, an AR(1) with a large autoregressive coefficient) then the lag truncation $M$ needs to be large in order to accurately estimate $\omega^{2}$. However, under the alternative that $Y _ {t}$ is a unit root process, the estimator $\widehat{\omega}^{2}$ will increase roughly linearly with $M$ so that for any given sample the KPSS statistic can be made arbitrarily small by selecting $M$ sufficiently large.

Recall that the Andrews (1991) reference rule (14.51) is

$$
    M=\left(6 \frac{\rho^{2}}{\left(1-\rho^{2}\right)^{2}}\right)^{1 / 3} n^{1 / 3}
$$

where $\rho$ is the first autocorrelation of $Y _ {t}$. For the KPSS test we should not replace $\rho$ with an estimator $\widehat{\rho}$ as the latter converges to 1 under $ℍ _ {0}$, leading to $M \rightarrow \infty$ rendering the test inconsistent. Instead we can use a default rule based on a reasonable alternative. Suppose we consider the alternative $\rho=0.8$. The associated Andrews' reference rule is $M=3.1 n^{1 / 3}$. This leads to a simple rule $M=3 n^{1 / 3}$. An interpretation of this choice is that it should approximately control the size of the test when the truth is an AR(1) with coefficient 0.8 but over-reject for more persistent AR processes.

*[Figure 16.4: image not reproduced; see manuscript p. 572.]*

Figure 16.4: Density of KPSS Distribution

The $\mathrm{KPSS} _ {2}$ test can be implemented in Stata using the command ${ }^{7}$ `kpss y, maxlag(q)`. For the $\mathrm{KPSS} _ {1}$ test add the option `notrend`. The command reports the KPSS statistics for $M=1, \ldots, q$, as well as asymptotic critical values. Approximate asymptotic p-values are not reported.

**Referenced equations:**

$$
    M=\left(6 \frac{\rho^{2}}{\left(1-\rho^{2}\right)^{2}}\right)^{1 / 3} n^{1 / 3} \qquad (14.51)
$$

**Note (addendum).** Mathematical completion: Notice that because KPSS tests are *upper-tailed* ($\alpha(q) := ℙ(\int _ {0}^{1}V _ {2}^{2} \ge q)$ is strictly decreasing in $q \gt 0$), linear interpolation between $q _ {1} = 0.157$ ($\alpha _ {1} = 0.04$) and $q _ {2} = 0.169$ ($\alpha _ {2} = 0.03$) at $x = 0.163$ gives $\widehat{p}(0.163) = \frac{0.04(0.169 - 0.163) + 0.03(0.163 - 0.157)}{0.169 - 0.157} = \frac{0.04(0.006) + 0.03(0.006)}{0.012} = 0.035$ ($3.5{\char"25}$) exactly. Evaluating Andrews's (1991) $\mathop{\mathrm{AR}}\nolimits(1)$ Bartlett-kernel MSE-optimal bandwidth (14.51) at $\rho = 0.8$ gives $\bigl(6 \times \frac{0.64}{(1 - 0.64)^{2}}\bigr)^{1/3}n^{1/3} = \bigl(\frac{3.84}{0.1296}\bigr)^{1/3}n^{1/3} = \bigl(\frac{800}{27}\bigr)^{1/3}n^{1/3} \approx 3.0944\thinspace n^{1/3}$ (rounded to $3.1\thinspace n^{1/3}$ and simplified to $3n^{1/3}$). Moreover, the statement that replacing $\rho$ by $\widehat{\rho}$ fails because $\widehat{\rho} \to 1$ "under $ℍ _ {0}$" is a verbal slip for "under $ℍ _ {1}$ (the unit-root alternative)": under $ℍ _ {0}$ (stationarity), $\widehat{\rho} \xrightarrow{p} \rho \in (-1, 1)$ so data-dependent $\widehat{M}$ is $O _ {p}(n^{1/3})$, whereas under the unit-root alternative $ℍ _ {1}$, $1 - \widehat{\rho} = O _ {p}(n^{-1})$ (`Theorem 16.11`) makes $\widehat{M} \asymp n^{1/3}(1 - \widehat{\rho})^{-2/3} = O _ {p}(n)$, causing $\widehat{\omega}^{2} = O _ {p}(\widehat{M}n) = O _ {p}(n^{2})$ to grow at the same $O _ {p}(n^{2})$ rate as $n^{-2}\sum _ {i=1}^{n}(\sum _ {t=1}^{i}\widehat{e} _ {t})^{2} = O _ {p}(n) \cdot n^{-1}$ (Kwiatkowski, Phillips, Schmidt, and Shin (1992, Theorem 2)), which destroys consistency ($\mathrm{KPSS} = O _ {p}(n/\widehat{M}) = O _ {p}(1)$ instead of diverging to $+\infty$)!

**Note.** Illustrates KPSS p-value interpolation from Table 16.1, derives the default Newey-West lag truncation rule $M = 3 n^{1/3}$ by evaluating Andrews's AR(1) reference rule (14.51) at $\rho = 0.8$, displays the KPSS limit densities (Figure 16.4), and gives the Stata `kpss` syntax. Section 16.14 KPSS Stationarity Test. Source passage: Ch_16/Ch_16.md, lines 803-817, 825-825; manuscript p. 571-573.

**Note (references).** (1) Andrews, Donald W. K. (1991b): “Heteroskedasticity and autocorrelation consistent covariance matrix estimation,” *Econometrica*, 59, 817-858. · [DOI 10.2307/2938229](https://doi.org/10.2307/2938229) (2) Kwiatkowski, Denis, Peter C. B. Phillips, Peter Schmidt, and Yongcheol Shin (1992): “Testing the null hypothesis of stationarity against the alternative of a unit root,” *Journal of Econometrics*, 54, 159-178. · [DOI 10.1016/0304-4076(92)90104-y](https://doi.org/10.1016/0304-4076%2892%2990104-y)

---

### Example (16.14 macroeconomic KPSS stationarity test applications)

**Depends on:** Definition (16.14 local level model and KPSS statistics), Theorem 16.15, Example (16.13 macroeconomic unit root test applications), Example (16.14 KPSS p-value interpolation and bandwidth rule)

**Statement.**
To illustrate, Table 16.2 reports the $\mathrm{KPSS} _ {2}$ statistic for the same eight series as examined in the previous section, using $M=3 n^{1 / 3}$. For the first two quarterly series $n=228$ leading to $M=18$. For the six monthly series $n=684$ leading to $M=26$. For six of the eight series (all but consumption and the unemployment rate) the KPSS statistic equals or exceeds the 1\% critical value leading to a rejection of the null hypothesis of stationarity in favor of the alternative of a unit root. This is consistent with the ADF test which failed to reject a unit root for these series.

For the consumption series the KPSS statistic has a p-value of $12 {\char"25}$, which does not reject the hypothesis of stationarity. Recall that the ADF test failed to reject the hypothesis of a unit root. Thus neither test leads to a decisive result; as a pair the two tests are inconclusive. In this context I recommend staying with the prediction of economic theory (consumption is a martingale) as it is not rejected by a hypothesis test. The KPSS fails to reject stationarity but that does not mean that the series is stationary.

An interesting case is the unemployment rate series. It has $\mathrm{KPSS} _ {2}=0.14$ with a p-value of 6\%. This is borderline significant for rejection of stationarity. On the other hand, recall that the ADF test had a p-value of 1\% rejecting the unit root hypothesis. These results are borderline conflicting. To augment our information we calculate the $\mathrm{KPSS} _ {1}$ test as the unemployment rate does not appear to be trended. We find $\mathrm{KPSS} _ {1}=0.19$ with a p-value of $30 {\char"25}$. This is clearly in the non-rejection region, failing to provide evidence against stationarity. As a whole, the ADF test (reject unit root), the $\mathrm{KPSS} _ {1}$ test (accept stationarity), and the $\mathrm{KPSS} _ {2}$ test (borderline reject stationarity), taken together are consistent with the interpretation that the unemployment rate is a stationary process.

**Note (addendum).** Mathematical completion: Numerically, $\lfloor 3 \times 228^{1/3} \rceil = \lfloor 3 \times 6.1091 \rceil = \lfloor 18.327 \rceil = 18$ and $\lfloor 3 \times 684^{1/3} \rceil = \lfloor 3 \times 8.8109 \rceil = \lfloor 26.433 \rceil = 26$, matching Table 16.2; similarly, in Table 16.1, $\mathrm{KPSS} _ {2} = 0.113$ lies between ${0.103}$ ($15{\char"25}$) and ${0.119}$ ($10{\char"25}$) giving $\widehat{p} = \frac{0.15(0.119 - 0.113) + 0.10(0.113 - 0.103)}{0.016} = 0.11875 \approx 12{\char"25}$, $\mathrm{KPSS} _ {2} = 0.14$ lies between ${0.134}$ ($7{\char"25}$) and ${0.148}$ ($5{\char"25}$) giving $\widehat{p} = \frac{0.07(0.008) + 0.05(0.006)}{0.014} \approx 6.1{\char"25}$, and $\mathrm{KPSS} _ {1} = 0.19$ is right near the $30{\char"25}$ quantile ${0.185}$ ($\widehat{p} \approx 29.1{\char"25}$). Notice why $\mathrm{KPSS} _ {2}$ ($p = 0.06$) is more nearly significant than $\mathrm{KPSS} _ {1}$ ($p = 0.30$) on the untrended unemployment rate: under true level stationarity ($\beta = 0$), linear detrending projects $W$ orthogonal to $(1, r)^{\prime}$ into the second-level Brownian bridge $V _ {2}$, shrinking the null mean and critical values by more than half ($𝔼[\int _ {0}^{1}V _ {2}^{2}] = \frac{1}{15} \approx 0.067$ with $5{\char"25}$ critical value ${0.148}$, vs $𝔼[\int _ {0}^{1}V^{2}] = \frac{1}{6} \approx 0.167$ with $5{\char"25}$ critical value ${0.462}$), whereas a persistent multi-year business-cycle swing in finite samples is only partially absorbed by a global linear trend.

**Note.** Interprets $\mathrm{KPSS} _ 2$ and $\mathrm{KPSS} _ 1$ results alongside ADF tests for the eight U.S. macroeconomic series in Table 16.2. Section 16.14 KPSS Stationarity Test. Source passage: Ch_16/Ch_16.md, lines 819-823; manuscript p. 572-573.

---

### Example (16.15 spurious regression in simulated and US macroeconomic series)

**Depends on:** Result (16.15 spurious regression asymptotics)

**Statement.**
*[Figure 16.5: image not reproduced; see manuscript p. 573.]*

Figure 16.5: Plots of Empirical Series

To illustrate the problem examine Figure 16.5(a). Displayed are two time series, monthly for 1980-2018. A casual review of the graphs shows that both series are generally increasing over 1980-2010 with a no-growth period around 2000, and the series display a downward trend for the final decade. A more refined perusal may appear to reveal that Series 2 leads Series 1 by about five years, in the sense that Series 2 reaches turning points about five years before Series 1. A casual observer is likely to deduce based on Figure 16.5(a) that the two time series are strongly related.

However the truth is that Series 1 and Series 2 are statistically independent random walks generated by computer simulation, each standardized to have mean zero and unit variance for the purpose of visual comparison. The "fact" that both series are generally upward trended and have "similar" turning points are statistical accidents. Random walks have an uncanny ability to fool casual analysis. Newspaper (and other journalistic) articles containing plots of time series are routinely subject to the tricks of Figure 16.5(a). Economists are also routinely tricked and fooled.

Traditional statistical examination of the series in Figure 16.5(a) can also lead to a false inference of a strong relationship. A linear regression of Series 1 on Series 2 yields a slope coefficient of 0.76 with classical standard error of 0.03. The t-ratio for the test of a zero slope is $T=26$. The equation $R^{2}$ is 0.59. These traditional statistics support the incorrect inference that the two series are strongly related.

Spurious relationships of this form are commonplace in economic time series. An example is shown in Figure 16.5(b), which displays the U.S. labor force participation rate and U.S.-Canada exchange rate, quarterly for 1960-2018. As a visual aid both series have been normalized to have mean zero and unit variance. Both series appear to grow at a similar rate from 1960-2000, though the exchange rate is more volatile. From 2000-2018 they reverse course, with both series declining. The visual evidence is supported by traditional statistics. A linear regression of labor participation on the exchange rate yields a slope coefficient of 0.70 with a clasical standard error of 0.05. The t-ratio for the test of a zero slope is $T=15$. The equation $R^{2}$ is 0.49. The visual and statistical evidence support the inference that the two series are related.

This empirical "finding" that the labor participation and exchange rates are related does not make economic sense. Is this an example of a spurious regression between non-stationary variables? A visual inspection of each series supports the contention that each is non-stationary and may be well characterized as a unit root process. We saw in Sections 16.13 and 16.14 that the ADF and KPSS tests support the hypothesis that the exchange rate is a unit root process. Similar tests reach the same conclusion for labor force participation. Thus the two series are reasonably characterized as unit root processes and these two series could be an empirical example of a spurious regression.

To understand magnitudes, Figure 16.6(a) displays the asymptotic distributon ${ }^{9}$ of $\hat{\rho}$. The density has most probability mass in the interval [-0.5, 0.5], over which the density is essentially flat. This means that the sample correlation has a diffuse distribution. Above we saw that the two simulated random walks had a sample correlation ${ }^{10}$ of 0.76 and the two empirical series a sample correlation of 0.70. We can now see that these results are consistent with the distribution shown in Figure 16.6(a) and are therefore uninformative regarding the underlying relationships.

*[Figure 16.6: image not reproduced; see manuscript p. 575.]*

Figure 16.6: Properties of Spurious Regression

The fact that the t-ratio diverges as $n$ increases means that the coverage of classical confidence intervals worses as $n$ increases. To calibrate the magnitude of this distortion examine Figure 16.6(b). This plots ${ }^{11}$ the finite-sample coverage probability of classical nominal 95\% confidence intervals for the slope using student t critical values plotted as a function of sample size $n$. The observations were generated as independent random walks with normal innovations. You can see that the coverage ranges from 0.68 (for $n=10$ ) to 0.2 (for $n=200$ ). These coverage rates are unacceptably below the nominal coverage level of 0.95.

For example, take the simulated random walk series from Figure 16.5(a). Estimating model (16.13) we find $\widehat{\beta}=0.004$ with a standard error of 0.005. Thus by adding the lagged dependent variable the spurious regression relationship has been broken. Now take the empirical series from Figure 16.5(b). We estimate an analog of (16.13) augmented with a linear trend. The estimate of $\beta$ in this model is 0.16 with a standard error of 0.12. Once again the spurious regression relationship has been broken by a simple dynamic re-adjustment.

**Referenced equations:**

$$
    Y _ {t}=\alpha+\beta X _ {t}+\xi _ {t} \qquad (16.12)
$$

$$
    Y _ {t}=\alpha+\beta X _ {t}+\delta Y _ {t-1}+e _ {t} \qquad (16.13)
$$

**Note (addendum).** Mathematical completion: In simple OLS with an intercept, $R^{2} = \widehat{\rho}^{2}$ and $T = \sqrt{n - 2}\thinspace\widehat{\rho}/\sqrt{1 - \widehat{\rho}^{2}}$ hold identically: for the monthly 1980–2018 simulation ($n = 468$), $\widehat{\rho} \approx \sqrt{0.59} \approx 0.768$ gives $T = \sqrt{466}\thinspace(0.768)/\sqrt{0.41} \approx 25.9 \approx 26$, and for the quarterly 1960–2018 empirical pair ($n = 236$), $\widehat{\rho} = 0.70$ gives $R^{2} = 0.49$ and $T = \sqrt{234}\thinspace(0.70)/\sqrt{0.51} \approx 15.0 = 15$ (note that standardizing each series to sample mean ${0}$ and sample variance ${1}$ forces $\widehat{\beta} = \widehat{\rho}$ identically!). In the dynamic augmentation (16.13) $Y _ {t} = \alpha + \beta X _ {t} + \delta Y _ {t-1} + e _ {t}$, notice why $s(\widehat{\beta}) = 0.005$ in the simulation ($n = 468$) is of order $n^{-1} \approx 0.0021$ rather than $n^{-1/2} \approx 0.046$: because $X _ {t}$ is $I(1)$ while $e _ {t}$ is $I(0)$, $\widehat{\beta}$ converges to ${0}$ at the *super-consistent* rate $O _ {p}(n^{-1})$ (`Result (16.15 spurious regression asymptotics)`), breaking the $O _ {p}(n^{1/2})$ t-statistic explosion ($T _ {\beta} = 0.004/0.005 = 0.80 = O _ {p}(1){}$), though as proved in `Result (16.15 spurious regression asymptotics)` (Sims, Stock, and Watson (1990, Theorem 1)), exact $\mathrm{N}(0, 1)$ critical values for testing whether $X$ affects $Y$ additionally require including $X _ {t-1}$ alongside $Y _ {t-1}$.

**Note.** Illustrates spurious correlation and regression on two independent simulated random walks ($\widehat{\beta} = 0.76$, $T = 26$, $R^2 = 0.59$) and on U.S. labor force participation versus the U.S.-Canada exchange rate ($\widehat{\beta} = 0.70$, $T = 15$, $R^2 = 0.49$; Figures 16.5-16.6), documents finite-sample CI under-coverage, and shows how adding $Y _ {t-1}$ in (16.13) eliminates the spurious significance. Section 16.15 Spurious Regression. Source passage: Ch_16/Ch_16.md, lines 831-843, 875-879, 909-909, 925-925; manuscript p. 573-577.

**Note (references).** (1) Sims, C. A., Stock, J. H., and Watson, M. W. (1990), "Inference in Linear Time Series Models with Some Unit Roots", Econometrica 58(1), 113-144. · [DOI 10.2307/2938337](https://doi.org/10.2307/2938337)

---

### Example (16.17 US Treasury interest rate spread and error correction)

**Depends on:** Definition (16.13 Augmented Dickey-Fuller statistic), Definition 16.5, Theorem 16.17

**Statement.**
To visualize, examine Figure 16.7(a). This shows two interest rate series. The solid line is the interest rate (quarterly for 1959-2017) on ten-year U.S. Treasury Bonds ${ }^{13}$. The dashed line is the interest rate on 3-month U.S. Treasury Bonds ${ }^{14}$. Over the 59-year period the two series move up and down together. The 10-year rate exceeds the 3-month rate in most time periods. For some periods the two lines pull apart but they always come together again. This indicates that the two time series are tightly tied together. From our unit root analysis we have already determined that the 10-year interest rate is consistent with a unit root process; the same findings apply to the 3-month series. Thus it appears that these are two time series which are individually unit root processes but jointly track each other closely.

To see this further define the **interest rate spread** as the difference between the two interest rates, long (10-year) minus short (3-month). This series is plotted in Figure 16.7(b). The mean of the series is displayed by the dashed line. What we can see is that the spread roughly appears to be mean reverting. With the possible exception of the first decade of the plot we see that that the spread crosses its mean multiple times each decade. The fluctuations appear to be stationary. Applying an ADF unit root test with no trend included to the spread yields $\mathrm{ADF}=-4.0$ which is less than the $1 {\char"25}$ critical value, rejecting the null hypothesis of a unit root. Thus the levels of the two interest rates appear to be non-stationary while the spread is stationary. This suggests that the two interest rate series are cointegrated.

This concept is formalized in the following definition.

*[Figure 16.7: image not reproduced; see manuscript p. 579.]*

Figure 16.7: Cointegration

In the interest rate example of Figure 16.7, there are $m=2$ series and $r=1$ cointegrating relationships. Our discussion assumes that the cointegrating vector is $\beta=(1,-1)^{\prime}$.

*[Figure 16.8: image not reproduced; see manuscript p. 581.]*

Figure 16.8: Error Correction Effect

To understand the error-correction effect examine Figure 16.8. This shows a scatter plot of the historical values of the two interest rate series from Figure 16.7. Also plotted is an estimate ${ }^{15}$ of the linear relation $\beta^{\prime} Y+\mu$ displayed as the solid line. This is the attractor of the system. For values of $Y$ on this line $\beta^{\prime} Y+\mu=0$. For values to the southeast $\beta^{\prime} Y+\mu\lt0$, and for values to the northwest $\beta^{\prime} Y+\mu\gt0$. The components of $\alpha$ dictate how these values impact the expected direction of $\Delta Y$. The arrows indicate these directions ${ }^{16}$. When $\beta^{\prime} Y+\mu\gt0$ the error correction decreases the 3-month rate and increases the 10-year rate, pushing $Y$ towards the line of attraction. When $\beta^{\prime} Y+\mu\lt0$ the error correction increases the 3-month rate and decreases the 10-year rate, again pushing $Y$ towards the line of attraction. In this particular example the two effects are similar in magnitude so the arrows show that both variables move towards the attractor in response to deviations.

**Note (addendum).** Mathematical completion: Letting $Y _ {t} = (R _ {3m,t},\thinspace R _ {10y,t})^{\prime}$ (or $(R _ {10y,t},\thinspace R _ {3m,t})^{\prime}$; in Figure 16.8 and Section 16.20's Table 16.4, $\beta = (1, -1)^{\prime}$ orders $Y _ {1t} = R _ {3m,t}$ on the vertical/first axis and $Y _ {2t} = R _ {10y,t}$ on the horizontal/second axis so $R _ {3m,t} - R _ {10y,t} + \mu = 0$ with ${\mu \approx 1.6 \gt 0}$, placing points with $R _ {3m,t} \gt R _ {10y,t} - \mu$ to the northwest where $\beta^{\prime}Y _ {t} + \mu \gt 0$!), stability of the error-correction mechanism in $\Delta Y _ {t} = \alpha(\beta^{\prime}Y _ {t-1} + \mu) + e _ {t}$ requires $\beta^{\prime}\alpha \lt 0$ (more precisely $-2 \lt \beta^{\prime}\alpha \lt 0$ in discrete time so $\vert1 + \beta^{\prime}\alpha\vert \lt 1$): with $\beta = (1, -1)^{\prime}$ and $\alpha = (\alpha _ {1}, \alpha _ {2})^{\prime}$ having $\alpha _ {1} \lt 0$ and $\alpha _ {2} \gt 0$ (e.g., $\widehat{\alpha} = (-0.09, 0.07)^{\prime}$ in Table 16.5), $\beta^{\prime}\alpha = \alpha _ {1} - \alpha _ {2} \approx -0.16 \in (-2, 0)$, so the equilibrium error $Z _ {t} + \mu = \beta^{\prime}Y _ {t} + \mu$ mean-reverts geometrically toward ${0}$ at rate $1 + \beta^{\prime}\alpha \approx 0.84$ per quarter while the orthogonal common-trend combination $\alpha _ {\perp}^{\prime}Y _ {t} \propto (0.07\thinspace R _ {3m,t} + 0.09\thinspace R _ {10y,t})$ behaves as the permanent $I(1)$ level factor (Gonzalo and Granger (1995)). Notice also why testing the *known* spread $(1, -1)Y _ {t}$ uses the standard univariate `Theorem 16.14` Intercept $1{\char"25}$ critical value $-3.43$ ($\mathrm{ADF} = -4.0 \lt -3.43$), whereas estimating $\widehat{\beta}$ requires the stricter Table 16.3 ($-3.89$) critical value.

**Note.** Examines quarterly 10-year and 3-month U.S. Treasury interest rates (1959-2017), showing that their spread is rejected for a unit root ($\mathrm{ADF} = -4.0$, Figure 16.7) and illustrating error-correction adjustment toward the cointegrating attractor line in Figure 16.8. Section 16.17 Cointegration. Source passage: Ch_16/Ch_16.md, lines 974-982, 986-986, 1029-1033; manuscript p. 578-582.

**Note (references).** (1) Gonzalo, Jesús and Clive W. J. Granger (1995): “Estimation of common long-memory components in cointegrated systems,” *Journal of Business and Economic Statistics*, 13, 27-35. · [DOI 10.1080/07350015.1995.10524576](https://doi.org/10.1080/07350015.1995.10524576)

---

### Example (16.19 Engle-Granger cointegration test on US Treasury rates)

**Depends on:** Definition (16.19 cointegrating regression and Engle-Granger statistic), Theorem 16.19, Theorem 16.20, Procedure (16.19 Engle-Granger cointegration test), Example (16.17 US Treasury interest rate spread and error correction)

**Statement.**
Theorem 16.19 shows that the estimator converges at the superconsistent $O _ {p}\left(n^{-1}\right)$ rate. This was discovered by Stock (1987) and the asymptotic distribution derived by Park and Phillips (1988). The asymptotic distribution is non-standard due to the serial correlation terms. Take our empirical example. A least squares regression of the 3-month interest rate on the 10-year interest rate yields the estimated equation $\widehat{Y} _ {1 t}=1.03 Y _ {2 t}-1.71$.

Under $ℍ _ {0}, Z _ {t}=\beta^{\prime} Y _ {t}$ is $I(1)$ yet under $ℍ _ {1} Z _ {t}$ is $I(0)$. When $\beta$ is known $ℍ _ {0}$ can be tested by appying a univariate ADF test on $Z _ {t}$. Take the interest rate example. We already conjectured that the interest rate spread is stationary which is the same as the hypothesis that $\beta=1$ is the cointegrating coefficient. Using this value we computed $\mathrm{ADF}=-4.0$ with an asymptotic p-value less than 0.01 . Hence we are able to reject the null hypothesis of a unit root in the spread, or equivalently reject the null hypothesis of no cointegration.

To illustrate, take the interest rate application. These variables are non-trended so we use model (16.21) with the "Intercept" critical values. The least squares residuals are $\widehat{u} _ {1 t}=\widehat{Y} _ {1 t}-1.03 Y _ {2 t}-1.7$. Applying an ADF test with $p=8$ we obtain $\mathrm{EG}=-4.0$. This is smaller than the 1\% asymptotic critical value of -3.9 from Table 16.3. We therefore reject the hypothesis of no cointegration, supporting the hypothesis that the pair are cointegrated.

**Referenced equations:**

$$
    Y _ {1 t}=\mu+\beta^{\prime} Y _ {2 t}+u _ {1 t} \qquad (16.21)
$$

**Note (printed slip).** The residual formula prints $\widehat{u} _ {1t} = \widehat{Y} _ {1t} - 1.03 Y _ {2t} - 1.7$; since the fitted regression reported earlier in Section 16.19 is $\widehat{Y} _ {1t} = 1.03 Y _ {2t} - 1.71$, the residual is $\widehat{u} _ {1t} = Y _ {1t} - \widehat{Y} _ {1t} = Y _ {1t} - 1.03 Y _ {2t} + 1.71$.

**Note (addendum).** Mathematical completion: Notice why `Example (16.19 Engle-Granger cointegration test on US Treasury rates)` intentionally omits OLS standard errors on $\widehat{Y} _ {1t} = 1.03\thinspace Y _ {2t} - 1.71$: by `Theorem 16.19`, although $\widehat{\beta} = 1.03$ is $O _ {p}(n^{-1})$ super-consistent, its limiting distribution $(\int _ {0}^{1}B _ {2}^{\ast}B _ {2}^{\ast\prime})^{-1}(\int _ {0}^{1}B _ {2}^{\ast}\thinspace dB _ {1} + \Sigma _ {21} + \Lambda _ {21})$ suffers from non-pivotal endogeneity ($\Omega _ {21} \ne 0$) and serial-correlation ($\Sigma _ {21} + \Lambda _ {21} \ne 0$) bias, invalidating classical OLS $t$-tests of $ℍ _ {0} : \beta = 1$ (unlike the Johansen VECM MLE in `Example (16.20 VECM estimation on US Treasury interest rates)`, where $\widehat{\beta} _ {2} = -1.01$ has a valid mixed-normal standard error ${0.07}$!). Also verify the lag-order convention: $\mathrm{EG} _ {p}$ with $p = 8$ fits an $\mathop{\mathrm{AR}}\nolimits(8)$ to $\widehat{u} _ {1t}$ without intercept (`Definition (16.19 cointegrating regression and Engle-Granger statistic)`), i.e., ${7}$ lagged differences $\Delta\widehat{u} _ {1,t-1}, \dots, \Delta\widehat{u} _ {1,t-7}$, and compares $\mathrm{EG} _ {8} = -4.0$ against the "Intercept", $m = 2$, $1{\char"25}$ critical value $-3.89$ (rounded to $-3.9$ in text) of Table 16.3.

**Note.** Estimates the bivariate cointegrating regression for 3-month and 10-year U.S. Treasury interest rates and applies both the known-spread ADF test and the Engle-Granger residual test ($\mathrm{EG} = -4.0$, rejecting no cointegration at the $1{\char"25}$ level). Section 16.19 Cointegrating Regression. Source passage: Ch_16/Ch_16.md, lines 1121-1121, 1134-1134, 1179-1179; manuscript p. 584-586.

**Note (references).** (1) Park, Joon Y. and Peter C. B. Phillips (1988): “Statistical inference in regressions with integrated processes: Part 1,” *Econometric Theory*, 4, 468-497. · [DOI 10.1017/s0266466600013402](https://doi.org/10.1017/s0266466600013402) (2) Stock, James H. (1987): “Asymptotic properties of least squares estimators of cointegrating vectors,” *Econometrica,* 55, 1035-1056. · [DOI 10.2307/1911260](https://doi.org/10.2307/1911260)

---

### Example (16.20 VECM estimation on US Treasury interest rates)

**Depends on:** Definition (16.18 VECM trend specifications), Theorem 16.21, Example (16.17 US Treasury interest rate spread and error correction)

**Statement.**
We illustrate with the two interest rate series already introduced. AIC selection on levels VARs selects a VAR(8); we report here a VAR(4) as it yields similar results. This implies a VECM with 3 dynamic lags. Since interest rates are not a trended series we use Trend Model 2. The estimated model is reported in Tables 16.4 and 16.5.

Table 16.4: VECM Cointegrating Vector
| &nbsp; | $\beta$ | s.e. |
| :--- | :--- | :--- |
| 3-Month | 1 | &nbsp; |
| 10-Year | -1.01 | 0.07 |
| Intercept | 1.58 | 0.46 |

Table 16.5: Vector Error Correction Model
| &nbsp; | ${\Delta 3}$-Month ${\rule{0pt}{1ex}} _ {t}$ | ${\Delta 10}$-Year ${\rule{0pt}{1ex}} _ {t}$ |
| :--- | :--- | :--- |
| $Z _ {t-1}$ | -0.09 <br> (0.04) | 0.07 <br> (0.03) |
| ${\Delta 3}$-Month ${\rule{0pt}{1ex}} _ {t-1}$ | 0.37 <br> (0.08) | 0.04 <br> (0.06) |
| ${\Delta 3}$-Month ${\rule{0pt}{1ex}} _ {t-2}$ | -0.20 <br> (0.08) | -0.08 <br> (0.06) |
| ${\Delta 3}$-Month ${\rule{0pt}{1ex}} _ {t-3}$ | 0.28 <br> (0.08) | 0.07 <br> (0.06) |
| ${\Delta 10}$-Year ${\rule{0pt}{1ex}} _ {t-1}$ | 0.06 <br> (0.07) | 0.21 <br> (0.08) |
| ${\Delta 10}$-Year ${\rule{0pt}{1ex}} _ {t-2}$ | -0.19 <br> (0.12) | -0.09 <br> (0.08) |
| ${\Delta 10}$-Year ${\rule{0pt}{1ex}} _ {t-3}$ | 0.10 <br> (0.12) | 0.06 <br> (0.08) |

Table 16.4 reports the estimated cointegrating vector $\beta$. The coefficient on the 3-month interest rate is normalized to one. The estimated coefficient on the 10-year rate is near -1 and the estimated intercept is about 1.6. The latter means that the 3-month rate is on average 1.6 percentage points below the 10-year rate. The coefficients of the estimated VECM are reported in Table 16.5, one column for each variable. The first reported coefficient is $\widehat{\alpha}$, the error-correction term. The coefficient for the 3-month rate is negative and that for the 10-year rate is positive and they are of similar magnitude. Thus when the 3-month rate exceeds the 10-year rate by more than the typical 1.6, the 3-month rate tends to fall and the 10-year rate tends to rise, moving the two rates closer to the cointegrating relation. The following six coefficients are the dynamic coefficients of the VECM. We can see that each variable tends to respond mostly to its own lagged changes. The 3-month interest rate has considerably larger coefficients than the 10-year rate indicating that it has stronger serial correlation. The varying signs of the coefficients reveal complicated dynamics..

In Stata use the command `vec` to estimate a VECM with given cointegrating rank $r$ and VAR order $p$.

**Referenced equations:**

$$
    \Delta Y _ {t}=\alpha \beta^{\prime} Y _ {t-1}+\Gamma _ {1} \Delta Y _ {t-1}+\cdots+\Gamma _ {p-1} \Delta Y _ {t-p+1}+a+e _ {t} . \qquad (16.23)
$$

**Note (addendum).** Mathematical completion: Under Trend Model 2, $\Delta Y _ {t} = \alpha(\beta^{\prime}Y _ {t-1} + \mu) + \sum _ {j=1}^{3}\Gamma _ {j}\Delta Y _ {t-j} + e _ {t}$ (`Definition (16.18 VECM trend specifications)`), normalizing the first entry of $\beta$ to ${1}$ gives $\widehat{\beta}^{\prime}Y _ {t-1} + \widehat{\mu} = R _ {3m,t-1} - 1.01\thinspace R _ {10y,t-1} + 1.58$, so at the steady-state attractor ($𝔼[\Delta Y _ {t}] = 0 \implies 𝔼[\beta^{\prime}Y _ {t-1} + \mu] = 0$), $𝔼[R _ {3m,t}] = 1.01\thinspace 𝔼[R _ {10y,t}] - 1.58$ (if $\beta _ {2} = -1$, the average term premium $𝔼[R _ {10y,t} - R _ {3m,t}] = 1.58$ percentage points). By Johansen (1995, Theorem 13.3 and Theorem 13.5) (Lütkepohl (2005, Proposition 7.4)), the normalized restricted-cointegrating parameters $(\widehat{\beta} _ {2}, \widehat{\mu}) = (-1.01, 1.58)$ converge at rate $O _ {p}(n^{-1})$ to a *zero-mean mixed-normal* distribution, so the expectations hypothesis slope restriction $\beta _ {2} = -1$ can be tested directly by the standard normal $t$-statistic $t = (-1.01 - (-1))/0.07 = -0.14$ ($p \approx 0.89$, strongly consistent with a one-for-one spread!), while the adjustment speeds $\widehat{\alpha} = (-0.09, 0.07)^{\prime}$ and short-run $\widehat{\Gamma} _ {1}, \widehat{\Gamma} _ {2}, \widehat{\Gamma} _ {3}$ converge at rate $O _ {p}(n^{-1/2})$ to a normal limit (`Theorem 16.21`), showing both short and long rates actively error-correct ($t = -0.09/0.04 = -2.25$ and $t = 0.07/0.03 = 2.33$; neither variable is weakly exogenous in the sense of Johansen (1992), which would correspond to $\alpha _ {1} = 0$ or $\alpha _ {2} = 0$).

**Note.** Reports Johansen VECM maximum likelihood estimates (Trend Model 2, 3 dynamic lags) for 3-month and 10-year U.S. Treasury rates in Tables 16.4 and 16.5, together with the Stata `vec` command. Section 16.20 VECM Estimation. Source passage: Ch_16/Ch_16.md, lines 1203-1223, 1235-1235; manuscript p. 586-588.

**Note (references).** (1) Johansen, Soren (1995): *Likelihood-Based Inference in Cointegrated Vector Auto-Regressive Models*, Oxford University Press. · [DOI 10.1093/0198774508.001.0001](https://doi.org/10.1093/0198774508.001.0001) (2) Johansen, Søren (1992): “Cointegration in partial systems and the efficiency of single-equation analysis,” *Journal of Econometrics*, 52, 389-402. · [DOI 10.1016/0304-4076(92)90019-n](https://doi.org/10.1016/0304-4076%2892%2990019-n) (3) Lütkepohl, Helmut (2005): *New Introduction to Multiple Time Series Analysis*, Springer. · [DOI 10.1007/978-3-540-27752-1](https://doi.org/10.1007/978-3-540-27752-1)

---

### Example (16.21 Johansen cointegration rank tests on US Treasury yields)

**Depends on:** Definition (16.21 VECM rank likelihood ratio trace statistic), Theorem 16.22, Procedure (16.21 sequential cointegration rank test), Example (16.20 VECM estimation on US Treasury interest rates)

**Statement.**
We illustrate using the interest rate series with a VAR(4) and Trend Model 2. Our starting presumption is that the variables are $I(1)$ and cointegrated, implying that the cointegrating rank is $r=1$. The value of LR(0) is 31.6. To compute the p-value we use Table 16.6 for Trend Model 2 with $m-r=2$. The value 31.6 exceeds the $1 {\char"25}$ critical value of 25.1 so the asymptotic p-value of the test is less than 1\%. Thus the null hypothesis of no cointegration is strongly rejected in favor of at least one cointegrating vector. The value of LR(1) is 2.8. The p-value is calculated using $m-r=1$. The value 2.8 is smaller than the 50\% critical value of 3.5 so the p-value is larger than 50\%. The statistic does not reject the hypothesis of $ℍ(1)$. Together the statistics are consistent with the modeling assumption that the series are $I(1)$ and mutually cointegrated.

For a broader application we expand to five Treasury interest rates ${ }^{19}$ : 3-month, 6-month, 1-year, 5-year, and 10-year. Our starting presumption is that the series are each $I(1)$ and that the system of variables are cointegrated, so that the cointegrating rank is at least one. If all four spreads are mutually stationary then the system will have four coingrating vectors, thus $r=4$. However if the the distribution of the spreads change over time the cointegrating rank could be less than four. Thus we expect $1 \leq r \leq 4$ but are uncertain of its precise value.

We report the likelihood ratio tests for cointegration rank in Table 16.9. The LR test for $r=0$ is 120 which exceeds the 1\% critical value of 85.4, and the LR test for $r=1$ is 68.3 which exceeds the 1\% critical value of 61.3, so we safely reject the hypotheses of $r=0$ and $r=1$. This suggests that $r \geq 2$. The LR test for $r=2$ is 33.6 with a p-value of 0.07, which is borderline significant. The tests for $r=3$ and $r=4$ are insignificant. In sum, we cannot reject the models $ℍ(2)$, $ℍ(3)$, or $ℍ(4)$. $ℍ(2)$ is doubtful, but the statistical evidence alone cannot distinguish $ℍ(3)$ versus $ℍ(4)$. Our recommendation in this context is to use either $ℍ(3)$ or $ℍ(4)$.

Table 16.9: Tests for Cointegrating Rank
| &nbsp; | LR(r) | p-value |
| :--- | :--- | :--- |
| 0 | 120 | ${\lt0.01}$ |
| 1 | 68.3 | ${\lt0.01}$ |
| 2 | 33.6 | 0.07 |
| 3 | 10.8 | ${\gt0.50}$ |
| 4 | 2.9 | ${\gt0.50}$ |

**Note (addendum).** Mathematical completion: In the five-yield expectations-hypothesis system $Y _ {t} = (R _ {3m,t}, R _ {6m,t}, R _ {1y,t}, R _ {5y,t}, R _ {10y,t})^{\prime}$ ($m = 5$), if every yield is driven by a single common stochastic short-rate factor $F _ {t} \sim I(1)$ plus stationary term premia $\psi _ {jt} \sim I(0)$ ($R _ {jt} = F _ {t} + \mu _ {j} + \psi _ {jt}$), then the four linearly independent spreads $R _ {j t} - R _ {3m,t}$ ($j \in \lbrace6m, 1y, 5y, 10y\rbrace$) form an $m \times 4$ full-column-rank matrix $\beta$ of cointegrating vectors (Hall, Anderson, and Granger (1992)), leaving $m - r = 5 - 4 = 1$ common stochastic trend ($r = 4$). Checking Table 16.9 against Table 16.6 (Trend Model 2): at $r = 0$ ($m - r = 5$), $\mathop{\mathrm{LR}}\nolimits(0) = 120 \gt 85.4$ ($1{\char"25}$); at $r = 1$ ($m - r = 4$), $\mathop{\mathrm{LR}}\nolimits(1) = 68.3 \gt 61.3$ ($1{\char"25}$); at $r = 2$ ($m - r = 3$), $\mathop{\mathrm{LR}}\nolimits(2) = 33.6$ lies between ${32.3}$ ($10{\char"25}$) and ${33.8}$ ($7{\char"25}$), interpolating to $\widehat{p} = \frac{0.07(33.6 - 32.3) + 0.10(33.8 - 33.6)}{1.5} \approx 0.074 \approx 0.07$ (failing to reject $ℍ(2)$ at strict $5{\char"25}$ cutoff ${35.2}$, so mechanical $5{\char"25}$ sequential testing stops at $\widehat{r} = 2$!); at $r = 3$ ($m - r = 2$), $\mathop{\mathrm{LR}}\nolimits(3) = 10.8 \lt 11.4$ ($50{\char"25}$); and at $r = 4$ ($m - r = 1$), $\mathop{\mathrm{LR}}\nolimits(4) = 2.9 \lt 3.45$ ($50{\char"25}$, confirming the system is not $I(0)$ stationary $r = 5$). Notice that we can also read off Johansen's companion maximum-eigenvalue statistics `Definition (16.21 VECM rank likelihood ratio trace statistic)` directly by differencing adjacent rows of Table 16.9: $\mathop{\mathrm{LR}}\nolimits _ {\max}(0) = 120 - 68.3 = 51.7$, $\mathop{\mathrm{LR}}\nolimits _ {\max}(1) = 68.3 - 33.6 = 34.7$, $\mathop{\mathrm{LR}}\nolimits _ {\max}(2) = 33.6 - 10.8 = 22.8$, $\mathop{\mathrm{LR}}\nolimits _ {\max}(3) = 10.8 - 2.9 = 7.9$, and $\mathop{\mathrm{LR}}\nolimits _ {\max}(4) = 2.9$.

**Note.** Applies Johansen's likelihood ratio trace test first to the bivariate quarterly Treasury system ($\mathop{\mathrm{LR}}\nolimits(0) = 31.6$, $\mathop{\mathrm{LR}}\nolimits(1) = 2.8$, supporting $r = 1$) and then to a five-variable monthly U.S. Treasury yield system (3-month, 6-month, 1-year, 5-year, and 10-year; Table 16.9, supporting $ℍ(3)$ or $ℍ(4){}$). Section 16.21 Testing for Cointegration in a VECM. Source passage: Ch_16/Ch_16.md, lines 1349-1362; manuscript p. 591.

**Note (references).** (1) Hall, Anthony D., Heather M. Anderson, and Clive W. J. Granger (1992): “A cointegration analysis of Treasury bill yields,” *The Review of Economics and Statistics*, 74, 116-126. · [DOI 10.2307/2109549](https://doi.org/10.2307/2109549)
