[Econometrics: records](../README.md) / [`examples_ch16`](README.md)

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
