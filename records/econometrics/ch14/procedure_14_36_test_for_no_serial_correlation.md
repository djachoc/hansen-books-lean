[Econometrics: records](../README.md) / [`ch14`](README.md)

### Procedure (14.36 test for no serial correlation)

**Depends on:** Definition 14.4, Definition (14.25 AR(p) process and companion matrix), Definition (14.30 least squares estimator of AR(p) model), Definition (14.34 covariance matrix estimators for AR(p)), Theorem 14.30, Theorem 14.33

**Statement.**
In some cases it may be of interest to test the hypothesis that the series $Y _ {t}$ is serially uncorrelated against the alternative that it is serially correlated. There have been many proposed tests of this hypothesis. The most appropriate is based on the least squares regression of an AR(p) model. Take the model

$$
    Y _ {t}=\alpha _ {0}+\alpha _ {1} Y _ {t-1}+\alpha _ {2} Y _ {t-2}+\cdots+\alpha _ {p} Y _ {t-p}+e _ {t}
$$

with $e _ {t}$ a MDS. In this model the series $Y _ {t}$ is serially uncorrelated if the slope coefficients are all zero. Thus the hypothesis of interest is

$$
    \begin{aligned}
    & ℍ _ {0}: \alpha _ {1}=\cdots=\alpha _ {p}=0 \cr
    & ℍ _ {1}: \alpha _ {j} \neq 0 \text { for some } j \geq 1 .
    \end{aligned}
$$

The test can be implemented by a Wald or F test. Estimate the AR(p) model by least squares. Form the Wald or F statistic using the variance estimator (14.48). (The Newey-West estimator should not be used as there is no serial correlation under the null hypothesis.) Accept the hypothesis if the test statistic is smaller than a conventional critical value (or if the p-value exceeds the significance level) and reject the hypothesis otherwise.

Implementation of this test requires a choice of autoregressive order $p$. This choice affects the power of the test. A sufficient number of lags should be included so to pick up potential serial correlation patterns but not so many that the power of the test is diluted. A reasonable choice in many applications is to set $p$ to equals $s$, the seasonal periodicity. Thus include four lags for quarterly data or twelve lags for monthly data.

**Referenced equations:**

$$
    \widehat{𝑽}=\widehat{𝑸}^{-1} \widehat{\Sigma} \widehat{𝑸}^{-1} \qquad (14.48)
$$

**Note (addendum).** Mathematical completion: Under strict stationarity, ergodicity, $\mathop{\mathrm{var}}\nolimits[Y _ t] \gt 0$, and $𝔼[Y _ t^4] \lt \infty$, testing $\alpha _ 1 = 0$ in the $\mathop{\mathrm{AR}}\nolimits(1)$ linear projection $Y _ t = \alpha _ 0 + \alpha _ 1 Y _ {t-1} + e _ t$ (or jointly $\alpha _ 1 = \cdots = \alpha _ k = 0$ in an $\mathop{\mathrm{AR}}\nolimits(k)$ linear projection via the $k$-restriction Wald statistic $W = n\widehat{\alpha} _ {1:k}'\widehat{𝑽} _ {1:k}^{-1}\widehat{\alpha} _ {1:k}$) requires distinguishing two null hypotheses in Lean 4: (1) Under the *martingale difference null* $ℍ _ 0^{\mathrm{MDS}} : 𝔼[Y _ t - \mu \mid ℱ _ {t-1}] = 0$ (which permits ARCH/GARCH conditional heteroskedasticity, e.g., asset returns), $Y _ t = \mu + e _ t$ satisfies `Theorem 14.30` and `Theorem 14.33` (assuming $\Sigma = 𝔼[X _ t X _ t' e _ t^2] \gt 0$), so the heteroskedasticity-robust $t$-statistic $t = \widehat{\alpha} _ 1 / s(\widehat{\alpha} _ 1) \xrightarrow{d} \mathrm{N}(0, 1)$ and Wald statistic $W \xrightarrow{d} \chi _ k^2$ (with $F = W/k \xrightarrow{d} \chi _ k^2/k$), whereas homoskedastic Box-Pierce / Ljung-Box statistics $n\sum _ {j=1}^k \widehat{\rho}(j)^2$ over-reject because $\mathop{\mathrm{var}}\nolimits(\sqrt{n}\widehat{\rho}(j)) = \frac{𝔼[(Y _ t - \mu)^2(Y _ {t-j} - \mu)^2]}{\gamma(0)^2} \ne 1$ under ARCH effects (Diebold (1986)). (2) Under the weaker *white-noise uncorrelatedness null* $ℍ _ 0^{\mathrm{WN}} : \gamma(1) = \cdots = \gamma(k) = 0$ without MDS structure (`Example (14.10 serially uncorrelated non-MDS)`), $X _ t e _ t$ can be serially correlated so Newey-West HAC covariance estimation (`Theorem 14.34` under $r \gt 8$) is required.

**Note.** Section 14.36 Testing the Hypothesis of No Serial Correlation. Source passage: Ch_14/Ch_14.md, lines 1582-1599; manuscript p. 485.

**Note (references).** (1) Diebold, Francis X. (1986): “Testing for serial correlation in the presence of ARCH,” *Proceedings of the American Statistical Association, Business and Economic Statistics Section*, 323-328. · No DOI, ISBN or JSTOR identifier found.
