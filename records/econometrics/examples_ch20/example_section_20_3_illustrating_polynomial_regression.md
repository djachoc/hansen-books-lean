[Econometrics: records](../README.md) / [`examples_ch20`](README.md)

### Example (Section 20.3 Illustrating Polynomial Regression)

**Depends on:** Definition (20.1 series least squares estimator), Definition (20.2 polynomial regression model)

**Statement.**
Consider the cps09mar dataset and a regression of $\log$ (wage) on experience for women with a college education (education=16), separately for white women and Black women. The classical Mincer model uses a quadratic in experience. Given the large sample sizes ( 4682 for white women and 517 for Black women) we can consider higher order polynomials. In Figure 20.1 we plot least squares estimates of the CEFs using polynomials of order 2, 4, 8, and 12.

Examine panel (a) which shows the estimates for the sub-sample of white women. The quadratic specification appears mis-specified with a shape noticably different from the other estimates. The difference between the polynomials of order 4, 8, and 12 is relatively minor, especially for experience levels below 20.

Now examine panel (b) which shows the estimates for the sub-sample of Black women. This panel is quite different from panel (a). The estimates are erratic and increasingly so as the polynomial order increases. Assuming we are expecting a concave (or nearly concave) experience profile the only estimate which satisfies this is the quadratic.

Why the difference between panels (a) and (b)? The most likely explanation is the different sample sizes. The sub-sample of Black women has much fewer observations so the CEF is much less precisely estimated, giving rise to the erratic plots. This suggests (informally) that it may be preferred to use a smaller polynomial order $p$ in the second sub-sample, or equivalently to use a larger $p$ when the sample size $n$ is larger. The idea that model complexity - the number of coefficients $K$ - should vary with sample size $n$ is an important feature of series regression.

The erratic nature of the estimated polynomial regressions in Figure 20.1(b) is a common feature of higher-order estimated polynomial regressions. Better results can sometimes be obtained by a spline regression which is described in Section 20.5.

*[Figure 20.1: image not reproduced; see manuscript p. 709.]*
Figure 20.1: Polynomial Estimates of Experience Profile

**Note (addendum).** Mathematical completion: With experience recorded in integer years $\lbrace0, 1, \dots, x _ {\max}\rbrace$ ($x _ {\max} \ge 45$), the design matrix $𝑿 _ {K}$ for polynomial orders $p \in \lbrace2, 4, 8, 12\rbrace$ ($K = p + 1 \le 13$) has full column rank $K$ whenever at least ${13}$ distinct experience values appear in each subsample (`Definition (20.2 polynomial regression model)`). Unscaled experience powers $X _ {i}^{12}$ reach $45^{12} \approx 6.89 \times 10^{19}$, making $𝑿 _ {K}^{\prime}𝑿 _ {K}$ severely ill-conditioned in floating-point arithmetic; rescaling experience onto $[-1, 1]$ or expanding in Legendre polynomials leaves the exact OLS curve $\widehat{m} _ {K}(x)$ algebraically invariant by `Definition (20.2 basis transformations and linear series expansion)`, whereas the erratic oscillations for $p = 8$ and $p = 12$ in panel (b) ($n = 517$) versus panel (a) ($n = 4682$) reflect genuine Runge-type boundary variance inflation $\mathop{\mathrm{var}}\nolimits(\widehat{m} _ {K}(x) \mid 𝑿) \asymp \frac{\sigma^{2}(x)}{n}\zeta _ {K}(x)^{2}$ (`Example (20.9 normalized regressor length under uniform X)`), where at $p = 12$ ($K = 13$) the uniform-design endpoint factor $\zeta _ {13}^{2}/n = 169/517 \approx 0.327$ is nearly an order of magnitude larger than $169/4682 \approx 0.036$.

**Note.** Empirical illustration on the cps09mar dataset comparing polynomial orders $p = 2, 4, 8, 12$ for $\log(\text{wage})$ on experience among college-educated white women ($n = 4682$) and Black women ($n = 517$), motivating complexity $K$ growing with sample size $n$. Section 20.3 Illustrating Polynomial Regression. Source passage: Ch_20/Ch_20.md, lines 105-116; manuscript p. 709.
