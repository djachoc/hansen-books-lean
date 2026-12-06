[Econometrics: records](../README.md) / [`examples_ch24`](README.md)

### Example (24.13 log wage experience profile for college-educated women)

**Depends on:** Definition (24.6 quantile regression estimator), Definition (24.13 series quantile regression approximation)

**Statement.**
To illustrate we revisit the nonparametric polynomial estimates of the experience profile for college-educated women earlier displayed in Figure 20.1. We estimate ${ }^{4}$ log wage quantile regressions on a $5^{t h}$-order polynomial in experience and display the estimates in Figure 24.6. There are two notable features. First, the $\tau=0.1$ quantile function peaks at a low level of experience (about 10 years) and then declines substantially with experience. This is likely an indicator of the wage-path of women on the low end of the pay scale. Second, even though this is in a logarithmic scale the gaps betwen the quantile functions substantially widen with experience. This means that heterogeneity in wages increases more than proportionately as experience increases.

**Note (addendum).** Mathematical completion: Assuming $ℙ[Y \gt 0 \mid X = x] = 1$, `Result (24.4 monotone equivariance of conditional quantiles)` gives $q _ {\tau}^{\log Y}(x) = \log q _ {\tau}^{Y}(x)$, so for $0 \lt \tau _ {1} \lt \tau _ {2} \lt 1$ the log-quantile gap equals the log quantile ratio: $q _ {\tau _ {2}}^{\log Y}(x) - q _ {\tau _ {1}}^{\log Y}(x) = \log\bigl(q _ {\tau _ {2}}^{Y}(x)/q _ {\tau _ {1}}^{Y}(x)\bigr)$. Under purely proportionate dispersion $Y = s(X)U$ ($s(x) \gt 0$, $U \gt 0$ independent of $X$), $\log Y = \log s(X) + \log U$ has constant log-quantile gaps $ℚ _ {\tau _ {2}}[\log U] - ℚ _ {\tau _ {1}}[\log U]$; hence a strictly increasing log-quantile gap in experience $x$ is mathematically equivalent to a strictly increasing relative quantile ratio $q _ {\tau _ {2}}^{Y}(x)/q _ {\tau _ {1}}^{Y}(x)$ (more-than-proportionate upper-tail dispersion).

**Note.** Footnote 4 notes that the sample consists of the $n=5199$ observations of women with a college degree (16 years of education); Figure 24.6 is on manuscript p. 806. Section 24.13 Nonparametric Quantile Regression. Source passage: Ch_24/Ch_24.md, lines 565-565; manuscript p. 805.
