[Econometrics: records](../README.md) / [`examples_ch10`](README.md)

### Example (10.8 variance and log variance)

**Depends on:** Result (10.8 transformation-respecting percentile interval), Example (10.7 CPS bootstrap standard errors)

**Statement.**
To illustrate the usefulness of the transformation-respecting property consider the variance $\sigma^{2}$. In some cases it is useful to report the variance $\sigma^{2}$ and in other cases it is useful to report the standard deviation $\sigma$. Thus we may be interested in confidence intervals for $\sigma^{2}$ or $\sigma$. To illustrate, the asymptotic 95\% normal confidence interval for $\sigma^{2}$ which we calculate from Table 13.2 is [0.060, 0.228]. Taking square roots we obtain an interval for $\sigma$ of $[0.244,0.477]$. Alternatively, the delta method standard error for $\widehat{\sigma}=0.379$ is 0.057, leading to an asymptotic 95\% confidence interval for $\sigma$ of [0.265, 0.493] which is different. This shows that the delta method is not transformation-respecting. In contrast, the 95\% percentile interval for $\sigma^{2}$ is [0.062, 0.220] and that for $\sigma$ is [0.249, 0.469] which is identical to the square roots of the interval for $\sigma^{2}$.

The bootstrap percentile intervals for the four estimators are reported in Table 13.2.

In Stata, percentile confidence intervals can be obtained by using the command `estat bootstrap, percentile` or the command `estat bootstrap, all` after an estimation command which calculates standard errors via the bootstrap.

**Note (printed slip).** Both references to “Table 13.2” in this passage (the source of the asymptotic interval for $\sigma^{2}$, and the table reporting the percentile intervals) should read Table 10.2.

**Note (addendum).** Mathematical completion: Checking the arithmetic and delta-method curvature: from Table 10.2, $\widehat{\sigma}^2 = 0.144$ with $s^{\mathrm{asy}}(\widehat{\sigma}^2) = 0.043$ gives $[0.144 - 1.96(0.043),\thinspace 0.144 + 1.96(0.043)] = [0.0597, 0.2283] \simeq [0.060, 0.228]$, whose exact square roots are $[\sqrt{0.060}, \sqrt{0.228}] = [0.2449, 0.4775]$; meanwhile for $g(v) = \sqrt{v}$ ($g'(v) = \frac{1}{2\sqrt{v}}$), $\widehat{\sigma} = \sqrt{0.144} = 0.37947$ and the delta-method standard error is $\frac{s^{\mathrm{asy}}(\widehat{\sigma}^2)}{2\widehat{\sigma}} = \frac{0.043}{2(0.37947)} = 0.05666 \simeq 0.057$, giving $[0.379 - 1.96(0.057),\thinspace 0.379 + 1.96(0.057)] = [0.267, 0.491]$ (`[0.265, 0.493]` at machine precision), which shifts upward relative to $[0.245, 0.477]$ by Jensen's concavity gap, whereas for the percentile interval $[\sqrt{0.062}, \sqrt{0.220}] = [0.2490, 0.4690] \simeq [0.249, 0.469]$ holds identically by `Result (10.8 transformation-respecting percentile interval)`.

**Note.** Section 10.8 Percentile Interval. Source passage: Ch_10/Ch_10.md, lines 401-405; manuscript p. 267-268.
