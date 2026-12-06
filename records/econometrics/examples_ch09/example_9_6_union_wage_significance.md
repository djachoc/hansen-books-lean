[Econometrics: records](../README.md) / [`examples_ch09`](README.md)

### Example (9.6 union wage significance)

**Depends on:** Example (9.1 union wage hypothesis), Definition (9.6 statistical significance), Definition (9.2 absolute t-statistic), Definition (9.5 Type II error and power), Example (Section 4.19 Empirical Example)

**Statement.**
Let us return to the example about the union wage premium as measured in Table 4.1. The absolute t-statistic for the coefficient on "Male Union Member" is ${0.095} / 0.020=4.7$, which is greater than the $5 {\char"25}$ asymptotic critical value of 1.96. Therefore we reject the hypothesis that union membership does not affect wages for men. In this case we can say that union membership is statistically significant for men. However, the absolute t-statistic for the coefficient on "Female Union Member" is ${0.023} / 0.020=1.2$, which is less than 1.96 and therefore we do not reject the hypothesis that union membership does not affect wages for women. In this case we find that membership for women is not statistically significant.

When a test accepts a null hypothesis (when a test is not statistically significant) a common misinterpretation is that this is evidence that the null hypothesis is true. This is incorrect. Failure to reject is by itself not evidence. Without an analysis of power we do not know the likelihood of making a Type II error and thus are uncertain. In our wage example it would be a mistake to write that "the regression finds that female union membership has no effect on wages". This is an incorrect and most unfortunate interpretation. The test has failed to reject the hypothesis that the coefficient is zero but that does not mean that the coefficient is actually zero.

**Note (printed slip).** The text cites Table 4.1; the union coefficients and standard errors are in Table 4.2 (Section 4.19). Section 9.1 quotes the “Female Union Member” coefficient as 0.022, but Table 4.2 gives the 0.023 used here.

**Note (addendum).** Mathematical completion: At the Table 4.2 figures (`Example (Section 4.19 Empirical Example)`), $0.095/0.020 = 4.75 \gt 1.96$ ($p = 2(1 - \Phi(4.75)) \approx 2.03 \times 10^{-6}$) and $0.023/0.020 = 1.15 \lt 1.96$ ($p = 2(1 - \Phi(1.15)) \approx 0.2501$). Crucially, the $95{\char"25}$ confidence interval for the female union coefficient is $0.023 \pm 1.96(0.020) = [-0.0162, 0.0622]$, which includes positive wage effects exceeding $6{\char"25}$, and by `Theorem 9.10` a true premium of $\theta = 0.020$ (${\delta \approx 1}$) has two-sided $5{\char"25}$ asymptotic power $\Phi(1 - 1.96) + \Phi(-1 - 1.96) \approx 0.170$, i.e. an $83{\char"25}$ Type II error probability of failing to reject $\theta = 0$.

**Note.** Section 9.6 Statistical Significance. Source passage: Ch_09/Ch_09.md, lines 165-167; manuscript p. 226.
