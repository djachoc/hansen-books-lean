[Econometrics: records](../README.md) / [`examples_ch09`](README.md)

### Example (9.8 marriage wage intervals)

**Depends on:** Example (9.7 marriage wage p-values)

**Statement.**
For example, consider the question about the effect of marriage status on mean log wages. We had found that the effect is "highly significant" for men and "close to significant" for women. Now, let's construct asymptotic 95\% confidence intervals for the coefficients. The one for men is [0.19, 0.23] and that for women is [-0.00, 0.03]. This shows that average wages for married men are about 19-23\% higher than for unmarried men, which is substantial, while the difference for women is about 0-3\%, which is small. These *magnitudes* are more informative than the results of the hypothesis tests.

**Note (addendum).** Mathematical completion: From Table 4.2 (`Example (Section 4.19 Empirical Example)`: $\widehat{\beta} _ {\mathrm{MM}} = 0.211, s = 0.010$; $\widehat{\beta} _ {\mathrm{MF}} = 0.016, s = 0.010$), (7.35) gives $0.211 \pm 1.96(0.010) = [0.1914, 0.2306] \simeq [0.19, 0.23]$ (corresponding to exact percentage wage differentials $e^{\beta} - 1 \in [21.1{\char"25}, 25.9{\char"25}]$ by `Result (2.4 percentage differences and logarithms)`) and $0.016 \pm 1.96(0.010) = [-0.0036, 0.0356] \simeq [-0.00, 0.03]$ (which contains ${0}$, matching $p = 0.094 \ge 0.05$ by `Definition (9.19 test statistic inversion)`).

**Note.** Section 9.8 t-ratios and the Abuse of Testing. Source passage: Ch_09/Ch_09.md, lines 243-243; manuscript p. 229.
