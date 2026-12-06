[Probability and Statistics: records](../README.md) / [`exercises_ch17`](README.md)

### Exercise 17.7

**Depends on:** Definition (17.6 kernel variance estimators and standard errors), Definition (17.3 kernel density estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 17.7** Using the asymptotic formula (17.9) to calculate standard errors $s(x)$ for $\widehat{f}(x)$, find an expression which indicates when $\widehat{f}(x)-2 s(x)\lt0$, which means that the asymptotic 95\% confidence interval contains negative values. For what values of $x$ is this likely (that is, around the mode or towards the tails)? If you generate a plot of $\widehat{f}(x)$ with confidence bands, and the latter include negative values, how should you interpret this?

**Referenced equations:**

$$
    \widehat{V} _ {\widehat{f}}(x)=\frac{\widehat{f}(x) R _ {K}}{n h} . \qquad (17.9)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $n \ge 1$, $h \gt 0$, and $K$ satisfies `Definition 17.1` so that $\widehat{f}(x) \ge 0$ and $R _ K \gt 0$, making $s(x) = \widehat{V} _ {\widehat{f}}(x)^{1/2} = (\widehat{f}(x)R _ K / (nh))^{1/2}$ well-defined and nonnegative. Note also the boundary case $\widehat{f}(x) = 0$ (which occurs outside the union of observation windows for compactly supported kernels, whereas $\widehat{f}(x) \gt 0$ everywhere for the Gaussian kernel): when $\widehat{f}(x) = 0$, $s(x) = 0$ and $\widehat{f}(x) - 2s(x) = 0$, so strict inequality $\widehat{f}(x) - 2s(x) \lt 0$ requires distinguishing $\widehat{f}(x) \gt 0$ from $\widehat{f}(x) = 0$.

**Note.** Section 17.17 Exercises. Source passage: Ch_17/Ch_17.md, lines 745-745; manuscript p. 355.
