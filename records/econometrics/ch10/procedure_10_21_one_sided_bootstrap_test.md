[Econometrics: records](../README.md) / [`ch10`](README.md)

### Procedure (10.21 one-sided bootstrap test)

**Depends on:** Procedure (10.21 bootstrap t-test)

**Statement.**
If desired, the bootstrap test can be implemented as a one-sided test. In this case the statistic is the signed version of the t-ratio, and bootstrap critical values are calculated from the upper tail of the distribution for the alternative $ℍ _ {1}: \theta\gt\theta _ {0}$, and from the lower tail for the alternative $ℍ _ {1}: \theta\lt\theta _ {0}$. There is a connection between the one-sided tests and the percentile-t confidence interval. The latter is the set of parameter values $\theta$ which are not rejected by either one-sided $100 \alpha / 2 {\char"25}$ bootstrap t-test.

**Note (addendum).** Mathematical completion: Beware the direction sign when inverting one-sided bootstrap $t$-tests into one-sided $\text{percentile-}t$ confidence intervals: rejecting $ℍ _ 0 : \theta = \theta _ 0$ against $ℍ _ 1 : \theta \gt \theta _ 0$ when $T(\theta _ 0) = (\widehat{\theta} - \theta _ 0)/s(\widehat{\theta}) \gt q _ {1-\alpha}^\ast$ inverts to the lower one-sided confidence interval $\lbrace\theta _ 0 : T(\theta _ 0) \le q _ {1-\alpha}^\ast\rbrace = [\widehat{\theta} - s(\widehat{\theta}) q _ {1-\alpha}^\ast, \infty)$, whereas rejecting against $ℍ _ 1 : \theta \lt \theta _ 0$ when $T(\theta _ 0) \lt q _ \alpha^\ast$ inverts to the upper one-sided confidence interval $(-\infty, \widehat{\theta} - s(\widehat{\theta}) q _ \alpha^\ast]$.

**Note.** Section 10.21 Bootstrap Hypothesis Tests. Source passage: Ch_10/Ch_10.md, lines 1191-1191; manuscript p. 287.
