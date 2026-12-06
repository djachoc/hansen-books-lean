[Probability and Statistics: records](../README.md) / [`exercises_ch15`](README.md)

### Exercise 15.2

**Depends on:** Definition (15.2 weighted mean squared error), Result (15.2 weighted bias-variance decomposition)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 15.2** Let $\widehat{\theta}$ and $\widetilde{\theta}$ be two estimators. Suppose $\widehat{\theta}$ is unbiased. Suppose $\widetilde{\theta}$ is biased but has variance which is 0.09 less than $\widehat{\theta}$.

(a) If $\widetilde{\theta}$ has a bias of $-0.1$ which estimator is preferred based on MSE?

(b) Find the level of the bias of $\widetilde{\theta}$ at which the two estimators have the same MSE.

**Note (addendum).** Mathematical completion (problem hypotheses): Implicitly assumes scalar estimators $\widehat{\theta}, \widetilde{\theta}$ of a scalar parameter $\theta \in ℝ$ ($K = 1$, unweighted MSE as in `Definition 6.10` and `Theorem 6.5`) with finite second moments $𝔼[\widehat{\theta}^{2}] \lt \infty$ and $𝔼[\widetilde{\theta}^{2}] \lt \infty$, and $\mathop{\mathrm{var}}\nolimits[\widehat{\theta}] \ge 0.09$ so that $\mathop{\mathrm{var}}\nolimits[\widetilde{\theta}] = \mathop{\mathrm{var}}\nolimits[\widehat{\theta}] - 0.09 \ge 0$ is non-negative.

**Note.** Section 15.10 Exercises. Source passage: Ch_15/Ch_15.md, lines 448-452; manuscript p. 314.
