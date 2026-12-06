[Probability and Statistics: records](../README.md) / [`exercises_ch08`](README.md)

### Exercise 8.7

**Depends on:** Theorem 8.8

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 8.7** Assume $\sqrt{n}(\widehat{\theta}-\theta) \xrightarrow[d]{ } \mathrm{N}\left(0, v^{2}\right)$. Use the Delta Method to find the asymptotic distribution of the following statistics

(a) $\widehat{\theta}^{2}$.

(b) $\widehat{\theta}^{4}$.

(c) $\widehat{\theta}^{k}$.

(d) $\widehat{\theta}^{2}+\widehat{\theta}^{3}$

(e) $\frac{1}{1+\widehat{\theta}^{2}}$.

(f) $\frac{1}{1+\exp (-\widehat{\theta})}$.

**Note (addendum).** Mathematical completion (problem hypotheses): As in Section 8.10, interpret the asymptotic distribution of each statistic $h(\widehat{\theta})$ as that of the centered, $\sqrt{n}$-scaled quantity $\sqrt{n}(h(\widehat{\theta}) - h(\theta))$. In part (c), assume $k$ is a positive integer (or assume ${\theta \ne 0}$ if $k$ is a negative integer, and ${\theta \gt 0}$ if $k \in ℝ \setminus ℤ$ so $u \mapsto u^k$ is real-valued and continuously differentiable near $\theta$); obtaining a non-degenerate normal limit in any part additionally requires $v^2 \gt 0$ and $h^{\prime}(\theta) \ne 0$.

**Note.** Section 8.16 assumes a sample of independent random variables with n observations. Section 8.16 Exercises. Source passage: Ch_08/Ch_08.md, lines 532-544; manuscript p. 177.
