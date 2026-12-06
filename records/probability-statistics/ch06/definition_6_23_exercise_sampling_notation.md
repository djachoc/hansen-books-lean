[Probability and Statistics: records](../README.md) / [`ch06`](README.md)

### Definition (6.23 exercise sampling notation)

**Depends on:** Definition 6.2, Definition 6.7, Definition (6.7 plug-in variance and standard deviation), Definition (6.13 bias-corrected variance estimator)

**Statement.**
Most of the problems assume a random sample $\left\lbrace X _ {1}, X _ {2}, \ldots, X _ {n}\right\rbrace$ from a common distribution $F$ with density $f$ such that $𝔼[X]=\mu$ and $\mathop{\mathrm{var}}\nolimits[X]=\sigma^{2}$ for a generic random variable $X \sim F$. The sample mean and variances are denoted $\bar{X} _ {n}$ and $\widehat{\sigma}^{2}=n^{-1} \sum _ {i=1}^{n}\left(X _ {i}-\bar{X} _ {n}\right)^{2}$, with the bias-corrected variance $s^{2}=(n-1)^{-1} \sum _ {i=1}^{n}\left(X _ {i}-\bar{X} _ {n}\right)^{2}$.

**Note (addendum).** Mathematical completion: Across Section 6.23, $\bar{X} _ {n}$ and $\widehat{\sigma}^{2}$ require $n \ge 1$, whereas every exercise referencing $s^{2}$ implicitly requires $n \ge 2$; $\mathop{\mathrm{var}}\nolimits[X] = \sigma^{2} \lt \infty$ assumes $𝔼[X^{2}] \lt \infty$ (while exercises involving higher moments require finite higher moments specified individually); and although a density $f$ is mentioned here, only the order-statistic density parts of Exercise 6.16 and Exercise 6.17 require absolute continuity of $F$ (for example, Exercise 6.11 is discrete).

**Note.** Section 6.23 Exercises. Source passage: Ch_06/Ch_06.md, lines 862-862; manuscript p. 146.
