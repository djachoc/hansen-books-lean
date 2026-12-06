[Econometrics: records](../README.md) / [`ch09`](README.md)

### Definition (9.6 statistical significance)

**Depends on:** Definition (9.3 significance level and asymptotic critical value), Definition (9.2 test statistic and critical value)

**Statement.**
When a test rejects $ℍ _ {0}$ at the 5\% significance level it is common to say that the statistic is **statistically significant** and if the test accepts $ℍ _ {0}$ it is common to say that the statistic is **not statistically significant** or that it is **statistically insignificant**. It is helpful to remember that this is simply a compact way of saying "Using the statistic $T$ the hypothesis $ℍ _ {0}$ can [cannot] be rejected at the asymptotic 5\% level." Furthermore, when the null hypothesis $ℍ _ {0}: \theta=0$ is rejected it is common to say that the coefficient $\theta$ is statistically significant, because the test has rejected the hypothesis that the coefficient is equal to zero.

**Note (addendum).** Mathematical completion: By `Definition (9.19 test statistic inversion)`, for the two-sided $t$-test at $\alpha = 0.05$ ($c = \Phi^{-1}(0.975) \approx 1.96$), "statistically significant" ($\vert T(0)\vert \gt c$) is logically equivalent to $0 \notin [\widehat{\theta} - c\thinspace s(\widehat{\theta}),\thinspace \widehat{\theta} + c\thinspace s(\widehat{\theta})]$, whereas "statistically insignificant" ($\vert T(0)\vert \le c$) implies only that ${0}$ lies inside the $95{\char"25}$ confidence set alongside uncountably many nonzero alternatives $\theta = O(n^{-1/2})$ whose Type II error probability $1 - \pi _ {n}(P)$ approaches $1 - \alpha = 0.95$ (`hansen_2022_probabilitystatistics :: Result (13.7 interpretation of nonrejection)`).

**Note.** Section 9.6 Statistical Significance. Source passage: Ch_09/Ch_09.md, lines 163-163; manuscript p. 226.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
