[Econometrics: records](../README.md) / [`ch09`](README.md)

### Definition (9.18 exact sampling distribution)

**Depends on:** none

**Statement.**
Recall, our data consist of observations $\left(Y _ {i}, X _ {i}\right)$ which are random draws from a population distribution $F$. Let $\theta$ be a parameter and let $T=T\left(\left(Y _ {1}, X _ {1}\right), \ldots,\left(Y _ {n}, X _ {n}\right), \theta\right)$ be a statistic of interest, for example an estimator $\widehat{\theta}$ or a t-statistic $(\widehat{\theta}-\theta) / s(\widehat{\theta})$. The exact distribution of $T$ is

$$
    G(u, F)=ℙ[T \leq u \mid F] .
$$

While the asymptotic distribution of $T$ might be known, the exact (finite sample) distribution $G$ is generally unknown.

Monte Carlo simulation uses numerical simulation to compute $G(u, F)$ for selected choices of $F$. This is useful to investigate the performance of the statistic $T$ in reasonable situations and sample sizes. The basic idea is that for any given $F$ the distribution function $G(u, F)$ can be calculated numerically through simulation. The name **Monte Carlo** derives from the Mediterranean gambling resort where games of chance are played.

**Note (addendum).** Mathematical completion: Formally, for a fixed sample size $n \ge 1$ and population distribution $F$ on $(ℝ \times ℝ^{k}, ℬ(ℝ \times ℝ^{k}))$ with implied parameter $\theta = \theta(F)$, if $T(\cdot, \theta(F))$ is Borel measurable and $F^{\otimes n}$-almost surely finite, $u \mapsto G(u, F) := F^{\otimes n}(\lbrace z \in (ℝ \times ℝ^{k})^{n} : T(z, \theta(F)) \le u\rbrace)$ is the exact finite-sample pushforward CDF of $T$ under $F^{\otimes n}$ (`hansen_2022_probabilitystatistics :: Definition (6.8 sampling distribution)`).

**Note.** Section 9.18 Monte Carlo Simulation. Source passage: Ch_09/Ch_09.md, lines 745-753; manuscript p. 241.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
