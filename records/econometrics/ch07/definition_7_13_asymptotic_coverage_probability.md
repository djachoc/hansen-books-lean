[Econometrics: records](../README.md) / [`ch07`](README.md)

### Definition (7.13 asymptotic coverage probability)

**Depends on:** Definition (7.13 coverage probability), Definition (7.13 conventional asymptotic confidence interval), Definition (7.12 asymptotically pivotal statistic)

**Statement.**
We call the limit the **asymptotic coverage probability** and call $\widehat{C}$ an asymptotic $1-\alpha {\char"25}$ confidence interval for $\theta$. Since the t-ratio is asymptotically pivotal the asymptotic coverage probability is independent of the parameter $\theta$.

**Note (addendum).** Mathematical completion: Pointwise asymptotic coverage $\lim _ {n \to \infty}ℙ _ {P}[\theta(P) \in \widehat{C} _ {n}] = 1 - \alpha$ for each fixed $P \in 𝒫$ (`Theorem 7.12`) is strictly weaker than *uniform* asymptotic coverage $\liminf _ {n \to \infty}\inf _ {P \in 𝒫}ℙ _ {P}[\theta(P) \in \widehat{C} _ {n}] = 1 - \alpha$ (`hansen_2022_probabilitystatistics :: Definition 14.8`): over the unrestricted class $𝒫$ satisfying `Assumptions 7.2`–`7.4`, uniform asymptotic coverage of (7.35) equals ${0}$ even for the intercept-only sample mean (Bahadur and Savage (1956, Corollary 2); `hansen_2022_probabilitystatistics :: Definition 14.8` completion), whereas uniform asymptotic coverage $1 - \alpha$ holds over subclasses $𝒫 _ {0} \subset 𝒫$ with uniformly bounded $(4 + \delta)$-th moments, $\lambda _ {\min}(𝑸 _ {XX}) \ge c _ {1} \gt 0$, and $V _ {\theta}(P) \ge c _ {2} \gt 0$.

**Note.** The limit referred to here is the limit of the interval’s coverage probability as sample size increases. Section 7.13 Confidence Intervals. Source passage: Ch_07/Ch_07.md, lines 966-966; manuscript p. 181.

**Note (references).** (1) Bahadur, Raghu R. and Leonard J. Savage (1956): “The nonexistence of certain statistical procedures in nonparametric problems,” *The Annals of Mathematical Statistics*, 27, 1115-1122. · [DOI 10.1214/aoms/1177728077](https://doi.org/10.1214/aoms/1177728077) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
