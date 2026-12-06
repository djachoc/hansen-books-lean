[Probability and Statistics: records](../README.md) / [`ch14`](README.md)

### Definition (14.3 normal-based interval)

**Depends on:** Definition 14.1, Definition 14.3, Definition 6.11

**Statement.**
A normal-based $1-\alpha$ confidence interval is

$$
    C=\left[\widehat{\theta}-Z _ {1-\alpha / 2} s(\widehat{\theta}), \quad \widehat{\theta}+Z _ {1-\alpha / 2} s(\widehat{\theta})\right] \qquad (14.2)
$$

where $Z _ {1-\alpha / 2}$ is the $1-\alpha / 2$ quantile of the standard normal distribution.

**Note (addendum).** Mathematical completion: Well-posedness requires $\alpha \in (0, 1)$—so $1 - \alpha/2 \in (1/2, 1)$, and because $\Phi : ℝ \to (0, 1)$ is a strictly increasing $C^{\infty}$ bijection with $\Phi(0) = 1/2$ (`hansen_2022_econometrics :: Definition (5.2 standard normal distribution)`), $Z _ {1-\alpha/2} = \Phi^{-1}(1 - \alpha/2) \in (0, \infty)$ is uniquely defined, finite, and strictly positive (`hansen_2022_econometrics :: Definition (7.13 conventional asymptotic confidence interval)`)—together with $s(\widehat{\theta}) \ge 0$ almost surely so $L \le U$ (and $s(\widehat{\theta}) \gt 0$ almost surely for exact coverage when $T = (\widehat{\theta} - \theta)/s(\widehat{\theta}) \sim \mathrm{N}(0, 1)$, or $ℙ[s(\widehat{\theta} _ {n}) \gt 0] \to 1$ for asymptotic coverage). Moreover, for smooth studentized statistics admitting a first-order Edgeworth expansion $ℙ[T _ {n} \le x] = \Phi(x) + n^{-1/2}q _ {1}(x)\phi(x) + O(n^{-1})$ with even polynomial $q _ {1}(-x) = q _ {1}(x)$ (`Theorem 9.12`; Hall (1992, Theorem 2.2)), symmetric two-sided parity cancellation $(q _ {1}(c) - q _ {1}(-c))\phi(c) = 0$ eliminates the $O(n^{-1/2})$ skewness error in (14.2), yielding two-sided coverage error $ℙ[\theta \in C] = (1 - \alpha) + O(n^{-1})$ as compared to $O(n^{-1/2})$ for one-sided intervals (`Result (9.9 normal approximation errors for t-ratios)`; `hansen_2022_econometrics :: Result (7.19 one-sided and two-sided coverage errors)`; Hall (1992, Section 2.3)).

**Note.** Section 14.3 writes the interval around the estimator, with its standard error as the scale. Later in the section the book says that the interval is exact when the t-ratio has an exact standard normal distribution and an asymptotic approximation when the t-ratio is asymptotically standard normal. Section 14.3 Simple Confidence Intervals. Source passage: Ch_14/Ch_14.md, lines 45-51; manuscript p. 297.

**Note (references).** (1) Hall, Peter (1992): *The Bootstrap and Edgeworth Expansion*, Springer-Verlag. · [DOI 10.1007/978-1-4612-4384-7](https://doi.org/10.1007/978-1-4612-4384-7) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
