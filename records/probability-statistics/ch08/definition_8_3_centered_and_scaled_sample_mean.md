[Probability and Statistics: records](../README.md) / [`ch08`](README.md)

### Definition (8.3 centered and scaled sample mean)

**Depends on:** none

**Statement.**
This suggests renormalizing the statistic as

$$
    Z _ {n}=\sqrt{n}\left(\bar{X} _ {n}-\mu\right) .
$$

**Note (addendum).** Mathematical completion: Well-posedness of $Z _ n = \sqrt{n}(\bar{X} _ n - \mu)$ with $\bar{X} _ n = \frac{1}{n}\sum _ {i=1}^n X _ i$ requires $n \ge 1$ and $𝔼\vert X _ i\vert \lt \infty$ with common mean $\mu = 𝔼[X _ i]$. The variance stabilization $𝔼[Z _ n] = 0$ and $\mathop{\mathrm{var}}\nolimits[Z _ n] = \sigma^2 \lt \infty$ invoked in Section 8.3 (`Theorem 6.1` and `Theorem 6.3`) additionally requires $𝔼[X _ i^2] \lt \infty$ with common variance $\sigma^2 = \mathop{\mathrm{var}}\nolimits[X _ i] \ge 0$ and pairwise uncorrelated observations ($\mathop{\mathrm{cov}}\nolimits(X _ i, X _ j) = 0$ for $i \ne j$, which holds under i.i.d. sampling; cf. `hansen_2022_econometrics :: Theorem 6.3`); $\sigma^2 = 0$ is permitted and yields $Z _ n = 0$ almost surely.

**Note.** Section 8.3 takes the sample mean of observations with mean μ and variance σ². The centered and scaled mean has mean zero and variance σ². Section 8.3 Sample Mean. Source passage: Ch_08/Ch_08.md, lines 25-29; manuscript p. 166.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
