[Econometrics: records](../README.md) / [`ch03`](README.md)

### Definition (3.3 sample mean)

**Depends on:** Definition (3.2 dataset and sample)

**Statement.**
To start, suppose that we are interested in the population mean $\mu$ of a random variable $Y$ with distribution function $F$

$$
    \mu=𝔼[Y]=\int _ {-\infty}^{\infty} y d F(y). \qquad (3.5)
$$

The expectation $\mu$ is a function of the distribution $F$. To estimate $\mu$ given $n$ random variables $Y _ {i}$ from $F$ a natural estimator is the sample mean

$$
    \widehat{\mu}=\bar{Y}=\frac{1}{n} \sum _ {i=1}^{n} Y _ {i} .
$$

Notice that we have written this using two pieces of notation. The notation $\bar{Y}$ with the bar on top is conventional for a sample mean. The notation $\widehat{\mu}$ with the hat " $\wedge$ " is conventional in econometrics to denote an estimator of the parameter $\mu$. In this case $\bar{Y}$ is the estimator of $\mu$, so $\widehat{\mu}$ and $\bar{Y}$ are the same. The sample mean $\bar{Y}$ can be viewed as the natural analog of the population mean (3.5) because $\bar{Y}$ equals the expectation (3.5) with respect to the empirical distribution – the discrete distribution which puts weight ${1} / n$ on each observation $Y _ {i}$. There are other justifications for $\bar{Y}$ as an estimator for $\mu$. We will defer these discussions for now. Suffice it to say that it is the conventional estimator.

**Note (addendum).** Mathematical completion: Well-posedness of the population expectation $\mu = 𝔼[Y] = \int _ {-\infty}^{\infty} y\thinspace dF(y)$ in (3.5) as a finite real Lebesgue–Stieltjes integral requires integrability $𝔼\vert Y\vert = \int _ {-\infty}^{\infty} \vert y\vert\thinspace dF(y) \lt \infty$ (`Integrable` in `Mathlib`; cf. `hansen_2022_probabilitystatistics :: Definition (2.26 well-defined expectation)`), whereas for any integer $n \ge 1$ and Borel-measurable $Y _ {1}, \dots, Y _ {n} : \Omega \to ℝ$, the sample mean $\bar{Y} = n^{-1}\sum _ {i=1}^{n} Y _ {i} = \int _ {-\infty}^{\infty} y\thinspace d\widehat{F} _ {n}(y)$—the exact expectation under the random empirical probability measure $\widehat{F} _ {n} := n^{-1}\sum _ {i=1}^{n} \delta _ {Y _ {i}}$—is a well-defined Borel-measurable random variable even when $𝔼\vert Y\vert$ fails to exist (e.g., Cauchy $F$), and satisfies $𝔼[\bar{Y}] = \mu$ whenever $𝔼\vert Y _ {i}\vert \lt \infty$ and $𝔼[Y _ {i}] = \mu$ for $1 \le i \le n$.

**Note.** Section 3.3 Moment Estimators. Source passage: Ch_03/Ch_03.md, lines 56-68; manuscript p. 62.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
