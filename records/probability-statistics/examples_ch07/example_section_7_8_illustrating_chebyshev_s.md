[Probability and Statistics: records](../README.md) / [`examples_ch07`](README.md)

### Example (Section 7.8 Illustrating Chebyshev's)

**Depends on:** Theorem 7.1, Theorem 6.3

**Statement.**
The proof of the WLLN is based on Chebyshev's inequality. The beauty is that it applies to any distribution with a finite variance. A limitation is that the implied probability bounds can be quite imprecise.

Take the U.S. hourly wage distribution for which the variance is $\sigma^{2}=430$. Suppose we take a random sample of $n$ individuals, take the sample mean of the wages $\bar{X} _ {n}$, and use this an an estimator of the expectation $\mu$. How accurate is the estimator? For example, how large would the sample size need to be in order for the probability to be less than $1 {\char"25}$ that $\bar{X} _ {n}$ differs from the true value by less than ${\char"24} 1$ ?

We know that $𝔼\left[\bar{X} _ {n}\right]=\mu$ and $\mathop{\mathrm{var}}\nolimits\left[\bar{X} _ {n}\right]=\sigma^{2} / n=430 / n$. Chebyshev's inequality states that

$$
    ℙ\left[\left\vert\bar{X} _ {n}-\mu\right\vert \geq 1\right]=ℙ\left[\left\vert\bar{X} _ {n}-𝔼\left[\bar{X} _ {n}\right]\right\vert \geq 1\right] \leq \mathop{\mathrm{var}}\nolimits\left[\bar{X} _ {n}\right]=\frac{430}{n} .
$$

This implies the following probability bounds

$$
    ℙ\left[\left\vert\bar{X} _ {n}-\mu\right\vert \geq 1\right] \leq\left\lbrace\begin{array}{ccc}
    1 & \text { if } & n=430 \cr
    0.5 & \text { if } & n=860 \cr
    0.25 & \text { if } & n=1720 \cr
    0.01 & \text { if } & n=43,000 .
    \end{array}\right.
$$

In order for the sample mean to be within &#8203;\$1 of the true value with 99\% probability by Chebyshev's inequality, the sample size would have to be 43,000!

The reason why the sample size needs to be so large is that Chebyshev's inequality needs to hold for all possible distributions and threshold values. One way to intrepret this is that Chebyshev's inequality is conservative. The inequality is true but it can considerably overstate the probability.

Still, our calculations do illustrate the WLLN. The probability bound that $\bar{X} _ {n}$ differs from $\mu$ by ${\char"24} 1$ is steadily decreasing as $n$ increases.

**Note (printed slip).** The question asks for the probability to be less than 1% that the sample mean “differs from the true value by less than &#8203;\$1”. The event bounded in the display that follows is a difference of at least &#8203;\$1; read “differs from the true value by at least &#8203;\$1”.

**Note (addendum).** Mathematical completion: Assuming an i.i.d. (or pairwise uncorrelated identically distributed) sample with $\sigma^{2} = \mathop{\mathrm{var}}\nolimits[X _ {1}] = 430 \lt \infty$ (hence finite mean $\mu = 𝔼[X _ {1}]$), `Theorem 7.1` gives $ℙ[\vert\bar{X} _ {n} - \mu\vert \ge 1] \le 430 / n$; passing to complements gives $ℙ[\vert\bar{X} _ {n} - \mu\vert \le 1] \ge ℙ[\vert\bar{X} _ {n} - \mu\vert \lt 1] = 1 - ℙ[\vert\bar{X} _ {n} - \mu\vert \ge 1] \ge 1 - 430 / n = 0.99$ at $n = 43{,}000$ (and $n \ge 43{,}001$ if a strict upper bound $ℙ[\vert\bar{X} _ {n} - \mu\vert \ge 1] \lt 0.01$ is required). Chebyshev's $O(1 / \alpha)$ dependence on the tail level $\alpha = 0.01$ is conservative because it must accommodate heavy-tailed laws possessing only two moments (`Example (7.4 distribution tail probabilities)`): under the normal CLT approximation $\bar{X} _ {n} - \mu \approx \mathrm{N}(0, 430 / n)$ (`Theorem 8.3`), $2(1 - \Phi(\sqrt{n / 430})) \le 0.01$ requires only $n \ge 430 z _ {0.995}^{2} \approx 2{,}853.01$ ($n = 2{,}854$, ${15}$-fold smaller), and when $\vert X _ {i} - \mu\vert \le M \lt \infty$ a.s. (or $X _ {i}$ is sub-Gaussian), Hoeffding's and Bernstein's exponential concentration inequalities (Boucheron, Lugosi, and Massart (2013, Theorem 2.8); Boucheron, Lugosi, and Massart (2013, Corollary 2.11); Billingsley (1999, Theorem M20); `hansen_2022_econometrics :: Result (Bernstein's Inequality B.40)`) give $ℙ[\vert\bar{X} _ {n} - \mu\vert \ge \delta] \le 2\exp(-\frac{n\delta^{2}}{2\sigma^{2} + 2M\delta / 3})$, requiring only $n = O(\ln(1 / \alpha))$ in $\alpha$.

**Note.** Section 7.8 Illustrating Chebyshev's. Source passage: Ch_07/Ch_07.md, lines 205-230; manuscript p. 154-155.

**Note (references).** (1) Billingsley, Patrick (1999): *Convergence of Probability Measures*, Second Edition, New York: Wiley. · [DOI 10.1002/9780470316962](https://doi.org/10.1002/9780470316962) (2) Boucheron, S., Lugosi, G. and Massart, P. (2013). "Concentration Inequalities: A Nonasymptotic Theory of Independence." Oxford University Press. · [DOI 10.1093/acprof:oso/9780199535255.001.0001](https://doi.org/10.1093/acprof:oso/9780199535255.001.0001) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
