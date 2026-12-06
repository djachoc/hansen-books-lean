[Probability and Statistics: records](../README.md) / [`ch03`](README.md)

### Definition (3.6 Poisson distribution)

**Depends on:** none

**Statement.**
A **Poisson** random variable has support on the non-negative integers.

$$
    \begin{aligned}
    \pi(x \mid \lambda) & =\frac{e^{-\lambda} \lambda^{x}}{x!}, \quad x=0,1,2 \ldots, \cr
    \lambda & \gt0 .
    \end{aligned}
$$

The parameter $\lambda$ indexes the mean and spread. In economics the Poisson distribution is often used for arrival times. Econometricians use it for count (integer-valued) data.

**Note (addendum).** The text describes the Poisson distribution as a model for arrival times. In a Poisson process this distribution describes the number of arrivals in an interval, while the time between arrivals is exponential.

**Note (addendum).** Mathematical completion: Setting $\pi(x \mid \lambda) = 0$ for $x \notin ℕ _ {0} := \lbrace0, 1, 2, \dots\rbrace$, for every ${\lambda \gt 0}$ (and $\lambda = 0$ under $0^{0} = 1$, giving unit mass at ${0}$) we have $\pi(x \mid \lambda) \gt 0$ on $ℕ _ {0}$ and $\sum _ {x=0}^{\infty} \pi(x \mid \lambda) = e^{-\lambda}\sum _ {x=0}^{\infty} \frac{\lambda^{x}}{x!} = e^{-\lambda}e^{\lambda} = 1$ from the Maclaurin series of $\exp(\lambda)$ (`Definition A.10`; Johnson, Kemp, and Kotz (2005, Chapter 4)). The Poisson law arises as the rare-event limit of `Definition (3.4 binomial distribution)` (Bass (2024, Proposition 21.47)): if $X _ {n} \sim \mathop{\mathrm{Binomial}}\nolimits(n, p _ {n})$ with $np _ {n} \to \lambda \gt 0$, then for each fixed $x \in ℕ _ {0}$, $\pi(x \mid n, p _ {n}) = \frac{(np _ {n})^{x}}{x!}\prod _ {j=0}^{x-1}(1 - \frac{j}{n})(1 - p _ {n})^{-x}(1 - p _ {n})^{n} \to \frac{e^{-\lambda}\lambda^{x}}{x!}$ as $n \to \infty$ since $(1 - p _ {n})^{n} = \exp(n\log(1 - p _ {n})) \to e^{-\lambda}$ (cf. part 2 of Theorem A.7), and is uniquely characterized on $ℕ _ {0}$ by the Stein–Chen identity $𝔼[\lambda g(X+1) - Xg(X)] = 0$ for bounded $g$ (Ross (2011, Lemma 4.1)). In econometrics, conditional Poisson laws define count-data regression and pseudo-maximum likelihood in companion `hansen_2022_econometrics :: Definition (26.11 count data and Poisson regression)` and `hansen_2022_econometrics :: Result (26.11 Poisson QMLE under CEF specification)`.

**Note.** Section 3.6 Poisson Distribution. Source passage: Ch_03/Ch_03.md, lines 134-143; manuscript p. 58.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Johnson, Norman L., Adrienne W. Kemp, and Samuel Kotz (2005): *Univariate Discrete Distributions*, Third Edition, Wiley. · [DOI 10.1002/0471715816](https://doi.org/10.1002/0471715816) (4) Ross, N. (2011), "Fundamentals of Stein's method", Probability Surveys 8, 210-293. · [DOI 10.1214/11-PS182](https://doi.org/10.1214/11-PS182)
