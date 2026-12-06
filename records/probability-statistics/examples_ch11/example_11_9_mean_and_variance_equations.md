[Probability and Statistics: records](../README.md) / [`examples_ch11`](README.md)

### Example (11.9 mean and variance equations)

**Depends on:** Definition (11.9 moment equation estimator)

**Statement.**
For example, the mean and variance satisfy

$$
    𝔼\left[\begin{array}{c}
    (X-\mu)^{2}-\sigma^{2} \cr
    (X-\mu)
    \end{array}\right]=0 .
$$

We can set

$$
    m\left(x, \mu, \sigma^{2}\right)=\binom{(x-\mu)^{2}-\sigma^{2}}{(x-\mu)} .
$$

The population moment condition is

$$
    𝔼\left[m\left(X, \mu, \sigma^{2}\right)\right]=0 .
$$

The sample estimator of $𝔼\left[m\left(X, \mu, \sigma^{2}\right)\right]$ is

$$
    0=\bar{m} _ {n}\left(\mu, \sigma^{2}\right)=\binom{\frac{1}{n} \sum _ {i=1}^{n}\left(X _ {i}-\mu\right)^{2}-\sigma^{2}}{\frac{1}{n} \sum _ {i=1}^{n}\left(X _ {i}-\mu\right)} .
$$

The estimators $\left(\widehat{\mu}, \widehat{\sigma}^{2}\right)$ solve

$$
    0=\bar{m} _ {n}\left(\widehat{\mu}, \widehat{\sigma}^{2}\right) .
$$

These are identical to the sample mean and variance.

**Note (printed slip).** The definition of the sample moment vector prints “0 = m̄ₙ(μ, σ²) = …”; omit the leading “0 =”, since m̄ₙ vanishes at the estimators (μ̂, σ̂²) in the next display rather than at the population parameters (μ, σ²).

**Note (addendum).** Mathematical completion: Well-posedness of $𝔼[m(X, \mu, \sigma^{2})]$ requires $𝔼[X^{2}] \lt \infty$, while Theorem 11.4 requires $𝔼\Vert m(X, \mu, \sigma^{2})\Vert^{2} \lt \infty \iff 𝔼[X^{4}] \lt \infty$ and $\sigma^{2} \gt 0$ for interiority in $ℝ \times (0, \infty)$. The sample equations form a sequential two-step system that solves uniquely for every sample: $\frac{1}{n}\sum _ {i=1}^{n}(X _ {i} - \widehat{\mu}) = 0$ gives $\widehat{\mu} = \bar{X} _ {n}$, and substituting $\widehat{\mu}$ into the first coordinate gives $\widehat{\sigma}^{2} = \frac{1}{n}\sum _ {i=1}^{n}(X _ {i} - \bar{X} _ {n})^{2}$. Moreover, evaluating the transposed Jacobian $𝑸 = 𝔼[\frac{\partial}{\partial(\mu, \sigma^{2})}m(X, \mu, \sigma^{2})^{\prime}]$ at the truth gives anti-diagonal $𝑸 = \bigl(\substack{0\cr -1}\mkern4mu \substack{-1\cr 0}\bigr)$ because the cross-derivative $𝔼[\frac{\partial}{\partial \mu}((X - \mu)^{2} - \sigma^{2})] = -2𝔼[X - \mu] = 0$ vanishes; by Newey and McFadden (1994, Theorem 6.1), first-step estimation of $\widehat{\mu}$ has zero first-order asymptotic effect on $\widehat{\sigma}^{2}$, recovering $𝑸^{-1\prime}\Omega 𝑸^{-1} = \bigl(\substack{\sigma^{2}\cr \mu _ {3}}\mkern4mu \substack{\mu _ {3}\cr \mu _ {4} - \sigma^{4}}\bigr)$ and matching `Example (11.4 variance)`.

**Note.** Section 11.9 Moment Equations. Source passage: Ch_11/Ch_11.md, lines 687-720; manuscript p. 237-238.

**Note (references).** (1) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)
