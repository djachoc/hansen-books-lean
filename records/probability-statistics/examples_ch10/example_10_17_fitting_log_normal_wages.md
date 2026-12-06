[Probability and Statistics: records](../README.md) / [`examples_ch10`](README.md)

### Example (10.17 fitting log-normal wages)

**Depends on:** Example (10.17 hourly wage density), Definition 10.12, Theorem 10.14

**Statement.**
For example, to estimate the parameters of a log-normal approximating model, we estimate the log-normal distribution, which is identical to fitting a normal model to the logarithm. This produces the best-fitting log-normal density function in the sense of minimizing the Kullback-Leibler divergence.

**Note (addendum).** Mathematical completion: Assume $X _ {i} \gt 0$ a.s. For $(\mu, \sigma^{2}) \in ℝ \times (0, \infty)$ and $Y _ {i} := \log X _ {i}$, the log-normal log-density decomposes via the change-of-variables Jacobian $d y/d x = 1/x$ (`Theorem 2.2`) as $\log f(X _ {i} \mid \mu, \sigma^{2}) = -\log X _ {i} - \frac{1}{2}\log(2\pi\sigma^{2}) - \frac{(Y _ {i} - \mu)^{2}}{2\sigma^{2}} = -\log X _ {i} + \log \phi _ {\mu,\sigma^{2}}(Y _ {i})$. Since $-\sum _ {i=1}^{n}\log X _ {i}$ does not depend on $(\mu, \sigma^{2})$, maximizing $\ell _ {n}(\mu, \sigma^{2})$ is algebraically identical to normal MLE on $\lbrace Y _ {1}, \dots, Y _ {n}\rbrace$ (yielding $\widehat{\mu} = \bar{Y} _ {n}$ and $\widehat{\sigma}^{2} = n^{-1}\sum _ {i=1}^{n}(Y _ {i} - \bar{Y} _ {n})^{2}$ whenever the $Y _ {i}$ are not all equal). At the population level, assuming $𝔼[(\log X)^{2}] \lt \infty$ and $\mathop{\mathrm{var}}\nolimits[\log X] \gt 0$, maximizing $\ell(\mu, \sigma^{2}) = -𝔼[\log X] - \frac{1}{2}\log(2\pi\sigma^{2}) - \frac{\mathop{\mathrm{var}}\nolimits[\log X] + (𝔼[\log X] - \mu)^{2}}{2\sigma^{2}}$ (and, when $\int _ {0}^{\infty} f(x)\vert\log f(x)\vert\thinspace dx \lt \infty$, minimizing $\mathop{\mathrm{KLIC}}\nolimits(f, f _ {\mu,\sigma^{2}})$ via `Theorem 10.14`) yields the unique pseudo-true parameters $\mu _ {0} = 𝔼[\log X]$ and $\sigma _ {0}^{2} = \mathop{\mathrm{var}}\nolimits[\log X]$.

**Note.** Section 10.17 Approximating Models. Source passage: Ch_10/Ch_10.md, lines 1045-1045; manuscript p. 215.
