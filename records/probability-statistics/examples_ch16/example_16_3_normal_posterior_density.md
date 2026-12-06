[Probability and Statistics: records](../README.md) / [`examples_ch16`](README.md)

### Example (16.3 normal posterior density)

**Depends on:** Example (16.2 normal marginal density), Definition (16.3 posterior density), Theorem 5.17

**Statement.**
Take our earlier example where $X \sim \mathrm{\nobreakspace N}(\theta, 1)$ and $\theta \sim \mathrm{N}(0,1)$. We can calculate from Theorem 5.17 that the posterior density is $\theta \sim \mathrm{N}\left(\frac{X}{2}, \frac{1}{2}\right)$.

**Note (addendum).** Mathematical completion: The notation $\theta \sim \mathrm{N}(X/2, 1/2)$ denotes the conditional posterior distribution $\theta \mid X \sim \mathrm{N}(X/2, 1/2)$. In `Theorem 5.17` with $(Y, X _ {\mathrm{Thm\thinspace5.17}}) = (X, \theta)$, $\mu = 0$, $\Sigma _ {XX} = 1$, and $\Sigma _ {YY} = 1$ (so $\Sigma _ {YY} + \Sigma _ {XX} = 2 \gt 0$ is invertible), the conditional mean is $\Sigma _ {YY}(\Sigma _ {YY} + \Sigma _ {XX})^{-1}\mu + \Sigma _ {XX}(\Sigma _ {YY} + \Sigma _ {XX})^{-1}X = \frac{1}{2}(0) + \frac{1}{2}X = \frac{X}{2}$ and the conditional variance is $\Sigma _ {XX} - \Sigma _ {XX}(\Sigma _ {YY} + \Sigma _ {XX})^{-1}\Sigma _ {XX} = 1 - \frac{1}{2} = \frac{1}{2}$ (matching the precision update ${1} + 1 = 2$ of `Result (16.9 mean with known precision)` with $n = \nu = \bar{\nu} = 1$ and $\bar{\mu} = 0$).

**Note.** Section 16.3 Posterior Density. Source passage: Ch_16/Ch_16.md, lines 82-82; manuscript p. 318.
