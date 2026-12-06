[Econometrics: records](../README.md) / [`ch05`](README.md)

### Definition (5.2 univariate normal distribution)

**Depends on:** Definition (5.2 standard normal distribution)

**Statement.**
If $Z \sim \mathrm{\nobreakspace N}(0,1)$ and $X=\mu+\sigma Z$ for $\mu \in ℝ$ and ${\sigma \geq 0}$ then $X$ has the **univariate normal distribution**, written $X \sim \mathrm{\nobreakspace N}\left(\mu, \sigma^{2}\right)$. By change-of-variables $X$ has the density

$$
    f(x)=\frac{1}{\sqrt{2 \pi \sigma^{2}}} \exp \left(-\frac{(x-\mu)^{2}}{2 \sigma^{2}}\right), \quad-\infty\lt x\lt\infty .
$$

The expectation and variance of $X$ are $\mu$ and $\sigma^{2}$, respectively.

**Note (addendum).** Mathematical completion: Although the affine definition $X = \mu + \sigma Z$ permits ${\sigma \ge 0}$ (and $\mu + \sigma Z \sim \mathrm{N}(\mu, \sigma^{2})$ holds for ${\sigma \lt 0}$ as well since $-Z \sim \mathrm{N}(0, 1){}$), the displayed Lebesgue density $f(x)$ requires strict positivity ${\sigma \gt 0}$ (`hansen_2022_probabilitystatistics :: Theorem 5.2`): at $\sigma = 0$, $X = \mu$ almost surely has the Dirac point-mass law $\delta _ {\mu}$, which is singular with respect to Lebesgue measure and has no density on $ℝ$. For ${\sigma \gt 0}$, $g(z) = \mu + \sigma z$ is a smooth bijection $ℝ \to ℝ$ with inverse $g^{-1}(x) = (x - \mu)/\sigma$ and Jacobian $\vert(g^{-1})'(x)\vert = 1/\sigma$, giving $f(x) = \sigma^{-1}\phi((x - \mu)/\sigma)$, while $𝔼[X] = \mu$ and $\mathop{\mathrm{var}}\nolimits[X] = \sigma^{2}$ hold for all ${\sigma \ge 0}$.

**Note.** Section 5.2 The Normal Distribution. Source passage: Ch_05/Ch_05.md, lines 44-50; manuscript p. 139.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
