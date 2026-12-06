[Probability and Statistics: records](../README.md) / [`ch03`](README.md)

### Definition (3.12 standard normal and scaled density notation)

**Depends on:** Definition (3.12 normal distribution)

**Statement.**
When $\mu=0$ and $\sigma^{2}=1$ it is called the **standard normal**. The standard normal density function is typically written as $\phi(x)$, and the distribution function as $\Phi(x)$.
The normal density function can be written as $\phi _ {\sigma}(x-\mu)$ where $\phi _ {\sigma}(u)=\sigma^{-1} \phi(u / \sigma)$. $\mu$ is a location parameter and $\sigma^{2}$ is a scale parameter.

**Note (addendum).** Mathematical completion: Here $\sigma = +\sqrt{\sigma^{2}} \gt 0$ denotes the positive standard deviation, $\Phi(x) = \int _ {-\infty}^{x} \phi(u)\thinspace du$ is smooth and strictly increasing onto $(0, 1)$ with $\Phi(-x) = 1 - \Phi(x)$ (`Result (5.2 standard normal symmetry)`) and $F(x \mid \mu, \sigma^{2}) = \Phi((x - \mu)/\sigma)$, and $\phi _ {\sigma}(x - \mu) = \sigma^{-1}\phi((x - \mu)/\sigma) = f(x \mid \mu, \sigma^{2})$. In standard location-scale terminology ($X = \mu + \sigma Z$ with $Z \sim \mathrm{N}(0, 1){}$), ${\sigma \gt 0}$ is the linear scale parameter (sharing the units of $X$ and $\mu$), while $\sigma^{2} \gt 0$ is the variance (squared-scale) parameter; $\Phi$ and $\phi$ directly parameterize probit binary choice and Tobit/truncated-normal conditional means (Theorem 5.8 and Theorem 5.9; companion `hansen_2022_econometrics :: Definition (25.3 probit model)`, `hansen_2022_econometrics :: Definition (27.2 Tobit regression model)`, and `hansen_2022_econometrics :: Result (27.3 censored and truncated conditional means)`).

**Note.** Section 3.12 Normal Distribution. Source passage: Ch_03/Ch_03.md, lines 273-274; manuscript p. 61.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
