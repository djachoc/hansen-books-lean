[Probability and Statistics: records](../README.md) / [`examples_ch02`](README.md)

### Example (2.9 exponential quantiles)

**Depends on:** Definition (2.9 quantiles and percentiles)

**Statement.**
**Example**: Exponential Distribution. $F(x)=1-\exp (-x)$ for $x \geq 0$. To find a quantile $q(\alpha)$ set $\alpha=1-\exp (-x)$ and solve for $x$, thus $x=-\log (1-\alpha)$. For example the 0.9 quantile is $-\log (1-0.9) \simeq 2.3$, the 0.5 quantile is $-\log (1-0.5) \simeq 0.7$.

**Note (addendum).** Mathematical completion: With $F(x) = 0$ for $x \lt 0$ (`Example (2.8 exponential distribution)`), $F$ maps $[0, \infty)$ strictly increasingly onto $[0, 1)$, so $q(\alpha) = -\log(1 - \alpha) \in (0, \infty)$ is the unique finite $\alpha$-quantile for every $\alpha \in (0, 1)$ (while at $\alpha = 1$, $-\log(1 - \alpha) = +\infty \notin ℝ$); exact values are $q(0.9) = \log 10 \approx 2.3026$ and median $q(0.5) = \log 2 \approx 0.6931$ (compare `hansen_2022_econometrics :: Definition (2.2 quantiles and percentiles)`).

**Note.** Section 2.9 Quantiles. Source passage: Ch_02/Ch_02.md, lines 317-317; manuscript p. 31.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
