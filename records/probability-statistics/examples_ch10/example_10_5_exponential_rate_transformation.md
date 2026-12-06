[Probability and Statistics: records](../README.md) / [`examples_ch10`](README.md)

### Example (10.5 exponential rate transformation)

**Depends on:** Example (10.3 exponential likelihood maximization), Theorem 10.3

**Statement.**
**Example**: $f(x \mid \lambda)=\lambda^{-1} \exp (-x / \lambda)$. We know the MLE is $\widehat{\lambda}=\bar{X} _ {n}$. Set $\beta=1 / \lambda$ so $h(\lambda)=1 / \lambda$. The log density of the reparameterized model is $\log f(x \mid \beta)=\log \beta-x \beta$. The log-likelihood function is

$$
    \ell _ {n}(\beta)=n \log \beta-\beta n \bar{X} _ {n}
$$

which has maximizer $\widehat{\beta}=1 / \bar{X} _ {n}=h\left(\bar{X} _ {n}\right)$ as claimed.

**Note (addendum).** Mathematical completion: Assumes $\bar{X} _ {n} \gt 0$ (which holds with probability ${1}$), with $h : (0, \infty) \to (0, \infty)$, $h(\lambda) = 1/\lambda$, a smooth bijection. Unlike the scale log-likelihood $\ell _ {n}(\lambda)$ (`Example (10.3 exponential likelihood curvature)`), the canonical exponential-family rate log-likelihood $\ell _ {n}^{\ast}(\beta) = n\log\beta - n\bar{X} _ {n}\beta$ is strictly globally concave on $(0, \infty)$ since $\frac{d^{2}}{d\beta^{2}}\ell _ {n}^{\ast}(\beta) = -n/\beta^{2} \lt 0$ for all ${\beta \gt 0}$, so the unique critical point $\widehat{\beta} = 1/\bar{X} _ {n}$ is immediately certified as the unique global maximizer (just as Olsen's reparameterization $(\alpha, h) = (\beta/\sigma, 1/\sigma)$ globally concavifies the Tobit log-likelihood in `hansen_2022_econometrics :: Result (27.5 Olsen global concavity of reparameterized Tobit log-likelihood)`).

**Note.** Section 10.5 Invariance Property. Source passage: Ch_10/Ch_10.md, lines 234-240; manuscript p. 197.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
