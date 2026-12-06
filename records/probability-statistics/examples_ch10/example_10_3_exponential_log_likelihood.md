[Probability and Statistics: records](../README.md) / [`examples_ch10`](README.md)

### Example (10.3 exponential log likelihood)

**Depends on:** Definition 10.5

**Statement.**
**Example**: $f(x \mid \lambda)=\lambda^{-1} \exp (-x / \lambda)$. The log-density is $\log f(x \mid \lambda)=-\log \lambda-x / \lambda$. The log-likelihood function is

$$
    \ell _ {n}(\lambda) \equiv \log L _ {n}(\lambda)=\sum _ {i=1}^{n}\left(-\log \lambda-\frac{X _ {i}}{\lambda}\right)=-n \log \lambda-\frac{n \bar{X} _ {n}}{\lambda} .
$$

**Note (addendum).** Mathematical completion: Evaluating $\log f(X _ {i} \mid \lambda) = -\log\lambda - X _ {i}/\lambda$ requires $\lambda \in (0, \infty)$ and $X _ {i} \ge 0$ for all $i = 1, \dots, n$ (under `Example (10.2 exponential parametric family)`, if $X _ {i} \lt 0$ for any $i$ then $f(X _ {i} \mid \lambda) = 0$ and $\ell _ {n}(\lambda) = -\infty$).

**Note.** Section 10.3 Likelihood. Source passage: Ch_10/Ch_10.md, lines 105-109; manuscript p. 194.
