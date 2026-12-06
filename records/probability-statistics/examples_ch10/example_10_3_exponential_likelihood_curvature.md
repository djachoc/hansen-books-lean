[Probability and Statistics: records](../README.md) / [`examples_ch10`](README.md)

### Example (10.3 exponential likelihood curvature)

**Depends on:** Example (10.3 exponential log likelihood), Theorem 10.1

**Statement.**
**Example**: $f(x \mid \lambda)=\lambda^{-1} \exp (-x / \lambda)$. The first order condition is

$$
    0=\frac{d}{d \lambda} \ell _ {n}(\lambda)=-\frac{n}{\lambda}+\frac{n \bar{X} _ {n}}{\lambda^{2}} .
$$

The unique solution is $\widehat{\lambda}=\bar{X} _ {n}$. The second order condition is

$$
    \frac{d^{2}}{d \lambda^{2}} \ell _ {n}(\widehat{\lambda})=\frac{n}{\widehat{\lambda}^{2}}-2 \frac{n \bar{X} _ {n}}{\widehat{\lambda}^{3}}=-\frac{n}{\bar{X} _ {n}^{2}}\lt0 .
$$

This verifies that $\widehat{\lambda}$ is a maximizer rather than a minimizer. This log-likelihood function is displayed in Figure 10.1(b) for $\bar{X} _ {n}=2$. The maximizer as marked is the MLE $\widehat{\lambda}$, and equals the maximizer in panel (a). You can see that the likelihood $L _ {n}(\lambda)$ in panel (a) and log-likelihood $\ell _ {n}(\lambda)$ in panel (b) have similar shapes.

**Note (addendum).** Mathematical completion: Assuming $\bar{X} _ {n} \gt 0$ (which holds almost surely), note that $\ell _ {n}(\lambda) = -n\log\lambda - n\bar{X} _ {n}/\lambda$ is *not* globally concave on $(0, \infty)$ because $\frac{d^{2}}{d\lambda^{2}}\ell _ {n}(\lambda) = \frac{n}{\lambda^{3}}(\lambda - 2\bar{X} _ {n}) \gt 0$ for all $\lambda \gt 2\bar{X} _ {n}$. Checking $\ell _ {n}''(\widehat{\lambda}) = -n/\bar{X} _ {n}^{2} \lt 0$ alone certifies only a strict local maximum; global maximization on $(0, \infty)$ follows because $\frac{d}{d\lambda}\ell _ {n}(\lambda) = \frac{n}{\lambda^{2}}(\bar{X} _ {n} - \lambda)$ is strictly positive on $(0, \bar{X} _ {n})$ and strictly negative on $(\bar{X} _ {n}, \infty)$.

**Note.** Section 10.3 Likelihood. Source passage: Ch_10/Ch_10.md, lines 126-138; manuscript p. 195.
