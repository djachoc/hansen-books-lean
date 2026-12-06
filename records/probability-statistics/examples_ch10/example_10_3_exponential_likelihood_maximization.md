[Probability and Statistics: records](../README.md) / [`examples_ch10`](README.md)

### Example (10.3 exponential likelihood maximization)

**Depends on:** Definition 10.3, Definition 10.4

**Statement.**
**Example**: $f(x \mid \lambda)=\lambda^{-1} \exp (-x / \lambda)$. The likelihood function is

$$
    L _ {n}(\lambda)=\prod _ {i=1}^{n}\left(\frac{1}{\lambda} \exp \left(-\frac{X _ {i}}{\lambda}\right)\right)=\frac{1}{\lambda^{n}} \exp \left(-\frac{n \bar{X} _ {n}}{\lambda}\right) .
$$

The first order condition for maximization is

$$
    0=\frac{d}{d \lambda} L _ {n}(\lambda)=-n \frac{1}{\lambda^{n+1}} \exp \left(-\frac{n \bar{X} _ {n}}{\lambda}\right)+\frac{1}{\lambda^{n}} \exp \left(-\frac{n \bar{X} _ {n}}{\lambda}\right) \frac{n \bar{X} _ {n}}{\lambda^{2}} .
$$

Cancelling the common terms and solving we find the unique solution which is the MLE for $\lambda$ :

$$
    \widehat{\lambda}=\bar{X} _ {n} .
$$

This likelihood function is displayed in Figure 10.1(a) for $\bar{X} _ {n}=2$. The maximizer as marked is the MLE $\widehat{\lambda}$.

**Note (addendum).** Mathematical completion: Maximizing over $\lambda \in \Theta = (0, \infty)$ requires $X _ {i} \ge 0$ for all $i$ and $\bar{X} _ {n} \gt 0$, which hold with probability ${1}$ under continuous exponential sampling on $(0, \infty)$ for every $n \ge 1$ (whereas if $\bar{X} _ {n} = 0$, $L _ {n}(\lambda) = \lambda^{-n} \to +\infty$ as ${\lambda \downarrow 0}$ and no maximizer exists in $(0, \infty){}$). Moreover, factoring $\frac{d}{d\lambda}L _ {n}(\lambda) = \lambda^{-(n+2)}\exp(-n\bar{X} _ {n}/\lambda)n(\bar{X} _ {n} - \lambda)$ shows that $L _ {n}'(\lambda) \gt 0$ on $(0, \bar{X} _ {n})$ and $L _ {n}'(\lambda) \lt 0$ on $(\bar{X} _ {n}, \infty)$, which directly certifies $\widehat{\lambda} = \bar{X} _ {n}$ as the unique global maximizer on $(0, \infty)$.

**Note.** The sample mean is defined in Section 6.5. Section 10.3 Likelihood. Source passage: Ch_10/Ch_10.md, lines 75-93; manuscript p. 194.
