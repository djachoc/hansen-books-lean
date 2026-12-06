[Probability and Statistics: records](../README.md) / [`examples_ch13`](README.md)

### Example (13.12 exponential likelihood ratio)

**Depends on:** Definition (13.12 two-sided likelihood ratio test)

**Statement.**
To illustrate, Figure 13.10 displays an exponential log-likelihood function along with a hypothesized value $\theta _ {0}$ and the MLE $\widehat{\theta}$. The likelihood ratio statistic is twice the difference between the log-likelihood function at the two values. The likelihood ratio test rejects the null hypothesis if this difference is sufficiently large.

*[Figure 13.10: image not reproduced; see manuscript p. 287.]*

Figure 13.10: Likelihood Ratio

**Note (printed slip).** Figure 13.10 labels the vertical difference between log-likelihoods LRₙ. The statistic defined in the adjacent text is twice that difference.

**Note (addendum).** Mathematical completion: Under `Definition (3.9 exponential distribution)` ($f(x \mid \theta) = \theta^{-1}\exp(-x/\theta)$ for $x \ge 0$, ${\theta \gt 0}$), on the probability-one event $\lbrace\bar{X} _ {n} \gt 0\rbrace$ we have $\ell _ {n}(\theta) = -n\log \theta - n\bar{X} _ {n}/\theta$ with derivative $\ell _ {n}^{\prime}(\theta) = n(\bar{X} _ {n} - \theta)/\theta^{2}$ (strictly positive on $(0, \bar{X} _ {n})$ and strictly negative on $(\bar{X} _ {n}, \infty){}$), so $\widehat{\theta} = \bar{X} _ {n}$ is the unique global maximizer on $(0, \infty)$ and $\mathrm{LR} _ {n} = 2(\ell _ {n}(\bar{X} _ {n}) - \ell _ {n}(\theta _ {0})) = 2n(\bar{X} _ {n}/\theta _ {0} - 1 - \log(\bar{X} _ {n}/\theta _ {0})) \ge 0$ (strictly positive for $\bar{X} _ {n} \ne \theta _ {0}$ since $\log u \lt u - 1$ for $u \gt 0$, $u \ne 1$).

**Note.** Section 13.12 Likelihood Ratio Test Against Composite Alternatives. Source passage: Ch_13/Ch_13.md, lines 502-506; manuscript p. 287.
