[Probability and Statistics: records](../README.md) / [`examples_ch10`](README.md)

### Example (10.6 normal variance)

**Depends on:** Procedure (10.6 maximum likelihood estimation)

**Statement.**
**Example:** Normal distribution with known mean. The density of $X$ is

$$
    f\left(x \mid \sigma^{2}\right)=\frac{1}{\left(2 \pi \sigma^{2}\right)^{1 / 2}} \exp \left(-\frac{\left(x-\mu _ {0}\right)^{2}}{2 \sigma^{2}}\right) .
$$

The log density is

$$
    \log f\left(x \mid \sigma^{2}\right)=-\frac{1}{2} \log (2 \pi)-\frac{1}{2} \log \left(\sigma^{2}\right)-\frac{\left(x-\mu _ {0}\right)^{2}}{2 \sigma^{2}} .
$$

The log likelihood is

$$
    \ell _ {n}\left(\sigma^{2}\right)=-\frac{n}{2} \log (2 \pi)-\frac{n}{2} \log \left(\sigma^{2}\right)-\frac{\sum _ {i=1}^{n}\left(X _ {i}-\mu _ {0}\right)^{2}}{2 \sigma^{2}} .
$$

The F.O.C. for $\widehat{\sigma}^{2}$ is

$$
    0=-\frac{n}{2 \widehat{\sigma}^{2}}+\frac{\sum _ {i=1}^{n}\left(X _ {i}-\mu _ {0}\right)^{2}}{2 \widehat{\sigma}^{4}} .
$$

The solution is

$$
    \widehat{\sigma}^{2}=\frac{1}{n} \sum _ {i=1}^{n}\left(X _ {i}-\mu _ {0}\right)^{2} .
$$

The S.O.C. is

$$
    \frac{\partial^{2}}{\partial\left(\sigma^{2}\right)^{2}} \ell _ {n}\left(\widehat{\sigma}^{2}\right)=\frac{n}{2 \widehat{\sigma}^{4}}-\frac{\sum _ {i=1}^{n}\left(X _ {i}-\mu _ {0}\right)^{2}}{\widehat{\sigma}^{6}}=-\frac{n}{2 \widehat{\sigma}^{4}}\lt0
$$

as required. The log-likelihood is displayed in Figure 10.3 for $\widehat{\sigma}^{2}=1$. The maximizer is marked as the MLE.

**Note (addendum).** Mathematical completion: Existence of a maximizer on $\Theta = (0, \infty)$ requires $\sum _ {i=1}^{n}(X _ {i} - \mu _ {0})^{2} \gt 0$, which holds with probability ${1}$ under any continuous distribution for all $n \ge 1$ (if $X _ {1} = \dots = X _ {n} = \mu _ {0}$, $\ell _ {n}(\sigma^{2}) = -\frac{n}{2}\log(2\pi\sigma^{2}) \to +\infty$ as $\sigma^{2} \downarrow 0$). Because $\frac{\partial^{2}}{\partial(\sigma^{2})^{2}}\ell _ {n}(\sigma^{2}) = \frac{n}{2\sigma^{6}}(\sigma^{2} - 2\widehat{\sigma}^{2}) \gt 0$ for $\sigma^{2} \gt 2\widehat{\sigma}^{2}$, $\ell _ {n}(\sigma^{2})$ is not globally concave in $\sigma^{2}$ on $(0, \infty)$ (though reparameterizing by the precision $\tau = 1/\sigma^{2} \gt 0$ makes $\ell _ {n}^{\ast}(\tau) = \frac{n}{2}\log(\frac{\tau}{2\pi}) - \frac{n\widehat{\sigma}^{2}}{2}\tau$ strictly globally concave via `Theorem 10.3`); directly in $\sigma^{2}$, global maximization at $\widehat{\sigma}^{2}$ follows from $\frac{\partial}{\partial(\sigma^{2})}\ell _ {n}(\sigma^{2}) = \frac{n}{2\sigma^{4}}(\widehat{\sigma}^{2} - \sigma^{2})$ being ${\gt 0}$ on $(0, \widehat{\sigma}^{2})$ and ${\lt 0}$ on $(\widehat{\sigma}^{2}, \infty)$.

**Note.** Section 10.6 Examples. Source passage: Ch_10/Ch_10.md, lines 293-329; manuscript p. 198.
