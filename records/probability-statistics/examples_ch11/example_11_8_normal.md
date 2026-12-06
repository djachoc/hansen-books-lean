[Probability and Statistics: records](../README.md) / [`examples_ch11`](README.md)

### Example (11.8 normal)

**Depends on:** Procedure (11.7 parametric method of moments), Definition (11.2 multivariate sample mean), Definition (11.5 central moments and sample analogs)

**Statement.**
**Example**: $\mathrm{N}\left(\mu, \sigma^{2}\right)$. The mean and variance are $\mu$ and $\sigma^{2}$. The estimators are $\widehat{\mu}=\bar{X} _ {n}$ and $\widehat{\sigma}^{2}$.

**Note (addendum).** Mathematical completion: Requires $(\mu, \sigma^{2}) \in ℝ \times (0, \infty)$ (`Definition 5.2`), with $\widehat{\sigma}^{2} \gt 0$ a.s. for $n \ge 2$ under i.i.d. sampling from $\mathrm{N}(\mu, \sigma^{2})$. Because $(X, X^{2})$ is the natural sufficient statistic of the Gaussian exponential family, $(\bar{X} _ {n}, \widehat{\sigma}^{2})$ coincides with the exact Gaussian MLE (`Theorem 10.1`) and attains the Cramér-Rao lower bound $\mathop{\mathrm{diag}}\nolimits(\sigma^{2}, 2\sigma^{4})$.

**Note.** Section 11.8 Examples of Parametric Models. Source passage: Ch_11/Ch_11.md, lines 550-550; manuscript p. 234.
