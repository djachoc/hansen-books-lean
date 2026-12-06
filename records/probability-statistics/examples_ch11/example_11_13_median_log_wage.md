[Probability and Statistics: records](../README.md) / [`examples_ch11`](README.md)

### Example (11.13 median log wage)

**Depends on:** Example (11.13 empirical wage quantiles), Result (11.13 quantile equivariance)

**Statement.**
To illustrate with our empirical example, the log of the median wage is $\log (\widehat{q}(0.5))=\log (23.08)=3.14$. This equals the $10^{t h}$ order statistic of the log(wage) observations. The two are identical because of the equivariance property.

**Note (addendum).** Mathematical completion: Requires positive observations $X _ {i} \gt 0$ and relies specifically on the Type 1 order-statistic median $\widehat{q}^{1}(0.5) = X _ {(10)}$ (Theorem 11.6); for the interpolated Type 2/5/7 median $\frac{1}{2}(X _ {(10)} + X _ {(11)})$ of `Example (11.13 wage quantile interpolation)`, strict concavity of $\log$ (Theorem 2.9) gives $\log(\frac{1}{2}(X _ {(10)} + X _ {(11)})) \gt \frac{1}{2}(\log X _ {(10)} + \log X _ {(11)})$ whenever $X _ {(10)} \ne X _ {(11)}$.

**Note.** Section 11.13 Sample Quantiles. Source passage: Ch_11/Ch_11.md, lines 940-940; manuscript p. 242.
