[Probability and Statistics: records](../README.md) / [`examples_ch16`](README.md)

### Example (16.9 prior variance observations)

**Depends on:** Result (16.9 precision with zero mean)

**Statement.**
This prior parameter $\alpha$ can also be interpreted in terms of the number of observations. Suppose we add ${2 \alpha}$ observations to the sample each taking the value $\bar{\sigma}$. The MLE on this augmented sample equals $\widehat{\sigma} _ {\text {Bayes }}^{2}$. Thus the prior parameter $\alpha$ can be interpreted in terms of confidence about $\sigma^{2}$ as measured by number of observations.

**Note (addendum).** Mathematical completion: Literal sample augmentation requires $2\alpha \in ℕ$ to be a positive integer (with ${2\alpha}$ pseudo-observations having average squared value $\bar{\sigma}^{2} = \beta/\alpha$, e.g. $\pm\bar{\sigma}$) and evaluates the known-zero-mean normal MLE $(n + 2\alpha)^{-1}(\sum _ {i=1}^{n} X _ {i}^{2} + 2\alpha\bar{\sigma}^{2}) = \widehat{\sigma} _ {\mathrm{Bayes}}^{2}$ (averaging squared deviations around ${0}$, not around the augmented sample mean); for general real ${\alpha \gt 0}$, ${2\alpha}$ serves as a continuous effective prior degrees-of-freedom parameter.

**Note.** Section 16.9 Normal Sampling. Source passage: Ch_16/Ch_16.md, lines 401-401; manuscript p. 325.
