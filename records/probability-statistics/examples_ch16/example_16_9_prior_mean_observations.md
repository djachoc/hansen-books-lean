[Probability and Statistics: records](../README.md) / [`examples_ch16`](README.md)

### Example (16.9 prior mean observations)

**Depends on:** Result (16.9 mean with known precision)

**Statement.**
One way of interpreting the prior spread parameter $\bar{\nu}$ is in terms of “number of observations relative to variance”. Suppose that instead of using a prior we added $N=\bar{\nu} / \nu$ observations to the sample, each taking the value $\bar{\mu}$. The sample mean on this augmented sample is $\widehat{\mu} _ {\text {Bayes }}$. Thus one way to imagine selecting $\bar{\nu}$ relative to $\nu$ is to think of prior knowledge in terms of number of observations.

**Note (addendum).** Mathematical completion: Forming an actual augmented sample $(X _ {1}, \dots, X _ {n}, \bar{\mu}, \dots, \bar{\mu})$ of size $n + N$ requires $N = \bar{\nu}/\nu \in ℕ$ to be a positive integer, in which case $(n + N)^{-1}(\sum _ {i=1}^{n} X _ {i} + N\bar{\mu}) = \widehat{\mu} _ {\mathrm{Bayes}}$ and $(n + N)\nu = n\nu + \bar{\nu}$; for general real $\bar{\nu}/\nu \gt 0$, $N = \bar{\nu}/\nu$ acts as a continuous effective prior pseudo-sample size.

**Note.** Section 16.9 Normal Sampling. Source passage: Ch_16/Ch_16.md, lines 366-366; manuscript p. 324.
