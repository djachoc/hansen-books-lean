[Probability and Statistics: records](../README.md) / [`examples_ch11`](README.md)

### Example (11.13 wage quantile interpolation)

**Depends on:** Definition (11.13 quantile estimator types), Example (11.13 empirical wage quantiles)

**Statement.**
To illustrate, consider again estimation of the median wage from Table 6.1. The $10^{t h}$ and $11^{t h}$ order statistics are 23.08 and 24.04, respectively, and $n \alpha=10$ is an integer, so the empirical quantile interval for the median is [23.08,24.04]. The point estimates are $\widehat{q}^{1}(0.5)=23.08$ and $\widehat{q}^{2}(0.5)=\widehat{q}^{5}(0.5)=\widehat{q}^{7}(0.5)=23.56$.

Consider the 0.66 quantile. The point estimates are $\widehat{q}^{1}(0.66)=\widehat{q}^{2}(0.66)=31.73, \widehat{q}^{5}(0.66)=31.15$, and $\hat{q}^{7}(0.66)=30.85$. Note that the latter two are smaller than the empirical quantile 31.73.

The differences can be greatest at the extreme quantiles. Consider the 0.95 quantile. The empirical quantile is the $19^{t h}$ order statistic $\widehat{q}^{1}(0.95)=43.08$. $\widehat{q}^{2}(0.95)=\widehat{q}^{5}(0.95)=48.85$ is average of the $19^{t h}$ and $20^{t h}$ order statistics, and $\widehat{q}^{7}(0.95)=43.65$.

**Note.** Section 11.13 Sample Quantiles. Source passage: Ch_11/Ch_11.md, lines 966-970; manuscript p. 243.
