[Probability and Statistics: records](../README.md) / [`examples_ch11`](README.md)

### Example (11.13 empirical wage quantiles)

**Depends on:** Theorem 11.6, Example (11.12 wage empirical distribution)

**Statement.**
To illustrate, consider estimation of the median wage from the dataset reported in Table 6.1. In this example, $n=20$ and $\alpha=0.5$. Thus $n \alpha=10$ is an integer. The $10^{t h}$ order statistic for the wage (the $10^{t h}$ smallest observed wage) is $\mathit{wage} _ {(10)}=23.08$. This is the empirical median $\widehat{q}(0.5)=23.08$. To estimate the 0.66 quantile of this distribution, $n \alpha=13.2$, so we round up to 14 . The $14^{t h}$ order statistic (and empirical 0.66 quantile) is $\widehat{q}(0.66)=31.73$.

Figure 11.3(b) displays the empirical quantile function of the 20-observation sample from Figure 11.3(a). It is a step function with steps at 1/20, 2/20, etc. The height of the function at each step is the associated order statistic.

**Note.** Section 11.13 Sample Quantiles. Source passage: Ch_11/Ch_11.md, lines 934-936; manuscript p. 242.
