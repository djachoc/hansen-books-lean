[Econometrics: records](../README.md) / [`examples_ch10`](README.md)

### Example (10.17 CPS bias correction)

**Depends on:** Definition (10.17 bias-corrected percentile interval), Example (10.7 CPS bootstrap standard errors)

**Statement.**
The bootstrap BC percentile intervals for the four estimators are reported in Table 13.2. They are generally similar to the percentile intervals, though the intervals for $\sigma^{2}$ and $\mu$ are somewhat shifted to the right.

In Stata, BC percentile confidence intervals can be obtained by using the command `estat bootstrap` after an estimation command which calculates standard errors via the bootstrap.

**Note (printed slip).** The text prints “reported in Table 13.2”. The BC percentile intervals are in Table 10.2.

**Note.** Section 10.17 Bias-Corrected Percentile Interval. Source passage: Ch_10/Ch_10.md, lines 930-932; manuscript p. 281.
