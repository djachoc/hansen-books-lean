[Econometrics: records](../README.md) / [`examples_ch10`](README.md)

### Example (10.30 tracking in Kenyan schools)

**Depends on:** Definition (10.30 pairs cluster bootstrap), Definition (10.5 cluster-robust jackknife variance), Definition (10.8 percentile interval), Definition (10.17 bias-corrected percentile interval), Definition (10.18 accelerated bias-corrected percentile interval)

**Statement.**
To illustrate the use of the pairs cluster bootstrap, Table 10.4 reports the estimates of the example from Section 4.21 of the effect of tracking on testscores from Duflo, Dupas, and Kremer (2011). In addition to the asymptotic cluster standard error we report the cluster jackknife and cluster bootstrap standard errors as well as three percentile-type confidence intervals. We use 10,000 bootstrap replications. In this example the asymptotic, jackknife, and cluster bootstrap standard errors are identical, which reflects the good balance of this particular regression design.

Table 10.4: Comparison of Methods for Estimate of Effect of Tracking
| Coefficient on *Tracking* | 0.138 |
| :--- | :--- |
| Asymptotic cluster s.e. | (0.078) |
| Jackknife cluster s.e. | (0.078) |
| Cluster Bootstrap s.e. | (0.078) |
| 95\% Percentile Interval | [-0.013, 0.291] |
| 95\% BC Percentile Interval | [-0.015, 0.289] |
| $95 {\char"25} \mathrm{BC} _ {a}$ Percentile Interval | [-0.018, 0.286] |

In Stata, to obtain cluster bootstrap standard errors and confidence intervals use the options `cluster(id)` `vce(bootstrap, reps(#))`, where `id` is the cluster variable and `#` is the number of replications.

**Note.** Section 10.30 Bootstrap for Clustered Observations. Source passage: Ch_10/Ch_10.md, lines 1616-1628; manuscript p. 298.

**Note (references).** (1) Duflo, Esther, Pascaline Dupas, and Michael Kremer (2011): “Peer effects, teacher incentives, and the impact of tracking: Evidence from a randomized evaluation in Kenya,” *American Economic Review*, 101, 1739-1774. · [DOI 10.1257/aer.101.5.1739](https://doi.org/10.1257/aer.101.5.1739)
