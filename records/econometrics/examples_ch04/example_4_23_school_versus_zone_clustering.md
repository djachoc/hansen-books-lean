[Econometrics: records](../README.md) / [`examples_ch04`](README.md)

### Example (4.23 school versus zone clustering)

**Depends on:** Example (4.21 Kenyan school tracking), Result (4.23 clustering level and covariance estimation), Result (4.22 inference with few heterogeneous clusters)

**Statement.**
To illustrate the thought experiment consider the empirical example of Duflo, Dupas, and Kremer (2011). They reported standard errors clustered at the school level and the application uses 111 schools. Thus $G=111$ is the effective sample size. The number of observations (students) ranges from 19 to 62, which is reasonably homogeneous. This seems like a well balanced application of clustered variance estimation. However, one could imagine clustering at a different level of aggregation. We might consider clustering at a less aggregate level such as the classroom level, but this cannot be done in this particular application as there was only one classroom per school. Clustering at a more aggregate level could be done in this application at the level of the "zone". However, there are only 9 zones. Thus if we cluster by zone, $G=9$ is the effective sample size which would lead to imprecise standard errors. In this particular example clustering at the school level (as done by the authors) is indeed the prudent choice.

**Note (printed slip).** This paragraph says the application uses 111 schools and that G = 111. Section 4.21 gives 121 schools and G = 121 for the same estimation sample, and 121 is the count consistent with its other figures (n = 5795 students and an average cluster size of 48).

**Note (addendum).** Mathematical completion: Beyond high sampling variance (`Result (4.23 clustering level and covariance estimation)`), clustering at the $G = 9$ zone level imposes the deterministic rank ceiling $\mathop{\mathrm{rank}}\nolimits(\widehat{𝑽} _ {\widehat{\beta}}) \le \min(k, G - 1) = \min(k, 8)$ (`Definition (4.21 cluster-robust covariance estimator)`), so any specification with $k \ge 9$ regressors produces a singular zone-clustered covariance matrix incapable of testing $q \ge 9$ joint restrictions.

**Note.** Section 4.23 At What Level to Cluster? Source passage: Ch_04/Ch_04.md, lines 1625-1625; manuscript p. 132.

**Note (references).** (1) Duflo, Esther, Pascaline Dupas, and Michael Kremer (2011): “Peer effects, teacher incentives, and the impact of tracking: Evidence from a randomized evaluation in Kenya,” *American Economic Review*, 101, 1739-1774. · [DOI 10.1257/aer.101.5.1739](https://doi.org/10.1257/aer.101.5.1739)
