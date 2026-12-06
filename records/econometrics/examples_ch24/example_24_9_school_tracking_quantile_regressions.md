[Econometrics: records](../README.md) / [`examples_ch24`](README.md)

### Example (24.9 school tracking quantile regressions)

**Depends on:** Definition (24.6 quantile regression estimator), Definition (24.9 cluster-robust quantile regression covariance estimator)

**Statement.**
We illustrate the application of clustered quantile regression using the Duflo, Dupas, and Kremer (2011) school tracking application. (See Section 4.21.) Recall, the question was whether or not tracking (separating students into classrooms based on an initial test) influenced average end-of-year scores. We repeat the analysis using quantile regression. Parameter estimates and bootstrap standard errors (calculated by clustered bootstrap using 10,000 replications, clustered by school) are reported in Table 24.2.

The results are mixed. The point estimates suggest that there is a stronger effect of tracking at higher quantiles than lower quantiles. This is consistent with the premise that tracking affects students heterogeneously, has no negative effects, and has the greatest impact on the upper end. The standard errors and confidence intervals, however, are also larger for the higher quantiles, such that the quantile regression coefficients at high quantiles are imprecisely estimated. Using the t test, two of the five slope coefficients are (borderline) statistically significant at the 5\% level and one at the 10\% level. In apparant contradiction, all five of the 95\% BC percentile intervals include 0. Overall the evidence that tracking affects student performance is weak.

Table 24.2: Quantile Regressions of Student Testscores on Tracking
| &nbsp; | $\tau=0.1$ | $\tau=0.3$ | $\tau=0.5$ | $\tau=0.7$ | $\tau=0.9$ |
| :--- | :--- | :--- | :--- | :--- | :--- |
| tracking | 0.069 | 0.136 | 0.125 | 0.185 | 0.151 |
| bootstrap standard error | (0.045) | (0.069) | (0.074) | (0.127) | (0.126) |
| 95\% confidence interval | [-0.02,.15] | [-0.01,.27] | [-0.01,.28] | [-0.06,.44] | [-0.11,.40] |

**Note (addendum).** Mathematical completion: Forming the two-sided $t$-ratios $\widehat{\beta} _ {\tau}/\mathop{\mathrm{se}}\nolimits _ {\mathrm{boot}}(\widehat{\beta} _ {\tau})$ directly from Table 24.2 gives ${0.069}/0.045 = 1.533$ ($p = 0.125$), ${0.136}/0.069 = 1.971$ ($p = 0.049$), ${0.125}/0.074 = 1.689$ ($p = 0.091$), ${0.185}/0.127 = 1.457$ ($p = 0.145$), and ${0.151}/0.126 = 1.198$ ($p = 0.231$); thus under the reported clustered bootstrap standard errors and two-sided normal critical values (${1.96}$ and ${1.645}$), *one* slope ($\tau = 0.3$) is borderline significant at the $5{\char"25}$ level and *one* ($\tau = 0.5$) at the $10{\char"25}$ level (the prose's \"two at $5{\char"25}$ and one at $10{\char"25}$\" would correspond either to one-sided cutoffs ${1.645}$ for ${\tau \in \lbrace0.3, 0.5\rbrace}$ and ${1.282}$ for ${\tau \in \lbrace0.1, 0.7\rbrace}$ or to unclustered analytic standard errors). Because `tracking` ${\in \lbrace0, 1\rbrace}$ is binary with no additional covariates, each slope estimate $\widehat{\beta} _ {\tau} = \widehat{q} _ {\tau}^{(1)} - \widehat{q} _ {\tau}^{(0)}$ is the exact difference of treated and control sample $\tau$-quantiles, whose clustered bootstrap distribution over school-level resamples can be skewed and non-smooth; at $\tau = 0.3$, the symmetric normal interval $0.136 \pm 1.96(0.069) = [0.001, 0.271]$ barely excludes ${0}$, whereas bias-correction and skewness shift the $95{\char"25}$ BC percentile interval to $[-0.01, 0.27]$.

**Note.** Section 24.9 Clustered Dependence. Source passage: Ch_24/Ch_24.md, lines 435-444; manuscript p. 801.

**Note (references).** (1) Duflo, Esther, Pascaline Dupas, and Michael Kremer (2011): “Peer effects, teacher incentives, and the impact of tracking: Evidence from a randomized evaluation in Kenya,” *American Economic Review*, 101, 1739-1774. · [DOI 10.1257/aer.101.5.1739](https://doi.org/10.1257/aer.101.5.1739)
