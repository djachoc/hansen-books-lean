[Econometrics: records](../README.md) / [`examples_ch12`](README.md)

### Example (12.11 Card college proximity Wald estimate)

**Depends on:** Example (Section 12.6 College Proximity), Definition (12.11 Wald estimator)

**Statement.**
We can illustrate using the Card proximity example. If we estimate a simple IV model with no covariates we obtain the estimate $\widehat{\beta} _ {\mathrm{iv}}=0.19$. If we estimate the group-mean of log wages and education based on the instrument college we find

| &nbsp; | near college | not near college | difference |
| :--- | :--- | :--- | :--- |
| log(wage) | 6.311 | 6.156 | 0.155 |
| education | 13.527 | 12.698 | 0.829 |
| ratio | &nbsp; | &nbsp; | 0.19 |

Based on these estimates the Wald estimator of the slope coefficient is $(6.311-6.156) /(13.527-12.698)=$ ${0.155} / 0.829=0.19$, the same as the IV estimator.

**Note (addendum).** Mathematical completion: Numerically, $(6.311 - 6.156)/(13.527 - 12.698) = 0.155/0.829 \approx 0.18697$, which rounds to ${0.19}$ and coincides identically with bivariate IV using $(1, \mathit{college})^{\prime}$ (`Definition (12.11 Wald estimator)`). Notice why this unadjusted Wald estimate (${0.19}$) exceeds the covariate-adjusted IV(a) estimate (${0.132}$ in `Table 12.1`): in `Table 12.2`, growing up near a 4-year college covaries strongly with urban residence and non-southern residence, both of which directly enter the structural wage equation in `Table 12.1` ($\widehat{\beta} _ {\mathit{urban}} = 0.131$, $\widehat{\beta} _ {\mathit{south}} = -0.105$); omitting these included exogenous controls leaves regional wage differentials inside $e$ and violates $\mathop{\mathrm{Cov}}\nolimits(\mathit{college}, e) = 0$.

**Note.** Section 12.11 Wald Estimator. Source passage: Ch_12/Ch_12.md, lines 633-641; manuscript p. 344-345.
