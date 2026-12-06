[Econometrics: records](../README.md) / [`examples_ch10`](README.md)

### Example (10.15 peak earnings experience)

**Depends on:** Definition (10.14 trimmed bootstrap variance), Definition (10.3 jackknife variance estimator), Definition (10.7 bootstrap standard error)

**Statement.**
To illustrate the seriousness of the problem we use the simple wage regression (7.31) which we repeat here. This is the subsample of married Black women with 982 observations. The point estimates and standard errors are

$$
    \widehat{\log (\mathit{wage})}=\underset{(0.008)}{0.118} \mathit{education}+\underset{(0.006)}{0.016} \mathit{experience}- \underset{(0.012)}{0.022} \mathit{experience}^{2} / 100+\underset{(0.157)}{0.947} .
$$

We are interested in the experience level which maximizes expected log wages $\theta _ {3}=-50 \beta _ {2} / \beta _ {3}$. The point estimate and standard errors calculated with different methods are reported in Table 10.3 below.

The point estimate of the experience level with maximum earnings is $\widehat{\theta} _ {3}=35$. The asymptotic and jackknife standard errors are about 7. The bootstrap standard error, however, is 825! Confused by this unusual value we rerun the bootstrap and obtain a standard error of 544. Each was computed with 10,000 bootstrap replications. The fact that the two bootstrap standard errors are considerably different when recomputed (with different starting seeds) is indicative of moment failure. When there is an enormous discrepancy like this between the asymptotic and bootstrap standard error, and between bootstrap runs, it is a signal that there may be moment failure and consequently bootstrap standard errors are unreliable.

A trimmed bootstrap with $\tau=25$ (set to slightly exceed three asymptotic standard errors) produces a more reasonable standard error of 10.

One message from this application is that when different methods produce very different standard errors we should be cautious about trusting any single method. The large discrepancies indicate poor asymptotic approximations, rendering all methods inaccurate. Another message is to be cautious about reporting conventional bootstrap standard errors. Trimmed versions are preferred, especially for nonlinear functions of estimated coefficients.

Table 10.3: Experience Level Which Maximizes Expected log Wages
| Estimate | 35.2 |
| :--- | :--- |
| Asymptotic s.e. | (7.0) |
| Jackknife s.e. | (7.0) |
| Bootstrap s.e. (standard) | (825) |
| Bootstrap s.e. (repeat) | (544) |
| Bootstrap s.e. (trimmed) | (10.1) |

**Referenced equations:**

$$
    \widehat{\log (\mathit{wage})}=\underset{(0.008)}{0.118} \mathit{education}+\underset{(0.006)}{0.016} \mathit{experience}- \underset{(0.012)}{0.022} \mathit{experience}^{2} / 100+\underset{(0.157)}{0.947} . \qquad (7.31)
$$

**Note (addendum).** Mathematical completion: Numerically, from the rounded 3-decimal coefficients in (7.31) one obtains $-50(0.016)/(-0.022) = 36.36$ (${35.2}$ in Table 10.3 from unrounded OLS estimates). Notice *why* moment failure strikes $\widehat{\theta} _ 3^\ast = -50 \widehat{\beta} _ 2^\ast / \widehat{\beta} _ 3^\ast$ here even with $n = 982$: the denominator's asymptotic $t$-ratio is only $\widehat{\beta} _ 3 / s(\widehat{\beta} _ 3) = -0.022 / 0.012 = -1.83$, meaning $\widehat{\beta} _ 3^\ast \approx 0$ lies less than ${1.85}$ standard errors from the point estimate! Under `Theorem 10.18`, $ℙ^\ast(\vert\widehat{\beta} _ 3^\ast\vert \lt \epsilon) \approx \Phi(\frac{\epsilon + 0.022}{0.012}) - \Phi(\frac{-\epsilon + 0.022}{0.012}) \approx 2\phi(1.83)\frac{\epsilon}{0.012} \approx 12.5\thinspace\epsilon$, so among $B = 10{,}000$ draws roughly ${12}$ draws satisfy $\vert\widehat{\beta} _ 3^\ast\vert \lt 10^{-4}$, producing $\vert\widehat{\theta} _ 3^\ast\vert \gt 8{,}000$ and dominating the untrimmed sample variance while leaving the trimmed estimator (`Theorem 10.19`) well-behaved (though when the denominator $t$-ratio is as small as $-1.83$, weak-identification Fieller inversion of $ℍ _ 0 : \beta _ 2 + (\theta _ 0 / 50)\beta _ 3 = 0$ is more reliable than any standard-error interval, Fieller (1954)).

**Note.** Section 10.15 Unreliability of Untrimmed Bootstrap Standard Errors. Source passage: Ch_10/Ch_10.md, lines 742-763; manuscript p. 277.

**Note (references).** (1) Fieller, Edgar C. (1954): “Some problems in interval estimation,” *Journal of the Royal Statistical Society: Series B*, 16, 175-185. · [DOI 10.1111/j.2517-6161.1954.tb00159.x](https://doi.org/10.1111/j.2517-6161.1954.tb00159.x)
