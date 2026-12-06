[Econometrics: records](../README.md) / [`ch10`](README.md)

### Procedure (10.25 selecting bootstrap replications)

**Depends on:** Procedure (10.6 nonparametric bootstrap)

**Statement.**
How many bootstrap replications should be used? There is no universally correct answer as there is a trade-off between accuracy and computation cost. Computation cost is essentially linear in $B$. Accuracy (either standard errors or p-values) is proportional to $B^{-1 / 2}$. Improved accuracy can be obtained but only at a higher computational cost.

In most empirical research, most calculations are quick and investigatory, not requiring full accuracy. But final results (those going into the final version of the paper) should be accurate. Thus it seems reasonable to use asymptotic and/or bootstrap methods with a modest number of replications for daily calculations, but use a much larger $B$ for the final version.

In particular, for final calculations, $B=10,000$ is desired, with $B=1000$ a minimal choice. In contrast, for daily quick calculations values as low as $B=100$ may be sufficient for rough estimates.

**Note (addendum).** Mathematical completion: Quantitatively (Andrews and Buchinsky (2000, Theorem 1)), for a nominal $\text{level-}\alpha$ test or $(1-\alpha)$ quantile at continuous limit density $f _ \xi(\xi _ {1-\alpha}) \gt 0$, the conditional asymptotic distribution of the $B$-draw quantile error as $B \to \infty$ is $\sqrt{B}(q _ {1-\alpha,B}^\ast - q _ {1-\alpha,\infty}^\ast) \mid 𝒳 _ n \xrightarrow{d^\ast} \mathrm{N}\negthinspace\left(0, \frac{\alpha(1-\alpha)}{f _ \xi(\xi _ {1-\alpha})^2}\right)$, while the conditional simulation error of $p _ B^\ast$ around $p _ \infty^\ast$ satisfies $\sqrt{B}(p _ B^\ast - p _ \infty^\ast) \mid 𝒳 _ n \xrightarrow{d^\ast} \mathrm{N}(0, p _ \infty^\ast(1 - p _ \infty^\ast))$; choosing $B$ so $(B + 1)\alpha \in ℕ$ (e.g. $B = 9{,}999$ rather than $10{,}000$) avoids fractional-order-statistic interpolation bias (Hall (1986)).

**Note.** Section 10.25 How Many Bootstrap Replications? Source passage: Ch_10/Ch_10.md, lines 1381-1385; manuscript p. 291.

**Note (references).** (1) Andrews, Donald W. K. and Moshe Buchinsky (2000): “A three-step method for choosing the number of bootstrap repetitions,” *Econometrica*, 68, 23-51. · [DOI 10.1111/1468-0262.00092](https://doi.org/10.1111/1468-0262.00092) (2) Hall, Peter (1986): “On the number of bootstrap simulations required to construct a confidence interval,” *The Annals of Statistics*, 14, 1453-1462. · [DOI 10.1214/aos/1176350169](https://doi.org/10.1214/aos/1176350169)
