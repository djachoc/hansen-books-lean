[Econometrics: records](../README.md) / [`examples_ch09`](README.md)

### Example (9.6 economic significance of wages)

**Depends on:** Definition (9.6 statistical significance)

**Statement.**
In our wage regression example we might consider wage effects of 1\% magnitude or less as being "close to zero". In a log wage regression this corresponds to a dummy variable with a coefficient less than 0.01. If the standard error is sufficiently small (less than 0.005) then a coefficient estimate of 0.01 will be statistically significant but not economically significant. This occurs frequently in applications with very large sample sizes where standard errors can be quite small.

The solution is to focus whenever possible on confidence intervals and the economic meaning of the coefficients. For example, if the coefficient estimate is 0.005 with a standard error of 0.002 then a 95\% confidence interval would be [0.001, 0.009] indicating that the true effect is likely between 0\% and 1\%, and hence is slightly positive but small. This is much more informative than the misleading statement "the effect is statistically positive".

**Note (addendum).** Mathematical completion: Numerically, when $\widehat{\theta} = 0.01$ and $s(\widehat{\theta}) \lt 0.005$, $\vert T(0)\vert = 0.01/s(\widehat{\theta}) \gt 2 \gt \Phi^{-1}(0.975) \approx 1.960$; for $\widehat{\theta} = 0.005$ and $s(\widehat{\theta}) = 0.002$, $\vert T(0)\vert = 2.5 \gt 1.96$ ($p \approx 0.0124$) while $\widehat{\theta} \pm 1.96\thinspace s(\widehat{\theta}) = [0.00108, 0.00892] \simeq [0.001, 0.009] \subset (0, 0.01)$, certifying both ${\theta \gt 0}$ and practical smallness ${\vert\theta\vert \lt 0.01}$ (whereas formally testing substantive negligibility against $\vert\theta\vert \lt \Delta$ at level $\alpha$ via Schuirmann's (1987) two one-sided tests rejects $\vert\theta\vert \ge \Delta$ iff $[\widehat{\theta} - \Phi^{-1}(1 - \alpha)s(\widehat{\theta}),\thinspace \widehat{\theta} + \Phi^{-1}(1 - \alpha)s(\widehat{\theta})] \subset (-\Delta, \Delta){}$).

**Note.** Section 9.6 Statistical Significance. Source passage: Ch_09/Ch_09.md, lines 172-174; manuscript p. 226-227.

**Note (references).** (1) Schuirmann, Donald J. (1987): “A comparison of the two one-sided tests procedure and the power approach for assessing the equivalence of average bioavailability,” *Journal of Pharmacokinetics and Biopharmaceutics*, 15, 657-680. · [DOI 10.1007/BF01068419](https://doi.org/10.1007/BF01068419)
