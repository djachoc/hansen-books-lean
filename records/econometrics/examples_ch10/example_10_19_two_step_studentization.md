[Econometrics: records](../README.md) / [`examples_ch10`](README.md)

### Example (10.19 two-step studentization)

**Depends on:** Definition (10.19 percentile-t interval)

**Statement.**
It is typical to calculate percentile-t intervals with t-ratios constructed with conventional asymptotic standard errors. But this is not the only possible implementation. The percentile-t interval can be constructed with any data-dependent measure of scale. For example, if $\widehat{\theta}$ is a two-step estimator for which it is unclear how to construct a correct asymptotic standard error, but we know how to calculate a standard error $s(\widehat{\theta})$ appropriate for the second step alone, then $s(\widehat{\theta})$ can be used for a percentile-t-type interval as described above. It will not possess the higher-order accuracy properties of the following section, but it will satisfy the conditions for first-order validity.

**Note (addendum).** Mathematical completion: Formally, if $\sqrt{n}(\widehat{\theta} - \theta) \xrightarrow{d} \mathrm{N}(0, V _ {\mathrm{total}})$ and $\sqrt{n}(\widehat{\theta}^\ast - \widehat{\theta}) \xrightarrow{d^\ast} \mathrm{N}(0, V _ {\mathrm{total}})$ while a naive second-step scale $s(\widehat{\theta})$ satisfies $\sqrt{n} s(\widehat{\theta}) \xrightarrow{p} \sigma _ 2 \gt 0$ and $\sqrt{n} s(\widehat{\theta}^\ast) \xrightarrow{p^\ast} \sigma _ 2 \gt 0$ with $\sigma _ 2^2 \neq V _ {\mathrm{total}}$ (Murphy and Topel (1985)), then $T \xrightarrow{d} \mathrm{N}(0, V _ {\mathrm{total}}/\sigma _ 2^2)$ and $T^\ast \xrightarrow{d^\ast} \mathrm{N}(0, V _ {\mathrm{total}}/\sigma _ 2^2)$ share the **same** continuous limit $\xi \sim \mathrm{N}(0, V _ {\mathrm{total}}/\sigma _ 2^2)$, so `Theorem 10.14` guarantees first-order asymptotic coverage $1 - \alpha$; however, because $V _ {\mathrm{total}}/\sigma _ 2^2$ depends on unknown nuisance parameters, $T$ is **not asymptotically pivotal**, so the leading Cornish–Fisher quantile $\sqrt{V _ {\mathrm{total}}/\sigma _ 2^2}\thinspace z _ \alpha$ must be estimated at error $O _ p(n^{-1/2})$ and `Theorem 10.15`'s second-order refinement is lost!

**Note.** Section 10.19 Percentile-t Interval. Source passage: Ch_10/Ch_10.md, lines 1051-1051; manuscript p. 284.

**Note (references).** (1) Murphy, Kevin M. and Robert H. Topel (1985): “Estimation and inference in two-step econometric models,” *Journal of Business and Economic Statistics*, 3, 370-379. · [DOI 10.1080/07350015.1985.10509471](https://doi.org/10.1080/07350015.1985.10509471)
