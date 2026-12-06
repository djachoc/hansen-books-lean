[Econometrics: records](../README.md) / [`ch10`](README.md)

### Definition (10.1 jackknife)

**Depends on:** Definition (10.1 resampling)

**Statement.**
The **jackknife** is the distribution obtained from the $n$ leave-one-out estimators (see Section 3.20). The jackknife is most commonly used for variance estimation.

**Note (addendum).** Mathematical completion: Beyond variance estimation (Tukey (1958)), Quenouille (1949) and Quenouille (1956) introduced the delete-1 jackknife to eliminate $O(n^{-1})$ estimator bias: if a symmetric statistic $\widehat{\theta} _ n = T _ n(Y _ 1, \dots, Y _ n)$ on i.i.d. data admits the bias expansion $𝔼[\widehat{\theta} _ n] = \theta _ 0 + \frac{c _ 1}{n} + \frac{c _ 2}{n^2} + O(n^{-3})$ for constants $c _ 1, c _ 2$ independent of $n$, then each leave-one-out estimate $\widehat{\theta} _ {(-i)}$ is computed on an i.i.d. sample of size $n - 1 \ge 1$ so $𝔼[\bar{\theta}] = \frac{1}{n}\sum _ {i=1}^n 𝔼[\widehat{\theta} _ {(-i)}] = \theta _ 0 + \frac{c _ 1}{n-1} + \frac{c _ 2}{(n-1)^2} + O(n^{-3})$; consequently the jackknife bias estimator $\widehat{\mathrm{bias}}^{\mathrm{jack}} = (n-1)(\bar{\theta} - \widehat{\theta} _ n)$ satisfies $𝔼[\widehat{\mathrm{bias}}^{\mathrm{jack}}] = \frac{c _ 1}{n} + \frac{(2n-1)c _ 2}{n(n-1)} + O(n^{-2})$, and the bias-corrected jackknife estimator $\widehat{\theta}^{\mathrm{jack}} = n\widehat{\theta} _ n - (n-1)\bar{\theta} = \frac{1}{n}\sum _ {i=1}^n \widetilde{\theta} _ i$ (the average of Tukey's pseudo-values $\widetilde{\theta} _ i = n\widehat{\theta} _ n - (n-1)\widehat{\theta} _ {(-i)}$) satisfies $𝔼[\widehat{\theta}^{\mathrm{jack}}] = \theta _ 0 + n\left(\frac{c _ 1}{n} + \frac{c _ 2}{n^2}\right) - (n-1)\left(\frac{c _ 1}{n-1} + \frac{c _ 2}{(n-1)^2}\right) + O(n^{-3}) = \theta _ 0 - \frac{c _ 2}{n(n-1)} + O(n^{-3}) = \theta _ 0 + O(n^{-2})$, algebraically cancelling the $c _ 1/n$ term.

**Note.** Section 10.1 Introduction. Source passage: Ch_10/Ch_10.md, lines 14-14; manuscript p. 257.

**Note (references).** (1) Quenouille, M. H. (1949): “Approximate tests of correlation in time series,” *Journal of the Royal Statistical Society Series B*, 11, 18-84. · [DOI 10.1111/j.2517-6161.1949.tb00023.x](https://doi.org/10.1111/j.2517-6161.1949.tb00023.x) (2) Quenouille, M. H. (1956): “Notes on bias in estimation,” *Biometrika*, 43, 353-360. · [DOI 10.1093/biomet/43.3-4.353](https://doi.org/10.1093/biomet/43.3-4.353) (3) Tukey, John (1958): “Bias and confidence in not quite large samples,” *Annals of Mathematical Statistics*, 29, 614. · [JSTOR: 2237363](https://www.jstor.org/stable/2237363) (in *Abstracts of Papers*)
