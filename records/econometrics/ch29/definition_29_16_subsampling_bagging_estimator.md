[Econometrics: records](../README.md) / [`ch29`](README.md)

### Definition (29.16 subsampling bagging estimator)

**Depends on:** Definition (29.16 bagging estimator)

**Statement.**
While Breiman's proposal and most applications of bagging are implemented using the nonparametric bootstrap, an alternative is to use subsampling. A subsampling estimator is based on sampling without replacement rather than with replacement as done in the conventional bootstrap. Samples of size $s\lt n$ are drawn from the original sample and used to construct the estimator $\hat{m} _ {b}^{\ast}(x)$. Otherwise the methods are identical. It turns out that it is somewhat easier to develop a distribution theory for bagging under subsampling, so a subsampling assumption is frequently employed in theoretical treatments.

**Note (addendum).** Mathematical completion: When subsets $S _ {b} \subset \lbrace1, \dots, n\rbrace$ of fixed cardinality $s \in \lbrace1, \dots, n - 1\rbrace$ are drawn uniformly *without* replacement, the ideal bagged estimator $𝔼^{\ast}[\widehat{m}^{\ast}(x)] = \binom{n}{s}^{-1}\sum _ {\vert S\vert = s}\widehat{m} _ {S}(x)$ is a complete $\text{order-}s$ symmetric U-statistic (and the $\text{finite-}B$ average is an incomplete U-statistic; Bühlmann and Yu (2002, Section 3.3); Mentch and Hooker (2016)). Sampling without replacement eliminates duplicate observations within each subsample and enables direct application of the Hoeffding–ANOVA decomposition (`Efron and Stein (1981)` Decomposition Lemma and Theorem 1) when $s = s _ {n} \to \infty$ with $s _ {n}/n \to 0$.

**Note.** Section 29.16 Bagging. Source passage: Ch_29/Ch_29.md, lines 649-649; manuscript p. 942.

**Note (references).** (1) Bühlmann, Peter and Bin Yu (2002): “Analyzing bagging,” *The Annals of Statistics*, 30, 927-961 . · [DOI 10.1214/aos/1031689014](https://doi.org/10.1214/aos/1031689014) (2) Efron, B. and Stein, C. (1981). "The Jackknife Estimate of Variance." The Annals of Statistics, 9(3), 586-596. · [DOI 10.1214/aos/1176345462](https://doi.org/10.1214/aos/1176345462) (3) Mentch, Lucas and Giles Hooker (2016): “Quantifying uncertainty in random forests via confidence intervals and hypothesis tests,” *Journal of Machine Learning Research*, 17(26), 1-41. · No DOI, ISBN or JSTOR identifier found.
