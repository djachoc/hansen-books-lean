[Econometrics: records](../README.md) / [`ch11`](README.md)

### Definition (11.12 sample principal components)

**Depends on:** Definition 11.1

**Statement.**
Principal components are sensitive to the scaling of $X$. Consequently, it is recommended to first scale each element of $X$ to have mean zero and unit variance. In this case $\Sigma$ is a correlation matrix.

The sample principal components are obtained by replacing the unknowns by sample estimators. Let $\widehat{\Sigma}$ be the sample covariance or correlation matrix and $\widehat{h} _ {1}, \widehat{h} _ {2}, \ldots, \widehat{h} _ {k}$ its ordered eigenvectors. The sample principal components are $\widehat{h} _ {j}^{\prime} X _ {i}$.

**Note (addendum).** Mathematical completion: Standardizing $X$ to correlation scale requires strictly positive population variances $\mathop{\mathrm{var}}\nolimits[X _ {j}] \gt 0$ and strictly positive sample variances $\widehat{s} _ {j}^{2} := \frac{1}{n}\sum _ {i=1}^{n}(X _ {ji} - \bar{X} _ {j})^{2} \gt 0$ for every coordinate $j = 1, \dots, k$ (ruling out constant variables in sample), and sample principal component scores are evaluated on centered (or standardized) observations $\widehat{U} _ {ji} = \widehat{h} _ {j}^{\prime}(X _ {i} - \bar{X})$. Under i.i.d. sampling with $𝔼\Vert X _ {i}\Vert^{2} \lt \infty$ (and $\mathop{\mathrm{var}}\nolimits[X _ {j}] \gt 0$ on correlation scale), $\widehat{\Sigma} \xrightarrow{p} \Sigma$ by `Theorem 6.2` and `Theorem 6.6`, so Weyl's perturbation inequality (Horn and Johnson (2012, Corollary 4.3.15)) yields $\vert\widehat{d} _ {j} - d _ {j}\vert \le \Vert\widehat{\Sigma} - \Sigma\Vert \xrightarrow{p} 0$ for all $j$, whereas consistency of an individual sample eigenvector $\widehat{h} _ {j}$ (up to sign ${\pm 1}$) additionally requires eigenvalue simplicity $d _ {j-1} \gt d _ {j} \gt d _ {j+1}$.

**Note.** In Stata, PCA is implemented with the pca command (which normalizes observations to correlation scale by default); in R, prcomp or princomp compute PCA (unscaled covariance matrix by default). Section 11.12 Principal Component Analysis. Source passage: Ch_11/Ch_11.md, lines 814-816; manuscript p. 321.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2
