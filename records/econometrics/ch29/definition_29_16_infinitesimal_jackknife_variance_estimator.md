[Econometrics: records](../README.md) / [`ch29`](README.md)

### Definition (29.16 infinitesimal jackknife variance estimator)

**Depends on:** Definition (29.16 bagging estimator)

**Statement.**
Wager, Hastie, and Efron (2014) propose estimators of $V _ {n}(x)=\mathop{\mathrm{var}}\nolimits\left[\widehat{m} _ {\text {bag }}(x)\right]$. Let $N _ {i b}$ denote the number of times observation $i$ appears in the bootstrap sample $b$ and $N _ {i}=B^{-1} \sum _ {b=1}^{B} N _ {i b}$. The **infinitesimal jackknife** estimator of $V _ {n}$ is

$$
    \widehat{V} _ {n}(x)=\sum _ {i=1}^{n} \mathop{\mathrm{cov}}\nolimits^{\ast}\left(N _ {i}, \widehat{m} _ {\mathrm{bag}}(x)\right)^{2}=\sum _ {i=1}^{n}\left(\frac{1}{B} \sum _ {b=1}^{B}\left(N _ {i b}-N _ {i}\right)\left(\widehat{m} _ {b}^{\ast}(x)-\widehat{m} _ {\mathrm{bag}}(x)\right)\right)^{2} . \qquad (29.18)
$$

This variance estimator is based on Efron (2014).

**Note (printed slip).** In (29.18), the middle expression prints $\mathop{\mathrm{cov}}\nolimits^{\ast}(N _ {i}, \widehat{m} _ {\mathrm{bag}}(x))^{2}$, where $N _ {i}$ and $\widehat{m} _ {\mathrm{bag}}(x)$ are already averaged over $b=1,\ldots,B$; as shown by the explicit sum on the right, read $\mathop{\mathrm{cov}}\nolimits^{\ast}(N _ {i b}, \widehat{m} _ {b}^{\ast}(x))^{2}$ across bootstrap draws $b$.

**Note (addendum).** Mathematical completion: Correcting $\mathop{\mathrm{cov}}\nolimits^{\ast}(N _ {i}, \widehat{m} _ {\mathrm{bag}}(x))^{2}$ to $\mathop{\mathrm{cov}}\nolimits^{\ast}(N _ {ib}, \widehat{m} _ {b}^{\ast}(x))^{2}$, as $B \to \infty$ the estimator (29.18) converges $ℙ^{\ast}$-a.s. to the ideal bootstrap infinitesimal jackknife functional $V _ {\mathrm{IJ}}^{\infty}(x) := \sum _ {i=1}^{n}\bigl(\mathop{\mathrm{cov}}\nolimits _ {\ast}(N _ {i1}, \widehat{m} _ {1}^{\ast}(x))\bigr)^{2}$ (Efron (2014, Theorem 1)), which coincides with the directional-derivative jackknife variance of the smoothed bootstrap functional $P \mapsto 𝔼 _ {P}[\widehat{m}^{\ast}(x)]$ at the empirical measure $P _ {n}$. However, for *finite* $B$, because $\sum _ {i=1}^{n}\mathop{\mathrm{var}}\nolimits _ {\ast}(N _ {i1}) = n(1 - 1/n) = n - 1$ sums across all $n$ observations, expanding the squared sample covariance across $b = 1, \dots, B$ reveals an upward Monte Carlo bias $𝔼^{\ast}[\widehat{V} _ {n}(x)] = \frac{(B - 1)^{2}}{B^{2}}V _ {\mathrm{IJ}}^{\infty}(x) + \frac{B - 1}{B^{2}}\sum _ {i=1}^{n}\mathop{\mathrm{var}}\nolimits _ {\ast}\bigl((N _ {i1} - 1)(\widehat{m} _ {1}^{\ast}(x) - \widehat{m} _ {\infty}(x))\bigr) \approx V _ {\mathrm{IJ}}^{\infty}(x) + \frac{n}{B}\mathop{\mathrm{var}}\nolimits _ {\ast}(\widehat{m} _ {1}^{\ast}(x))$; thus raw (29.18) requires $B \gg n$ for consistency unless one subtracts the Wager, Hastie, and Efron (2014, eq. (6)) bias correction $\frac{n - 1}{B^{2}}\sum _ {b=1}^{B}(\widehat{m} _ {b}^{\ast}(x) - \widehat{m} _ {\mathrm{bag}}(x))^{2}$.

**Note.** Section 29.16 Bagging. Source passage: Ch_29/Ch_29.md, lines 641-647; manuscript p. 942.

**Note (references).** (1) Efron, Bradley (2014): “Estimation and accuracy after model selection,” (with discussion), *Journal of the American Statistical Association*, 109, 991-1007. · [DOI 10.1080/01621459.2013.823775](https://doi.org/10.1080/01621459.2013.823775) (2) Wager, Stefan, Trevor Hastie, and Bradley Efron (2014): “Confidence intervals for random forests: The jackknife and the infinitesimal jackknife,” *The Journal of Machine Learning Research*, 15, 1625-1651. · [Preprint DOI 10.48550/arXiv.1311.4555](https://doi.org/10.48550/arXiv.1311.4555)
