[Econometrics: records](../README.md) / [`ch12`](README.md)

### Definition (12.22 Fuller modified LIML estimator)

**Depends on:** Definition (12.13 limited information maximum likelihood estimator), Definition (12.13 k-class estimator and IV representation of LIML)

**Statement.**
The LIML estimator has a more severe moment problem as it has no finite integer moments (Mariano, 1982) regardless of the number of over-identifying restrictions. Due to this lack of moments Fuller (1977) proposed the following modification of LIML. His estimator is

$$
    \begin{aligned}
    \widehat{\beta} _ {\text {Fuller }} & =\left(𝑿^{\prime}\left(𝑰 _ {n}-K 𝑴 _ {𝒁}\right) 𝑿\right)^{-1}\left(𝑿^{\prime}\left(𝑰 _ {n}-K 𝑴 _ {𝒁}\right) 𝒀 _ {1}\right) \cr
    K & =\widehat{\kappa}-\frac{C}{n-k}
    \end{aligned}
$$

for some $C \geq 1$. Fuller showed that his estimator has all moments finite under suitable conditions.

**Note (addendum).** Mathematical completion: An elementary Loewner-order bound explains why LIML has *no* finite positive integer moments for any degree of overidentification (Mariano (1982, Section 3); Phillips (1984, Theorem 3.1)) whereas Fuller's (1977) modification $K = \widehat{\kappa} - \alpha _ {n}$ with $\alpha _ {n} := C/(n - k) \gt 0$ ($C \gt 0$, $n \gt \max(k, \ell + k _ {2} - 1)$; note Fuller (1977, Theorem 1) uses degrees of freedom $n - \ell$, which is asymptotically identical for fixed $\ell$ and preferable when $\ell/n \to \alpha \in (0, 1){}$) restores finite moments: From the definition of $\widehat{\kappa}$ in (12.36), $\overrightarrow{𝒀}^{\prime}(𝑴 _ {1} - \widehat{\kappa}𝑴 _ {𝒁})\overrightarrow{𝒀} \ge 0$ for *every* sample realization, so its trailing $k _ {2} \times k _ {2}$ principal block satisfies $𝒀 _ {2}^{\prime}(𝑴 _ {1} - \widehat{\kappa}𝑴 _ {𝒁})𝒀 _ {2} \ge 0$ (`Theorem A.4`), which hits singularity whenever $\widehat{\gamma} _ {1} = 0$ (producing heavy Cauchy-like tails of $\widehat{\beta} _ {\mathrm{liml}}$). Subtracting $\alpha _ {n} \gt 0$ shifts the Schur complement of $𝒁 _ {1}^{\prime}𝒁 _ {1} \gt 0$ in $𝑿^{\prime}(𝑰 _ {n} - K𝑴 _ {𝒁})𝑿$ to $𝑺 _ {\mathrm{Fuller}} := 𝒀 _ {2}^{\prime}(𝑴 _ {1} - K𝑴 _ {𝒁})𝒀 _ {2} = 𝒀 _ {2}^{\prime}(𝑴 _ {1} - \widehat{\kappa}𝑴 _ {𝒁})𝒀 _ {2} + \alpha _ {n}𝒀 _ {2}^{\prime}𝑴 _ {𝒁}𝒀 _ {2} \ge \alpha _ {n}𝒀 _ {2}^{\prime}𝑴 _ {𝒁}𝒀 _ {2}$! By Loewner inversion (Horn and Johnson (2012, Corollary 7.7.4)), $\Vert 𝑺 _ {\mathrm{Fuller}}^{-1}\Vert _ {2} \le \alpha _ {n}^{-1}\Vert(𝒀 _ {2}^{\prime}𝑴 _ {𝒁}𝒀 _ {2})^{-1}\Vert _ {2}$. Under joint normality (where $𝒀 _ {2}^{\prime}𝑴 _ {𝒁}𝒀 _ {2} \mid 𝒁 \sim W _ {k _ {2}}(n - \ell, \Sigma _ {22})$ by Gupta and Nagar (1999, Theorem 3.2.5)), the exact same $\text{trace/noncentral-}\chi^{2}$ argument as in `Theorem 12.7` shows $\Vert(𝒀 _ {2}^{\prime}𝑴 _ {𝒁}𝒀 _ {2})^{-1}\Vert _ {2}^{r/2}$ has finite expectation for all $0 \lt r \lt n - \ell - k _ {2} + 1$ (growing linearly with $n$!), and under bounded sub-Gaussian/sub-exponential error assumptions Fuller (1977, Theorem 1) proves finite moments with $C = 1$ eliminating $O(n^{-1})$ bias and $C = 4$ minimizing second-order $O(n^{-2})$ mean squared error.

**Note.** Defines Fuller's (1977) k-class modification with $K = \widehat{\kappa} - C/(n - k)$ for $C \geq 1$, which restores finite moments. Section 12.22 Finite Sample Theory. Source passage: Ch_12/Ch_12.md, lines 1347-1356; manuscript p. 360.

**Note (references).** (1) Fuller, Wayne A. (1977): “Some properties of a modification of the limited information estimator,” *Econometrica*, 45, 939-953. · [DOI 10.2307/1912683](https://doi.org/10.2307/1912683) (2) Gupta, A. K. and Nagar, D. K. (1999, copyright 2000). Matrix Variate Distributions. Monographs and Surveys in Pure and Applied Mathematics 104. Chapman & Hall/CRC. · ISBN 1-58488-046-5 (3) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (4) Mariano, Robert S. (1982): “Analytical small-sample distribution theory in econometrics: the simultaneous equations case,” *International Economic Review*, 23, 503-534. · [DOI 10.2307/2526371](https://doi.org/10.2307/2526371) (5) Phillips, Peter C. B. (1984): “The exact distribution of LIML: I,” *International Economic Review*, 25, 249-261. · [DOI 10.2307/2648878](https://doi.org/10.2307/2648878)
