[Econometrics: records](../README.md) / [`ch12`](README.md)

### Definition (12.19 IV-representation covariance matrix estimator for LIML)

**Depends on:** Definition (12.13 k-class estimator and IV representation of LIML)

**Statement.**
Consequently, one method to obtain an asymptotically valid covariance estimator for LIML is to use the 2SLS formula. However, this is not the best choice. Rather, consider the IV representation for LIML

$$
    \widehat{\beta} _ {\mathop{\mathrm{liml}}\nolimits}=\left(\widetilde{𝑿}^{\prime} 𝑿\right)^{-1}\left(\widetilde{𝑿}^{\prime} 𝒀 _ {1}\right)
$$

where

$$
    \widetilde{𝑿}=\binom{𝑿 _ {1}}{𝑿 _ {2}-\widehat{\kappa} \widehat{𝑼} _ {2}}
$$

and $\widehat{𝑼} _ {2}=𝑴 _ {𝒁} 𝑿 _ {2}$. The asymptotic covariance matrix formula for an IV estimator is

$$
    \widehat{𝑽} _ {\beta}=\left(\frac{1}{n} \widetilde{𝑿}^{\prime} 𝑿\right)^{-1} \widehat{\Omega}\left(\frac{1}{n} 𝑿^{\prime} \widetilde{𝑿}\right)^{-1} \qquad (12.42)
$$

where

$$
    \begin{aligned}
    & \widehat{\Omega}=\frac{1}{n} \sum _ {i=1}^{n} \widetilde{X} _ {i} \widetilde{X} _ {i} \widehat{e} _ {i}^{2} \cr
    & \widehat{e} _ {i}=Y _ {1 i}-X _ {i}^{\prime} \widehat{\beta} _ {\mathop{\mathrm{liml}}\nolimits} .
    \end{aligned}
$$

This simplifies to the 2SLS formula when $\widehat{\kappa}=1$ but otherwise differs. The estimator (12.42) is a better choice than the 2SLS formula for covariance matrix estimation as it takes advantage of the LIML estimator structure.

**Note (printed slip).** Below (12.42), the formula for $\widehat{\Omega}$ prints $\frac{1}{n}\sum _ {i=1}^n \widetilde{X} _ i \widetilde{X} _ i \widehat{e} _ i^2$ without a transpose prime on the second $\widetilde{X} _ i$; read $\frac{1}{n}\sum _ {i=1}^n \widetilde{X} _ i \widetilde{X} _ i' \widehat{e} _ i^2$.

**Note (addendum).** Mathematical completion: Under `Assumption 12.2`, the IV-representation covariance estimator $\widehat{𝑽} _ {\beta}$ in (12.42) (with $\widehat{\Omega} = n^{-1}\sum _ {i=1}^{n}\widetilde{X} _ {i}\widetilde{X} _ {i}^{\prime}\widehat{e} _ {i}^{2}$) is consistent for the common strong-IV asymptotic covariance $𝑽 _ {\beta}$ of `Theorem 12.2`: writing $\widetilde{X} _ {i} = \widehat{X} _ {i} - \widehat{\mu}\widehat{u} _ {i}$ where $\widehat{X} _ {i} = \widehat{\bar{\Gamma}}^{\prime}Z _ {i}$ and $\widehat{u} _ {i} = X _ {i} - \widehat{X} _ {i}$ (row $i$ of $𝑴 _ {𝒁}𝑿$), `Result (12.19 asymptotic equivalence of LIML and 2SLS)` gives $\widehat{\mu} = O _ {p}(n^{-1})$ and $\widehat{\beta} _ {\mathrm{liml}} - \beta = O _ {p}(n^{-1/2})$, so $n^{-1}\widetilde{𝑿}^{\prime}𝑿 = n^{-1}𝑿^{\prime}𝑷 _ {𝒁}𝑿 - \widehat{\mu}(n^{-1}𝑿^{\prime}𝑴 _ {𝒁}𝑿) \xrightarrow{p} 𝑸 _ {XZ}𝑸 _ {ZZ}^{-1}𝑸 _ {ZX}$ and $n^{-1}\sum _ {i=1}^{n}\widetilde{X} _ {i}\widetilde{X} _ {i}^{\prime}\widehat{e} _ {i}^{2} = n^{-1}\sum _ {i=1}^{n}\widehat{X} _ {i}\widehat{X} _ {i}^{\prime}\widehat{e} _ {i}^{2} + O _ {p}(n^{-1}) \xrightarrow{p} 𝑸 _ {XZ}𝑸 _ {ZZ}^{-1}\Omega 𝑸 _ {ZZ}^{-1}𝑸 _ {ZX}$ under fourth moments. Crucially, under Bekker's many-instrument asymptotic regime $\ell/n \to \alpha \in (0, 1)$ (`Theorem 12.19`; Bekker (1994, Section 4); Hansen, Hausman, and Newey (2008, Section 2.2)), $\widehat{\mu} \xrightarrow{p} \frac{\alpha}{1 - \alpha} \gt 0$, so the naive 2SLS bread $(n^{-1}𝑿^{\prime}𝑷 _ {𝒁}𝑿)^{-1} \xrightarrow{p} (𝑯 + \alpha\Sigma _ {22})^{-1}$ is *inconsistent* for the true LIML inverse signal $𝑯^{-1}$, whereas (12.42)'s bread $(n^{-1}\widetilde{𝑿}^{\prime}𝑿)^{-1} = \big(n^{-1}𝑿^{\prime}(𝑷 _ {𝒁} - \widehat{\mu}𝑴 _ {𝒁})𝑿\big)^{-1} \xrightarrow{p} 𝑯^{-1}$ consistently recovers $𝑯^{-1}$ (though under many instruments the meat $\widehat{\Omega}$ requires a further Bekker/jackknife correction term because $\widetilde{X} _ {i}\widehat{e} _ {i}$ has larger variance than under fixed $\ell$).

**Note.** Section 12.19 LIML Asymptotic Distribution. Source passage: Ch_12/Ch_12.md, lines 1253-1280; manuscript p. 357.

**Note (references).** (1) Bekker, Paul A. (1994): “Alternative approximations to the distributions of instrumental variable estimators,” *Econometrica*, 62, 657-681. · [DOI 10.2307/2951662](https://doi.org/10.2307/2951662) (2) Hansen, Christian, Jerry Hausman, and Whitney Newey (2008): “Estimation with many instrumental variables,” *Journal of Business and Economic Statistics*, 26, 398-422. · [DOI 10.1198/073500108000000024](https://doi.org/10.1198/073500108000000024)
