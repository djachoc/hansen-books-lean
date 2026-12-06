[Econometrics: records](../README.md) / [`ch12`](README.md)

### Definition (12.23 Hall-Horowitz recentered bootstrap 2SLS estimator)

**Depends on:** Procedure (12.23 pairs bootstrap for 2SLS)

**Statement.**
An alternative suggested by Hall and Horowitz (1996) is to recenter the bootstrap 2SLS estimator so that it satisfies the correct orthogonality condition. Define

$$
    \widehat{\beta} _ {2 \mathrm{sls}}^{\ast \ast}=\left(𝑿^{\ast \prime} 𝒁^{\ast}\left(𝒁^{\ast \prime} 𝒁^{\ast}\right)^{-1} 𝒁^{\ast \prime} 𝑿^{\ast}\right)^{-1} 𝑿^{\ast \prime} 𝒁^{\ast}\left(𝒁^{\ast \prime} 𝒁^{\ast}\right)^{-1}\left(𝒁^{\ast \prime} 𝒀 _ {1}^{\ast}-𝒁^{\prime} \widehat{𝒆}\right) .
$$

We can see that

$$
    \begin{aligned}
    \sqrt{n}\left(\widehat{\beta} _ {2 \text { sls }}^{\ast \ast}-\widehat{\beta} _ {2 \text { sls }}\right) & =\left(\frac{1}{n} 𝑿^{\ast \prime} 𝒁^{\ast}\left(\frac{1}{n} 𝒁^{\ast \prime} 𝒁^{\ast}\right)^{-1} \frac{1}{n} 𝒁^{\ast \prime} 𝑿^{\ast}\right)^{-1} \cr
    & \times\left(\frac{1}{n} 𝑿^{\ast \prime} 𝒁^{\ast}\right)\left(\frac{1}{n} 𝒁^{\ast \prime} 𝒁^{\ast}\right)^{-1}\left(\frac{1}{\sqrt{n}} \sum _ {i=1}^{n}\left(Z _ {i}^{\ast} \mkern0mu e _ {i}^{\ast}-𝔼^{\ast}\left[Z^{\ast} e^{\ast}\right]\right)\right)
    \end{aligned}
$$

which converges to the $\mathrm{N}\left(0, 𝑽 _ {\beta}\right)$ distribution without special handling. Hall and Horowitz (1996) show that percentile-t methods applied to $\widehat{\beta} _ {2 \text { sls }}^{\ast \ast}$ achieve an asymptotic refinement and are thus preferred to the unadjusted bootstrap estimator.

**Note (addendum).** Mathematical completion: Substituting $𝒀 _ {1}^{\ast} = 𝑿^{\ast}\widehat{\beta} _ {2\mathrm{sls}} + 𝒆^{\ast}$ into $\widehat{\beta} _ {2\mathrm{sls}}^{\ast\ast}$ shows that subtracting $𝒁^{\prime}\widehat{𝒆} = n𝔼^{\ast}[Z _ {i}^{\ast}e _ {i}^{\ast}]$ eliminates the uncentered term (12.47) *identically* in every finite sample rather than merely at $o _ {p^{\ast}}(1)$! Specifically, in unadjusted pairs bootstrap (`Theorem 12.8`), the remainder $(\widehat{𝑮} _ {n}^{\ast} - \widehat{𝑮} _ {n})(n^{-1/2}𝒁^{\prime}\widehat{𝒆})$ in (12.47) is $O _ {p^{\ast}}(n^{-1/2}) \cdot O _ {p}(1) = O _ {p^{\ast}}(n^{-1/2})$ whenever $\ell \gt k$, which enters at the exact $n^{-1/2}$ Edgeworth skewness/kurtosis order and prevents symmetric $\text{percentile-}t$ tests based on $\widehat{\beta} _ {2\mathrm{sls}}^{\ast}$ from achieving $O(n^{-1})$ size refinements (Hall and Horowitz (1996, Theorem 2); Andrews (2002, Theorem 1)). By contrast, $\widehat{\beta} _ {2\mathrm{sls}}^{\ast\ast}$ (together with recentering the bootstrap covariance residual orthogonality) aligns the conditional bootstrap Edgeworth cumulants with the population cumulants up to $o _ {p}(n^{-1})$ under smooth Cramér and higher-moment conditions; when $\ell = k$ (just-identified IV), $𝒁^{\prime}\widehat{𝒆} = 0$ by (12.25), so $\widehat{\beta} _ {2\mathrm{sls}}^{\ast\ast} \equiv \widehat{\beta} _ {2\mathrm{sls}}^{\ast}$ identically.

**Note.** Defines the Hall-Horowitz (1996) moment-recentered bootstrap 2SLS estimator $\widehat{\beta} _ {2\mathrm{sls}}^{\ast\ast}$, which restores Edgeworth alignment for asymptotic refinements. Section 12.23 Bootstrap for 2SLS. Source passage: Ch_12/Ch_12.md, lines 1478-1493; manuscript p. 362.

**Note (references).** (1) Andrews, Donald W. K. (2002): “Higher-order improvements of a computationally attractive k-step bootstrap for extremum estimators,” *Econometrica*, 70, 119-162. · [DOI 10.1111/1468-0262.00271](https://doi.org/10.1111/1468-0262.00271) (2) Hall, Peter and Joel L. Horowitz (1996): “Bootstrap critical values for tests based on generalized-method-of-moments estimation,” *Econometrica*, 64, 891-916. · [DOI 10.2307/2171849](https://doi.org/10.2307/2171849) (3) Hall, Peter and Joel L. Horowitz (1996): “Bootstrap critical values for tests based on generalized-method-of-moments estimators,” *Econometrica*, 64, 891-916. · [DOI 10.2307/2171849](https://doi.org/10.2307/2171849)
