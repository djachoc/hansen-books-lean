[Econometrics: records](../README.md) / [`ch13`](README.md)

### Definition (13.26 recentered GMM bootstrap)

**Depends on:** Procedure (13.26 standard GMM bootstrap), Definition 13.1, Definition (13.8 efficient GMM estimator), Definition (13.25 nonlinear GMM estimator and efficient weight matrix)

**Statement.**
When the model is overidentified, as discussed for 2SLS, bootstrap GMM inference will not achieve an asymptotic refinement unless the bootstrap estimator is recentered to satisfy the orthogonality condition. We now describe the recentering recommended by Hall and Horowitz (1996).

For linear GMM wth weight matrix $𝑾$ the recentered GMM bootstrap estimator is

$$
    \widehat{\beta} _ {\mathrm{gmm}}^{\ast \ast}=\left(𝑿^{\ast \prime} 𝒁^{\ast} 𝑾^{\ast} 𝒁^{\ast \prime} 𝑿^{\ast}\right)^{-1}\left(𝑿^{\ast \prime} 𝒁^{\ast} 𝑾^{\ast}\left(𝒁^{\ast \prime} 𝒀^{\ast}-𝒁^{\prime} \widehat{𝒆}\right)\right)
$$

where $𝑾^{\ast}$ is the bootstrap version of $𝑾$ and $\widehat{𝒆}=𝒀-𝑿 \widehat{\beta} _ {\mathrm{gmm}}$. For efficient GMM,

$$
    𝑾^{\ast}=\left(\frac{1}{n} \sum _ {i=1}^{n} \mkern0mu Z _ {i}^{\ast} \mkern0mu Z _ {i}^{\ast \prime}\left(Y _ {i}^{\ast}-X _ {i}^{\ast \prime} \widetilde{\beta}^{\ast}\right)^{2}\right)^{-1}
$$

for preliminary estimator $\widetilde{\beta}^{\ast}$.

For nonlinear GMM (Section 13.25) the bootstrap criterion function is modified. The recentered bootstrap criterion is

$$
    \begin{aligned}
    J^{\ast \ast}(\beta) & =n\left(\bar{g} _ {n}^{\ast}(\beta)-\bar{g} _ {n}\left(\widehat{\beta} _ {\mathrm{gmm}}\right)\right)^{\prime} 𝑾^{\ast}\left(\bar{g} _ {n}^{\ast}(\beta)-\bar{g} _ {n}\left(\widehat{\beta} _ {\mathrm{gmm}}\right)\right) \cr
    \bar{g} _ {n}^{\ast}(\beta) & =\frac{1}{n} \sum _ {i=1}^{n} g _ {i}^{\ast}(\beta)
    \end{aligned}
$$

where $\bar{g} _ {n}\left(\widehat{\beta} _ {\text {gmm }}\right)$ is from the sample not from the bootstrap data. The bootstrap estimator is

$$
    \widehat{\beta} _ {\mathrm{gmm}}^{\ast \ast}=\mathop{\mathrm{argmin}}\nolimits J^{\ast \ast}(\beta) .
$$

**Note (addendum).** Mathematical completion: Defining the recentered bootstrap moment vector $\widetilde{g} _ {i}^{\ast}(\beta) := g _ {i}^{\ast}(\beta) - \bar{g} _ {n}(\widehat{\beta} _ {\mathrm{gmm}})$ enforces exact conditional orthogonality $𝔼^{\ast}[\widetilde{g} _ {i}^{\ast}(\widehat{\beta} _ {\mathrm{gmm}}) \mid 𝒳 _ {n}] = n^{-1}\sum _ {i=1}^{n}g _ {i}(\widehat{\beta} _ {\mathrm{gmm}}) - \bar{g} _ {n}(\widehat{\beta} _ {\mathrm{gmm}}) = 0$ in every sample (Hall and Horowitz (1996, Section 2); an alternative is tilting empirical weights via empirical likelihood so $\sum _ {i=1}^{n}\widehat{p} _ {i}g _ {i}(\widehat{\beta} _ {\mathrm{gmm}}) = 0$, Brown and Newey (2002)). In linear IV, $\bar{g} _ {n}^{\ast}(\beta) - \bar{g} _ {n}(\widehat{\beta} _ {\mathrm{gmm}}) = n^{-1}(𝒁^{\ast\prime}𝒀^{\ast} - 𝒁^{\ast\prime}𝑿^{\ast}\beta - 𝒁^{\prime}\widehat{𝒆})$ since $n\bar{g} _ {n}(\widehat{\beta} _ {\mathrm{gmm}}) = 𝒁^{\prime}\widehat{𝒆}$, yielding the displayed closed form $\widehat{\beta} _ {\mathrm{gmm}}^{\ast\ast}$. Note a crucial higher-order detail for $𝑾^{\ast}$: while the printed uncentered formula $𝑾^{\ast} = (n^{-1}\sum _ {i=1}^{n}Z _ {i}^{\ast}Z _ {i}^{\ast\prime}(Y _ {i}^{\ast} - X _ {i}^{\ast\prime}\widetilde{\beta}^{\ast})^{2})^{-1}$ is first-order valid ($\bar{g} _ {n}(\widehat{\beta} _ {\mathrm{gmm}}) = O _ {p}(n^{-1/2}){}$), achieving Hall and Horowitz (1996, Theorem 1) $O(n^{-1})$ Edgeworth refinements for symmetric two-sided $\text{percentile-}t$ tests requires computing $\widetilde{\beta}^{\ast}$, $𝑾^{\ast}$, and the studentizing covariance matrix $\widehat{𝑽} _ {\beta}^{\ast\ast}$ from the *recentered* bootstrap moments $\widetilde{g} _ {i}^{\ast}(\beta)$ as well!

**Note.** Section 13.26 Bootstrap for GMM. Source passage: Ch_13/Ch_13.md, lines 786-815; manuscript p. 433.

**Note (references).** (1) Brown, Bryan W. and Whitney K. Newey (2002): “Generalized method of moments, efficient bootstrapping, and improved inference,” *Journal of Business and Economic Statistics*, 20, 507-517. · [DOI 10.1198/073500102288618649](https://doi.org/10.1198/073500102288618649) (2) Hall, Peter and Joel L. Horowitz (1996): “Bootstrap critical values for tests based on generalized-method-of-moments estimation,” *Econometrica*, 64, 891-916. · [DOI 10.2307/2171849](https://doi.org/10.2307/2171849)
