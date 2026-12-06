[Econometrics: records](../README.md) / [`ch12`](README.md)

### Procedure (12.33 recentered bootstrap Sargan overidentification test)

**Depends on:** Procedure (12.23 pairs bootstrap for 2SLS), Definition (12.31 Sargan and Basmann overidentification test statistics)

**Statement.**
For the 2SLS estimator the standard overidentification test is based on the Sargan statistic

$$
    \begin{aligned}
    & S=n \frac{\widehat{𝒆}^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} \widehat{𝒆}}{\widehat{𝒆}^{\prime} \widehat{𝒆}} \cr
    & \widehat{𝒆}=𝒀-𝑿 \widehat{\beta} _ {2 \mathrm{sls}} .
    \end{aligned}
$$

The recentered bootstrap analog is

$$
    \begin{aligned}
    S^{\ast \ast} & =n \frac{\left(\widehat{𝒆}^{\ast \prime} 𝒁^{\ast}-𝒁^{\prime} \widehat{𝒆}\right)\left(𝒁^{\ast \prime} 𝒁^{\ast}\right)^{-1}\left(𝒁^{\ast \prime} \widehat{𝒆}^{\ast}-𝒁^{\prime} \widehat{𝒆}\right)}{\widehat{𝒆}^{\ast \prime} \widehat{𝒆}^{\ast}} \cr
    \widehat{𝒆}^{\ast} & =𝒀^{\ast}-𝑿^{\ast} \widehat{\beta} _ {2 \mathrm{sls}}^{\ast} .
    \end{aligned}
$$

On each bootstrap sample $S^{\ast \ast}(b)$ is calculated and stored. The bootstrap p-value is

$$
    p^{\ast}=\frac{1}{B} \sum _ {b=1}^{B} \mathbb{1}\left\lbrace S^{\ast \ast}(b)\gt S\right\rbrace .
$$

This bootstrap p-value is valid because the statistic $S^{\ast \ast}$ satisfies the overidentified moment conditions.

**Note (addendum).** Mathematical completion: Two remarkable asymptotic properties govern the recentered bootstrap Sargan test $S^{\ast\ast}$ ($\ell \gt k$, `Assumption 12.2`): (1) *First-order conditional bootstrap validity EVEN UNDER CONDITIONAL HETEROSKEDASTICITY*: Without loss of generality set $𝑸 _ {ZZ} = 𝑰 _ {\ell}$ and $𝑸 := 𝔼[ZX^{\prime}]$. As shown under `Theorem 12.16`, under general heteroskedasticity $\Omega = 𝔼[ZZ^{\prime}e^{2}] \gt 0$ (without assuming $𝔼[e^{2} \mid Z] = \sigma^{2}$!), the sample Sargan statistic converges to the non-pivotal weighted chi-square law $S \xrightarrow{d} \sigma^{-2}\xi^{\prime}𝑴 _ {𝑸}\xi$ where $\xi \sim \mathrm{N}(0, \Omega)$, $\sigma^{2} = 𝔼[e^{2}] \gt 0$, and $𝑴 _ {𝑸} = 𝑰 _ {\ell} - 𝑸(𝑸^{\prime}𝑸)^{-1}𝑸^{\prime}$. In the bootstrap sample, substituting $\widehat{𝒆}^{\ast} = 𝒆^{\ast} - 𝑿^{\ast}(\widehat{\beta} _ {2\mathrm{sls}}^{\ast} - \widehat{\beta} _ {2\mathrm{sls}})$ and invoking (12.45)–(12.47) of `Theorem 12.8` gives $n^{-1/2}(𝒁^{\ast\prime}\widehat{𝒆}^{\ast} - 𝒁^{\prime}\widehat{𝒆}) = n^{-1/2}(𝒁^{\ast\prime}𝒆^{\ast} - 𝒁^{\prime}\widehat{𝒆}) - (n^{-1}𝒁^{\ast\prime}𝑿^{\ast})\sqrt{n}(\widehat{\beta} _ {2\mathrm{sls}}^{\ast} - \widehat{\beta} _ {2\mathrm{sls}}) \xrightarrow{d^{\ast}} 𝑴 _ {𝑸}\xi^{\ast}$ with $\xi^{\ast} \sim \mathrm{N}(0, \Omega)$, while $n^{-1}\widehat{𝒆}^{\ast\prime}\widehat{𝒆}^{\ast} \xrightarrow{p^{\ast}} \sigma^{2}$! Hence $S^{\ast\ast} \xrightarrow{d^{\ast}} \sigma^{-2}\xi^{\ast\prime}𝑴 _ {𝑸}\xi^{\ast}$ replicates the *exact* first-order null distribution of $S$ even under arbitrary conditional heteroskedasticity (so as $n, B \to \infty$, $ℙ(p^{\ast} \le \alpha \mid ℍ _ {0}) \to \alpha$ by Polya's theorem since $\sigma^{-2}\xi^{\prime}𝑴 _ {𝑸}\xi$ has a continuous CDF for $\ell - k \ge 1$)! Conversely, omitting the recentering $-𝒁^{\prime}\widehat{𝒆}$ adds the $O _ {p}(1)$ drift $n^{-1/2}𝒁^{\prime}\widehat{𝒆}$ to $𝑴 _ {𝑸}\xi^{\ast}$, causing the uncentered bootstrap statistic to over-accept inconsistently (`Section 13.23`; Brown and Newey (2002, Section 3)). (2) *Hall–Horowitz second-order refinement*: For an $O(n^{-1})$ Edgeworth refinement under conditional homoskedasticity (or for the asymptotically pivotal two-step GMM $J$ statistic), Hall and Horowitz (1996, Theorem 3) replace $\widehat{\beta} _ {2\mathrm{sls}}^{\ast}$ inside $\widehat{𝒆}^{\ast}$ with the recentered estimator $\widehat{\beta} _ {2\mathrm{sls}}^{\ast\ast}$ from `Definition (12.23 Hall-Horowitz recentered bootstrap 2SLS estimator)` so that $𝑿^{\ast\prime}𝒁^{\ast}(𝒁^{\ast\prime}𝒁^{\ast})^{-1}(𝒁^{\ast\prime}\widehat{𝒆}^{\ast\ast} - 𝒁^{\prime}\widehat{𝒆}) = 0$ holds *identically* in every bootstrap sample without the $O _ {p^{\ast}}(n^{-1/2})$ remainder from (12.47).

**Note.** Defines the moment-recentered bootstrap Sargan statistic $S^{\ast\ast}$ and bootstrap p-value $p^\ast = B^{-1}\sum _ {b=1}^B \mathbb{1}\lbrace S^{\ast\ast}(b) \gt S\rbrace$. Section 12.33 Bootstrap Overidentification Tests. Source passage: Ch_12/Ch_12.md, lines 2396-2420; manuscript p. 382.

**Note (references).** (1) Brown, Bryan W. and Whitney K. Newey (2002): “Generalized method of moments, efficient bootstrapping, and improved inference,” *Journal of Business and Economic Statistics*, 20, 507-517. · [DOI 10.1198/073500102288618649](https://doi.org/10.1198/073500102288618649) (2) Hall, Peter and Joel L. Horowitz (1996): “Bootstrap critical values for tests based on generalized-method-of-moments estimation,” *Econometrica*, 64, 891-916. · [DOI 10.2307/2171849](https://doi.org/10.2307/2171849)
