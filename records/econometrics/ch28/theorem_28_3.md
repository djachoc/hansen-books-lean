[Econometrics: records](../README.md) / [`ch28`](README.md)

### Theorem 28.3

**Depends on:** Definition (28.2 likelihood BIC and AIC), Definition (28.4 Kullback-Leibler information criterion and target T), Theorem 28.2

**Regime.** Conditional homoskedastic linear regression with $K$ regressors and known error variance $\sigma^2$; inherited: Theorem 28.2.

**Delivers.** Exact finite-sample unbiasedness $𝔼[\mathrm{AIC}]=T$ of AIC for the expected predictive log-likelihood target $T$.

**Statement.**
**Theorem 28.3** Under the assumptions of Theorem 28.2, $𝔼[\mathrm{AIC}]=T$. AIC is thus an unbiased estimator of $T$.

**Referenced equations:**

$$
    \mathrm{AIC}=n+n \log \left(2 \pi \widehat{\sigma}^{2}\right)+2 K . \qquad (28.4)
$$

$$
    \mathrm{AIC}=-2 \ell _ {n}(\widehat{\theta})+2 K . \qquad (28.7)
$$

$$
    \begin{aligned}
    T & =n \log \left(2 \pi \sigma^{2}\right)+n+K=T _ {0}+K  \qquad (28.12)
    \end{aligned}
$$

$$
    \begin{aligned}
    𝔼\left[-2 \ell _ {n}(\widehat{\theta})\right] & =n \log \left(2 \pi \sigma^{2}\right)+n-K=T _ {0}-K . \qquad (28.13)
    \end{aligned}
$$

**Proof.**
Expression (28.13) shows the converse story. It shows that the sample log-likelihood function is smaller than the idealized value $T _ {0}$ by $K$. This is the cost of in-sample over-fitting. The sample log-likelihood is an in-sample measure of fit and therefore understates the population log-likelihood. The two expressions together show that the expected sample log-likelihood is smaller than the target value $T$ by ${2} K$. This is the combined cost of over-fitting and parameter estimation.

Combining these expressions we can suggest an unbiased estimator for $T$. In the normal regression model we use (28.4). Since $n \log (2 \pi)+n$ does not vary across models it are often omitted. Thus for linear regression it is common to use the definition $\mathrm{AIC}=n \log \left(\widehat{\sigma}^{2}\right)+2 K$.

**Note (addendum).** The motivating text in Section 28.4 cites the unknown-variance regression formula (28.4), $\mathrm{AIC}=n+n\log(2\pi\widehat{\sigma}^2)+2K$, before stating that $𝔼[\mathrm{AIC}]=T$ under the assumptions of Theorem 28.2. Because Theorem 28.2 treats $\sigma^2$ as known and evaluates $-2\ell _ n(\widehat{\theta})=n\log(2\pi\sigma^2)+\sigma^{-2}\sum _ {i=1}^n\widehat{e} _ i^2$, exact unbiasedness $𝔼[\mathrm{AIC}]=T$ holds for the likelihood formula $\mathrm{AIC}=-2\ell _ n(\widehat{\theta})+2K$ of (28.7) rather than (28.4) (for which $𝔼[\log(\widehat{\sigma}^2)]\lt\log(\sigma^2)$ by Jensen's inequality).

**Note (addendum).** Mathematical completion: Complementing the addendum distinguishing known-variance $\mathrm{AIC} = -2\ell _ {n}(\widehat{\theta}) + 2K$ of (28.7) from unknown-variance (28.4): (1) For known $\sigma^{2} \gt 0$, $ℙ[\mathop{\mathrm{rank}}\nolimits(𝑿) = K] = 1$, $𝔼[𝒆 \mid 𝑿] = 0$, and $𝔼[𝒆𝒆^{\prime} \mid 𝑿] = \sigma^{2}𝑰 _ {n}$, unbiasedness $𝔼[-2\ell _ {n}(\widehat{\beta}) + 2K] = T$ actually holds for *any* integrable conditional mean $𝒎 = 𝔼[𝒀 \mid 𝑿]$ ($𝔼\Vert 𝒎\Vert^{2} \lt \infty$), even when $𝑴𝒎 \ne 0$ (misspecified linear regression!), because $T = T _ {0} + \sigma^{-2}𝔼[𝒎^{\prime}𝑴𝒎] + K$ and $𝔼[-2\ell _ {n}(\widehat{\beta})] = T _ {0} + \sigma^{-2}𝔼[𝒎^{\prime}𝑴𝒎] - K$ share the identical misspecification term $\sigma^{-2}𝔼[𝒎^{\prime}𝑴𝒎]$. (2) When $\sigma^{2}$ is unknown and estimated by $\widehat{\sigma}^{2} = n^{-1}\widehat{𝒆}^{\prime}\widehat{𝒆}$ under exact conditional normality $𝒆 \mid 𝑿 \sim \mathrm{N}(0, \sigma^{2}𝑰 _ {n})$ with $𝑴𝒎 = 0$ and $n \gt k + 2$ ($K = k + 1$ total parameters), independence of $\widehat{\beta}$ and $n\widehat{\sigma}^{2}/\sigma^{2} \sim \chi _ {n-k}^{2}$ (`Theorem 5.6` and `Theorem 5.7`) with $𝔼[\sigma^{2}/\widehat{\sigma}^{2}] = \frac{n}{n - k - 2}$ yields $T - 𝔼[-2\ell _ {n}(\widehat{\beta}, \widehat{\sigma}^{2})] = n(\frac{n}{n - k - 2}(1 + \frac{k}{n}) - 1) = \frac{2n(k + 1)}{n - k - 2} = 2K + \frac{2K(K + 1)}{n - K - 1}$, motivating the finite-sample bias-corrected criterion $\mathrm{AIC} _ {c} = -2\ell _ {n}(\widehat{\theta}) + \frac{2nK}{n - K - 1}$ of Hurvich and Tsai (1989, Theorem 1), whose bias relative to $\mathrm{AIC}$ is $O(n^{-1})$ for fixed $K$.

**Note.** The argument appears in the two paragraphs preceding the statement box, combining (28.12) and (28.13) from Theorem 28.2 so that adding ${2}K$ to $-2\ell _ n(\widehat{\theta})$ yields expectation $T$. Section 28.4 Akaike Information Criterion for Regression. Source passage: Ch_28/Ch_28.md, lines 241-241; proof lines 233-235; manuscript p. 875.

**Note (references).** (1) Hurvich, Clifford M. and Chih-Ling Tsai (1989): “Regression and time series model selection in small samples,” *Biometrika*, 76, 297-307. · [DOI 10.1093/biomet/76.2.297](https://doi.org/10.1093/biomet/76.2.297)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch28/FiniteSampleRisk.lean#L179-L199). Also: [`theorem_28_3_misspecified`](../../../lean/Hansen_METRICS/Ch28/FiniteSampleRisk.lean#L255-L338)
