[Econometrics: records](../README.md) / [`ch28`](README.md)

### Definition (28.2 linear regression BIC AIC and CV)

**Depends on:** none

**Statement.**
We first list selection criteria for the linear regression model $Y=X^{\prime} \beta+e$ with $\sigma^{2}=𝔼\left[e^{2}\right]$ and a $k \times 1$ coefficient vector $\beta$. Let $\widehat{\beta}$ be the least squares estimator, $\widehat{e} _ {i}$ the least squares residual, and $\widehat{\sigma}^{2}=n^{-1} \sum _ {i=1}^{n} \widehat{e} _ {i}^{2}$ the variance estimator. The number of estimated parameters ( $\beta$ and $\sigma^{2}$ ) is $K=k+1$.

**Bayesian Information Criterion**

$$
    \mathrm{BIC}=n+n \log \left(2 \pi \widehat{\sigma}^{2}\right)+K \log (n) . \qquad (28.3)
$$

**Akaike Information Criterion**

$$
    \mathrm{AIC}=n+n \log \left(2 \pi \widehat{\sigma}^{2}\right)+2 K . \qquad (28.4)
$$

**Cross-Validation**

$$
    \mathrm{CV}=\sum _ {i=1}^{n} \widetilde{e} _ {i}^{2} \qquad (28.5)
$$

where $\widetilde{e} _ {i}$ are the least squares leave-one-out prediction errors.

**Note (addendum).** Mathematical completion: Algebraic well-posedness of (28.3)–(28.5) requires full column rank $\mathop{\mathrm{rank}}\nolimits(𝑿) = k \le n$ so $\widehat{\beta} = (𝑿^{\prime}𝑿)^{-1}𝑿^{\prime}𝒀$ is unique, strictly positive residual variance $\widehat{\sigma}^{2} = n^{-1}\sum _ {i=1}^{n}\widehat{e} _ {i}^{2} \gt 0$ (requiring $𝒀 \notin \mathop{\mathrm{col}}\nolimits(𝑿)$, which holds $ℙ$-a.s. when $n \gt k$ and $𝒀 \mid 𝑿$ has a continuous conditional distribution) so $\log(2\pi\widehat{\sigma}^{2}) \in ℝ$ is finite, and leverage bounds $h _ {ii} = X _ {i}^{\prime}(𝑿^{\prime}𝑿)^{-1}X _ {i} \lt 1$ for all $i = 1, \dots, n$ ($\iff \mathop{\mathrm{rank}}\nolimits(𝑿 _ {(-i)}) = k$) so every leave-one-out error $\widetilde{e} _ {i}$ is uniquely defined (`Theorem 3.7`). Equations (28.3)–(28.4) follow from substituting the concentrated Gaussian log-likelihood $\ell _ {n}(\widehat{\beta}, \widehat{\sigma}^{2}) = -\frac{n}{2}\log(2\pi\widehat{\sigma}^{2}) - \frac{n}{2}$ (`Result (5.5 maximized log-likelihood)`) into (28.6)–(28.7) with $K = k + 1$ counting $\sigma^{2}$ alongside $\beta \in ℝ^{k}$ (whereas Sections 28.4 and 28.10 treat $\sigma^{2}$ as known or drop constants invariant across linear models of common variance structure, writing $K$ for $k$).

**Note.** Summary definitions of BIC, AIC, and unscaled leave-one-out cross-validation (CV) for linear regression with $K=k+1$ estimated parameters ($\beta$ and $\sigma^2$). Section 28.8 defines the $n^{-1}$-scaled CV criterion. Section 28.2 Model Selection. Source passage: Ch_28/Ch_28.md, lines 63-83; manuscript p. 871-872.
