[Econometrics: records](../README.md) / [`ch13`](README.md)

### Result (13.17 equivalence of efficient constrained GMM and EMD in linear regression)

**Depends on:** Definition (13.5 overidentified linear IV moment model), Theorem 13.2, Result (13.15 efficient linearly constrained GMM estimator)

**Regime.** Deterministic sample specialization of linearly constrained efficient GMM to the linear projection model with Z = X and full-rank linear constraints R' beta = c. No moment condition.

**Delivers.** Algebraic equality of the efficient linearly constrained GMM estimator and the efficient minimum distance estimator in linear regression.

**Statement.**
In Chapter 8 we discussed estimation of the projection model subject to linear constraints $𝑹^{\prime} \beta=𝒄$, which includes exclusion restrictions. Since the projection model is a special case of GMM the constrained projection model is also constrained GMM. From the results of Section 13.15 we find that the efficient constrained GMM estimator is

$$
    \widehat{\beta} _ {\mathrm{cgmm}}=\widehat{\beta} _ {\mathrm{ols}}-\widehat{𝑽} _ {\beta} 𝑹\left(𝑹^{\prime} \widehat{𝑽} _ {\beta} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta} _ {\mathrm{ols}}-𝒄\right)=\widehat{\beta} _ {\mathrm{emd}},
$$

the efficient minimum distance estimator. Thus for linear constraints on the linear projection model efficient GMM equals efficient minimum distance. Thus one convenient method to implement efficient minimum distance is GMM.

**Referenced equations:**

$$
    g _ {i}(\beta)=Z _ {i}\left(Y _ {i}-X _ {i}^{\prime} \beta\right) \qquad (13.5)
$$

$$
    \widehat{\beta} _ {\mathrm{cgmm}}=\widehat{\beta} _ {\mathrm{gmm}}-\widehat{𝑽} _ {\beta} 𝑹\left(𝑹^{\prime} \widehat{𝑽} _ {\boldsymbol{\beta}} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta} _ {\mathrm{gmm}}-𝒄\right) \qquad (13.19)
$$

$$
    \widetilde{\beta} _ {\mathrm{emd}}=\widehat{\beta}-\widehat{𝑽} _ {\beta} 𝑹\left(𝑹^{\prime} \widehat{𝑽} _ {\beta} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta}-𝒄\right) . \qquad (8.25)
$$

**Proof.**
Take the conventional projection model $Y=X^{\prime} \beta+e$ with $𝔼[X e]=0$. This is a special case of GMM as it is model (13.5) with $Z=X$. The just-identified GMM estimator equals least squares $\widehat{\beta} _ {\mathrm{gmm}}=\widehat{\beta} _ {\mathrm{ols}}$.

**Note (addendum).** Mathematical completion: Assume $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ ($n \gt k$, so $\widehat{𝑸} _ {XX} = n^{-1}𝑿^{\prime}𝑿 \gt 0$ and unconstrained GMM with $𝒁 = 𝑿$ equals $\widehat{\beta} _ {\mathrm{ols}} = (𝑿^{\prime}𝑿)^{-1}𝑿^{\prime}𝒀$ by `Theorem 13.2`), $\widehat{\Omega} = n^{-1}\sum _ {i=1}^{n}X _ {i}X _ {i}^{\prime}\widehat{e} _ {i}^{2} \gt 0$ ($\widehat{e} _ {i} = Y _ {i} - X _ {i}^{\prime}\widehat{\beta} _ {\mathrm{ols}}$; note that OLS normal equations $n^{-1}𝑿^{\prime}\widehat{𝒆} = 0$ make centered $\widehat{\Omega}^{\ast}$ and uncentered $\widehat{\Omega}$ algebraically identical here!), and $\mathop{\mathrm{rank}}\nolimits(𝑹) = q$ ($1 \le q \le k$). Then (13.11) simplifies to $\widehat{𝑽} _ {\beta} = (\widehat{𝑸} _ {XX}\widehat{\Omega}^{-1}\widehat{𝑸} _ {XX})^{-1} = \widehat{𝑸} _ {XX}^{-1}\widehat{\Omega}\widehat{𝑸} _ {XX}^{-1} = \widehat{𝑽} _ {\beta}^{\mathrm{HC}0}$ in (7.19), so substituting into (13.19) (`Result (13.15 efficient linearly constrained GMM estimator)`) yields $\widehat{\beta} _ {\mathrm{cgmm}} = \widehat{\beta} _ {\mathrm{emd}}$ in (8.25) identically (imposing $q \ge 1$ linear constraints reduces free parameters to $k - q \lt k = \ell$, turning the just-identified OLS system into an overidentified system with $q$ overidentifying restrictions).

**Note.** Section 13.17 specializes the linear IV moment condition (13.5) to $Z = X$ so that unconstrained GMM equals OLS immediately before applying (13.19). Applying (13.19) relies on Exercise 13.7 and Exercise 13.6, both marked UNVERIFIED (exercises posed without solutions). Section 13.17 Constrained Regression. Source passage: Ch_13/Ch_13.md, lines 502-508; proof lines 500-500; manuscript p. 426.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch13/LinearAndConstrainedGMM.lean#L3787-L3831)
