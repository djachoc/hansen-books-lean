[Econometrics: records](../README.md) / [`ch13`](README.md)

### Result (13.15 efficient linearly constrained GMM estimator)

**Depends on:** Definition (13.15 linearly constrained GMM estimator), Result (13.15 closed-form linearly constrained GMM estimator), Definition (13.10 two-step GMM and weight matrix estimators), Definition (13.12 GMM covariance matrix estimators and standard errors), Exercise 13.7

**Regime.** Deterministic algebraic specialization of linearly constrained GMM (13.16) when the weight matrix is set to the unconstrained efficient weight matrix estimate W = Omega_hat^{-1}. No moment condition.

**Delivers.** Equivalence of the efficient linearly constrained GMM formula (13.19) with the efficient minimum distance formula (8.25).

**Statement.**
Now suppose that the the weight matrix is set as $𝑾=\widehat{\Omega}^{-1}$, the efficient weight matrix from unconstrained estimation. In this case the constrained GMM estimator can be written as

$$
    \widehat{\beta} _ {\mathrm{cgmm}}=\widehat{\beta} _ {\mathrm{gmm}}-\widehat{𝑽} _ {\beta} 𝑹\left(𝑹^{\prime} \widehat{𝑽} _ {\boldsymbol{\beta}} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta} _ {\mathrm{gmm}}-𝒄\right) \qquad (13.19)
$$

which is the same formula (8.25) as efficient minimum distance. (For details, see Exercise 13.7.)

**Referenced equations:**

$$
    \widehat{\beta} _ {\mathrm{cgmm}}=\widehat{\beta} _ {\mathrm{gmm}}-\left(𝑿^{\prime} 𝒁 𝑾 𝒁^{\prime} 𝑿\right)^{-1} 𝑹\left(𝑹^{\prime}\left(𝑿^{\prime} 𝒁 𝑾 𝒁^{\prime} 𝑿\right)^{-1} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta} _ {\mathrm{gmm}}-𝒄\right) . \qquad (13.16)
$$

$$
    \widehat{𝑽} _ {\beta}=\left(\widehat{𝑸}^{\prime} \widehat{\Omega}^{-1} \widehat{𝑸}\right)^{-1}=\left(\left(\frac{1}{n} 𝑿^{\prime} 𝒁\right) \widehat{\Omega}^{-1}\left(\frac{1}{n} 𝒁^{\prime} 𝑿\right)\right)^{-1} . \qquad (13.11)
$$

$$
    \widetilde{\beta} _ {\mathrm{emd}}=\widehat{\beta}-\widehat{𝑽} _ {\beta} 𝑹\left(𝑹^{\prime} \widehat{𝑽} _ {\beta} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta}-𝒄\right) . \qquad (8.25)
$$

**Proof.** Not proved in source. The book says: "(For details, see Exercise 13.7.)"

**Note (addendum).** Mathematical completion (omitted finite-sample derivation): Assume $\widehat{\Omega} \gt 0$, $\mathop{\mathrm{rank}}\nolimits(𝒁^{\prime}𝑿) = k$, and $\mathop{\mathrm{rank}}\nolimits(𝑹) = q \le k$, so the unconstrained efficient covariance estimator $\widehat{𝑽} _ {\beta} = (\widehat{𝑸}^{\prime}\widehat{\Omega}^{-1}\widehat{𝑸})^{-1}$ in (13.11) is symmetric positive definite ($\widehat{𝑸} = n^{-1}𝒁^{\prime}𝑿$) and $𝑹^{\prime}\widehat{𝑽} _ {\beta}𝑹 \gt 0$. Setting $𝑾 = \widehat{\Omega}^{-1}$ in `Result (13.15 closed-form linearly constrained GMM estimator)` gives $𝑿^{\prime}𝒁𝑾𝒁^{\prime}𝑿 = n^{2}\widehat{𝑸}^{\prime}\widehat{\Omega}^{-1}\widehat{𝑸} = n^{2}\widehat{𝑽} _ {\beta}^{-1}$, hence $(𝑿^{\prime}𝒁\widehat{\Omega}^{-1}𝒁^{\prime}𝑿)^{-1} = n^{-2}\widehat{𝑽} _ {\beta}$. Substituting this into (13.16) cancels $n^{-2}$ against $(n^{-2})^{-1} = n^{2}$: $(n^{-2}\widehat{𝑽} _ {\beta})𝑹(𝑹^{\prime}(n^{-2}\widehat{𝑽} _ {\beta})𝑹)^{-1}(𝑹^{\prime}\widehat{\beta} _ {\mathrm{gmm}} - 𝒄) = \widehat{𝑽} _ {\beta}𝑹(𝑹^{\prime}\widehat{𝑽} _ {\beta}𝑹)^{-1}(𝑹^{\prime}\widehat{\beta} _ {\mathrm{gmm}} - 𝒄)$, yielding (13.19) identically and matching the efficient minimum distance formula (8.25).

**Note.** The book defers the derivation to Exercise 13.7, and (13.16) depends on Exercise 13.6; both Exercise 13.6 and Exercise 13.7 are marked UNVERIFIED (exercises posed without solutions). Section 13.15 Restricted GMM. Source passage: Ch_13/Ch_13.md, lines 431-437; manuscript p. 424.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch13/LinearAndConstrainedGMM.lean#L2501-L2553)
