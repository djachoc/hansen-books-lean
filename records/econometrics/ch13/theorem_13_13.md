[Econometrics: records](../README.md) / [`ch13`](README.md)

### Theorem 13.13

**Depends on:** Definition (13.19 GMM distance statistic), Definition (13.14 GMM Wald statistic), Result (13.15 efficient linearly constrained GMM estimator), Definition (13.12 GMM covariance matrix estimators and standard errors)

**Regime.** Deterministic finite-sample comparison of unrestricted and constrained efficient GMM criteria evaluated with a common positive definite covariance matrix estimate Omega_tilde = Omega_hat. No moment condition.

**Delivers.** Non-negativity D >= 0 of the GMM distance statistic under a common weight matrix and exact equality D = W with the Wald statistic under linear hypotheses.

**Statement.**
**Theorem 13.13** If $\widetilde{\Omega}=\widehat{\Omega}$ then $D \geq 0$. Furthermore, if $r$ is linear in $\beta$ then $D$ equals the Wald statistic.

**Referenced equations:**

$$
    \widehat{\beta} _ {\mathrm{cgmm}}=\widehat{\beta} _ {\mathrm{gmm}}-\widehat{𝑽} _ {\beta} 𝑹\left(𝑹^{\prime} \widehat{𝑽} _ {\boldsymbol{\beta}} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta} _ {\mathrm{gmm}}-𝒄\right) \qquad (13.19)
$$

$$
    \widehat{𝑽} _ {\beta}=\left(\widehat{𝑸}^{\prime} \widehat{\Omega}^{-1} \widehat{𝑸}\right)^{-1}=\left(\left(\frac{1}{n} 𝑿^{\prime} 𝒁\right) \widehat{\Omega}^{-1}\left(\frac{1}{n} 𝒁^{\prime} 𝑿\right)\right)^{-1} . \qquad (13.11)
$$

**Proof.**
The statement that $\widetilde{\Omega}=\widehat{\Omega}$ implies $D \geq 0$ follows from the fact that in this case the criterion functions $\widehat{J}(\beta)=\widetilde{J}(\beta)$ are identical so the constrained minimum cannot be smaller than the unconstrained. The statement that linear hypotheses and $\widetilde{\Omega}=\widehat{\Omega}$ implies $D=W$ follows from applying the expression for the constrained GMM estimator (13.19) and using the covariance matrix formula (13.11).

**Note (addendum).** Mathematical completion (complete deterministic proof and $\text{negative-}D$ counterexample when $\widetilde{\Omega} \ne \widehat{\Omega}$): (1) *Non-negativity* $D \ge 0$: Requires only that $\widetilde{\Omega} = \widehat{\Omega} \gt 0$ and minimizers $\widehat{\beta} _ {\mathrm{gmm}} \in \mathop{\mathrm{argmin}}\nolimits _ {b \in ℝ^{k}}\widehat{J}(b)$ and $\widehat{\beta} _ {\mathrm{cgmm}} \in \mathop{\mathrm{argmin}}\nolimits _ {r(b) = \theta _ {0}}\widehat{J}(b)$ exist (holding for arbitrary nonlinear moments $g _ {i}(\beta)$ and arbitrary constraints $r(\beta) = \theta _ {0}$): since $\lbrace b \in ℝ^{k} : r(b) = \theta _ {0}\rbrace \subseteq ℝ^{k}$, $\widehat{J}(\widehat{\beta} _ {\mathrm{gmm}}) \le \widehat{J}(\widehat{\beta} _ {\mathrm{cgmm}}) = \widetilde{J}(\widehat{\beta} _ {\mathrm{cgmm}})$, so $D = \widetilde{J}(\widehat{\beta} _ {\mathrm{cgmm}}) - \widehat{J}(\widehat{\beta} _ {\mathrm{gmm}}) \ge 0$. Counterexample when $\widetilde{\Omega} \ne \widehat{\Omega}$: in any overidentified sample with $\widehat{J}(\widehat{\beta} _ {\mathrm{gmm}}) \gt 0$ where $r(\widehat{\beta} _ {\mathrm{gmm}}) = \theta _ {0}$ holds in sample (so $\widehat{\beta} _ {\mathrm{cgmm}} = \widehat{\beta} _ {\mathrm{gmm}}$) and $\widetilde{\Omega} = 2\widehat{\Omega}$, $D = \frac{1}{2}\widehat{J}(\widehat{\beta} _ {\mathrm{gmm}}) - \widehat{J}(\widehat{\beta} _ {\mathrm{gmm}}) = -\frac{1}{2}\widehat{J}(\widehat{\beta} _ {\mathrm{gmm}}) \lt 0$. (2) *Exact finite-sample equality* $D = W$ *for linear hypotheses*: Requires the linear IV model (`Definition (13.5 overidentified linear IV moment model)`), $\widetilde{\Omega} = \widehat{\Omega} \gt 0$, $\mathop{\mathrm{rank}}\nolimits(𝒁^{\prime}𝑿) = k$ (so $\widehat{𝑽} _ {\beta} = (\widehat{𝑸}^{\prime}\widehat{\Omega}^{-1}\widehat{𝑸})^{-1} \gt 0$ in (13.11)), $r(\beta) = 𝑹^{\prime}\beta$ with $\mathop{\mathrm{rank}}\nolimits(𝑹) = q \le k$, and that $W$ uses the *same* $\widehat{\Omega}$ inside $\widehat{𝑽} _ {\theta} = 𝑹^{\prime}\widehat{𝑽} _ {\beta}𝑹$. Under $\widetilde{\Omega} = \widehat{\Omega}$, (13.26) holds *identically* without $o _ {p}(1)$ remainder: $D = n(\widehat{\beta} _ {\mathrm{cgmm}} - \widehat{\beta} _ {\mathrm{gmm}})^{\prime}\widehat{𝑽} _ {\beta}^{-1}(\widehat{\beta} _ {\mathrm{cgmm}} - \widehat{\beta} _ {\mathrm{gmm}})$; substituting $\widehat{\beta} _ {\mathrm{cgmm}} - \widehat{\beta} _ {\mathrm{gmm}} = -\widehat{𝑽} _ {\beta}𝑹(𝑹^{\prime}\widehat{𝑽} _ {\beta}𝑹)^{-1}(𝑹^{\prime}\widehat{\beta} _ {\mathrm{gmm}} - \theta _ {0})$ from (13.19) (`Result (13.15 efficient linearly constrained GMM estimator)`) gives $D = n(𝑹^{\prime}\widehat{\beta} _ {\mathrm{gmm}} - \theta _ {0})^{\prime}(𝑹^{\prime}\widehat{𝑽} _ {\beta}𝑹)^{-1}(𝑹^{\prime}\widehat{𝑽} _ {\beta}𝑹)(𝑹^{\prime}\widehat{𝑽} _ {\beta}𝑹)^{-1}(𝑹^{\prime}\widehat{\beta} _ {\mathrm{gmm}} - \theta _ {0}) = n(𝑹^{\prime}\widehat{\beta} _ {\mathrm{gmm}} - \theta _ {0})^{\prime}\widehat{𝑽} _ {\theta}^{-1}(𝑹^{\prime}\widehat{\beta} _ {\mathrm{gmm}} - \theta _ {0}) = W$.

**Note.** Section 13.19 proves both assertions in the paragraph immediately following the theorem. The proof of the linear-hypothesis equality invokes (13.19), which depends on Exercise 13.7 and Exercise 13.6, both marked UNVERIFIED (exercises posed without solutions). Section 13.19 Distance Test. Source passage: Ch_13/Ch_13.md, lines 619-619; proof lines 621-621; manuscript p. 428.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch13/OveridTestsAndNonlinearGMM.lean#L1551-L1582). Also: [`theorem_13_13_distance_nonneg`](../../../lean/Hansen_METRICS/Ch13/OveridTestsAndNonlinearGMM.lean#L1510-L1549)
