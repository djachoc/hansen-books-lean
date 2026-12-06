[Econometrics: records](../README.md) / [`ch28`](README.md)

### Result (28.14 heuristic asymptotic motivation of FIC)

**Depends on:** Definition (28.14 Focused Information Criterion)

**Regime.** Parametric likelihood model under standard asymptotic normality conditions for unrestricted MLE $\widehat{\mu}$ and restricted MLE $\widetilde{\mu}$ with asymptotic variance matrix $𝑽 _ \theta=ℐ^{-1}$.

**Delivers.** Approximate unbiasedness of $\widehat{B}-2n^{-1}𝑮'𝑽 _ \theta 𝑹(𝑹'𝑽 _ \theta 𝑹)^{-1}𝑹'𝑽 _ \theta 𝑮$ for the Focus $\mathrm{F}$.

**Statement.**
It follows that an approximately unbiased estimator for F is

$$
    \widehat{B}-2 n^{-1} 𝑮^{\prime} 𝑽 _ {\theta} 𝑹\left(𝑹^{\prime} 𝑽 _ {\theta} 𝑹\right)^{-1} 𝑹 𝑽 _ {\theta} 𝑮 .
$$

The FIC is obtained by replacing the unknown $𝑮, 𝑹$, and $n^{-1} 𝑽 _ {\theta}$ by estimates.

**Proof.**
Claeskens and Hjort motivate the FIC using a local misspecification asymptotic framework. We use a simpler heuristic motivation. First take the unrestricted MLE. Under standard conditions $\widehat{\mu}$ has asymptotic variance $𝑮^{\prime} 𝑽 _ {\theta} 𝑮$ where $𝑽 _ {\theta}=ℐ^{-1}$. As the estimator is asymptotically unbiased it follows that

$$
    \mathop{\mathrm{mse}}\nolimits[\widehat{\mu}] \simeq \mathop{\mathrm{var}}\nolimits[\widehat{\mu}] \simeq n^{-1} 𝑮^{\prime} 𝑽 _ {\theta} 𝑮 .
$$

Second take the restricted MLE. Under standard conditions $\widetilde{\mu}$ has asymptotic variance

$$
    𝑮^{\prime}\left(𝑽 _ {\theta}-𝑽 _ {\theta} 𝑹\left(𝑹^{\prime} 𝑽 _ {\theta} 𝑹\right)^{-1} 𝑹 𝑽 _ {\theta}\right) 𝑮 .
$$

$\widetilde{\mu}$ also has a probability limit, say $\mu _ {R}$, which (generally) differs from $\mu$. Together we find that

$$
    \mathop{\mathrm{mse}}\nolimits[\widetilde{\mu}] \simeq B+n^{-1} 𝑮^{\prime}\left(𝑽 _ {\theta}-𝑽 _ {\theta} 𝑹\left(𝑹^{\prime} 𝑽 _ {\theta} 𝑹\right)^{-1} 𝑹 𝑽 _ {\theta}\right) 𝑮
$$

where $B=\left(\mu-\mu _ {R}\right)^{2}$. Subtracting, we find that the Focus is

$$
    \mathrm{F} \simeq B-n^{-1} 𝑮^{\prime} 𝑽 _ {\theta} 𝑹\left(𝑹^{\prime} 𝑽 _ {\theta} 𝑹\right)^{-1} 𝑹 𝑽 _ {\theta} 𝑮 .
$$

The plug-in estimator $\widehat{B}=(\widehat{\mu}-\widetilde{\mu})^{2}$ of $B$ is biased because

$$
    \begin{aligned}
    𝔼[\widehat{B}] & =(𝔼[\widehat{\mu}-\widetilde{\mu}])^{2}+\mathop{\mathrm{var}}\nolimits[\widehat{\mu}-\widetilde{\mu}] \cr
    & \simeq B+\mathop{\mathrm{var}}\nolimits[\widehat{\mu}]-\mathop{\mathrm{var}}\nolimits[\widetilde{\mu}] \cr
    & \simeq B+n^{-1} 𝑮^{\prime} 𝑽 _ {\theta} 𝑹\left(𝑹^{\prime} 𝑽 _ {\theta} 𝑹\right)^{-1} 𝑹 𝑽 _ {\theta} 𝑮 .
    \end{aligned}
$$

**Note (printed slip).** In all five displays of this derivation, the variance-reduction term prints $𝑹(𝑹'𝑽 _ \theta 𝑹)^{-1}𝑹𝑽 _ \theta$ without a transpose prime on the factor $𝑹$ following the inverse; read $𝑹(𝑹'𝑽 _ \theta 𝑹)^{-1}𝑹'𝑽 _ \theta$.

**Note (addendum).** Mathematical completion (Hausman orthogonality and local-misspecification derivation of Claeskens and Hjort (2003, Theorem 2.1)): Two steps underlie the heuristic derivation (with $𝑹^{\prime}$ restored after $(𝑹^{\prime}𝑽 _ {\theta}𝑹)^{-1}$ per the printed-slip note): (1) *Why* $\mathop{\mathrm{var}}\nolimits[\widehat{\mu} - \widetilde{\mu}] \simeq \mathop{\mathrm{var}}\nolimits[\widehat{\mu}] - \mathop{\mathrm{var}}\nolimits[\widetilde{\mu}]$ *holds*: Under a correctly specified full model ($𝑽 _ {\theta} = ℐ^{-1} \gt 0$, $\mathop{\mathrm{rank}}\nolimits(𝑹) = q$), the first-order asymptotic expansion of the restricted MLE gives $\widehat{\theta} - \widetilde{\theta} \simeq 𝑷 _ {𝑹}(\widehat{\theta} - \theta _ {0}) + \text{bias}$ where $𝑷 _ {𝑹} := 𝑽 _ {\theta}𝑹(𝑹^{\prime}𝑽 _ {\theta}𝑹)^{-1}𝑹^{\prime}$ satisfies $𝑷 _ {𝑹}𝑽 _ {\theta}(𝑰 _ {K} - 𝑷 _ {𝑹}^{\prime}) = 0$, so $\mathop{\mathrm{cov}}\nolimits _ {\mathrm{asym}}(\widehat{\mu} - \widetilde{\mu}, \widetilde{\mu}) = 0$ by the asymptotic Hausman Equality (`Result (8.4 finite-sample Hausman Equality)`), giving $\mathop{\mathrm{var}}\nolimits _ {\mathrm{asym}}[\widehat{\mu}] = \mathop{\mathrm{var}}\nolimits _ {\mathrm{asym}}[\widetilde{\mu}] + \mathop{\mathrm{var}}\nolimits _ {\mathrm{asym}}[\widehat{\mu} - \widetilde{\mu}]$ (note this fails if the full model is misspecified so $\mathop{\mathrm{var}}\nolimits _ {\mathrm{asym}}[\sqrt{n}(\widehat{\theta} - \theta _ {\ast})] = 𝑯^{-1}\boldsymbol{\Omega}𝑯^{-1} \ne 𝑯^{-1}$). (2) *Rigorous Pitman local-misspecification limit* (Claeskens and Hjort (2003, Theorem 2.1)): Under fixed misspecification $r(\theta _ {0}) \ne 0$, $B = (\mu - \mu _ {R})^{2} = \Theta(1)$ dominates the $O(n^{-1})$ variance term. Balancing squared bias and variance at $O(n^{-1})$ sets $\theta _ {n} = \theta _ {0} + n^{-1/2}\vartheta$ with $r(\theta _ {0}) = 0$ and $\sqrt{n}r(\theta _ {n}) \to \delta = 𝑹^{\prime}\vartheta \in ℝ^{q}$. Under local asymptotic normality, $\sqrt{n}(\widehat{\theta} - \theta _ {n}) \xrightarrow{d} Z \sim \mathrm{N}(0, 𝑽 _ {\theta})$ and $\sqrt{n}(\widetilde{\theta} - \theta _ {n}) \xrightarrow{d} (𝑰 _ {K} - 𝑷 _ {𝑹})Z - 𝑽 _ {\theta}𝑹(𝑹^{\prime}𝑽 _ {\theta}𝑹)^{-1}\delta$. Setting $\mu _ {n} = g(\theta _ {n})$, $\omega := (𝑹^{\prime}𝑽 _ {\theta}𝑹)^{-1}𝑹^{\prime}𝑽 _ {\theta}𝑮$, and $\tau _ {R}^{2} := 𝑮^{\prime}𝑽 _ {\theta}𝑹(𝑹^{\prime}𝑽 _ {\theta}𝑹)^{-1}𝑹^{\prime}𝑽 _ {\theta}𝑮 \ge 0$, the Delta Method yields $\sqrt{n}(\widehat{\mu} - \mu _ {n}) \xrightarrow{d} 𝑮^{\prime}Z \sim \mathrm{N}(0, 𝑮^{\prime}𝑽 _ {\theta}𝑮)$, $\sqrt{n}(\widetilde{\mu} - \mu _ {n}) \xrightarrow{d} \mathrm{N}(-\omega^{\prime}\delta, 𝑮^{\prime}𝑽 _ {\theta}𝑮 - \tau _ {R}^{2})$, and $\sqrt{n}(\widehat{\mu} - \widetilde{\mu}) \xrightarrow{d} 𝑮^{\prime}𝑷 _ {𝑹}Z + \omega^{\prime}\delta \sim \mathrm{N}(\omega^{\prime}\delta, \tau _ {R}^{2})$. Thus the limiting scaled Focus is $n\mathrm{F} _ {\mathrm{lim}} = (\omega^{\prime}\delta)^{2} - \tau _ {R}^{2}$, while $n(\widehat{\mu} - \widetilde{\mu})^{2}$ converges in distribution to a scaled noncentral $\chi _ {1}^{2}$ variable with expectation $(\omega^{\prime}\delta)^{2} + \tau _ {R}^{2}$, so $n\mathrm{FIC}$ is asymptotically unbiased (though non-consistent) for $n\mathrm{F} _ {\mathrm{lim}}$.

**Note.** The heuristic derivation precedes the concluding display, approximating $\mathop{\mathrm{mse}}\nolimits[\widehat{\mu}]$, $\mathop{\mathrm{mse}}\nolimits[\widetilde{\mu}]$, and $𝔼[(\widehat{\mu}-\widetilde{\mu})^2]$ to correct the plug-in squared-bias estimator $\widehat{B}$. Section 28.14 Focused Information Criterion. Source passage: Ch_28/Ch_28.md, lines 802-808; proof lines 768-800; manuscript p. 888-889.

**Note (references).** (1) Claeskens, Gerda and Nils Lid Hjort (2003): “The focused information criterion,” *Journal of the American Statistical Association*, 98, 900-945. · [DOI 10.1198/016214503000000819](https://doi.org/10.1198/016214503000000819)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch28/FocusedRisk.lean#L15-L81)
