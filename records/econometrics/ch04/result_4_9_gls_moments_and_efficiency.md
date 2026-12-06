[Econometrics: records](../README.md) / [`ch04`](README.md)

### Result (4.9 GLS moments and efficiency)

**Depends on:** Definition (4.9 generalized least squares estimator), Theorem 4.5

**Regime.** Linear regression with full column rank and a known positive definite covariance factor; inherited: the model (4.17)–(4.19).

**Delivers.** Conditional unbiasedness of GLS and attainment of the covariance lower bound.

**Statement.**
This shows that the GLS estimator is unbiased and has a covariance matrix which equals the lower bound from Theorem 4.5. This shows that the lower bound is sharp. GLS is thus efficient in the class of unbiased estimators.

**Proof.**
You can calculate that

$$
    \begin{gathered}
    𝔼\left[\widetilde{\beta} _ {\text {gls }} \mid 𝑿\right]=\beta  \qquad (4.23)
    \end{gathered}
$$

$$
    \begin{gathered}
    \mathop{\mathrm{var}}\nolimits\left[\widetilde{\beta} _ {\text {gls }} \mid 𝑿\right]=\sigma^{2}\left(𝑿^{\prime} \Sigma^{-1} 𝑿\right)^{-1} . \qquad (4.24)
    \end{gathered}
$$

**Note (addendum).** Mathematical completion (omitted proof of (4.23)–(4.24) and classical Aitken BLUE proof): Assume (4.17)–(4.19) with $n \ge k \ge 1$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, $0 \le \sigma^{2} \lt \infty$, and $\sigma(𝑿)$-measurable symmetric $\Sigma \gt 𝟎$ on the conditioning event. Substituting $𝒀 = 𝑿\beta + 𝒆$ into (4.22) gives $\widetilde{\beta} _ {\mathrm{gls}} - \beta = (𝑿'\Sigma^{-1}𝑿)^{-1}𝑿'\Sigma^{-1}𝒆$. Pulling out the $\sigma(𝑿)$-measurable matrix $(𝑿'\Sigma^{-1}𝑿)^{-1}𝑿'\Sigma^{-1}$ via `Theorem 2.3` yields $𝔼[\widetilde{\beta} _ {\mathrm{gls}} - \beta \mid 𝑿] = (𝑿'\Sigma^{-1}𝑿)^{-1}𝑿'\Sigma^{-1}𝔼[𝒆 \mid 𝑿] = 𝟎$ a.s., proving (4.23), and $\mathop{\mathrm{var}}\nolimits[\widetilde{\beta} _ {\mathrm{gls}} \mid 𝑿] = (𝑿'\Sigma^{-1}𝑿)^{-1}𝑿'\Sigma^{-1}(\sigma^{2}\Sigma)\Sigma^{-1}𝑿(𝑿'\Sigma^{-1}𝑿)^{-1} = \sigma^{2}(𝑿'\Sigma^{-1}𝑿)^{-1}$, proving (4.24). Directly within the linear unbiased class $\widetilde{\beta} = 𝑨(𝑿)'𝒀$ ($𝑨'𝑿 = 𝑰 _ {k}$, cf. `Exercise 4.6`), setting $𝑪 := 𝑨 - \Sigma^{-1}𝑿(𝑿'\Sigma^{-1}𝑿)^{-1}$ gives $𝑿'𝑪 = 𝑰 _ {k} - 𝑰 _ {k} = 𝟎$, so $\mathop{\mathrm{var}}\nolimits[\widetilde{\beta} \mid 𝑿] - \mathop{\mathrm{var}}\nolimits[\widetilde{\beta} _ {\mathrm{gls}} \mid 𝑿] = \sigma^{2}\bigl(𝑨'\Sigma 𝑨 - (𝑿'\Sigma^{-1}𝑿)^{-1}\bigr) = \sigma^{2}𝑪'\Sigma 𝑪 \ge 𝟎$ by `Theorem A.4` item 1 (Horn and Johnson (2012, Observation 7.1.8); Aitken (1935)), with equality when $\sigma^{2} \gt 0$ iff $𝑪 = 𝟎$ ($\widetilde{\beta} = \widetilde{\beta} _ {\mathrm{gls}}$). Note that if $\Sigma$ is misspecified or replaced by a data-dependent $\widehat{\Sigma}(𝒀, 𝑿)$ (FGLS), exact finite-sample unbiasedness and (4.24) no longer hold without additional symmetry conditions.

**Note.** The two displays immediately before the conclusion state the conditional moments. Comparing the second display with Theorem 4.5 gives efficiency. The moment calculations themselves are left to the reader. Section 4.9 Generalized Least Squares. Source passage: Ch_04/Ch_04.md, lines 549-549; proof lines 535-547; manuscript p. 108.

**Note (references).** (1) Aitken, Alexander C. (1935): “On least squares and linear combination of observations,” *Proceedings of the Royal Society of Edinburgh*, 55, 42-48. · [DOI 10.1017/s0370164600014346](https://doi.org/10.1017/s0370164600014346) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch04/FiniteSampleAndGaussMarkov.lean#L5284-L5350). Also: [`result_4_9_gls_moments_efficiency_unbiased`](../../../lean/Hansen_METRICS/Ch04/FiniteSampleAndGaussMarkov.lean#L5352-L5381)
