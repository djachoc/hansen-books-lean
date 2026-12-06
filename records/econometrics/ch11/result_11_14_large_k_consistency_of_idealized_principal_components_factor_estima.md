[Econometrics: records](../README.md) / [`ch11`](README.md)

### Result (11.14 large-k consistency of idealized principal components factor estimator)

**Depends on:** Theorem 11.9, Assumption 11.1

**Regime.** Approximate factor model X_i = Lambda F_i + u_i under population normalization Lambda' Lambda = D, E[u_i] = 0, var[u_i] = Psi, ignoring loading estimation error, as k -> infty; inherited: Assumption 11.1.

**Delivers.** Unbiasedness, variance formula D^{-1} Lambda' Psi Lambda D^{-1}, variance bound B / lambda_min(Lambda' Lambda) -> 0, and consistency F_hat_i ->\_p F_i as k -> infty.

**Statement.**
This shows that $\widehat{F} _ {i}$ is an unbiased estimator for $F _ {i}$ and has variance $\mathop{\mathrm{var}}\nolimits\left[\widehat{F} _ {i}\right]=𝑫^{-1} \Lambda^{\prime} \Psi \Lambda 𝑫^{-1}$. Under Assumption 11.1, $\left\Vert\mathop{\mathrm{var}}\nolimits\left[\widehat{F} _ {i}\right]\right\Vert \leq B / \lambda _ {\text {min }}\left(\Lambda^{\prime} \Lambda\right) \rightarrow 0$. Thus $\widehat{F} _ {i}$ is consistent for $F _ {i}$ as $k \rightarrow \infty$.

**Proof.**
Now consider the estimated factors

$$
    \widehat{F} _ {i}=𝑫^{-1 / 2} 𝑯^{\prime} X _ {i}=𝑫^{-1} \Lambda^{\prime} X _ {i}
$$

where for simplicity we ignore estimation error. Since $X _ {i}=\Lambda F _ {i}+u _ {i}$ and $\Lambda^{\prime} \Lambda=𝑫$ we can write this as

$$
    \widehat{F} _ {i}=F _ {i}+𝑫^{-1} \Lambda^{\prime} u _ {i} .
$$

**Note (addendum).** Mathematical completion (clarification of idealized $(𝑯, 𝑫)$ and complete spectral-norm / Chebyshev proof): In the idealized display $\widehat{F} _ {i} = 𝑫^{-1/2}𝑯^{\prime}X _ {i} = 𝑫^{-1}\Lambda^{\prime}X _ {i}$ under $\Lambda^{\prime}\Lambda = 𝑫$, $(𝑯, 𝑫)$ denotes the loading polar/singular factorization $\Lambda = 𝑯𝑫^{1/2}$ ($𝑯^{\prime}𝑯 = 𝑰 _ {r}$, $𝑫 = \Lambda^{\prime}\Lambda \gt 0$ diagonal for all $k$ large enough that $\lambda _ {\min}(\Lambda^{\prime}\Lambda) \gt 0$ by `Assumption 11.1` condition 2; note that the true leading eigenvectors $𝑯 _ {\Sigma}$ of $\Sigma = \Lambda\Lambda^{\prime} + \Psi$ satisfy $\Vert 𝑯 _ {\Sigma}𝑯 _ {\Sigma}^{\prime} - 𝑯𝑯^{\prime}\Vert \le 2B/\lambda _ {\min}(\Lambda^{\prime}\Lambda) \to 0$ by Davis–Kahan perturbation). Conditioning on $F _ {i}$ with $𝔼[u _ {i} \mid F _ {i}] = 0$ and $\mathop{\mathrm{var}}\nolimits[u _ {i} \mid F _ {i}] = \Psi$ (or treating $F _ {i}$ as fixed parameters with $𝔼[u _ {i}] = 0$ and $\mathop{\mathrm{var}}\nolimits[u _ {i}] = \Psi$), $\widehat{F} _ {i} - F _ {i} = 𝑫^{-1}\Lambda^{\prime}u _ {i}$ has mean ${0}$ and covariance $\mathop{\mathrm{var}}\nolimits[\widehat{F} _ {i} \mid F _ {i}] = 𝑫^{-1}\Lambda^{\prime}\Psi\Lambda 𝑫^{-1}$. For every unit vector $c \in ℝ^{r}$ ($\Vert c\Vert = 1$), setting $w := \Lambda 𝑫^{-1}c \in ℝ^{k}$ and applying `Result (A.15 quadratic form and trace extrema)` together with `Assumption 11.1` condition 1 gives $c^{\prime}(𝑫^{-1}\Lambda^{\prime}\Psi\Lambda 𝑫^{-1})c = w^{\prime}\Psi w \le \lambda _ {\max}(\Psi)\Vert w\Vert^{2} \le B(c^{\prime}𝑫^{-1}\Lambda^{\prime}\Lambda 𝑫^{-1}c) = B(c^{\prime}𝑫^{-1}c) \le B\lambda _ {\max}(𝑫^{-1}) = B/\lambda _ {\min}(𝑫) = B/\lambda _ {\min}(\Lambda^{\prime}\Lambda) \to 0$ as $k \to \infty$. Since $r$ is fixed, $𝔼[\Vert\widehat{F} _ {i} - F _ {i}\Vert^{2} \mid F _ {i}] = \mathop{\mathrm{tr}}\nolimits(\mathop{\mathrm{var}}\nolimits[\widehat{F} _ {i} \mid F _ {i}]) \le r\Vert\mathop{\mathrm{var}}\nolimits[\widehat{F} _ {i} \mid F _ {i}]\Vert \le rB/\lambda _ {\min}(\Lambda^{\prime}\Lambda) \to 0$, so Markov's inequality (`Result (Markov's Inequality (standard form) B.36)`) yields $ℙ(\Vert\widehat{F} _ {i} - F _ {i}\Vert \gt \varepsilon) \le \varepsilon^{-2}rB/\lambda _ {\min}(\Lambda^{\prime}\Lambda) \to 0$ for all ${\varepsilon \gt 0}$ (for the feasible PCA estimator when $(n, k) \to \infty$ jointly under strong factors, Bai (2003, Theorem 1) proves $\widetilde{F} _ {i} - 𝑯 _ {n,k}^{\prime}F _ {i} = O _ {p}(k^{-1/2} + n^{-1}){}$).

**Note.** Section 11.14 substitutes X_i = Lambda F_i + u_i and Lambda' Lambda = D into the population-analog principal-components factor formula immediately before bounding var[F_hat_i] under Assumption 11.1. As noted immediately afterward, Bai (2003) extends consistency to the feasible principal-components estimator when n, k -> infty jointly. Section 11.14 Approximate Factor Models. Source passage: Ch_11/Ch_11.md, lines 1011-1011; proof lines 999-1009; manuscript p. 326-327.

**Note (references).** (1) Bai, Jushan (2003): “Inferential theory for factor models of large dimensions,” *Econometrica*, 71,135-172. · [DOI 10.1111/1468-0262.00392](https://doi.org/10.1111/1468-0262.00392)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch11/RRRPrincipalComponentsAndWishart.lean#L3720-L3908). Also: [`result_11_14_large_k_consistency_idealized_condVar`](../../../lean/Hansen_METRICS/Ch11/RRRPrincipalComponentsAndWishart.lean#L3910-L3969)
