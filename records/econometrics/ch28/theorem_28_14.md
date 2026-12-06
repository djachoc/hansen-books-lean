[Econometrics: records](../README.md) / [`ch28`](README.md)

### Theorem 28.14

**Depends on:** Definition (28.2 weighted mean-squared error), Definition (28.23 restricted James-Stein shrinkage estimator), Theorem 28.12

**Regime.** Exact finite-sample normal estimator $\widehat{\theta}\sim\mathrm{N}(\theta,𝑽)$ shrunk towards $q\gt2$ linear restrictions $𝑹'\theta=𝒓$ with $𝑾=𝑽^{-1}$; inherited: Theorem 28.12.

**Delivers.** Uniform WMSE dominance of the restricted positive-part James-Stein estimator when the number of restrictions satisfies $q\gt2$.

**Statement.**
**Theorem 28.14** Under the assumptions of Theorem 28.12, if $q\gt2$ then

$$
    \text { wmse }\left[\widetilde{\theta}^{+}\right]\lt\text {wmse }[\widetilde{\theta}] .
$$

**Proof.** Not proved in source.

**Note (printed slip).** The display prints $\mathop{\mathrm{wmse}}\nolimits[\widetilde{\theta}^+]\lt\mathop{\mathrm{wmse}}\nolimits[\widetilde{\theta}]$, although $\widetilde{\theta}$ is not defined in Section 28.23; the accompanying discussion in Section 28.23 interprets the theorem as dominance over the original unrestricted estimator $\widehat{\theta}$ (read $\mathop{\mathrm{wmse}}\nolimits[\widetilde{\theta}^+]\lt\mathop{\mathrm{wmse}}\nolimits[\widehat{\theta}]$, or note that Exercise 28.8 uses $\widetilde{\theta}$ for the unadjusted restricted Stein estimator, which also satisfies $\mathop{\mathrm{wmse}}\nolimits[\widetilde{\theta}^+]\lt\mathop{\mathrm{wmse}}\nolimits[\widetilde{\theta}]\lt\mathop{\mathrm{wmse}}\nolimits[\widehat{\theta}]$).

**Note (addendum).** Mathematical completion (omitted proof via orthogonal subspace decomposition): Assume $\widehat{\theta} \sim \mathrm{N}(\theta, 𝑽)$ with $𝑽 \gt 0$, $𝑹 \in ℝ^{K \times q}$ with $\mathop{\mathrm{rank}}\nolimits(𝑹) = q$ and $2 \lt q \le K$, $𝒓 \in ℝ^{q}$, and $𝑾 = 𝑽^{-1}$, and let $\widetilde{\theta} := \widehat{\theta} - \frac{q - 2}{(\widehat{\theta} - \widehat{\theta} _ {𝑹})^{\prime}𝑽^{-1}(\widehat{\theta} - \widehat{\theta} _ {𝑹})}(\widehat{\theta} - \widehat{\theta} _ {𝑹})$ denote the unadjusted restricted Stein-Rule estimator (clarifying the printed slip noted above; Judge and Bock (1978, Chapter 10)). Set $Z := 𝑽^{-1/2}\widehat{\theta} \sim \mathrm{N}(\mu, 𝑰 _ {K})$ ($\mu = 𝑽^{-1/2}\theta$), $\boldsymbol{\Pi} := 𝑽^{1/2}𝑹(𝑹^{\prime}𝑽𝑹)^{-1}𝑹^{\prime}𝑽^{1/2}$ (symmetric idempotent orthogonal projection of rank $\mathop{\mathrm{tr}}\nolimits(\boldsymbol{\Pi}) = q$), and $z _ {0} := 𝑽^{1/2}𝑹(𝑹^{\prime}𝑽𝑹)^{-1}𝒓 \in \mathop{\mathrm{col}}\nolimits(\boldsymbol{\Pi})$. Choose an orthogonal matrix $𝑯 = [𝑯 _ {1}, 𝑯 _ {2}] \in ℝ^{K \times K}$ ($𝑯^{\prime}𝑯 = 𝑰 _ {K}$) with $𝑯 _ {1} \in ℝ^{K \times q}$ spanning $\mathop{\mathrm{col}}\nolimits(\boldsymbol{\Pi})$ ($\boldsymbol{\Pi} = 𝑯 _ {1}𝑯 _ {1}^{\prime}$, $𝑰 _ {K} - \boldsymbol{\Pi} = 𝑯 _ {2}𝑯 _ {2}^{\prime}$). Then $U _ {1} := 𝑯 _ {1}^{\prime}(Z - z _ {0}) \sim \mathrm{N}(\nu _ {1}, 𝑰 _ {q})$ ($\nu _ {1} = 𝑯 _ {1}^{\prime}(\mu - z _ {0})$, $\Vert\nu _ {1}\Vert^{2} = (𝑹^{\prime}\theta - 𝒓)^{\prime}(𝑹^{\prime}𝑽𝑹)^{-1}(𝑹^{\prime}\theta - 𝒓) =: \lambda _ {𝑹}$) and $U _ {2} := 𝑯 _ {2}^{\prime}(Z - \mu) \sim \mathrm{N}(0, 𝑰 _ {K-q})$, with $𝑽^{-1/2}(\widehat{\theta} - \widehat{\theta} _ {𝑹}) = \boldsymbol{\Pi}Z - z _ {0} = 𝑯 _ {1}U _ {1}$ and $Q _ {q} := (\widehat{\theta} - \widehat{\theta} _ {𝑹})^{\prime}𝑽^{-1}(\widehat{\theta} - \widehat{\theta} _ {𝑹}) = \Vert U _ {1}\Vert^{2} \sim \chi _ {q}^{2}(\lambda _ {𝑹})$. By $𝑯 _ {1}^{\prime}𝑯 _ {2} = 0$, $𝑽^{-1/2}(\widetilde{\theta} - \theta) = 𝑯 _ {1}[(1 - \frac{q - 2}{\Vert U _ {1}\Vert^{2}})U _ {1} - \nu _ {1}] + 𝑯 _ {2}U _ {2}$ and $𝑽^{-1/2}(\widetilde{\theta}^{+} - \theta) = 𝑯 _ {1}[(1 - \frac{q - 2}{\Vert U _ {1}\Vert^{2}}) _ {+}U _ {1} - \nu _ {1}] + 𝑯 _ {2}U _ {2}$, so Pythagorean orthogonality splits the risks additively: $\mathop{\mathrm{wmse}}\nolimits[\widetilde{\theta}] = 𝔼\Vert(1 - \frac{q - 2}{\Vert U _ {1}\Vert^{2}})U _ {1} - \nu _ {1}\Vert^{2} + (K - q) = K - (q - 2)^{2}𝔼[Q _ {q}^{-1}] \lt K = \mathop{\mathrm{wmse}}\nolimits[\widehat{\theta}]$ by `Theorem 28.12` on $ℝ^{q}$ ($q \gt 2$), and $\mathop{\mathrm{wmse}}\nolimits[\widetilde{\theta}^{+}] = 𝔼\Vert(1 - \frac{q - 2}{\Vert U _ {1}\Vert^{2}}) _ {+}U _ {1} - \nu _ {1}\Vert^{2} + (K - q) \lt \mathop{\mathrm{wmse}}\nolimits[\widetilde{\theta}] \lt \mathop{\mathrm{wmse}}\nolimits[\widehat{\theta}]$ by `Theorem 28.13` on $ℝ^{q}$. For the feasible estimator (28.27) under Pitman local misspecification $𝑹^{\prime}\theta _ {n} - 𝒓 = n^{-1/2}\delta$ and general quadratic loss weight $𝑾 \ge 0$, Hansen (2016, Theorem 1) and Hansen (2016, Theorem 2) establish uniform asymptotic risk dominance over $\widehat{\theta}$ whenever $\mathop{\mathrm{tr}}\nolimits(𝑽^{\ast}𝑾) \gt 2\lambda _ {\max}(𝑽^{\ast}𝑾)$ where $𝑽^{\ast} = 𝑽𝑹(𝑹^{\prime}𝑽𝑹)^{-1}𝑹^{\prime}𝑽$.

**Note.** Section 28.23 Shrinkage Towards Restrictions. Source passage: Ch_28/Ch_28.md, lines 1116-1120; manuscript p. 900.

**Note (references).** (1) Hansen, Bruce E. (2016): “Efficient shrinkage in parametric models,” *Journal of Econometrics*, 190, 115-132. · [DOI 10.1016/j.jeconom.2015.09.003](https://doi.org/10.1016/j.jeconom.2015.09.003) (2) Judge, George G. and M. E. Bock (1978): *The Statistical Implications of Pre-Test and Stein-Rule Estimators in Econometrics*, North-Holland. · [ISBN 0-7204-0729-X](https://openlibrary.org/isbn/072040729X)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch28/RestrictedShrinkage.lean#L172-L344). Also: [`theorem_28_14`](../../../lean/Hansen_METRICS/Ch28/RestrictedShrinkage.lean#L28-L170)
