[Econometrics: records](../README.md) / [`ch10`](README.md)

### Result (10.16 finite-sample percentile coverage)

**Depends on:** Definition (10.8 percentile interval), Result (10.8 transformation-respecting percentile interval)

**Regime.** Strictly increasing transformation with symmetric pivotal estimation error and matching bootstrap law.

**Delivers.** Exact percentile interval coverage.

**Statement.**
This calculation shows that under these assumptions the percentile interval has exact coverage $1-\alpha$. The nice thing about this argument is the introduction of the unknown transformation $\psi(u)$ for which the percentile interval automatically adapts. The unpleasant feature is the assumption of symmetry. Similar to the asymptotic argument the calculation strongly relies on the symmetry of the distribution $H(x)$. Without symmetry the coverage will be incorrect.

**Proof.**
Assume that there exists an unknown but strictly increasing transformation $\psi(\theta)$ such that $\psi(\widehat{\theta})- \psi(\theta)$ has a pivotal distribution $H(u)$ (does not vary with $\theta$ ) which is symmetric about zero. For example, if $\widehat{\theta} \sim \mathrm{N}\left(\theta, \sigma^{2}\right)$ we can set $\psi(\theta)=\theta / \sigma$. Alternatively, if $\widehat{\theta}=\exp (\widehat{\mu})$ and $\widehat{\mu} \sim \mathrm{N}\left(\mu, \sigma^{2}\right)$ then we can set $\psi(\theta)= \log (\theta) / \sigma$.

To assess the coverage of the percentile interval, observe that since the distribution $H$ is pivotal the bootstrap distribution $\psi\left(\widehat{\theta}^{\ast}\right)-\psi(\widehat{\theta})$ also has distribution $H(u)$. Let $\bar{q} _ {\alpha}$ be the $\alpha^{th}$ quantile of the distribution $H$. Since $q _ {\alpha}^{\ast}$ is the $\alpha^{th}$ quantile of the distribution of $\widehat{\theta}^{\ast}$ and $\psi\left(\widehat{\theta}^{\ast}\right)-\psi(\widehat{\theta})$ is a monotonic transformation of $\widehat{\theta}^{\ast}$, by the quantile equivariance property we deduce that $\bar{q} _ {\alpha}+\psi(\widehat{\theta})=\psi\left(q _ {\alpha}^{\ast}\right)$. The percentile interval has coverage

$$
    \begin{aligned}
    ℙ\left[\theta \in C^{\mathrm{pc}}\right] & =ℙ\left[q _ {\alpha / 2}^{\ast} \leq \theta \leq q _ {1-\alpha / 2}^{\ast}\right] \cr
    & =ℙ\left[\psi\left(q _ {\alpha / 2}^{\ast}\right) \leq \psi(\theta) \leq \psi\left(q _ {1-\alpha / 2}^{\ast}\right)\right] \cr
    & =ℙ\left[\psi(\widehat{\theta})-\psi\left(q _ {\alpha / 2}^{\ast}\right) \geq \psi(\widehat{\theta})-\psi(\theta) \geq \psi(\widehat{\theta})-\psi\left(q _ {1-\alpha / 2}^{\ast}\right)\right] \cr
    & =ℙ\left[-\bar{q} _ {\alpha / 2} \geq \psi(\widehat{\theta})-\psi(\theta) \geq-\bar{q} _ {1-\alpha / 2}\right] \cr
    & =H\left(-\bar{q} _ {\alpha / 2}\right)-H\left(-\bar{q} _ {1-\alpha / 2}\right) \cr
    & =H\left(\bar{q} _ {1-\alpha / 2}\right)-H\left(\bar{q} _ {\alpha / 2}\right) \cr
    & =1-\alpha .
    \end{aligned}
$$

The second equality applies the monotonic transformation $\psi(u)$ to all elements. The fourth uses the relationship $\bar{q} _ {\alpha}+\psi(\widehat{\theta})=\psi\left(q _ {\alpha}^{\ast}\right)$. The fifth uses the defintion of $H$. The sixth uses the symmetry property of $H$, and the final is by the definition of $\bar{q} _ {\alpha}$ as the $\alpha^{th}$ quantile of $H$.

**Note (addendum).** Mathematical completion (valid proof of `Result (10.16 finite-sample percentile coverage)`): For Lean 4 formalization, note that the exact finite-sample transfer step $\text{"}\psi(\widehat{\theta}) - \psi(\theta) \sim \xi _ n$ independent of $\theta \implies \psi(\widehat{\theta}^\ast) - \psi(\widehat{\theta}) \mid 𝒳 _ n \sim \xi _ n$" holds **literally at finite $n$** under a **parametric bootstrap** $Y _ 1^\ast, \dots, Y _ n^\ast \stackrel{\mathrm{i.i.d.}}{\sim} F _ {\widehat{\theta}}$ in a parametric model $\lbrace F _ \theta : \theta \in \Theta\rbrace$ (Efron (1982, Section 10.5)), where conditional on $\widehat{\theta} = \vartheta \in \Theta$ the bootstrap draw is an exact sample from $F _ \vartheta$ so $ℒ^\ast(\psi(\widehat{\theta}^\ast) - \psi(\widehat{\theta}) \mid \widehat{\theta} = \vartheta) = ℒ _ \vartheta(\psi(\widehat{\theta}) - \psi(\vartheta)) = \xi _ n$ (assuming $\psi : \Theta \to ℝ$ is a strictly increasing homeomorphism onto $ℝ$ and $\xi _ n$ is continuous and symmetric around ${0}$ with strictly increasing quantiles at $\alpha/2, 1 - \alpha/2$, and $B = \infty$); under the **nonparametric bootstrap** $Y _ i^\ast \stackrel{\mathrm{i.i.d.}}{\sim} F _ n$, the conditional distribution of $\psi(\widehat{\theta}^\ast)$ is discrete with at most $n^n$ atoms so exact equality with a continuous law $\xi _ n$ cannot hold at finite $n$, and the argument instead proves asymptotic validity (and invariance of coverage error across monotone transformations $\psi$) as $n \to \infty$.

**Note.** The argument is in the running text on working-copy lines 810–826. Section 10.16 Consistency of the Percentile Interval. Source passage: Ch_10/Ch_10.md, lines 828-828; proof lines 810-826; manuscript p. 279.

**Note (references).** (1) Efron, Bradley (1982): *The Jackknife, the Bootstrap, and Other Resampling Plans*, Society for Industrial and Applied Mathematics. · [DOI 10.1137/1.9781611970319](https://doi.org/10.1137/1.9781611970319)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/CoverageAndRefinements.lean#L253-L302). Also: [`result_10_16_finite_sample_percentile_coverage_reparam`](../../../lean/Hansen_METRICS/Ch10/CoverageAndRefinements.lean#L304-L333)
