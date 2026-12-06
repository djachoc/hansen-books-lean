[Econometrics: records](../README.md) / [`ch08`](README.md)

### Theorem 8.3

**Depends on:** Definition (8.2 constrained least squares), Definition (8.1 linear constraints), Exercise 8.8

**Regime.** Linear regression with conditional mean-zero errors, constant conditional second moment and the correct linear restriction (8.1).

**Delivers.** Conditional covariance matrix of CLS under homoskedasticity.

**Statement.**
**Theorem 8.3** In the homoskedastic linear regression model (8.14)-(8.15) with $𝔼\left[e^{2} \mid X\right]=\sigma^{2}$, under (8.1),

$$
    \begin{aligned}
    𝑽 _ {\widetilde{\beta}}^{0} & =\mathop{\mathrm{var}}\nolimits\left[\widetilde{\beta} _ {\mathrm{cls}} \mid 𝑿\right] \cr
    & =\left(\left(𝑿^{\prime} 𝑿\right)^{-1}-\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑹\left(𝑹^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑹\right)^{-1} 𝑹^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1}\right) \sigma^{2} .
    \end{aligned}
$$

**Referenced equations:**

$$
    \begin{aligned}
    Y & =X^{\prime} \beta+e  \qquad (8.14)
    \end{aligned}
$$

$$
    \begin{aligned}
    𝔼[e \mid X] & =0 . \qquad (8.15)
    \end{aligned}
$$

$$
    𝑹^{\prime} \beta=𝒄 \qquad (8.1)
$$

**Proof.** Not proved in source. The book says: "For a proof see Exercise 8.8."

**Note (addendum).** Mathematical completion (omitted proof of `Theorem 8.3`): Assume $n \ge k \ge 1$, $ℙ(\mathop{\mathrm{rank}}\nolimits(𝑿) = k) = 1$, $\mathop{\mathrm{rank}}\nolimits(𝑹) = q \le k$, $𝑹^{\prime}\beta = 𝒄$, strict exogeneity $𝔼[𝒆 \mid 𝑿] = 0$ a.s., and spherical conditional error covariance $\mathop{\mathrm{var}}\nolimits[𝒆 \mid 𝑿] = 𝔼[𝒆𝒆^{\prime} \mid 𝑿] = \sigma^{2}𝑰 _ {n}$ with $\sigma^{2} \in [0, \infty)$ (which follows from $𝔼[e _ {i} \mid X _ {i}] = 0$ and $𝔼[e _ {i}^{2} \mid X _ {i}] = \sigma^{2}$ under cross-observation independence `Assumption 4.1`; without conditional uncorrelation $𝔼[e _ {i}e _ {\ell} \mid 𝑿] = 0$ for $i \ne \ell$, constant marginal conditional variance alone does not yield $\sigma^{2}𝑰 _ {n}$). *Proof*: Set $𝑳 := ((𝑿^{\prime}𝑿)^{-1} - 𝑨)𝑿^{\prime}$, where $𝑨 = (𝑿^{\prime}𝑿)^{-1}𝑹[𝑹^{\prime}(𝑿^{\prime}𝑿)^{-1}𝑹]^{-1}𝑹^{\prime}(𝑿^{\prime}𝑿)^{-1}$. By `Theorem 8.2` and part 2 of `Theorem 8.1`, $\widetilde{\beta} _ {\mathrm{cls}} - 𝔼[\widetilde{\beta} _ {\mathrm{cls}} \mid 𝑿] = \widetilde{\beta} _ {\mathrm{cls}} - \beta = 𝑳𝒆$. For any conditional covariance $\mathop{\mathrm{var}}\nolimits[𝒆 \mid 𝑿] = 𝑫$, $\mathop{\mathrm{var}}\nolimits[\widetilde{\beta} _ {\mathrm{cls}} \mid 𝑿] = 𝑳𝑫𝑳^{\prime}$. Under $𝑫 = \sigma^{2}𝑰 _ {n}$, expanding $𝑳𝑳^{\prime} = ((𝑿^{\prime}𝑿)^{-1} - 𝑨)(𝑿^{\prime}𝑿)((𝑿^{\prime}𝑿)^{-1} - 𝑨)$ and using $𝑨(𝑿^{\prime}𝑿)𝑨 = 𝑨$ gives $((𝑿^{\prime}𝑿)^{-1} - 𝑨) - 𝑨 + 𝑨 = (𝑿^{\prime}𝑿)^{-1} - 𝑨$, proving $𝑽 _ {\widetilde{\beta}}^{0} = ((𝑿^{\prime}𝑿)^{-1} - 𝑨)\sigma^{2}$. Note that $𝑽 _ {\widetilde{\beta}}^{0} \ge 0$ has rank $k - q$ (for $\sigma^{2} \gt 0$) with null space $\mathop{\mathrm{col}}\nolimits(𝑹)$, and parameterizing $B = \lbrace\beta _ {0} + 𝑹 _ {\perp}\theta\rbrace$ in `Theorem 4.4` shows $\widetilde{\beta} _ {\mathrm{cls}}$ attains the minimum conditional covariance matrix among all unbiased estimators of $\beta \in B$.

**Note.** The book defers the proof to Exercise 8.8, which is marked UNVERIFIED (an exercise posed without a solution). Section 8.4 Finite Sample Properties. Source passage: Ch_08/Ch_08.md, lines 220-227; manuscript p. 200.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch08/FiniteSampleCLSAndMD.lean#L940-L963). Also: [`theorem_8_3_posSemidef`](../../../lean/Hansen_METRICS/Ch08/FiniteSampleCLSAndMD.lean#L965-L1021), [`theorem_8_3_mulVec_eq_zero_iff`](../../../lean/Hansen_METRICS/Ch08/FiniteSampleCLSAndMD.lean#L1023-L1058)
