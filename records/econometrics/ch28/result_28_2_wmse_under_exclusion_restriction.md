[Econometrics: records](../README.md) / [`ch28`](README.md)

### Result (28.2 WMSE under exclusion restriction)

**Depends on:** Definition (28.2 weighted mean-squared error), Exercise 28.1

**Regime.** Unbiased $K \times 1$ estimator $\widehat{\theta}$ with known covariance matrix $𝑽$, restricted zero estimator $\widetilde{\theta}=0$, and weight matrix $𝑾=𝑽^{-1}$.

**Delivers.** Exact WMSE identities $\mathop{\mathrm{wmse}}\nolimits[\widehat{\theta}]=K$ and $\mathop{\mathrm{wmse}}\nolimits[\widetilde{\theta}]=\theta'𝑽^{-1}\theta\stackrel{\text{def}}{=}\lambda$.

**Statement.**
For our two estimators we calculate that

$$
    \begin{aligned}
    & \text { wmse }[\widehat{\theta}]=K  \qquad (28.1)
    \end{aligned}
$$

$$
    \begin{aligned}
    & \text { wmse }[\widetilde{\theta}]=\theta^{\prime} 𝑽^{-1} \theta \stackrel{\text { def }}{=} \lambda . \qquad (28.2)
    \end{aligned}
$$

**Proof.** Not proved in source. The book says: "(See Exercise 28.1)"

**Note (addendum).** Mathematical completion (omitted proof of (28.1)–(28.2)): Assume $K \ge 1$, $𝔼\Vert\widehat{\theta}\Vert^{2} \lt \infty$, unbiasedness $𝔼[\widehat{\theta}] = \theta$, and symmetric positive definiteness $𝑽 = \mathop{\mathrm{var}}\nolimits[\widehat{\theta}] = 𝔼[(\widehat{\theta} - \theta)(\widehat{\theta} - \theta)^{\prime}] \gt 0$ so $𝑽^{-1}$ exists (`hansen_2022_probabilitystatistics :: Theorem 15.1`). Substituting $𝑾 = 𝑽^{-1}$ into `Definition (28.2 weighted mean-squared error)` yields $\mathop{\mathrm{wmse}}\nolimits[\widehat{\theta}] = \mathop{\mathrm{tr}}\nolimits(𝔼[(\widehat{\theta} - \theta)(\widehat{\theta} - \theta)^{\prime}]𝑽^{-1}) = \mathop{\mathrm{tr}}\nolimits(𝑽𝑽^{-1}) = \mathop{\mathrm{tr}}\nolimits(𝑰 _ {K}) = K$, proving (28.1). For the deterministic zero estimator $\widetilde{\theta} = 0$, $\widetilde{\theta} - \theta = -\theta$ is non-random, so $\mathop{\mathrm{wmse}}\nolimits[\widetilde{\theta}] = 𝔼[(-\theta)^{\prime}𝑽^{-1}(-\theta)] = \theta^{\prime}𝑽^{-1}\theta = \lambda \ge 0$, proving (28.2) (with $\lambda = 0 \iff \theta = 0$ because $𝑽^{-1} \gt 0$).

**Note.** The book defers the proof to Exercise 28.1, which is marked UNVERIFIED (an exercise posed without a solution). Section 28.2 Model Selection. Source passage: Ch_28/Ch_28.md, lines 33-45; manuscript p. 871.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch28/ShrinkageRisk.lean#L16-L32)
