[Econometrics: records](../README.md) / [`ch28`](README.md)

### Theorem 28.11

**Depends on:** Definition (28.2 weighted mean-squared error), Result (28.19 bias variance and WMSE of linear shrinkage estimator), Exercise 28.6

**Regime.** Estimator $\widehat{\theta}\sim(\theta,𝑽)$ with fixed-weight linear shrinkage estimator $\widetilde{\theta}=(1-w)\widehat{\theta}$ and $𝑾=𝑽^{-1}$.

**Delivers.** Range $0\lt w\lt2K/(K+\lambda)$ of WMSE dominance over $\widehat{\theta}$, oracle optimal weight $w _ 0=K/(K+\lambda)$, and minimized oracle WMSE $K\lambda/(K+\lambda)$.

**Statement.**
**Theorem 28.11** If $\widehat{\theta} \sim(\theta, 𝑽)$ and $\widetilde{\theta}=(1-w) \widehat{\theta}$ then

1. wmse $[\widetilde{\theta}]\lt\mathop{\mathrm{wmse}}\nolimits[\widehat{\theta}]$ if $0\lt w\lt2 K /(K+\lambda)$.
2. wmse $[\widetilde{\theta}]$ is minimized by the shrinkage weight $w _ {0}=K /(K+\lambda)$.
3. The minimized WMSE is wmse $[\widetilde{\theta}]=K \lambda /(K+\lambda)$.

**Referenced equations:**

$$
    \begin{aligned}
    & \text { wmse }[\widetilde{\theta}]=\theta^{\prime} 𝑽^{-1} \theta \stackrel{\text { def }}{=} \lambda . \qquad (28.2)
    \end{aligned}
$$

$$
    \mathop{\mathrm{wmse}}\nolimits[\widetilde{\theta}]=K(1-w)^{2}+w^{2} \lambda \qquad (28.23)
$$

**Proof.** Not proved in source. The book says: "For the proof see Exercise 28.6."

**Note (addendum).** Mathematical completion (omitted proof of parts 1–3): Assume $K \ge 1$, $𝔼\Vert\widehat{\theta}\Vert^{2} \lt \infty$, $𝔼[\widehat{\theta}] = \theta$, and $𝑽 \gt 0$, so $\lambda = \theta^{\prime}𝑽^{-1}\theta \ge 0$ and $K + \lambda \ge K \ge 1 \gt 0$ (`hansen_2022_probabilitystatistics :: Theorem 15.2`). Combining `Result (28.2 WMSE under exclusion restriction)` ($\mathop{\mathrm{wmse}}\nolimits[\widehat{\theta}] = K$) with (28.23) ($\mathop{\mathrm{wmse}}\nolimits[\widetilde{\theta}] = K(1 - w)^{2} + w^{2}\lambda$): (1) over $w \in ℝ$, $\mathop{\mathrm{wmse}}\nolimits[\widetilde{\theta}] - \mathop{\mathrm{wmse}}\nolimits[\widehat{\theta}] = (K + \lambda)w^{2} - 2Kw = w((K + \lambda)w - 2K) \lt 0$ if and only if $0 \lt w \lt 2K/(K + \lambda)$ (note that when $0 \le \lambda \lt K$, $2K/(K + \lambda) \gt 1$, so within $w \in [0, 1]$ strict improvement holds on $(0, 1]$); (2) completing the square gives $\mathop{\mathrm{wmse}}\nolimits[\widetilde{\theta}] = (K + \lambda)(w - w _ {0})^{2} + \frac{K\lambda}{K + \lambda}$ where $w _ {0} = \frac{K}{K + \lambda} \in (0, 1]$, which is the unique global minimizer on $ℝ$ and on $[0, 1]$ because $K + \lambda \gt 0$; and (3) substituting $w = w _ {0}$ yields $\mathop{\mathrm{wmse}}\nolimits[\widetilde{\theta}] = \frac{K\lambda}{K + \lambda}$.

**Note.** The book defers the proof to Exercise 28.6, which is marked UNVERIFIED (an exercise posed without a solution). Result (28.19 bias variance and WMSE of linear shrinkage estimator) also rests on Exercise 28.6, which is UNVERIFIED. Section 28.19 Shrinkage Methods. Source passage: Ch_28/Ch_28.md, lines 980-984; manuscript p. 896.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch28/ShrinkageRisk.lean#L118-L142). Also: [`theorem_28_11_iff_unique`](../../../lean/Hansen_METRICS/Ch28/ShrinkageRisk.lean#L88-L116), [`theorem_28_11`](../../../lean/Hansen_METRICS/Ch28/ShrinkageRisk.lean#L59-L86)
