[Econometrics: records](../README.md) / [`ch28`](README.md)

### Result (28.19 bias variance and WMSE of linear shrinkage estimator)

**Depends on:** Definition (28.2 weighted mean-squared error), Exercise 28.6

**Regime.** Estimator $\widehat{\theta}$ with mean $\theta$ and covariance matrix $𝑽$, linear shrinkage estimator $\widetilde{\theta}=(1-w)\widehat{\theta}$ with fixed scalar weight $w\in[0,1]$, and WMSE weight matrix $𝑾=𝑽^{-1}$.

**Delivers.** Exact bias $-w\theta$, covariance $(1-w)^2𝑽$, and weighted MSE $\mathop{\mathrm{wmse}}\nolimits[\widetilde{\theta}]=K(1-w)^2+w^2\lambda$.

**Statement.**
The simplest shrinkage estimator takes the form $\widetilde{\theta}=(1-w) \widehat{\theta}$ for some shrinkage weight $w \in[0,1]$. Setting $w=0$ we obtain $\widetilde{\theta}=\widehat{\theta}$ (no shrinkage) and setting $w=1$ we obtain $\widetilde{\theta}=0$ (full shrinkage). It is straightforward to calculate the MSE of this estimator. Assume $\widehat{\theta} \sim(\theta, 𝑽)$. Then $\widetilde{\theta}$ has bias

$$
    \mathop{\mathrm{bias}}\nolimits[\widetilde{\theta}]=𝔼[\widetilde{\theta}]-\theta=-w \theta, \qquad (28.21)
$$

variance

$$
    \mathop{\mathrm{var}}\nolimits[\tilde{\theta}]=(1-w)^{2} 𝑽, \qquad (28.22)
$$

and weighted mean squared error (using the weight matrix $𝑾=𝑽^{-1}$ )

$$
    \mathop{\mathrm{wmse}}\nolimits[\widetilde{\theta}]=K(1-w)^{2}+w^{2} \lambda \qquad (28.23)
$$

where $\lambda=\theta^{\prime} 𝑽^{-1} \theta$.

**Proof.** Not proved in source. Exercise 28.6 asks the reader to verify (28.21), (28.22), and (28.23).

**Note (addendum).** Mathematical completion (omitted proof of (28.21)–(28.23)): Assume $K \ge 1$, $𝔼\Vert\widehat{\theta}\Vert^{2} \lt \infty$, $𝔼[\widehat{\theta}] = \theta$, $\mathop{\mathrm{var}}\nolimits[\widehat{\theta}] = 𝑽 \gt 0$, and deterministic scalar $w \in ℝ$ (`hansen_2022_probabilitystatistics :: Result (15.3 fixed-weight shrinkage risk)`). By linearity of expectation, $𝔼[\widetilde{\theta}] = 𝔼[(1 - w)\widehat{\theta}] = (1 - w)\theta$, giving $\mathop{\mathrm{bias}}\nolimits[\widetilde{\theta}] = (1 - w)\theta - \theta = -w\theta$ (28.21). Subtracting $𝔼[\widetilde{\theta}]$ gives $\widetilde{\theta} - 𝔼[\widetilde{\theta}] = (1 - w)(\widehat{\theta} - \theta)$, so $\mathop{\mathrm{var}}\nolimits[\widetilde{\theta}] = 𝔼[(1 - w)^{2}(\widehat{\theta} - \theta)(\widehat{\theta} - \theta)^{\prime}] = (1 - w)^{2}𝑽$ (28.22). Writing $\widetilde{\theta} - \theta = (1 - w)(\widehat{\theta} - \theta) - w\theta$ and using $𝔼[\widehat{\theta} - \theta] = 0$, the cross term $-2w(1 - w)\theta^{\prime}𝑽^{-1}𝔼[\widehat{\theta} - \theta]$ vanishes, yielding $\mathop{\mathrm{wmse}}\nolimits[\widetilde{\theta}] = (1 - w)^{2}\mathop{\mathrm{tr}}\nolimits(𝑽𝑽^{-1}) + (-w\theta)^{\prime}𝑽^{-1}(-w\theta) = K(1 - w)^{2} + w^{2}\lambda$ (28.23) for every $w \in ℝ$.

**Note.** The book leaves verification of (28.21)-(28.23) to Exercise 28.6, which is marked UNVERIFIED (an exercise posed without a solution). Section 28.19 Shrinkage Methods. Source passage: Ch_28/Ch_28.md, lines 960-978; manuscript p. 895-896.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch28/ShrinkageRisk.lean#L34-L57)
