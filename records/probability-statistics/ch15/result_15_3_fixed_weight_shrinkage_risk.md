[Probability and Statistics: records](../README.md) / [`ch15`](README.md)

### Result (15.3 fixed-weight shrinkage risk)

**Depends on:** Definition (15.3 fixed-weight shrinkage estimator), Result (15.2 weighted bias-variance decomposition)

**Regime.** Unbiased initial estimator with covariance V and fixed shrinkage weight between zero and one.

**Delivers.** Weighted MSE as a quadratic function of the shrinkage weight.

**Statement.**
Its MSE equals

$$
    \begin{aligned}
    \mathop{\mathrm{mse}}\nolimits[\tilde{\theta}] & =\mathop{\mathrm{bias}}\nolimits[\tilde{\theta}]^{\prime} 𝑽^{-1} \mathop{\mathrm{bias}}\nolimits[\tilde{\theta}]+\mathop{\mathrm{tr}}\nolimits\left(𝑽^{-1} \mathop{\mathrm{var}}\nolimits[\tilde{\theta}]\right) \cr
    & =w \theta^{\prime} 𝑽^{-1} w \theta+\mathop{\mathrm{tr}}\nolimits\left(𝑽^{-1} 𝑽(1-w)^{2}\right) \cr
    & =w^{2} \theta^{\prime} 𝑽^{-1} \theta+(1-w)^{2} \mathop{\mathrm{tr}}\nolimits\left(𝑰 _ {K}\right) \cr
    & =w^{2} \lambda+(1-w)^{2} K \qquad (15.3)
    \end{aligned}
$$

where $\lambda=\theta^{\prime} 𝑽^{-1} \theta$.

**Proof.**
It is straightforward to calculate the MSE of this estimator. Recall that $\widehat{\theta} \sim(\theta, 𝑽)$. The shrinkage estimator $\widetilde{\theta}$ has bias

$$
    \mathop{\mathrm{bias}}\nolimits[\widetilde{\theta}]=𝔼[\widetilde{\theta}]-\theta=𝔼[(1-w) \widehat{\theta}]-\theta=-w \theta, \qquad (15.1)
$$

and variance

$$
    \mathop{\mathrm{var}}\nolimits[\widetilde{\theta}]=\mathop{\mathrm{var}}\nolimits[(1-w) \widehat{\theta}]=(1-w)^{2} 𝑽 . \qquad (15.2)
$$

**Note (addendum).** Mathematical completion: Requires $K \ge 1$, $𝔼\Vert\widehat{\theta}\Vert^{2} \lt \infty$, $𝔼[\widehat{\theta}] = \theta$, $\mathop{\mathrm{var}}\nolimits[\widehat{\theta}] = 𝑽 \gt 0$ (so $𝑽^{-1} \gt 0$ exists and $\lambda = \theta^{\prime}𝑽^{-1}\theta \ge 0$, with $\lambda = 0 \iff \theta = 0$ by Horn and Johnson (2012, Observation 7.1.6)), and deterministic scalar $w \in ℝ$ (companion `hansen_2022_econometrics :: Result (28.19 bias variance and WMSE of linear shrinkage estimator)`). Here (15.1) follows from $𝔼[(1 - w)\widehat{\theta}] - \theta = (1 - w)\theta - \theta = -w\theta$, (15.2) follows from `Theorem 4.22` applied to $((1 - w)𝑰 _ {K})\widehat{\theta}$, and in the second line of the MSE display substituting $\mathop{\mathrm{bias}}\nolimits[\widetilde{\theta}] = -w\theta$ cancels both minus signs simultaneously since $(-w\theta)^{\prime}𝑽^{-1}(-w\theta) = w^{2}\theta^{\prime}𝑽^{-1}\theta = w^{2}\lambda$. The quadratic formula (15.3) holds identically for every $w \in ℝ$, not only $w \in [0, 1]$ (compare Tikhonov / ridge shrinkage in `hansen_2022_econometrics :: Definition (29.5 ridge regression estimator)`).

**Note.** The book first computes the bias and variance. The display in the statement substitutes both into the MSE decomposition. Section 15.3 Shrinkage. Source passage: Ch_15/Ch_15.md, lines 82-93; proof lines 70-80; manuscript p. 306.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch15/DefsAndFixedWeight.lean#L301-L333)
