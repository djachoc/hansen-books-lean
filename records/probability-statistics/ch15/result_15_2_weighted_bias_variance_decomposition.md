[Probability and Statistics: records](../README.md) / [`ch15`](README.md)

### Result (15.2 weighted bias-variance decomposition)

**Depends on:** Definition (15.2 weighted mean squared error)

**Regime.** Vector estimator with bias and covariance, weighted by the inverse covariance of the initial estimator.

**Delivers.** A decomposition of weighted MSE into squared weighted bias and a covariance trace.

**Statement.**
We can write the MSE as

$$
    \begin{aligned}
    \mathop{\mathrm{mse}}\nolimits[\widetilde{\theta}] & =𝔼\left[\mathop{\mathrm{tr}}\nolimits\left((\tilde{\theta}-\theta)^{\prime} 𝑽^{-1}(\tilde{\theta}-\theta)\right)\right] \cr
    & =𝔼\left[\mathop{\mathrm{tr}}\nolimits\left(𝑽^{-1}(\tilde{\theta}-\theta)(\tilde{\theta}-\theta)^{\prime}\right)\right] \cr
    & =\mathop{\mathrm{tr}}\nolimits\left(𝑽^{-1} 𝔼\left[(\tilde{\theta}-\theta)(\tilde{\theta}-\theta)^{\prime}\right]\right) \cr
    & =\mathop{\mathrm{bias}}\nolimits[\tilde{\theta}]^{\prime} 𝑽^{-1} \mathop{\mathrm{bias}}\nolimits[\tilde{\theta}]+\mathop{\mathrm{tr}}\nolimits\left(𝑽^{-1} \mathop{\mathrm{var}}\nolimits[\tilde{\theta}]\right) .
    \end{aligned}
$$

**Proof.**
The first equality uses the fact that a scalar is a 1 × 1 matrix and thus equals the trace of that matrix. The second equality uses the property $\mathop{\mathrm{tr}}\nolimits(𝑨𝑩)=\mathop{\mathrm{tr}}\nolimits(𝑩 𝑨)$. The third equality uses the fact that the trace is a linear operator, so we can exchange expectation with the trace. (For more information on the trace operator see Appendix A.11.) The final line sets bias $[\widetilde{\theta}]=𝔼[\widetilde{\theta}-\theta]$.

**Note (addendum).** Mathematical completion: Requires $𝔼\Vert\widetilde{\theta}\Vert^{2} \lt \infty$ and $𝑽 \gt 0$ (the identical trace algebra holds for any symmetric weight matrix $𝑾 \ge 0$, generalizing scalar `Theorem 6.5`; companion `hansen_2022_econometrics :: Definition (28.2 weighted mean-squared error)`). Since $2\vert(\widetilde{\theta} _ {j} - \theta _ {j})(\widetilde{\theta} _ {k} - \theta _ {k})\vert \le \Vert\widetilde{\theta} - \theta\Vert^{2} \le 2\Vert\widetilde{\theta}\Vert^{2} + 2\Vert\theta\Vert^{2} \in L^{1}$, every entry of $(\widetilde{\theta} - \theta)(\widetilde{\theta} - \theta)^{\prime}$ is integrable, so $𝔼[\mathop{\mathrm{tr}}\nolimits(𝑽^{-1}(\widetilde{\theta} - \theta)(\widetilde{\theta} - \theta)^{\prime})] = \mathop{\mathrm{tr}}\nolimits(𝑽^{-1}𝔼[(\widetilde{\theta} - \theta)(\widetilde{\theta} - \theta)^{\prime}])$ holds by finite-sum linearity of expectation (`Theorem A.17`; Bass (2024, Theorem 7.4)). For the omitted final step, set $m = 𝔼[\widetilde{\theta}]$ and $b = m - \theta = \mathop{\mathrm{bias}}\nolimits[\widetilde{\theta}]$, write $\widetilde{\theta} - \theta = (\widetilde{\theta} - m) + b$, and expand the outer product: since $𝔼[\widetilde{\theta} - m] = 0$, the cross terms $𝔼[\widetilde{\theta} - m]b^{\prime}$ and $b𝔼[\widetilde{\theta} - m]^{\prime}$ vanish, giving $𝔼[(\widetilde{\theta} - \theta)(\widetilde{\theta} - \theta)^{\prime}] = \mathop{\mathrm{var}}\nolimits[\widetilde{\theta}] + bb^{\prime}$. Linearity and cyclic invariance of trace (`Result (A.11 cyclic property of trace)`) then yield $\mathop{\mathrm{tr}}\nolimits(𝑽^{-1}(\mathop{\mathrm{var}}\nolimits[\widetilde{\theta}] + bb^{\prime})) = \mathop{\mathrm{tr}}\nolimits(𝑽^{-1}\mathop{\mathrm{var}}\nolimits[\widetilde{\theta}]) + \mathop{\mathrm{tr}}\nolimits(b^{\prime}𝑽^{-1}b) = b^{\prime}𝑽^{-1}b + \mathop{\mathrm{tr}}\nolimits(𝑽^{-1}\mathop{\mathrm{var}}\nolimits[\widetilde{\theta}])$.

**Note.** The display gives the algebra. The next paragraph explains the trace equalities and specifies the bias. Section 15.2 Mean Squared Error. Source passage: Ch_15/Ch_15.md, lines 48-57; proof lines 59-59; manuscript p. 306.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch15/DefsAndFixedWeight.lean#L265-L279). Also: [`result_15_2_weighted_bias_variance_weight`](../../../lean/Hansen_PSE/Ch15/DefsAndFixedWeight.lean#L176-L263)
