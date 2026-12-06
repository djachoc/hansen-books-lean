[Probability and Statistics: records](../README.md) / [`ch15`](README.md)

### Theorem 15.1

**Depends on:** Assumption (15.1 initial estimator), Definition (15.2 weighted mean squared error), Result (15.2 weighted bias-variance decomposition)

**Regime.** K-dimensional unbiased initial estimator with covariance V, under inverse-covariance weighting.

**Delivers.** Weighted MSE of the initial estimator equals K.

**Statement.**
**Theorem 15.1** mse $[\widehat{\theta}]=K$.

**Proof.**
Now consider the MSE of the initial estimator $\widehat{\theta}$ which is assumed to be unbiased and has variance $𝑽$. We find that its weighted MSE is mse $[\widehat{\theta}]=\mathop{\mathrm{tr}}\nolimits\left(𝑽^{-1} \mathop{\mathrm{var}}\nolimits[\widehat{\theta}]\right)=\mathop{\mathrm{tr}}\nolimits\left(𝑽^{-1} 𝑽\right)=K$.

**Note (addendum).** Mathematical completion: Requires $K \ge 1$, $𝔼\Vert\widehat{\theta}\Vert^{2} \lt \infty$, unbiasedness $𝔼[\widehat{\theta}] = \theta$, and $𝑽 = \mathop{\mathrm{var}}\nolimits[\widehat{\theta}] \gt 0$ (`Assumption (15.1 initial estimator)`). By unbiasedness, $\mathop{\mathrm{bias}}\nolimits[\widehat{\theta}] = 𝔼[\widehat{\theta}] - \theta = 0$, so the quadratic bias term in `Result (15.2 weighted bias-variance decomposition)` vanishes and `Definition (A.11 matrix inverse)` gives $\mathop{\mathrm{mse}}\nolimits[\widehat{\theta}] = \mathop{\mathrm{tr}}\nolimits(𝑽^{-1}𝑽) = \mathop{\mathrm{tr}}\nolimits(𝑰 _ {K}) = K$ (companion `hansen_2022_econometrics :: Result (28.2 WMSE under exclusion restriction)`). In the normal location model $\widehat{\theta} \sim \mathrm{N}(\theta, 𝑽)$, this constant risk $K$ also equals the exact minimax risk $\inf _ {\check{\theta}}\sup _ {\theta \in ℝ^{K}}\mathop{\mathrm{mse}}\nolimits[\check{\theta}] = K$ over $ℝ^{K}$ (Lehmann and Casella (1998, Theorem 5.3.4)).

**Note.** The paragraph immediately before the theorem evaluates the trace at the covariance of the initial estimator. Section 15.2 Mean Squared Error. Source passage: Ch_15/Ch_15.md, lines 63-63; proof lines 61-61; manuscript p. 306.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Lehmann, Erich L. and George Casella (1998): *Theory of Point Estimation*, Second Edition, Springer. · [DOI 10.1007/b98854](https://doi.org/10.1007/b98854)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch15/DefsAndFixedWeight.lean#L283-L297)
