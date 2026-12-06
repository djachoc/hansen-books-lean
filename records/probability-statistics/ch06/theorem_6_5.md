[Probability and Statistics: records](../README.md) / [`ch06`](README.md)

### Theorem 6.5

**Depends on:** Definition 6.8, Definition (6.10 sampling variance), Definition 6.10

**Regime.** Any estimator with finite variance.

**Delivers.** Decomposition of mean squared error into variance and squared bias.

**Statement.**
**Theorem 6.5** For any estimator with a finite variance, mse $[\widehat{\theta}]=\mathop{\mathrm{var}}\nolimits[\widehat{\theta}]+(\mathop{\mathrm{bias}}\nolimits[\widehat{\theta}])^{2}$.

**Proof.**
By expanding the square we find that

$$
    \begin{aligned}
    \mathop{\mathrm{mse}}\nolimits[\widehat{\theta}] & =𝔼\left[(\widehat{\theta}-\theta)^{2}\right] \cr
    & =𝔼\left[(\widehat{\theta}-𝔼[\widehat{\theta}]+𝔼[\widehat{\theta}]-\theta)^{2}\right] \cr
    & =𝔼\left[(\widehat{\theta}-𝔼[\widehat{\theta}])^{2}\right]+2 𝔼[\widehat{\theta}-𝔼[\widehat{\theta}]] (𝔼[\widehat{\theta}]-\theta)+(𝔼[\widehat{\theta}]-\theta)^{2} \cr
    & =\mathop{\mathrm{var}}\nolimits[\widehat{\theta}]+(\mathop{\mathrm{bias}}\nolimits[\widehat{\theta}])^{2} .
    \end{aligned}
$$

Thus the MSE is the variance plus the squared bias. The MSE as a measure of accuracy combines the variance and bias.

**Note (addendum).** Mathematical completion: Requires both a finite parameter $\vert\theta\vert \lt \infty$ and $𝔼[\widehat{\theta}^{2}] \lt \infty$ (so $𝔼\vert\widehat{\theta}\vert \lt \infty$, $\mathop{\mathrm{var}}\nolimits[\widehat{\theta}] \lt \infty$, and $\mathop{\mathrm{bias}}\nolimits[\widehat{\theta}] = 𝔼[\widehat{\theta}] - \theta \in ℝ$ are all finite). Setting $U = \widehat{\theta} - 𝔼[\widehat{\theta}] \in L^{2}(ℙ) \subset L^{1}(ℙ)$ and the deterministic constant $c = 𝔼[\widehat{\theta}] - \theta \in ℝ$, $(U + c)^{2} = U^{2} + 2c U + c^{2}$ has integrable summands, so linearity of expectation (Bass (2024, Theorem 7.4)) gives $𝔼[(U + c)^{2}] = 𝔼[U^{2}] + 2c𝔼[U] + c^{2} = \mathop{\mathrm{var}}\nolimits[\widehat{\theta}] + c^{2}$ since $𝔼[U] = 𝔼[\widehat{\theta}] - 𝔼[\widehat{\theta}] = 0$ (see `Result (15.2 weighted bias-variance decomposition)` and companion `hansen_2022_econometrics :: Definition (28.2 weighted mean-squared error)` for the multivariate weighted-trace counterpart).

**Note.** The square is expanded in the preceding display and the cross term vanishes. Section 6.11 Mean Squared Error. Source passage: Ch_06/Ch_06.md, lines 404-404; proof lines 391-402; manuscript p. 138.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch06/SampleMomentsAndBLUE.lean#L182-L196)
