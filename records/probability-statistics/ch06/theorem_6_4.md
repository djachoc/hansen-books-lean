[Probability and Statistics: records](../README.md) / [`ch06`](README.md)

### Theorem 6.4

**Depends on:** Definition (6.10 sampling variance)

**Regime.** Affine transformation of an estimator by fixed coefficients, no additional moment condition stated.

**Delivers.** Variance scales by the square of the slope.

**Statement.**
**Theorem 6.4** If $\widehat{\beta}=a \widehat{\theta}+b$ then $\mathop{\mathrm{var}}\nolimits[\widehat{\beta}]=a^{2} \mathop{\mathrm{var}}\nolimits[\widehat{\theta}]$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem 6.4): Assume $𝔼[\widehat{\theta}^{2}] \lt \infty$ (so $𝔼\vert\widehat{\theta}\vert \lt \infty$ and $\mathop{\mathrm{var}}\nolimits[\widehat{\theta}] \lt \infty$; without finite variance, $a = 0$ and $\mathop{\mathrm{var}}\nolimits[\widehat{\theta}] = \infty$ produce $\mathop{\mathrm{var}}\nolimits[\widehat{\beta}] = 0$ against the indeterminate product $0^{2} \cdot \infty$) and let $a, b \in ℝ$ be deterministic constants. Then $𝔼[\widehat{\beta}^{2}] = 𝔼[(a\widehat{\theta} + b)^{2}] \le 2a^{2}𝔼[\widehat{\theta}^{2}] + 2b^{2} \lt \infty$, and by linearity of expectation (Theorem 2.5; Bass (2024, Theorem 7.4)) $𝔼[\widehat{\beta}] = a𝔼[\widehat{\theta}] + b$, so $\widehat{\beta} - 𝔼[\widehat{\beta}] = a(\widehat{\theta} - 𝔼[\widehat{\theta}])$. Squaring and taking expectations yields $\mathop{\mathrm{var}}\nolimits[\widehat{\beta}] = 𝔼[a^{2}(\widehat{\theta} - 𝔼[\widehat{\theta}])^{2}] = a^{2}𝔼[(\widehat{\theta} - 𝔼[\widehat{\theta}])^{2}] = a^{2}\mathop{\mathrm{var}}\nolimits[\widehat{\theta}]$ (matching Theorem 2.7 and Bass (2024, Definition (mean and variance)); for vector $\widehat{\theta} \in ℝ^{m}$ with $𝔼\Vert\widehat{\theta}\Vert^{2} \lt \infty$ and deterministic $𝑨 \in ℝ^{k \times m}$, $𝒃 \in ℝ^{k}$, Theorem 4.22 and Davidson (1994, Theorem 9.18) give $\mathop{\mathrm{var}}\nolimits[𝑨\widehat{\theta} + 𝒃] = 𝑨\mathop{\mathrm{var}}\nolimits[\widehat{\theta}]𝑨^{\prime}$, and companion `hansen_2022_econometrics :: Result (4.6 covariance under a linear transformation)` gives the conditional regression analogue).

**Note.** Section 6.10 Estimation Variance. Source passage: Ch_06/Ch_06.md, lines 377-377; manuscript p. 137.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch06/SampleMomentsAndBLUE.lean#L175-L180)
