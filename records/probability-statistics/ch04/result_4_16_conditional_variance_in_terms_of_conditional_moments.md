[Probability and Statistics: records](../README.md) / [`ch04`](README.md)

### Result (4.16 conditional variance in terms of conditional moments)

**Depends on:** Definition 4.15, Definition 4.14

**Regime.** Conditional distribution of Y given X = x. No moment condition stated.

**Delivers.** Conditional variance as the conditional second moment minus the square of the conditional mean.

**Statement.**

$$
    \mathop{\mathrm{var}}\nolimits[Y \mid X=x]=𝔼\left[Y^{2} \mid X=x\right]-(𝔼[Y \mid X=x])^{2} . \qquad (4.2)
$$

**Proof.**
By expanding the quadratic we can re-express the conditional variance as

**Note (addendum).** Mathematical completion: Assumes $𝔼[Y^{2} \mid X = x] \lt \infty$ at a valid conditioning point $x$ (which implies $𝔼[\vert Y\vert \mid X = x] \le \frac{1}{2}(1 + 𝔼[Y^{2} \mid X = x]) \lt \infty$, so $m(x) = 𝔼[Y \mid X = x] \in ℝ$ is finite and the right-hand side avoids $\infty - \infty$). Treating $m(x)$ as a deterministic constant under the conditional law $F _ {Y \mid X}(\cdot \mid x)$ and using conditional linearity (Bass (2024, Proposition 21.18); cf. `Theorem 2.6` and `hansen_2022_econometrics :: Definition 2.1`), $\mathop{\mathrm{var}}\nolimits[Y \mid X = x] = 𝔼[Y^{2} - 2m(x)Y + m(x)^{2} \mid X = x] = 𝔼[Y^{2} \mid X = x] - 2m(x)𝔼[Y \mid X = x] + m(x)^{2} = 𝔼[Y^{2} \mid X = x] - m(x)^{2} \ge 0$.

**Note.** The sentence introducing equation (4.2) identifies expansion of the quadratic as the derivation. Section 4.16 Conditional Variance. Source passage: Ch_04/Ch_04.md, lines 925-927; proof lines 923-923; manuscript p. 97.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch04/IndependenceAndCovariance.lean#L276-L285). Also: [`result_4_16_conditional_variance_terms_pointwise`](../../../lean/Hansen_PSE/Ch04/IndependenceAndCovariance.lean#L287-L293)
