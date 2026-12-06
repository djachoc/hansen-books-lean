[Probability and Statistics: records](../README.md) / [`ch07`](README.md)

### Theorem 7.1

**Depends on:** none

**Regime.** Single random variable, finite mean and variance in the derivation, positive threshold.

**Delivers.** Two-sided probability bound in terms of variance.

**Statement.**
**Theorem 7.1 Chebyshev's Inequality**. For any random variable $X$ and any ${\delta\gt0}$

$$
    ℙ[\vert X-𝔼[X]\vert \geq \delta] \leq \frac{\mathop{\mathrm{var}}\nolimits[X]}{\delta^{2}} .
$$

**Proof.**
To derive the inequality set $Z=X-\mu$ and write the two-sided probability as

$$
    ℙ[\vert Z\vert \geq \delta]=\int _ {\lbrace\vert x\vert \geq \delta\rbrace} f(x) d x
$$

where $f(x)$ is the density of $Z$. Over the region $\lbrace\vert x\vert \geq \delta\rbrace$ the inequality $1 \leq x^{2} / \delta^{2}$ holds. Thus the above integral is smaller than

$$
    \int _ {\lbrace\vert x\vert \geq \delta\rbrace} \frac{x^{2}}{\delta^{2}} f(x) d x \leq \int _ {-\infty}^{\infty} \frac{x^{2}}{\delta^{2}} f(x) d x=\frac{\mathop{\mathrm{var}}\nolimits[Z]}{\delta^{2}}=\frac{\mathop{\mathrm{var}}\nolimits[X]}{\delta^{2}} .
$$

The inequality expands the region of integration to the real line and the following equality is the definition of the variance of $Z$ (since $Z$ has zero mean). We have established the following result.

**Note (addendum).** Mathematical completion (valid proof of Theorem 7.1 for general distributions): Assume $X : (\Omega, ℱ, ℙ) \to ℝ$ is a Borel-measurable real random variable with $𝔼[X^{2}] \lt \infty$ (which by `Theorem 2.9` implies $(𝔼\vert X\vert)^{2} \le 𝔼[X^{2}] \lt \infty$, so both $\mu = 𝔼[X] \in ℝ$ and $\mathop{\mathrm{var}}\nolimits[X] = 𝔼[(X - \mu)^{2}] \in [0, \infty)$ are finite; if $𝔼\vert X\vert \lt \infty$ and $\mathop{\mathrm{var}}\nolimits[X] = \infty$ the bound holds trivially in $[0, \infty]$, whereas if $𝔼\vert X\vert = \infty$, $𝔼[X]$ need not exist) and ${\delta \gt 0}$ (`ProbabilityTheory.meas_ge_le_variance_div_sq` in `Mathlib`; Bass (2024, Lemma 10.4); Davidson (1994, Theorem 9.9); companion `hansen_2022_econometrics :: Result (Chebyshev's Inequality B.38)`). The printed proof assumes $Z = X - \mu$ admits a Lebesgue density $f(x)$, excluding discrete and singular distributions. For an arbitrary measurable $X \in L^{2}(ℙ)$, set $Z = X - \mu$. For every $\omega \in \Omega$, the pointwise inequality $\mathbb{1}\lbrace\vert Z(\omega)\vert \ge \delta\rbrace \le Z(\omega)^{2} / \delta^{2}$ holds: if $\vert Z(\omega)\vert \lt \delta$ the left-hand side is $0 \le Z(\omega)^{2} / \delta^{2}$, while if $\vert Z(\omega)\vert \ge \delta \gt 0$ squaring gives $Z(\omega)^{2} \ge \delta^{2}$ and hence $1 \le Z(\omega)^{2} / \delta^{2}$. Because $\mathbb{1}\lbrace\vert Z\vert \ge \delta\rbrace$ and $Z^{2} / \delta^{2}$ are measurable, nonnegative, and integrable, monotonicity and linearity of expectation yield $ℙ[\vert X - 𝔼[X]\vert \ge \delta] = 𝔼[\mathbb{1}\lbrace\vert Z\vert \ge \delta\rbrace] \le 𝔼[Z^{2} / \delta^{2}] = \mathop{\mathrm{var}}\nolimits[X] / \delta^{2}$.

**Note.** The density argument immediately precedes the statement. Here μ is the mean of X. Section 7.4 Chebyshev's Inequality. Source passage: Ch_07/Ch_07.md, lines 114-118; proof lines 100-112; manuscript p. 152.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch07/ConvergenceAndWeakLaws.lean#L90-L97). Also: [`theorem_7_1_evariance`](../../../lean/Hansen_PSE/Ch07/ConvergenceAndWeakLaws.lean#L99-L106), [`theorem_7_1_real`](../../../lean/Hansen_PSE/Ch07/ConvergenceAndWeakLaws.lean#L108-L117)
