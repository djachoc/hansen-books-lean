[Probability and Statistics: records](../README.md) / [`ch06`](README.md)

### Theorem 6.2

**Depends on:** Definition 6.9

**Regime.** An unbiased estimator with fixed affine coefficients.

**Delivers.** Unbiasedness after an affine transformation.

**Statement.**
**Theorem 6.2** If $\widehat{\theta}$ is an unbiased estimator of $\theta$, then $\widehat{\beta}=a \widehat{\theta}+b$ is an unbiased estimator of $\beta=a \theta+b$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem 6.2): Assume $\widehat{\theta}$ is unbiased for $\theta$ over a distribution class $ℱ$ (`Definition 6.9`, so $\vert\theta(F)\vert \lt \infty$, $𝔼 _ {F}\vert\widehat{\theta}\vert \lt \infty$, and $𝔼 _ {F}[\widehat{\theta}] = \theta(F)$ for all $F \in ℱ$) and that $a, b \in ℝ$ are fixed deterministic constants not depending on the sample or unknown features of $F$ (determinism of $a$ is essential: if $\widehat{\theta} \sim \mathrm{N}(0, 1)$ is unbiased for $\theta = 0$ and $a = \mathop{\mathrm{sgn}}\nolimits(\widehat{\theta})$, then $a\widehat{\theta} = \vert\widehat{\theta}\vert$ has expectation $\sqrt{2/\pi} \ne 0$). For every $F \in ℱ$, the triangle inequality gives $𝔼 _ {F}\vert a\widehat{\theta} + b\vert \le \vert a\vert\thinspace 𝔼 _ {F}\vert\widehat{\theta}\vert + \vert b\vert \lt \infty$, so $\widehat{\beta} = a\widehat{\theta} + b \in L^{1}$, and linearity of expectation (Theorem 2.5; Bass (2024, Theorem 7.4)) yields $𝔼 _ {F}[\widehat{\beta}] = a\thinspace 𝔼 _ {F}[\widehat{\theta}] + b = a\theta(F) + b = \beta(F)$, hence $\mathop{\mathrm{bias}}\nolimits _ {F}[\widehat{\beta}] = 0$. (More generally, for $\widehat{\theta} \in ℝ^{m}$ with $𝔼 _ {F}\Vert\widehat{\theta}\Vert \lt \infty$ and deterministic $𝑨 \in ℝ^{k \times m}$, $𝒃 \in ℝ^{k}$, linearity of the integral (`Theorem A.17`; `ContinuousLinearMap.integral_comp_comm` in `Mathlib`) gives $𝔼 _ {F}[𝑨\widehat{\theta} + 𝒃] = 𝑨\theta(F) + 𝒃$; companion `hansen_2022_econometrics :: Definition 4.1` and `hansen_2022_econometrics :: Theorem 4.1`.)

**Note.** Section 6.9 Estimation Bias. Source passage: Ch_06/Ch_06.md, lines 322-322; manuscript p. 136.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch06/SampleMomentsAndBLUE.lean#L98-L106)
