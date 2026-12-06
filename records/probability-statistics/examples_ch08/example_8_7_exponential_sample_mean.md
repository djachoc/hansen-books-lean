[Probability and Statistics: records](../README.md) / [`examples_ch08`](README.md)

### Example (8.7 exponential sample mean)

**Depends on:** Theorem 8.3, Definition (8.7 approximate normal distribution of the sample mean)

**Statement.**
**Example**: If $X \sim \mathop{\mathrm{exponential}}\nolimits(\lambda)$ then $\bar{X} _ {n} \underset{a}{\sim} \mathrm{\nobreakspace N}\left(\lambda, \lambda^{2} / n\right)$. Furthermore, if $\lambda=5$ and $n=100, \bar{X} _ {n} \underset{a}{\sim} \mathrm{N}(5,1/4)$.

**Note (addendum).** Mathematical completion: Assume $X _ 1, \dots, X _ n$ are i.i.d. with scale parameter ${\lambda \gt 0}$. Note that this textbook parameterizes $\mathop{\mathrm{exponential}}\nolimits(\lambda)$ by scale (mean) with density $f(x) = \lambda^{-1}\exp(-x/\lambda)\mathbb{1}\lbrace x \gt 0\rbrace$, so $\mu = 𝔼[X] = \lambda$ and $\sigma^2 = \mathop{\mathrm{var}}\nolimits[X] = \lambda^2 \lt \infty$ (yielding $\sigma^2/n = 25/100 = 1/4$ at $\lambda = 5, n = 100$ by `Theorem 8.3`), whereas `Mathlib` and many probability texts (e.g., Bass (2024, Definition (densities and common distributions))) parameterize $\mathop{\mathrm{exponential}}\nolimits(\lambda)$ by rate $\lambda e^{-\lambda x}$ (mean $\lambda^{-1}$, variance $\lambda^{-2}$).

**Note.** Section 8.7 Applying the Central Limit Theorem. Source passage: Ch_08/Ch_08.md, lines 167-167; manuscript p. 169.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.
