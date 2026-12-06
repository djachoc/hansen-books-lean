[Probability and Statistics: records](../README.md) / [`ch06`](README.md)

### Result (6.14 bias of the standard error)

**Depends on:** Definition 6.11, Definition 6.9, Result (6.9 bias under nonlinear transformations)

**Regime.** The variance estimator is unbiased for the variance.

**Delivers.** Downward bias bound for its square root.

**Statement.**
It is useful to observe at this point that there is no reason to expect a standard error to be unbiased for its target $V^{1 / 2}$.

**Proof.**
In fact, if $\widehat{V}$ is unbiased for $V$ then $s(\widehat{\theta})=\widehat{V}^{1 / 2}$ is biased downwards by Jensen's inequality.

**Note (addendum).** Mathematical completion: Assume $\widehat{V} \ge 0$ almost surely with finite expectation $𝔼[\widehat{V}] = V \in [0, \infty)$ (which automatically implies $𝔼[\widehat{V}^{1/2}] \le \frac{1}{2}(1 + 𝔼[\widehat{V}]) \lt \infty$, so $s(\widehat{\theta}) \in L^{1}(ℙ){}$). When $V = 0$, $\widehat{V} = 0$ a.s. and $s(\widehat{\theta}) = 0$ is unbiased. When $V \gt 0$, strict concavity of $u \mapsto u^{1/2}$ on $[0, \infty)$ (Theorem 2.9; Bass (2024, Proposition 21.6); Davidson (1994, Theorem 9.12); companion `hansen_2022_econometrics :: Result (Jensen's Inequality B.27)` and `hansen_2022_econometrics :: Result (4.15 coefficient standard errors)`) is captured directly by the exact tangent-line algebraic identity $u^{1/2} - V^{1/2} - \frac{u - V}{2V^{1/2}} = -\frac{(u^{1/2} - V^{1/2})^{2}}{2V^{1/2}} \le 0$ for all $u \ge 0$: evaluating at $u = \widehat{V}$ and taking expectations (using $𝔼[\widehat{V} - V] = 0$) yields $𝔼[\widehat{V}^{1/2}] - V^{1/2} = -\frac{𝔼[(\widehat{V}^{1/2} - V^{1/2})^{2}]}{2V^{1/2}} \le 0$, proving strict downward bias $𝔼[\widehat{V}^{1/2}] \lt V^{1/2}$ if and only if $ℙ(\widehat{V} = V) \lt 1$ (equivalently $0 \lt \mathop{\mathrm{var}}\nolimits[\widehat{V}] \le \infty$). In particular, for $\widehat{V} = s^{2}$ on an i.i.d. sample with $n \ge 2$ and $0 \lt \sigma^{2} \lt \infty$, $\mathop{\mathrm{var}}\nolimits[s^{2}] \gt 0$ always holds (by Theorem 6.9 when $𝔼[X^{4}] \lt \infty$, and $\mathop{\mathrm{var}}\nolimits[s^{2}] = +\infty$ when $𝔼[X^{4}] = \infty$), so $𝔼[s] \lt \sigma$ and $𝔼[s(\bar{X} _ {n})] \lt \sigma/\sqrt{n}$ strictly; under $X _ {i} \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{N}(\mu, \sigma^{2})$, Theorem 6.12 gives the exact factor $𝔼[s] = \sqrt{\frac{2}{n - 1}}\frac{\Gamma(n/2)}{\Gamma((n - 1)/2)}\sigma \lt \sigma$, illustrating why the multiplicative bias depends on the unknown law $F$.

**Note.** The next sentence applies Jensen’s inequality to the square root of the variance estimator. Section 6.14 Standard Error. Source passage: Ch_06/Ch_06.md, lines 541-541; proof lines 542-542; manuscript p. 140.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch06/SampleVarianceAndVector.lean#L226-L300)
