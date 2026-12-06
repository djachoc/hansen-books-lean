[Probability and Statistics: records](../README.md) / [`ch07`](README.md)

### Result (7.5 weak law under finite variance)

**Depends on:** Theorem 7.2, Theorem 6.3

**Regime.** Random sample, common finite mean and variance.

**Delivers.** Convergence in probability of the sample mean to the mean.

**Statement.**
Since the latter limits to 0 as $n \rightarrow \infty$, Theorem 7.2 shows that $\bar{X} _ {n} \xrightarrow[p]{ } \mu$.
This is called the **weak law of large numbers**.

**Proof.**
Consider the sample mean $\bar{X} _ {n}$. We have learned that $\bar{X} _ {n}$ is unbiased for $\mu=𝔼[X]$ and has variance $\sigma^{2} / n$.

**Note (addendum).** Mathematical completion: Assume $(X _ {i}) _ {i \ge 1}$ are i.i.d. (or, more generally, pairwise uncorrelated) real random variables with common finite mean $\mu = 𝔼[X _ {i}] \in ℝ$ and uniformly bounded variances $\sup _ {i \ge 1} \mathop{\mathrm{var}}\nolimits[X _ {i}] \le \sigma^{2} \lt \infty$ (equivalently $𝔼[X _ {1}^{2}] \lt \infty$ under i.i.d. sampling; Bass (2024, Theorem 21.12); Davidson (1994, Theorem 19.1)). By `Theorem 6.3` (or variance additivity under pairwise uncorrelatedness), $𝔼[\bar{X} _ {n}] = \mu$ and $\mathop{\mathrm{var}}\nolimits[\bar{X} _ {n}] = n^{-2}\sum _ {i=1}^{n} \mathop{\mathrm{var}}\nolimits[X _ {i}] \le \sigma^{2} / n \to 0$ as $n \to \infty$; `Theorem 7.2` gives $\bar{X} _ {n} - \mu \xrightarrow{p} 0$, and since $\lbrace\vert\bar{X} _ {n} - \mu\vert \le \delta\rbrace = \lbrace\vert(\bar{X} _ {n} - \mu) - 0\vert \le \delta\rbrace$ for every ${\delta \gt 0}$, `Definition 7.2` yields $\bar{X} _ {n} \xrightarrow{p} \mu$.

**Note.** The preceding sentences give the mean and variance used in the statement’s application of Theorem 7.2. Section 7.5 Weak Law of Large Numbers. Source passage: Ch_07/Ch_07.md, lines 143-144; proof lines 142-142; manuscript p. 153.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch07/ConvergenceAndWeakLaws.lean#L259-L307). Also: [`result_7_5_weak_law_finite_variance_uncorrelated`](../../../lean/Hansen_PSE/Ch07/ConvergenceAndWeakLaws.lean#L309-L365)
