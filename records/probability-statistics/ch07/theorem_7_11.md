[Probability and Statistics: records](../README.md) / [`ch07`](README.md)

### Theorem 7.11

**Depends on:** Definition 7.1

**Regime.** Random sample, finite population variance, observations rescaled by the population standard deviation.

**Delivers.** Uniform convergence in probability of the rescaled sample mean to its expectation.

**Statement.**
**Theorem 7.11** Let $ℱ _ {\ast}$ denote the set of distributions for which $\sigma^{2}\lt\infty$. Define $X _ {i}^{\ast}=X _ {i} / \sigma$ and $\bar{X} _ {n}^{\ast}=$ $n^{-1} \sum _ {i=1}^{n} X _ {i}^{\ast}$. Then for all ${\epsilon\gt0}$, as $n \rightarrow \infty$

$$
    \sup _ {F \in \Im _ {\ast}} ℙ\left[\left\vert\bar{X} _ {n}^{\ast}-𝔼\left[X^{\ast}\right]\right\vert\gt\epsilon\right] \rightarrow 0 .
$$

**Proof.** Not proved in source.

**Note (printed slip).** The statement introduces the class as a script F with subscript ∗; the supremum prints it as ℑ with subscript ∗. Both denote the same class.

**Note (addendum).** Mathematical completion (omitted proof of Theorem 7.11): To prevent division by zero in $X _ {i}^{\ast} = X _ {i} / \sigma$ at degenerate point-mass distributions ($\sigma = 0$), restrict the class to non-degenerate finite-variance laws $ℱ _ {\ast} = \lbrace F \text{ on } ℝ : 0 \lt \sigma _ {F}^{2} := \mathop{\mathrm{var}}\nolimits _ {F}[X] \lt \infty\rbrace$ (which is non-empty, e.g. $\mathrm{N}(0, 1) \in ℱ _ {\ast}$, and under which $𝔼 _ {F}[X^{2}] \lt \infty$, $𝔼 _ {F}\vert X\vert \lt \infty$, and $\sigma = \sigma _ {F} = \sqrt{\sigma _ {F}^{2}} \gt 0$). Under each $F \in ℱ _ {\ast}$ and i.i.d. sampling $(X _ {1}, \dots, X _ {n}) \sim F^{\otimes n}$, the rescaled variables $X _ {i}^{\ast} = X _ {i} / \sigma _ {F}$ are i.i.d. with expectation $𝔼 _ {F}[X^{\ast}] = 𝔼 _ {F}[X] / \sigma _ {F}$ and unit variance $\mathop{\mathrm{var}}\nolimits _ {F}[X^{\ast}] = \sigma _ {F}^{-2}\mathop{\mathrm{var}}\nolimits _ {F}[X] = 1$, so the law of $X _ {i}^{\ast}$ belongs to $ℱ _ {2}(1)$ in `Theorem 7.10` with $B = 1$. Hence for every ${\epsilon \gt 0}$ and $n \ge 1$, `Theorem 6.3` and `Theorem 7.1` give $0 \le ℙ _ {F}[\vert\bar{X} _ {n}^{\ast} - 𝔼 _ {F}[X^{\ast}]\vert \gt \epsilon] \le ℙ _ {F}[\vert\bar{X} _ {n}^{\ast} - 𝔼 _ {F}[X^{\ast}]\vert \ge \epsilon] \le \mathop{\mathrm{var}}\nolimits _ {F}[\bar{X} _ {n}^{\ast}] / \epsilon^{2} = (\epsilon^{2} n)^{-1}$; taking the supremum over $F \in ℱ _ {\ast}$ yields $0 \le \sup _ {F \in ℱ _ {\ast}} ℙ _ {F}[\vert\bar{X} _ {n}^{\ast} - 𝔼 _ {F}[X^{\ast}]\vert \gt \epsilon] \le (\epsilon^{2} n)^{-1} \to 0$ as $n \to \infty$ (written without division as $ℙ _ {F}[\vert\bar{X} _ {n} - 𝔼 _ {F}[X]\vert \gt \epsilon\sigma _ {F}] \le (\epsilon^{2} n)^{-1}$, the uniform bound also holds at $\sigma _ {F} = 0$).

**Note.** Section 7.12 Uniformity Over Distributions. Source passage: Ch_07/Ch_07.md, lines 407-411; manuscript p. 159.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch07/UniformAndStrongLaws.lean#L316-L329). Also: [`theorem_7_11_bound`](../../../lean/Hansen_PSE/Ch07/UniformAndStrongLaws.lean#L256-L294), [`theorem_7_11_tendsto`](../../../lean/Hansen_PSE/Ch07/UniformAndStrongLaws.lean#L296-L314), [`theorem_7_11_rescaled`](../../../lean/Hansen_PSE/Ch07/UniformAndStrongLaws.lean#L331-L353)
