[Probability and Statistics: records](../README.md) / [`ch02`](README.md)

### Result (2.16 variance and degeneracy)

**Depends on:** Definition 2.15, Definition 2.16

**Regime.** A random variable X. No moment condition stated.

**Delivers.** Variance is nonnegative and equals zero exactly for a degenerate variable.

**Statement.**
The variance is necessarily non-negative $\sigma^{2} \geq 0$. It is either finite or infinite. It is zero only for degenerate random variables.

A degenerate random variable is essentially non-random, and has a variance of zero.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of $\sigma^{2} \ge 0$ and $\sigma^{2} = 0 \iff X$ is degenerate): Assume $𝔼\vert X\vert \lt \infty$ so $\mu := 𝔼[X] \in ℝ$ is defined (if $𝔼\vert X\vert = \infty$, then $𝔼[X^{2}] = \infty$, $X$ cannot be degenerate since a degenerate variable has $𝔼\vert X\vert = \vert c\vert \lt \infty$, and $\sigma^{2} = +\infty \gt 0$). First, since $Y := (X - \mu)^{2} \ge 0$ everywhere on $S$, its negative-half integral vanishes ($I _ {2} = 0$ in Definition 2.23), so $\sigma^{2} = 𝔼[Y] \in [0, \infty]$ is always well-defined (finite or $+\infty$) and nonnegative. Second (`ProbabilityTheory.evariance_eq_zero_iff` in Mathlib), if $X$ is degenerate (Definition 2.16), i.e., $ℙ[X = c] = 1$ for some $c \in ℝ$ (so $ℙ _ {X} = \delta _ {c}$), then $\mu = \int _ {ℝ}x\thinspace d\delta _ {c}(x) = c$ and $\sigma^{2} = \int _ {ℝ}(x - c)^{2}\thinspace d\delta _ {c}(x) = 0$ (note that $X$ need only equal $c$ $ℙ$-almost surely, not for every $\omega \in S$: e.g., $X(\omega) = \mathbb{1} _ {\lbrace0\rbrace}(\omega)$ on $([0, 1], ℬ([0, 1]), \lambda)$ is non-constant pointwise yet $ℙ[X = 0] = 1$ and $\sigma^{2} = 0$). Conversely, suppose $\sigma^{2} = 𝔼[(X - \mu)^{2}] = 0$; by Bass (2024, Proposition 8.1), a nonnegative measurable function with zero integral vanishes $ℙ$-almost everywhere. Explicitly, for each integer $n \ge 1$ let $A _ {n} := \lbrace\vert X - \mu\vert \ge 1/n\rbrace = \lbrace(X - \mu)^{2} \ge n^{-2}\rbrace$; pointwise on $S$, $(X - \mu)^{2} = n^{-2}\mathbb{1} _ {A _ {n}} + ((X - \mu)^{2} - n^{-2}\mathbb{1} _ {A _ {n}})$ with both summands nonnegative, so $0 = 𝔼[(X - \mu)^{2}] \ge n^{-2}ℙ[A _ {n}] \ge 0$, forcing $ℙ[A _ {n}] = 0$ for all $n \ge 1$. Since $\lbrace X \ne \mu\rbrace = \bigcup _ {n=1}^{\infty}A _ {n}$, countable subadditivity (from Axiom 3 of Definition 1.2) yields $0 \le ℙ[X \ne \mu] \le \sum _ {n=1}^{\infty}ℙ[A _ {n}] = 0$, whence $ℙ[X = \mu] = 1$, proving $X$ is degenerate.

**Note.** Section 2.16 Mean and Variance. Source passage: Ch_02/Ch_02.md, lines 696-696, 700-700; manuscript p. 40.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch02/MomentsAndInequalities.lean#L52-L57)
