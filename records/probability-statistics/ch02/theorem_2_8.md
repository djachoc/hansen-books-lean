[Probability and Statistics: records](../README.md) / [`ch02`](README.md)

### Theorem 2.8

**Depends on:** Definition 2.19

**Regime.** Random variable X and order m greater than one, no further moment condition stated.

**Delivers.** Invariance of central moments under additive shifts.

**Statement.**
**Theorem 2.8** For $m\gt1$ the central moments are invariant to additive shifts, that is $\mu _ {m}(a+X)=\mu _ {m}(X)$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of shift invariance of central moments and hypotheses): Assume $m \in \lbrace2, 3, \ldots\rbrace$ is an integer, $a \in ℝ$, and $𝔼\vert X\vert^{m} \lt \infty$ (or for even integer $m \ge 2$, $𝔼\vert X\vert \lt \infty$ with equality in $[0, \infty]$). Proof: Since $m \ge 2$ and $𝔼\vert X\vert^{m} \lt \infty$, Lyapunov's inequality (Theorem 2.11 with $1 \lt m$) gives $𝔼\vert X\vert \le (𝔼\vert X\vert^{m})^{1/m} \lt \infty$. By linearity of expectation (Theorem 2.5 / Lebesgue integral linearity in Bass (2024, Theorem 7.4)), $𝔼[a + X] = a + 𝔼[X] \in ℝ$. Subtracting gives the pointwise identity $(a + X) - 𝔼[a + X] = (a + X) - (a + 𝔼[X]) = X - 𝔼[X]$ on $S$, so $((a + X) - 𝔼[a + X])^{m} = (X - 𝔼[X])^{m}$, where $𝔼\vert X - 𝔼[X]\vert^{m} \le 2^{m-1}(𝔼\vert X\vert^{m} + \vert 𝔼[X]\vert^{m}) \lt \infty$ by Theorem 2.14. Taking expectations yields $\mu _ {m}(a + X) = 𝔼[((a + X) - 𝔼[a + X])^{m}] = 𝔼[(X - 𝔼[X])^{m}] = \mu _ {m}(X)$.

**Note.** Section 2.17 Moments. Source passage: Ch_02/Ch_02.md, lines 830-830; manuscript p. 42.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch02/MomentsAndInequalities.lean#L88-L98)
