[Probability and Statistics: records](../README.md) / [`ch02`](README.md)

### Theorem 2.1

**Depends on:** Definition 2.5, Definition 2.6

**Regime.** Discrete X with convergent expectation and constants a and b.

**Delivers.** Linearity of expectation under an affine transformation.

**Statement.**
**Theorem 2.1 Linearity of Expectation**. For any constants $a$ and $b$,

$$
    𝔼[a+b X]=a+b 𝔼[X] .
$$

**Proof.**
Using the definition of expectation

$$
    \begin{aligned}
    𝔼[a+b X] & =\sum _ {j=1}^{\infty}\left(a+b \tau _ {j}\right) \pi _ {j} \cr
    & =a \sum _ {j=1}^{\infty} \pi _ {j}+b \sum _ {j=1}^{\infty} \tau _ {j} \pi _ {j} \cr
    & =a+b 𝔼[X]
    \end{aligned}
$$

since $\sum _ {j=1}^{\infty} \pi _ {j}=1$ and $\sum _ {j=1}^{\infty} \pi _ {j} \tau _ {j}=𝔼[X]$.

**Note (addendum).** Mathematical completion: Assumes $X$ is discrete with finite expectation $𝔼\vert X\vert = \sum _ {j}\vert\tau _ {j}\vert\pi _ {j} \lt \infty$ (except when $b = 0$, where $a + 0\cdot X = a$ has expectation $a$ directly without requiring $𝔼\vert X\vert \lt \infty$, provided $0\cdot 𝔼[X]$ is read as ${0}$). Under $\sum _ {j}\vert\tau _ {j}\vert\pi _ {j} \lt \infty$ and $\sum _ {j}\pi _ {j} = 1$ (with finite sums when $𝒳$ is finite), the triangle inequality gives $\sum _ {j}\vert a + b\tau _ {j}\vert\pi _ {j} \le \vert a\vert\sum _ {j}\pi _ {j} + \vert b\vert\sum _ {j}\vert\tau _ {j}\vert\pi _ {j} = \vert a\vert + \vert b\vert 𝔼\vert X\vert \lt \infty$, justifying both absolute convergence of $𝔼[a + b X]$ in Definition 2.6 and termwise splitting of the series (`MeasureTheory.integral_add` and `MeasureTheory.integral_const_mul` in Mathlib; see Bass (2024, Theorem 7.4) and Bass (2024, Proposition 7.5)).

**Note.** Section 2.5 Expectation. Source passage: Ch_02/Ch_02.md, lines 153-157; proof lines 159-169; manuscript p. 26.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch02/LawsAndDensities.lean#L60-L67). Also: [`theorem_2_1_pmf`](../../../lean/Hansen_PSE/Ch02/LawsAndDensities.lean#L69-L73)
