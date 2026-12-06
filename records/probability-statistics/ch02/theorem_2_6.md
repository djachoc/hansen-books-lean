[Probability and Statistics: records](../README.md) / [`ch02`](README.md)

### Theorem 2.6

**Depends on:** Definition 2.15, Theorem 2.5

**Regime.** Random variable X, no moment condition stated.

**Delivers.** Variance expressed in terms of the first two raw moments.

**Statement.**
**Theorem 2.6** $\mathop{\mathrm{var}}\nolimits[X]=𝔼\left[X^{2}\right]-(𝔼[X])^{2}$.

**Proof.**
To see this expand the quadratic

$$
    (X-𝔼[X])^{2}=X^{2}-2 X 𝔼[X]+(𝔼[X])^{2}
$$

and then take expectations to find

$$
    \begin{aligned}
    \mathop{\mathrm{var}}\nolimits[X] & =𝔼\left[(X-𝔼[X])^{2}\right] \cr
    & =𝔼\left[X^{2}\right]-2 𝔼[X 𝔼[X]]+𝔼\left[(𝔼[X])^{2}\right] \cr
    & =𝔼\left[X^{2}\right]-2 𝔼[X] 𝔼[X]+(𝔼[X])^{2} \cr
    & =𝔼\left[X^{2}\right]-(𝔼[X])^{2} .
    \end{aligned}
$$

The third equality uses the fact that $𝔼[X]$ is a constant. The fourth combines terms.

**Note (addendum).** Mathematical completion: Requires $𝔼[X^{2}] \lt \infty$ (`MeasureTheory.MemLp X 2 P` and `ProbabilityTheory.variance_eq_sub` in Mathlib, which by Theorem 2.11 implies $𝔼\vert X\vert \lt \infty$ so $\mu := 𝔼[X] \in ℝ$ is finite; if $𝔼\vert X\vert \lt \infty$ and $𝔼[X^{2}] = \infty$, the identity also holds in $[0, \infty]$ as $+\infty = +\infty - \mu^{2}$, whereas if $𝔼[X] = \pm\infty$ as for Pareto with $\alpha = 1$, $𝔼[X^{2}] - (𝔼[X])^{2} = \infty - \infty$ is undefined). Under $𝔼[X^{2}] \lt \infty$, each term $X^{2}$, $-2\mu X$, and $\mu^{2}$ is integrable, justifying finite-sum linearity of expectation (`MeasureTheory.integral_add` in Mathlib; Bass (2024, Theorem 7.4)) in line 2 of the displayed proof.

**Note.** The expansion immediately after the statement ends with the explanation of the third and fourth equalities. Section 2.16 Mean and Variance. Source passage: Ch_02/Ch_02.md, lines 710-710; proof lines 712-729; manuscript p. 40.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch02/MomentsAndInequalities.lean#L71-L77)
