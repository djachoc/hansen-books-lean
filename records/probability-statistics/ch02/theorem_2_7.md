[Probability and Statistics: records](../README.md) / [`ch02`](README.md)

### Theorem 2.7

**Depends on:** Definition 2.15, Theorem 2.5

**Regime.** Random variable X under an affine transformation, no moment condition stated.

**Delivers.** Variance of the affine transformation as a multiple of the original variance.

**Statement.**
**Theorem 2.7** $\mathop{\mathrm{var}}\nolimits[a+b X]=b^{2} \mathop{\mathrm{var}}\nolimits[X]$.

**Proof.**
To see this notice that by linearity

$$
    𝔼[a+b X]=a+b 𝔼[X] .
$$

Thus

$$
    \begin{aligned}
    (a+b X)-𝔼[a+b X] & =a+b X-(a+b 𝔼[X]) \cr
    & =b(X-𝔼[X]) .
    \end{aligned}
$$

Hence

$$
    \begin{aligned}
    \mathop{\mathrm{var}}\nolimits[a+b X] & =𝔼\left[((a+b X)-𝔼[a+b X])^{2}\right] \cr
    & =𝔼\left[(b(X-𝔼[X]))^{2}\right] \cr
    & =b^{2} 𝔼\left[(X-𝔼[X])^{2}\right] \cr
    & =b^{2} \mathop{\mathrm{var}}\nolimits[X] .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Assumes $𝔼[X^{2}] \lt \infty$ (or $𝔼\vert X\vert \lt \infty$ in $[0, \infty]$ with $0\cdot\infty := 0$; when $b = 0$, $a + 0\cdot X = a$ is degenerate so $\mathop{\mathrm{var}}\nolimits[a + 0\cdot X] = 0 = 0^{2}\mathop{\mathrm{var}}\nolimits[X]$ directly even if $𝔼[X]$ is undefined, whereas the first line of the printed proof invokes $𝔼[a + b X] = a + b𝔼[X]$ and thus requires $𝔼\vert X\vert \lt \infty$; compare `ProbabilityTheory.variance_add_const` and `ProbabilityTheory.variance_const_mul` in Mathlib). Taking principal square roots also yields $\mathop{\mathrm{sd}}\nolimits[a + bX] = \sqrt{b^{2}\mathop{\mathrm{var}}\nolimits[X]} = \vert b\vert\mathop{\mathrm{sd}}\nolimits[X]$.

**Note.** The argument follows the statement and continues onto the next page through the variance calculation. The following paragraph gives invariance of variance to additive shifts as an implication. Section 2.16 Mean and Variance. Source passage: Ch_02/Ch_02.md, lines 731-731; proof lines 733-757; manuscript p. 40.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch02/MomentsAndInequalities.lean#L79-L84)
