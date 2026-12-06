[Probability and Statistics: records](../README.md) / [`ch04`](README.md)

### Theorem 4.9

**Depends on:** Definition 4.12

**Regime.** Two random variables with finite variances.

**Delivers.** Variance of their sum in terms of their variances and covariance.

**Statement.**
**Theorem 4.9** If $X$ and $Y$ have finite variances, $\mathop{\mathrm{var}}\nolimits[X+Y]=\mathop{\mathrm{var}}\nolimits[X]+\mathop{\mathrm{var}}\nolimits[Y]+2 \mathop{\mathrm{cov}}\nolimits(X, Y)$.

**Proof.**
To see this it is sufficient to assume that $X$ and $Y$ are zero mean. Completing the square and using the linear property of expectations

$$
    \begin{aligned}
    \mathop{\mathrm{var}}\nolimits[X+Y] & =𝔼\left[(X+Y)^{2}\right] \cr
    & =𝔼\left[X^{2}+Y^{2}+2 X Y\right] \cr
    & =𝔼\left[X^{2}\right]+𝔼\left[Y^{2}\right]+2 𝔼[X Y] \cr
    & =\mathop{\mathrm{var}}\nolimits[X]+\mathop{\mathrm{var}}\nolimits[Y]+2 \mathop{\mathrm{cov}}\nolimits(X, Y) .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: To justify the centering reduction (`ProbabilityTheory.variance_add` in `Mathlib`; Davidson (1994, Theorem 9.18)), since $\mathop{\mathrm{var}}\nolimits[X] \lt \infty$ and $\mathop{\mathrm{var}}\nolimits[Y] \lt \infty$ imply $X, Y, XY \in L^{1}(ℙ)$ (`Definition 4.12`), linearity (`Theorem 2.5`) gives $𝔼[X + Y] = 𝔼[X] + 𝔼[Y]$; setting $\tilde{X} := X - 𝔼[X]$ and $\tilde{Y} := Y - 𝔼[Y]$, we have $𝔼[\tilde{X}] = 𝔼[\tilde{Y}] = 0$, $(X + Y) - 𝔼[X + Y] = \tilde{X} + \tilde{Y}$, $\mathop{\mathrm{var}}\nolimits[\tilde{X}] = \mathop{\mathrm{var}}\nolimits[X]$, $\mathop{\mathrm{var}}\nolimits[\tilde{Y}] = \mathop{\mathrm{var}}\nolimits[Y]$, and $𝔼[\tilde{X}\tilde{Y}] = \mathop{\mathrm{cov}}\nolimits(X, Y)$, so expanding $𝔼[(\tilde{X} + \tilde{Y})^{2}]$ simultaneously establishes $\mathop{\mathrm{var}}\nolimits[X + Y] \lt \infty$ and the stated formula (more generally, for any $a, b \in ℝ$, $\mathop{\mathrm{var}}\nolimits[aX + bY] = a^{2}\mathop{\mathrm{var}}\nolimits[X] + b^{2}\mathop{\mathrm{var}}\nolimits[Y] + 2ab\mathop{\mathrm{cov}}\nolimits(X, Y){}$).

**Note.** The paragraph and display after the statement expand the square for centered variables. Section 4.12 Covariance and Correlation. Source passage: Ch_04/Ch_04.md, lines 660-660; proof lines 662-671; manuscript p. 92.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch04/IndependenceAndCovariance.lean#L169-L175)
