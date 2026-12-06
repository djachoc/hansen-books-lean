[Econometrics: records](../README.md) / [`ch02`](README.md)

### Theorem 2.7

**Depends on:** Definition (2.11 mean squared prediction error), Definition (2.5 conditional expectation function), Definition (2.8 CEF error), Theorem 2.4, Theorem 2.5

**Regime.** Population prediction given a random vector X, with finite second moment of Y.

**Delivers.** Minimum mean squared prediction error over predictors that are functions of X.

**Statement.**
**Theorem 2.7 Conditional Expectation as Best Predictor**
If $𝔼\left[Y^{2}\right]\lt\infty$, then for any predictor $g(X)$,

$$
    𝔼\left[(Y-g(X))^{2}\right] \geq 𝔼\left[(Y-m(X))^{2}\right]
$$

where $m(X)=𝔼[Y \mid X]$.

**Proof.**
To see this, note that the mean squared error of a predictor $g(X)$ is

$$
    \begin{aligned}
    𝔼\left[(Y-g(X))^{2}\right] & =𝔼\left[(e+m(X)-g(X))^{2}\right] \cr
    & =𝔼\left[e^{2}\right]+2 𝔼[e(m(X)-g(X))]+𝔼\left[(m(X)-g(X))^{2}\right] \cr
    & =𝔼\left[e^{2}\right]+𝔼\left[(m(X)-g(X))^{2}\right] \cr
    & \geq 𝔼\left[e^{2}\right] \cr
    & =𝔼\left[(Y-m(X))^{2}\right] .
    \end{aligned}
$$

The first equality makes the substitution $Y=m(X)+e$ and the third equality uses Theorem 2.4.4. The right-hand-side after the third equality is minimized by setting $g(X)=m(X)$, yielding the inequality in the fourth line. The minimum is finite under the assumption $𝔼\left[Y^{2}\right]\lt\infty$ as shown by Theorem 2.5.

**Note (addendum).** Mathematical completion (measurability, $L^{2}$-integrability guard in printed expansion, and uniqueness): Assume $𝔼[Y^{2}] \lt \infty$ (without finite second moment, e.g. $Y = X + \varepsilon$ with $\varepsilon \sim \mathrm{Cauchy}(0, 1)$ independent of $X$, $𝔼[(Y - g(X))^{2}] = +\infty$ for every Borel $g$ and $m(X)$ does not exist) and restrict "any predictor $g(X)$" to Borel-measurable $g : ℝ^{k} \to ℝ$ (`MeasureTheory.condExpL2` orthogonal projection onto $L^{2}(\Omega, \sigma(X), ℙ)$ in `Mathlib`; Bass (2024, Proposition 19.9 and Remark 19.11), Davidson (1994, Theorem 10.12)). Note a crucial integrability split in the printed proof: (1) If $𝔼[g(X)^{2}] = \infty$, then $𝔼[(Y - g(X))^{2}] = \infty$ (since $𝔼[Y^{2}] \lt \infty$ and $𝔼[(Y - g(X))^{2}] \lt \infty$ would imply $(𝔼[g(X)^{2}])^{1/2} \le (𝔼[Y^{2}])^{1/2} + (𝔼[(Y - g(X))^{2}])^{1/2} \lt \infty$ by `Result (Minkowski's Inequality B.34)`), so $𝔼[(Y - g(X))^{2}] = \infty \ge 𝔼[(Y - m(X))^{2}]$ holds immediately in $[0, \infty]$—whereas the printed algebraic expansion cannot be applied when $𝔼[g(X)^{2}] = \infty$ because $𝔼\vert e(m(X) - g(X))\vert$ need not be finite (violating the hypothesis of `Theorem 2.4` part 4). (2) If $𝔼[g(X)^{2}] \lt \infty$, then since $𝔼[m(X)^{2}] \le 𝔼[Y^{2}] \lt \infty$ (`Result (Conditional Expectation Inequality B.29)`) and $𝔼[e^{2}] \lt \infty$ (`Theorem 2.5`), we have $m(X) - g(X) \in L^{2}(ℙ)$ and `Result (Cauchy-Schwarz Inequality B.32)` gives $𝔼\vert e(m(X) - g(X))\vert \le (𝔼[e^{2}])^{1/2}(𝔼[(m(X) - g(X))^{2}])^{1/2} \lt \infty$, legitimizing `Theorem 2.4` part 4 to obtain $𝔼[e(m(X) - g(X))] = 0$ and the exact Pythagorean decomposition $𝔼[(Y - g(X))^{2}] = 𝔼[e^{2}] + 𝔼[(m(X) - g(X))^{2}] \ge 𝔼[e^{2}]$. Furthermore, equality $𝔼[(Y - g(X))^{2}] = 𝔼[(Y - m(X))^{2}]$ holds if and only if $𝔼[(m(X) - g(X))^{2}] = 0$, i.e., $g(X) = m(X)$ $ℙ$-almost surely.

**Note.** Section 2.11 expands the prediction loss immediately before the boxed theorem. The printed reference “Theorem 2.4.4” in the argument denotes part 4 of Theorem 2.4. Section 2.11 Best Predictor. Source passage: Ch_02/Ch_02.md, lines 530-537; proof lines 514-526; manuscript p. 25.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch02/LogAndCEF.lean#L311-L377). Also: [`theorem_2_7_pythagoras`](../../../lean/Hansen_METRICS/Ch02/LogAndCEF.lean#L782-L831), [`theorem_2_7_eq_iff`](../../../lean/Hansen_METRICS/Ch02/LogAndCEF.lean#L833-L882)
