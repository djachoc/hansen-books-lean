[Probability and Statistics: records](../README.md) / [`ch02`](README.md)

### Theorem 2.10

**Depends on:** Theorem 2.9

**Regime.** Any random variable X, no moment condition stated.

**Delivers.** Upper bound on the absolute value of an expectation.

**Statement.**
**Theorem 2.10** **Expectation Inequality**. For any random variable $X$

$$
    \vert 𝔼[X]\vert \leq 𝔼\vert X\vert .
$$

**Proof.**
The function $g(x)=\vert x\vert$ is convex. An application of Jensen's inequality with $g(x)$ yields the result.

**Note (addendum).** Mathematical completion: Requires $𝔼\vert X\vert \lt \infty$ so that $𝔼[X] \in ℝ$ is defined (`MeasureTheory.norm_integral_le_integral_norm` in Mathlib, Davidson (1994, Theorem 11.3) for real or complex $X$, and companion `hansen_2022_econometrics :: Result (Expectation Inequality B.30)`; if $𝔼[X]$ is undefined as in Cauchy, $\vert 𝔼[X]\vert$ is meaningless, while if $𝔼[X] = \pm\infty$ in Definition 2.23 then $\vert 𝔼[X]\vert = 𝔼\vert X\vert = +\infty$). Note also that $g(x) = \vert x\vert$ is not differentiable at $x = 0$, so when $𝔼[X] = 0$ the proof relies on the subgradient version of Theorem 2.9 (any $b \in [-1, 1]$ satisfies $\vert x\vert \ge bx$), or directly on integrating $-\vert X\vert \le X \le \vert X\vert$ to get $-𝔼\vert X\vert \le 𝔼[X] \le 𝔼\vert X\vert$ (with equality $\vert 𝔼[X]\vert = 𝔼\vert X\vert$ iff either $ℙ[X \ge 0] = 1$ or $ℙ[X \le 0] = 1$).

**Note.** Section 2.19 Applications of Jensen's Inequality. Source passage: Ch_02/Ch_02.md, lines 888-892; proof lines 894-894; manuscript p. 43.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch02/MomentsAndInequalities.lean#L134-L138)
