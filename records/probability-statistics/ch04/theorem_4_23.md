[Probability and Statistics: records](../README.md) / [`ch04`](README.md)

### Theorem 4.23

**Depends on:** Definition (4.18 Euclidean norm), Definition 4.16, Theorem 4.18

**Regime.** Any random vector of finite dimension m.

**Delivers.** Equivalence of integrability of the Euclidean norm and integrability of every component.

**Statement.**
**Theorem 4.23** For $X \in ℝ^{m}, 𝔼\Vert X\Vert\lt\infty$ if and only if $𝔼\left\vert X _ {j}\right\vert\lt\infty$ for $j=1, \ldots, m$.

**Proof.**
: Assume $𝔼\left\vert X _ {j}\right\vert \leq C\lt\infty$ for $j=1, \ldots, m$. Applying the triangle inequality (Theorem 4.18)

$$
    𝔼\Vert X\Vert \leq \sum _ {j=1}^{m} 𝔼\left\vert X _ {j}\right\vert \leq m C\lt\infty .
$$

For the reverse inequality, the Euclidean norm of a vector is larger than the length of any individual component, so for any $j,\left\vert X _ {j}\right\vert \leq\Vert X\Vert$. Thus, if $𝔼\Vert X\Vert\lt\infty$, then $𝔼\left\vert X _ {j}\right\vert\lt\infty$ for $j=1, \ldots, m$.

**Note (addendum).** Mathematical completion: For $m \ge 1$, finiteness of $𝔼\vert X _ {j}\vert$ for each $j \in \lbrace1, \ldots, m\rbrace$ allows setting $C := \max _ {1 \le j \le m}𝔼\vert X _ {j}\vert \lt \infty$, and both directions apply monotonicity of expectation on nonnegative random variables (from $\Vert X\Vert \le \sum _ {j=1}^{m}\vert X _ {j}\vert$ in `Theorem 4.18` and $\vert X _ {j}\vert = \sqrt{X _ {j}^{2}} \le \Vert X\Vert$) together with finite-sum linearity (`Theorem 2.5`), matching Bochner integrability `MeasureTheory.integrable_piLp_iff` in `Mathlib` and `hansen_2022_econometrics :: Assumption 2.1`. More generally, for every $p \in (0, \infty)$, $𝔼[\Vert X\Vert^{p}] \lt \infty$ holds if and only if $𝔼[\vert X _ {j}\vert^{p}] \lt \infty$ for all $j = 1, \ldots, m$, via $\max _ {1 \le j \le m}\vert X _ {j}\vert^{p} \le \Vert X\Vert^{p} \le m^{\max(0, p/2 - 1)}\sum _ {j=1}^{m}\vert X _ {j}\vert^{p}$ (`Theorem 2.14` and `Theorem 2.15`).

**Note.** Section 4.20 Multivariate Random Vectors. Source passage: Ch_04/Ch_04.md, lines 1233-1233; proof lines 1235-1241; manuscript p. 103.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch04/RandomVectorsAndCE.lean#L147-L153)
