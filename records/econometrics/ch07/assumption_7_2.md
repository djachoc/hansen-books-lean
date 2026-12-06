[Econometrics: records](../README.md) / [`ch07`](README.md)

### Assumption 7.2

**Depends on:** none

**Regime.** i.i.d. observations, finite fourth moments of Y and X, positive definite regressor moment matrix.

**Statement.**
**Assumption 7.2**

1. The variables $\left(Y _ {i}, X _ {𝒊}\right), i=1, \ldots, n$, are i.i.d..
2. $𝔼\left[Y^{4}\right]\lt\infty$.
3. $𝔼\Vert X\Vert^{4}\lt\infty$.
4. $𝑸 _ {X X}=𝔼\left[X X^{\prime}\right]$ is positive definite.

**Note (addendum).** Mathematical completion: By Lyapunov's inequality (`hansen_2022_probabilitystatistics :: Theorem 2.11`), $𝔼[Y^{2}] \le (𝔼[Y^{4}])^{1/2} \lt \infty$ and $𝔼\Vert X\Vert^{2} \le (𝔼\Vert X\Vert^{4})^{1/2} \lt \infty$, so `Assumption 7.2` strictly implies `Assumption 7.1`; moreover, $(a + b)^{4} \le 8a^{4} + 8b^{4}$ and Cauchy–Schwarz give $𝔼[e^{4}] = 𝔼[(Y - X'\beta)^{4}] \le 8𝔼[Y^{4}] + 8\Vert\beta\Vert^{4}𝔼\Vert X\Vert^{4} \lt \infty$ (part 6 of `Theorem 2.9`). Distinguish the exact role of fourth moments: `Assumption 7.1` alone does not imply $\Omega \lt \infty$ (counterexample: for $X \sim t _ {3}$ and $Y = \xi X$ with independent Rademacher ${\xi \in \lbrace\pm 1\rbrace}$, $\beta = 0$, $𝔼[Y^{2}] = 𝔼[X^{2}] = 3 \lt \infty$, yet $\Omega = 𝔼[X^{2}e^{2}] = 𝔼[X^{4}] = \infty$); marginal fourth moments in `Assumption 7.2` guarantee $𝔼[\Vert X\Vert^{2}e^{2}] \le (𝔼\Vert X\Vert^{4})^{1/2}(𝔼[e^{4}])^{1/2} \lt \infty$ under arbitrary conditional heteroskedasticity and directly yield the WLLN residual-replacement bound (7.23) in `Theorem 7.6` and the $o _ {p}(n^{-1/4})$ uniform residual rate in `Theorem 7.16`, whereas the sharper minimal condition $𝔼\Vert X\Vert^{2} \lt \infty$, $𝑸 _ {XX} \gt 0$, $𝔼[X e] = 0$, and $𝔼[\Vert X\Vert^{2}e^{2}] \lt \infty$ already suffices for both the CLT (`Theorem 7.2`, `Theorem 7.3`) and HC0–HC3 consistency (`Theorem 7.6`, `Theorem 7.7`).

**Note.** Fourth moments strengthen the second-moment conditions used for consistency. Section 7.3 Asymptotic Normality. Source passage: Ch_07/Ch_07.md, lines 136-141; manuscript p. 165.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch07/ConsistencyAndCLT.lean#L254-L263)
