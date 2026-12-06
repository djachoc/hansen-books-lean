[Econometrics: records](../README.md) / [`ch02`](README.md)

### Theorem 2.8

**Depends on:** Definition 2.1, hansen_2022_probabilitystatistics :: Theorem 4.14

**Regime.** Population conditional and unconditional variances with finite second moment of Y.

**Delivers.** Decomposition of total variance into expected conditional variance and variance of the conditional mean.

**Statement.**
**Theorem 2.8** If $𝔼\left[Y^{2}\right]\lt\infty$ then

$$
    \mathop{\mathrm{var}}\nolimits[Y]=𝔼[\mathop{\mathrm{var}}\nolimits[Y \mid X]]+\mathop{\mathrm{var}}\nolimits[𝔼[Y \mid X]] .
$$

**Proof.** Not proved in source. The book says: "See Theorem 4.14 of Probability and Statistics for Economists."

**Note (addendum).** Mathematical completion (omitted measure-theoretic proof of Law of Total Variance): Assume $Y \in L^{2}(\Omega, ℱ, ℙ)$ ($𝔼[Y^{2}] \lt \infty$) and let $X : (\Omega, ℱ) \to (ℝ^{k}, ℬ(ℝ^{k}))$ be any measurable random vector (discrete, continuous, mixed, or singular; cf. `hansen_2022_probabilitystatistics :: Theorem 4.14`). Note that $𝔼[Y^{2}] \lt \infty$ is essential to avoid undefined moments (e.g., $Y \sim \mathrm{Cauchy}(0, 1){}$). *Self-contained proof*: By `Result (Lyapunov's Inequality B.35)`, $𝔼\vert Y\vert \le (𝔼[Y^{2}])^{1/2} \lt \infty$, so $\mu := 𝔼[Y] \in ℝ$ and $m(X) := 𝔼[Y \mid X] \in L^{1}(ℙ)$ exist (`Theorem 2.13`) with $𝔼[m(X)] = \mu$ (`Theorem 2.1`). By `Result (Conditional Expectation Inequality B.29)` at $r = 2$, $𝔼[m(X)^{2}] \le 𝔼[Y^{2}] \lt \infty$, and by `Theorem 2.5`, $e := Y - m(X)$ satisfies $𝔼[e^{2}] \lt \infty$. Decompose $Y - \mu = (m(X) - \mu) + e$. Because $h(X) := m(X) - \mu \in L^{2}(ℙ)$ is Borel-measurable in $X$ and `Result (Cauchy-Schwarz Inequality B.32)` gives $𝔼\vert(m(X) - \mu)e\vert \le (𝔼[(m(X) - \mu)^{2}])^{1/2}(𝔼[e^{2}])^{1/2} \lt \infty$, `Theorem 2.4` part 4 yields $𝔼[(m(X) - \mu)e] = 0$. Expanding the square by linearity gives $\mathop{\mathrm{var}}\nolimits[Y] = 𝔼[(Y - \mu)^{2}] = 𝔼[(m(X) - \mu)^{2}] + 2𝔼[(m(X) - \mu)e] + 𝔼[e^{2}] = \mathop{\mathrm{var}}\nolimits[m(X)] + 𝔼[e^{2}]$. Finally, since $e^{2} = (Y - m(X))^{2} \in L^{1}(ℙ)$, applying `Definition 2.1` and `Theorem 2.1` to $e^{2}$ gives $𝔼[e^{2}] = 𝔼[𝔼[(Y - m(X))^{2} \mid X]] = 𝔼[\mathop{\mathrm{var}}\nolimits[Y \mid X]]$, establishing $\mathop{\mathrm{var}}\nolimits[Y] = 𝔼[\mathop{\mathrm{var}}\nolimits[Y \mid X]] + \mathop{\mathrm{var}}\nolimits[𝔼[Y \mid X]]$.

**Note.** Section 2.12 Conditional Variance. Source passage: Ch_02/Ch_02.md, lines 582-586; manuscript p. 26.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch02/LogAndCEF.lean#L417-L426)
