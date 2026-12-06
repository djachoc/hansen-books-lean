[Econometrics: records](../README.md) / [`ch06`](README.md)

### Theorem 6.10

**Depends on:** Definition (6.6 plug-in estimator), Definition 6.2

**Regime.** i.i.d. random vectors, finite second moment of h(Y) and a derivative of g continuous in a neighborhood of the population moment.

**Delivers.** Asymptotic normality of the plug-in estimator with the covariance matrix given in the statement.

**Statement.**
**Theorem 6.10** If $Y _ {i} \in ℝ^{m}$ are i.i.d., $h(u): ℝ^{m} \rightarrow ℝ^{k}, 𝔼\Vert h(Y)\Vert^{2}\lt\infty, g(u): ℝ^{k} \rightarrow$ $ℝ^{q}$, and $𝑮(u)=\frac{\partial}{\partial u} g(u)^{\prime}$ is continuous in a neighborhood of $\mu$, then as $n \rightarrow \infty$

$$
    \sqrt{n}(\widehat{\theta}-\theta) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, 𝑽 _ {\theta}\right)
$$

where $𝑽 _ {\theta}=𝑮^{\prime} 𝑽 𝑮, 𝑽=𝔼\left[(h(Y)-\mu)(h(Y)-\mu)^{\prime}\right]$, and $𝑮=𝑮(\mu)$.

**Proof.** Not proved in source. The book says (Section 6.1): "Asymptotic theory is covered in detail in Chapters 7-9 of *Probability and Statistics for Economists*."

**Note (addendum).** Mathematical completion (regularity conditions and omitted proof): Assume $(Y _ {i}) _ {i \ge 1}$ are i.i.d. Borel-measurable $ℝ^{m}$-valued random vectors ($m, k, q \ge 1$), $h : ℝ^{m} \to ℝ^{k}$ is Borel measurable with $𝔼\Vert h(Y)\Vert^{2} \lt \infty$, and $g : U \to ℝ^{q}$ (extended Borel-measurably outside the open neighborhood $U \subseteq ℝ^{k}$ of $\mu := 𝔼[h(Y)]$) has continuous transposed Jacobian $𝑮(u) = \frac{\partial}{\partial u}g(u)^{\prime} \in ℝ^{k \times q}$ on $U$—or, more generally, is Fréchet differentiable at $\mu \in U$ (differentiability at $\mu$ cannot be weakened to Lipschitz continuity: for $Y _ {i} \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{N}(0, 1)$, $h(y) = y$ so $\mu = 0$, and $g(u) = \vert u\vert$, $\sqrt{n}(\widehat{\theta} - \theta) = \vert\sqrt{n}\bar{Y}\vert \sim \vert\mathrm{N}(0, 1)\vert$ is folded normal rather than centered Gaussian). *Proof* (cf. `hansen_2022_probabilitystatistics :: Theorem 8.9`): Set $W _ {i} := h(Y _ {i}) \in ℝ^{k}$ ($i \ge 1$). Because $h$ is Borel measurable and $(Y _ {i}) _ {i \ge 1}$ are i.i.d., $(W _ {i}) _ {i \ge 1}$ are i.i.d. in $ℝ^{k}$ with $𝔼\Vert W _ {1}\Vert^{2} = 𝔼\Vert h(Y)\Vert^{2} \lt \infty$, so $\mu = 𝔼[W _ {1}] \in ℝ^{k}$ and $𝑽 = 𝔼[(W _ {1} - \mu)(W _ {1} - \mu)^{\prime}] \in ℝ^{k \times k}$ are finite ($𝑽 \ge 0$). By `Theorem 6.3`, $\sqrt{n}(\widehat{\mu} - \mu) = \sqrt{n}(\bar{W} - \mu) \xrightarrow{d} \xi \sim \mathrm{N}(0, 𝑽)$. Applying `Theorem 6.8` (equation (6.5)) to $g$ at $\mu$ yields $\sqrt{n}(\widehat{\theta} - \theta) = \sqrt{n}(g(\widehat{\mu}) - g(\mu)) \xrightarrow{d} \mathrm{N}(0, 𝑮^{\prime}𝑽𝑮) = \mathrm{N}(0, 𝑽 _ {\theta})$, where $𝑽 _ {\theta} \ge 0$ is symmetric positive semidefinite (and strictly positive definite iff $\mathop{\mathrm{rank}}\nolimits(𝑽^{1/2}𝑮) = q$).

**Note.** Section 6.6 Smooth Function Model. Source passage: Ch_06/Ch_06.md, lines 116-122; manuscript p. 159.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch06/AsymptoticReview.lean#L431-L457)
