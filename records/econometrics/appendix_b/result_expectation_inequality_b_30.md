[Econometrics: records](../README.md) / [`appendix_b`](README.md)

### Result (Expectation Inequality B.30)

**Depends on:** hansen_2022_probabilitystatistics :: Theorem 2.10

**Regime.** random vector Y in R^m with E&#124;&#124;Y&#124;&#124; < infty

**Delivers.** norm of expectation bound &#124;&#124;E[Y]&#124;&#124; <= E&#124;&#124;Y&#124;&#124;

**Statement.**
**Expectation Inequality**. For any random vector $Y \in ℝ^{m}$ with $𝔼\Vert Y\Vert\lt\infty$,

$$
    \Vert 𝔼[Y]\Vert \leq 𝔼\Vert Y\Vert . \qquad (\text{B.30})
$$

**Proof.** Not proved in source. The book says: "See Probability and Statistics for Economists, Theorem 2.10."

**Note (addendum).** Mathematical completion (omitted proof of vector expectation triangle inequality): Assume $m \ge 1$ and $Y : (\Omega, ℱ, ℙ) \to ℝ^{m}$ is Borel measurable with $𝔼\Vert Y\Vert \lt \infty$ (so every coordinate satisfies $𝔼\vert Y _ {j}\vert \le 𝔼\Vert Y\Vert \lt \infty$ and $𝔼[Y] = (𝔼[Y _ {1}], \dots, 𝔼[Y _ {m}])^{\prime} \in ℝ^{m}$ is finite; `norm_integral_le_integral_norm` in `Mathlib`, cf. `hansen_2022_probabilitystatistics :: Theorem 2.10`). *Proof*: Either apply `Result (Jensen's Inequality B.27)` to the convex Euclidean norm $g(𝒚) := \Vert 𝒚\Vert$ on $ℝ^{m}$ (`Result (Triangle Inequality B.14)` gives $\Vert\alpha 𝒚 _ {1} + (1-\alpha)𝒚 _ {2}\Vert \le \alpha\Vert 𝒚 _ {1}\Vert + (1-\alpha)\Vert 𝒚 _ {2}\Vert$), or argue directly from `Result (Schwarz Inequality B.12)`: if $\boldsymbol{\mu} := 𝔼[Y] = 𝟎$ then $\Vert\boldsymbol{\mu}\Vert = 0 \le 𝔼\Vert Y\Vert$, and if $\boldsymbol{\mu} \ne 𝟎$ then setting $𝒖 := \boldsymbol{\mu}/\Vert\boldsymbol{\mu}\Vert$ ($\Vert 𝒖\Vert = 1$) gives $\Vert 𝔼[Y]\Vert = 𝒖^{\prime}𝔼[Y] = 𝔼[𝒖^{\prime}Y] \le 𝔼[\Vert 𝒖\Vert\thinspace\Vert Y\Vert] = 𝔼\Vert Y\Vert$ (with equality iff $Y = c𝒖$ $ℙ$-a.s. for a scalar random variable $c \ge 0$). The inequality holds for any random matrix $Y \in ℝ^{m \times n}$ under either the spectral or Frobenius norm (by the first argument, every norm being convex), and the equality characterization carries over to the Frobenius norm but not to the spectral norm: $Y = \mathop{\mathrm{diag}}\nolimits(1, 0)$ or $Y = 𝑰 _ {2}$ with probability ${1}/2$ each gives $\Vert 𝔼[Y]\Vert = \Vert\mathop{\mathrm{diag}}\nolimits(1, 1/2)\Vert = 1 = 𝔼\Vert Y\Vert$, although $Y$ is not a.s. a nonnegative multiple of one fixed matrix.

**Note.** Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 199-203; manuscript p. 982.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L1460-L1466)
