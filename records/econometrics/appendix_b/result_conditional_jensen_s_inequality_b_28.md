[Econometrics: records](../README.md) / [`appendix_b`](README.md)

### Result (Conditional Jensen's Inequality B.28)

**Depends on:** Result (Jensen's Inequality B.27)

**Regime.** random vectors (Y, X) in R^m x R^k with E&#124;&#124;Y&#124;&#124; < infty and E&#124;&#124;g(Y)&#124;&#124; < infty; convex (or concave) function g: R^m -> R

**Delivers.** conditional Jensen's inequality g(E[Y &#124; X]) <= E[g(Y) &#124; X] (reversed for concave g)

**Statement.**
**Conditional Jensen's Inequality**. If $g(x): ℝ^{m} \rightarrow ℝ$ is convex, then for any random variables $(Y, X) \in ℝ^{m} \times ℝ^{k}$ for which $𝔼\Vert Y\Vert\lt\infty$ and $𝔼\Vert g(Y)\Vert\lt\infty$,

$$
    g(𝔼[Y \mid X]) \leq 𝔼[g(Y) \mid X] . \qquad (\text{B.28})
$$

If $g(x)$ is concave the inequality is reversed.

**Proof.**
**Proof of Conditional Jensen's Inequality (B.28)**. Apply Jensen's inequality to the conditional distribution.

**Note (addendum).** Mathematical completion (rigorous $\text{sub-}\sigma$-field proof): Let $Y : (\Omega, ℱ, ℙ) \to ℝ^{m}$ ($m \ge 1$) and $X$ (or any $\text{sub-}\sigma$-field $𝒢 := \sigma(X) \subseteq ℱ$) satisfy $𝔼\Vert Y\Vert \lt \infty$ and $𝔼\vert g(Y)\vert \lt \infty$ (reading $\vert g(Y)\vert$ for the printed $\Vert g(Y)\Vert$ since $g : ℝ^{m} \to ℝ$ is scalar-valued), where $g : ℝ^{m} \to ℝ$ is convex; then (B.28) holds $ℙ$-almost surely (cf. `hansen_2022_probabilitystatistics :: Theorem 4.13` and Davidson (1994, Theorem 10.18)). Because the printed 1-line appeal to a conditional distribution requires justifying regular conditional probabilities or bypassing them, here is a direct measure-theoretic proof valid for any $\text{sub-}\sigma$-field $𝒢 \subseteq ℱ$: let $\lbrace\boldsymbol{\mu} _ {k}\rbrace _ {k=1}^{\infty} = ℚ^{m}$ be a countable dense subset of $ℝ^{m}$. By the supporting-hyperplane construction in `Result (Jensen's Inequality B.27)`, for each $k \ge 1$ there exists $𝒃 _ {k} \in ℝ^{m}$ such that $g(𝒚) \ge \ell _ {k}(𝒚) := g(\boldsymbol{\mu} _ {k}) + 𝒃 _ {k}^{\prime}(𝒚 - \boldsymbol{\mu} _ {k})$ for all $𝒚 \in ℝ^{m}$; moreover, for any $𝒚 \in ℝ^{m}$, choosing $\boldsymbol{\mu} _ {k _ {j}} \to 𝒚$ and noting that subgradients $𝒃 _ {k _ {j}}$ are locally bounded on compact neighborhoods of $𝒚$ ($\Vert 𝒃 _ {k _ {j}}\Vert \le \delta^{-1}\sup _ {\Vert 𝒛-𝒚\Vert\le 2\delta}\vert g(𝒛) - g(\boldsymbol{\mu} _ {k _ {j}})\vert$) gives $\lim _ {j \to \infty} \ell _ {k _ {j}}(𝒚) = g(𝒚)$, whence $g(𝒚) = \sup _ {k \ge 1} \ell _ {k}(𝒚)$ for every $𝒚 \in ℝ^{m}$. By linearity and $ℙ$-a.s. monotonicity of conditional expectation (`MeasureTheory.condExp_mono` in `Mathlib`), for each $k \ge 1$ there is a $ℙ$-null set $N _ {k}$ outside which $𝔼[g(Y) \mid 𝒢] \ge 𝔼[\ell _ {k}(Y) \mid 𝒢] = g(\boldsymbol{\mu} _ {k}) + 𝒃 _ {k}^{\prime}(𝔼[Y \mid 𝒢] - \boldsymbol{\mu} _ {k}) = \ell _ {k}(𝔼[Y \mid 𝒢])$. Outside the countable union $N := \bigcup _ {k=1}^{\infty} N _ {k}$ ($ℙ[N] = 0$), taking $\sup _ {k \ge 1}$ yields $𝔼[g(Y) \mid 𝒢] \ge \sup _ {k \ge 1} \ell _ {k}(𝔼[Y \mid 𝒢]) = g(𝔼[Y \mid 𝒢])$, i.e., $g(𝔼[Y \mid X]) \le 𝔼[g(Y) \mid X]$ $ℙ$-a.s.

**Note.** Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 185-191; proof lines 524-524; manuscript p. 982.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L1351-L1367)
