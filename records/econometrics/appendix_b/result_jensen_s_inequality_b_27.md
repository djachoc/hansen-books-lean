[Econometrics: records](../README.md) / [`appendix_b`](README.md)

### Result (Jensen's Inequality B.27)

**Depends on:** hansen_2022_probabilitystatistics :: Theorem 2.9

**Regime.** random vector X with E&#124;&#124;X&#124;&#124; < infty and E&#124;g(X)&#124; < infty; convex (or concave) function g: R^m -> R

**Delivers.** Jensen's inequality g(E[X]) <= E[g(X)] (reversed for concave g)

**Statement.**
**Jensen's Inequality**. If $g(x): ℝ^{m} \rightarrow ℝ$ is convex, then for any random vector $X \in ℝ^{k}$ for which $𝔼\Vert X\Vert\lt\infty$ and $𝔼\vert g(X)\vert\lt\infty$,

$$
    g(𝔼[X]) \leq 𝔼[g(X)] . \qquad (\text{B.27})
$$

If $g(\cdot)$ is concave the inequality is reversed.

**Proof.** Not proved in source. The book says: "See Probability and Statistics for Economists, Theorem 2.9."

**Note (printed slip).** The statement prints $\text{'}X \in ℝ^k$' while $g(x) : ℝ^m \to ℝ$ is evaluated at $X$; read $\text{'}X \in ℝ^m$'.

**Note (addendum).** Mathematical completion (integrability hypotheses and omitted proof on $ℝ^{m}$): Let $m \ge 1$, let $X : (\Omega, ℱ, ℙ) \to ℝ^{m}$ be Borel measurable with $𝔼\Vert X\Vert \lt \infty$ (so $\boldsymbol{\mu} := 𝔼[X] \in ℝ^{m}$ exists), and let $g : ℝ^{m} \to ℝ$ be convex (`ConvexOn.map_integral_le` in `Mathlib`; cf. `hansen_2022_probabilitystatistics :: Theorem 2.9` and Davidson (1994, Theorem 9.12)). Every finite-valued convex function on all of $ℝ^{m}$ is automatically continuous on $ℝ^{m}$ (hence Borel measurable): on any cube $[-\delta, \delta]^{m}$, expressing $𝒚$ as a convex combination of the $2^{m}$ vertices bounds $g$ above by $M _ {\delta} := \max _ {𝒗 \in \lbrace-\delta, \delta\rbrace^{m}} g(\boldsymbol{\mu} + 𝒗)$, and convexity along rays through $\boldsymbol{\mu}$ yields $\vert g(𝒚) - g(\boldsymbol{\mu})\vert \le (M _ {\delta} - g(\boldsymbol{\mu}))\delta^{-1}\Vert 𝒚 - \boldsymbol{\mu}\Vert _ {\infty}$ for $\Vert 𝒚 - \boldsymbol{\mu}\Vert _ {\infty} \le \delta$. Moreover, in $[-\infty, \infty]$, $g(X)$ always has a well-defined expectation in $(-\infty, \infty]$ with $𝔼[g(X)^{-}] \lt \infty$ (though `Mathlib`'s Bochner integral additionally requires $𝔼\vert g(X)\vert \lt \infty$, since `integral` returns ${0}$ on non-integrable functions: for $g(x) = e^{x}$ and $X$ with density $e^{-\vert x\vert}/2$, $𝔼[X] = 0$ and $g(0) = 1$, while $𝔼[e^{X}] = +\infty$). *Proof*: Because $g$ is continuous and convex on $ℝ^{m}$, its epigraph $E := \lbrace(𝒙, t) \in ℝ^{m} \times ℝ : t \ge g(𝒙)\rbrace$ is nonempty, closed, and convex in $ℝ^{m+1}$. For $𝒑 _ {0} := (\boldsymbol{\mu}, g(\boldsymbol{\mu}) - 1) \notin E$, let $𝒒 = (𝒙 _ {0}, t _ {0}) \in E$ minimize $\Vert 𝒛 - 𝒑 _ {0}\Vert$ over $𝒛 \in E$ (attained on a closed ball intersect $E$); for every $𝒛 \in E$ and $\alpha \in (0, 1)$, $\Vert 𝒒 + \alpha(𝒛 - 𝒒) - 𝒑 _ {0}\Vert^{2} \ge \Vert 𝒒 - 𝒑 _ {0}\Vert^{2}$ gives $(𝒒 - 𝒑 _ {0})^{\prime}(𝒛 - 𝒒) \ge 0$. Writing $𝒒 - 𝒑 _ {0} = (𝒗, \gamma)$ with $𝒗 \in ℝ^{m}$ and $\gamma = t _ {0} - g(\boldsymbol{\mu}) + 1 \in ℝ$, evaluating at $𝒛 = (𝒙 _ {0}, t _ {0} + 1) \in E$ gives ${\gamma \ge 0}$; if $\gamma = 0$, then $𝒗 \ne 𝟎$ and $𝒗^{\prime}(𝒙 - 𝒙 _ {0}) \ge 0$ for all $(𝒙, g(𝒙)) \in E$ ($𝒙 \in ℝ^{m}$), failing at $𝒙 = 𝒙 _ {0} - 𝒗$. Thus ${\gamma \gt 0}$; setting $𝒃 := -𝒗/\gamma \in ℝ^{m}$ and evaluating at $𝒛 = (𝒙, g(𝒙)) \in E$ gives $g(𝒙) \ge t _ {0} + 𝒃^{\prime}(𝒙 - 𝒙 _ {0})$ for all $𝒙 \in ℝ^{m}$, while $0 \lt \Vert 𝒒 - 𝒑 _ {0}\Vert^{2} \le \Vert(\boldsymbol{\mu}, g(\boldsymbol{\mu})) - 𝒑 _ {0}\Vert^{2} = 1$ only bounds $\Vert 𝒒 - 𝒑 _ {0}\Vert$, so this hyperplane passes through $𝒒$ but need not touch the graph of $g$ at $\boldsymbol{\mu}$; repeating for $𝒑 _ {k} := (\boldsymbol{\mu}, g(\boldsymbol{\mu}) - k^{-1})$ ($k \ge 1$) produces unit normals $(𝒖 _ {k}, \gamma _ {k})$ on the compact sphere $𝕊^{m}$ with $\gamma _ {k} \gt 0$, passing to a convergent subsequence $(𝒖 _ {k _ {j}}, \gamma _ {k _ {j}}) \to (𝒖 _ {\ast}, \gamma _ {\ast})$ yields $𝒖 _ {\ast}^{\prime}(𝒙 - \boldsymbol{\mu}) + \gamma _ {\ast}(g(𝒙) - g(\boldsymbol{\mu})) \ge 0$ for all $𝒙 \in ℝ^{m}$ with $\gamma _ {\ast} \gt 0$ (again since $\mathop{\mathrm{dom}}\nolimits(g) = ℝ^{m}$), and setting $𝒃 _ {\ast} := -𝒖 _ {\ast}/\gamma _ {\ast} \in ℝ^{m}$ gives the exact supporting hyperplane $g(𝒙) \ge g(\boldsymbol{\mu}) + 𝒃 _ {\ast}^{\prime}(𝒙 - \boldsymbol{\mu})$ for all $𝒙 \in ℝ^{m}$. Substituting $𝒙 = X$ shows $g(X)^{-} \le (\vert g(\boldsymbol{\mu})\vert + \Vert 𝒃 _ {\ast}\Vert\thinspace\Vert X - \boldsymbol{\mu}\Vert) \in L^{1}(ℙ)$ and $g(X) \ge g(\boldsymbol{\mu}) + 𝒃 _ {\ast}^{\prime}(X - \boldsymbol{\mu})$, so taking expectations yields $𝔼[g(X)] \ge g(\boldsymbol{\mu}) + 𝒃 _ {\ast}^{\prime}(𝔼[X] - \boldsymbol{\mu}) = g(𝔼[X])$. If $g$ is strictly convex and $𝔼\vert g(X)\vert \lt \infty$, equality holds iff $X = 𝔼[X]$ $ℙ$-a.s.; for concave $g$, apply (B.27) to $-g$.

**Note.** Section B.4 Probability Inequalities. Source passage: Appendix_B/Appendix_B.md, lines 177-183; manuscript p. 982.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L1317-L1327). Also: [`result_jensen_s_inequality_b_2_strict_eq_iff`](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L1329-L1349)
