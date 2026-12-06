[Econometrics: records](../README.md) / [`ch06`](README.md)

### Theorem 6.9

**Depends on:** Definition (6.6 plug-in estimator), Definition 6.3, Definition 6.1

**Regime.** i.i.d. random vectors, integrable norm of h(Y) and continuity of g at the population moment.

**Delivers.** Consistency of the smooth-function plug-in estimator.

**Statement.**
**Theorem 6.9** If $Y _ {i} \in ℝ^{m}$ are i.i.d., $h(u): ℝ^{m} \rightarrow ℝ^{k}, 𝔼\Vert h(Y)\Vert\lt\infty$, and $g(u)$ : $ℝ^{k} \rightarrow ℝ^{q}$ is continuous at $\mu$, then $\widehat{\theta} \xrightarrow[p]{ } \theta$ as $n \rightarrow \infty$.

**Proof.** Not proved in source. The book says (Section 6.1): "Asymptotic theory is covered in detail in Chapters 7-9 of *Probability and Statistics for Economists*."

**Note (addendum).** Mathematical completion (regularity conditions and omitted proof): Assume $(Y _ {i}) _ {i \ge 1}$ are i.i.d. Borel-measurable $ℝ^{m}$-valued random vectors ($m, k, q \ge 1$), $h : ℝ^{m} \to ℝ^{k}$ is Borel measurable with $𝔼\Vert h(Y)\Vert \lt \infty$, and $g : ℝ^{k} \to ℝ^{q}$ is Borel measurable and continuous at $\mu := 𝔼[h(Y)]$ (if $g$ is initially defined on an open neighborhood $U \subseteq ℝ^{k}$ of $\mu$, extend $g$ Borel-measurably outside $U$; continuity at $\mu$ cannot be omitted, since for $Y _ {i} \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{N}(0, 1)$, $h(y) = y$, and $g(u) = \mathbb{1}\lbrace u \gt 0\rbrace$, $\widehat{\theta} = \mathbb{1}\lbrace\bar{Y} \gt 0\rbrace \sim \mathrm{Bernoulli}(1/2) \overset{p\rule[-0.5ex]{0pt}{0pt}}{\nrightarrow} 0 = \theta$). *Proof* (cf. `hansen_2022_probabilitystatistics :: Theorem 7.8`): By `Theorem 6.2`, $\widehat{\mu} = n^{-1}\sum _ {i=1}^{n} h(Y _ {i}) \xrightarrow{p} \mu = 𝔼[h(Y)]$ as $n \to \infty$. Since $\mu \in ℝ^{k}$ is deterministic and $g$ is Borel measurable and continuous at $\mu$, `Theorem 6.6` applied to $\widehat{\mu} \xrightarrow{p} \mu$ yields $\widehat{\theta} = g(\widehat{\mu}) \xrightarrow{p} g(\mu) = \theta$, establishing consistency under `Definition 6.3`.

**Note.** Section 6.6 Smooth Function Model. Source passage: Ch_06/Ch_06.md, lines 114-114; manuscript p. 159.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch06/AsymptoticReview.lean#L415-L429)
