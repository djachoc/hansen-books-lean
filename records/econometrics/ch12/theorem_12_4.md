[Econometrics: records](../README.md) / [`ch12`](README.md)

### Theorem 12.4

**Depends on:** Assumption 12.1, Theorem 12.1, Definition (12.20 plug-in 2SLS estimator of nonlinear parameter), Assumption 7.3

**Regime.** i.i.d. with continuous transformation r(beta); inherited: Assumption 12.1, Assumption 7.3

**Delivers.** consistency theta_hat_2sls = r(beta_hat_2sls) ->\_p theta = r(beta)

**Statement.**
**Theorem 12.4** Under Assumptions 12.1 and 7.3, as $n \rightarrow \infty, \widehat{\theta} _ {2 \mathrm{sls}} \xrightarrow[p]{ } \theta$.

**Proof.**
Consistency follows from Theorem 12.1 and the continuous mapping theorem.

**Note (addendum).** Mathematical completion: Recall from Chapter 7 that `Assumption 7.3` postulates that $r : ℝ^{k} \to ℝ^{q}$ is continuously differentiable in a neighborhood $𝒩$ of the true $\beta$ and $\mathop{\mathrm{rank}}\nolimits(\frac{\partial}{\partial\beta}r(\beta)^{\prime}) = q$ ($1 \le q \le k$). For consistency $\widehat{\theta} _ {2\mathrm{sls}} = r(\widehat{\beta} _ {2\mathrm{sls}}) \xrightarrow{p} r(\beta) = \theta$ alone, neither differentiability nor the rank condition in `Assumption 7.3` is needed: continuity of $r$ at the single deterministic point $\beta \in ℝ^{k}$ suffices! Indeed, by `Theorem 12.1`, $\widehat{\beta} _ {2\mathrm{sls}} \xrightarrow{p} \beta$, and for any ${\varepsilon \gt 0}$ continuity of $r$ at $\beta$ provides ${\delta \gt 0}$ such that $\Vert b - \beta\Vert \lt \delta \implies \Vert r(b) - r(\beta)\Vert \lt \varepsilon$, hence $ℙ(\Vert\widehat{\theta} _ {2\mathrm{sls}} - \theta\Vert \ge \varepsilon) \le ℙ(\Vert\widehat{\beta} _ {2\mathrm{sls}} - \beta\Vert \ge \delta) \to 0$ (`Theorem 6.6`; `hansen_2022_probabilitystatistics :: Result (8.2 convergence to a constant)`). Dropping continuity at $\beta$ falsifies `Theorem 12.4`: for $k = q = 1$ and $r(b) := \mathbb{1}\lbrace b \gt \beta\rbrace$ under `Assumption 12.2`, $ℙ(\widehat{\theta} _ {2\mathrm{sls}} = 1) \to 1/2$ rather than $r(\beta) = 0$.

**Note.** The one-sentence proof by Theorem 12.1 and the continuous mapping theorem immediately precedes the theorem box. Section 12.20 Functions of Parameters. Source passage: Ch_12/Ch_12.md, lines 1290-1290; proof lines 1288-1288; manuscript p. 358.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch12/TwoSLSAndAsymptotics.lean#L5495-L5506)
