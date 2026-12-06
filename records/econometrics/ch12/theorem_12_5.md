[Econometrics: records](../README.md) / [`ch12`](README.md)

### Theorem 12.5

**Depends on:** Assumption 12.2, Theorem 12.2, Theorem 12.3, Definition (12.20 plug-in 2SLS estimator of nonlinear parameter), Definition (12.20 delta-method 2SLS covariance matrix estimator), Assumption 7.3

**Regime.** i.i.d. with continuously differentiable r(beta) and full-rank Jacobian; inherited: Assumption 12.2, Assumption 7.3

**Delivers.** asymptotic normality sqrt(n)(theta_hat_2sls - theta) ->\_d N(0, R' V_beta R) and consistency V_hat_theta ->\_p V_theta

**Statement.**
**Theorem 12.5** Under Assumptions 12.2 and 7.3, as $n \rightarrow \infty$,

$$
    \sqrt{n}\left(\widehat{\theta} _ {2 \mathrm{sls}}-\theta\right) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, 𝑽 _ {\theta}\right)
$$

and $\widehat{𝑽} _ {\theta} \xrightarrow[p]{ } 𝑽 _ {\theta}$ where $𝑽 _ {\theta}=𝑹^{\prime} 𝑽 _ {\beta} 𝑹$ and $𝑹=\frac{\partial}{\partial \beta} 𝒓(\beta)^{\prime}$.

**Proof.**
The asymptotic distribution theory follows from Theorems 12.2 and 12.3 and the delta method.

**Note (addendum).** Mathematical completion: Complete step-by-step verification via the multivariate delta method (`Theorem 6.8`; `hansen_2022_probabilitystatistics :: Theorem 8.9`): Under `Assumption 7.3`, let $ℬ(\beta, \delta) \subset ℝ^{k}$ be an open ball around $\beta$ on which $r = (r _ {1}, \dots, r _ {q})^{\prime}$ is $C^{1}$ with $𝑹 := \frac{\partial}{\partial\beta}r(\beta)^{\prime} \in ℝ^{k \times q}$ of full column rank $q$. By `Theorem 12.1`, the event $A _ {n} := \lbrace\widehat{\beta} _ {2\mathrm{sls}} \in ℬ(\beta, \delta)\rbrace$ satisfies $ℙ(A _ {n}) \to 1$. On $A _ {n}$, convexity of $ℬ(\beta, \delta)$ and the scalar Mean Value Theorem applied to each coordinate $m \in \lbrace1, \dots, q\rbrace$ along the segment between $\beta$ and $\widehat{\beta} _ {2\mathrm{sls}}$ yield $\widetilde{\beta}^{(m)} = \beta + t _ {n,m}(\widehat{\beta} _ {2\mathrm{sls}} - \beta)$ ($t _ {n,m} \in [0, 1]$) such that $r _ {m}(\widehat{\beta} _ {2\mathrm{sls}}) - r _ {m}(\beta) = \nabla r _ {m}(\widetilde{\beta}^{(m)})^{\prime}(\widehat{\beta} _ {2\mathrm{sls}} - \beta)$. Stacking rows into $\widetilde{𝑹} _ {n} := [\nabla r _ {1}(\widetilde{\beta}^{(1)}), \dots, \nabla r _ {q}(\widetilde{\beta}^{(q)})] \in ℝ^{k \times q}$, since $\Vert\widetilde{\beta}^{(m)} - \beta\Vert \le \Vert\widehat{\beta} _ {2\mathrm{sls}} - \beta\Vert \xrightarrow{p} 0$ and $\nabla r _ {m}$ is continuous at $\beta$, `Theorem 6.6` gives $\widetilde{𝑹} _ {n} \xrightarrow{p} 𝑹$ and $\widehat{𝑹} = \frac{\partial}{\partial\beta}r(\widehat{\beta} _ {2\mathrm{sls}})^{\prime} \xrightarrow{p} 𝑹$. Combining $\sqrt{n}(\widehat{\beta} _ {2\mathrm{sls}} - \beta) \xrightarrow{d} \mathrm{N}(0, 𝑽 _ {\beta})$ (`Theorem 12.2`) with $\widetilde{𝑹} _ {n} \xrightarrow{p} 𝑹$ via Slutsky's theorem (`Theorem 6.7`) yields $\sqrt{n}(\widehat{\theta} _ {2\mathrm{sls}} - \theta) = \widetilde{𝑹} _ {n}^{\prime}\sqrt{n}(\widehat{\beta} _ {2\mathrm{sls}} - \beta) + o _ {p}(1) \xrightarrow{d} 𝑹^{\prime}\mathrm{N}(0, 𝑽 _ {\beta}) = \mathrm{N}(0, 𝑹^{\prime}𝑽 _ {\beta}𝑹)$. Likewise, combining $\widehat{𝑽} _ {\beta} \xrightarrow{p} 𝑽 _ {\beta}$ (`Theorem 12.3`) and $\widehat{𝑹} \xrightarrow{p} 𝑹$ via `Theorem 6.6` gives $\widehat{𝑽} _ {\theta} = \widehat{𝑹}^{\prime}\widehat{𝑽} _ {\beta}\widehat{𝑹} \xrightarrow{p} 𝑽 _ {\theta}$, where $𝑽 _ {\theta} = 𝑹^{\prime}𝑽 _ {\beta}𝑹 \gt 0$ (`Theorem A.4`) because $𝑽 _ {\beta} \gt 0$ and $\mathop{\mathrm{rank}}\nolimits(𝑹) = q$. Dropping $\mathop{\mathrm{rank}}\nolimits(𝑹) = q$ makes $𝑽 _ {\theta}$ singular: for $k = q = 1$ and $r(b) = (b - \beta)^{2}$, $𝑹 = 0$ gives $\sqrt{n}(\widehat{\theta} _ {2\mathrm{sls}} - \theta) \xrightarrow{p} 0$ while $n\widehat{\theta} _ {2\mathrm{sls}} \xrightarrow{d} V _ {\beta}\chi _ {1}^{2}$ is non-normal.

**Note.** The one-sentence delta-method invocation of Theorems 12.2 and 12.3 immediately precedes the theorem box. Section 12.20 Functions of Parameters. Source passage: Ch_12/Ch_12.md, lines 1305-1311; proof lines 1303-1303; manuscript p. 358.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch12/TwoSLSAndAsymptotics.lean#L5561-L5612)
