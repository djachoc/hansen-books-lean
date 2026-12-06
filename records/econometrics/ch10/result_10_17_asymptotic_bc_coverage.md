[Econometrics: records](../README.md) / [`ch10`](README.md)

### Result (10.17 asymptotic BC coverage)

**Depends on:** Theorem 10.13, Definition (10.17 bias-corrected percentile interval)

**Regime.** Common continuous symmetric limit; inherited: Theorem 10.13.

**Delivers.** Asymptotic nominal coverage of the BC interval.

**Statement.**
Furthermore, under the assumptions of Theorem 10.13, the BC interval has asymptotic coverage probability $1-\alpha$,
since the bias correction is asymptotically negligible.

**Proof.**
since the bias correction is asymptotically negligible.

**Note (addendum).** Mathematical completion (valid proof of `Result (10.17 asymptotic BC coverage)`): Supplying the full proof under the hypotheses of `Theorem 10.13` (with $F _ \xi$ continuous, symmetric around ${0}$, and strictly increasing at $\xi _ {\alpha/2}$ and $\xi _ {1-\alpha/2}$ (as in `Theorem 10.13`; nothing more is needed), and $B = B _ n \to \infty$): first, continuity and symmetry $F _ \xi(-x) = 1 - F _ \xi(x)$ at $x = 0$ imply $F _ \xi(0) = 1/2$; by (10.19) at the continuity point ${0}$ and conditional DKW (Massart (1990, Theorem 1)), $p^\ast = \frac{1}{B}\sum _ {b=1}^B \mathbb{1}\lbrace a _ n(\widehat{\theta} _ b^\ast - \widehat{\theta}) \le 0\rbrace = G _ n^\ast(0) + O _ {p^\ast}(B^{-1/2}) \xrightarrow{p^\ast} F _ \xi(0) = 1/2$. By `Theorem 10.3` applied to the continuous function $p \mapsto \Phi(z _ \beta + 2\Phi^{-1}(p))$ on $(0, 1)$, $z _ 0^\ast = \Phi^{-1}(p^\ast) \xrightarrow{p^\ast} \Phi^{-1}(1/2) = 0$, whence $x _ n^\ast(\beta) = \Phi(z _ \beta + 2 z _ 0^\ast) \xrightarrow{p^\ast} \Phi(z _ \beta) = \beta$ for both $\beta = \alpha/2$ and $\beta = 1 - \alpha/2$. Next, for any ${\epsilon \gt 0}$, strict increase at $\xi _ \beta$ gives $F _ \xi(\xi _ \beta - \epsilon) \lt \beta \lt F _ \xi(\xi _ \beta + \epsilon)$, so choose ${\delta \gt 0}$ with $F _ \xi(\xi _ \beta - \epsilon) \lt \beta - 2\delta \lt \beta + 2\delta \lt F _ \xi(\xi _ \beta + \epsilon)$; on the high-probability event $\lbrace\vert x _ n^\ast(\beta) - \beta\vert \lt \delta,\thinspace \vert G _ n^\ast(\xi _ \beta \pm \epsilon) - F _ \xi(\xi _ \beta \pm \epsilon)\vert \lt \delta,\thinspace \sup _ u \vert\widehat{G} _ {n,B}^\ast(u) - G _ n^\ast(u)\vert \lt \delta\rbrace$, monotonicity of quantiles gives $\xi _ \beta - \epsilon \le a _ n(q _ {x _ n^\ast(\beta)}^\ast - \widehat{\theta}) \le \xi _ \beta + \epsilon$, proving $a _ n(q _ {x _ n^\ast(\alpha/2)}^\ast - \widehat{\theta}) \xrightarrow{p^\ast} \xi _ {\alpha/2}$ and $a _ n(q _ {x _ n^\ast(1-\alpha/2)}^\ast - \widehat{\theta}) \xrightarrow{p^\ast} \xi _ {1-\alpha/2}$; repeating the final Slutsky step of `Theorem 10.13` yields $ℙ(\theta \in C^{\mathrm{bc}}) \to F _ \xi(-\xi _ {\alpha/2}) - F _ \xi(-\xi _ {1-\alpha/2}) = 1 - \alpha$.

**Note.** The argument is in the running text on working-copy line 925. Section 10.17 Bias-Corrected Percentile Interval. Source passage: Ch_10/Ch_10.md, lines 924-925; proof lines 925-925; manuscript p. 281.

**Note (references).** (1) Massart, Pascal (1990): “The tight constant in the Dvoretzky-Kiefer-Wolfowitz inequality,” *The Annals of Probability*, 18, 1269-1283. · [DOI 10.1214/aop/1176990746](https://doi.org/10.1214/aop/1176990746)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/CoverageAndRefinements.lean#L1080-L1153)
