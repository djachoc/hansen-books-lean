[Econometrics: records](../README.md) / [`ch11`](README.md)

### Assumption 11.1

**Depends on:** Definition (11.14 approximate factor model and least squares estimator)

**Regime.** Approximate factor model in the high-dimensional limit k -> infty with bounded idiosyncratic largest eigenvalue and diverging factor-loading minimum eigenvalue.

**Statement.**
**Assumption 11.1** As $k \rightarrow \infty$

1. $\lambda _ {\text {max }}(\Psi) \leq B\lt\infty$.
2. $\lambda _ {\text {min }}\left(\Lambda^{\prime} \Lambda\right) \rightarrow \infty$ as $k \rightarrow \infty$.

**Note (addendum).** Mathematical completion: Formalize `Assumption 11.1` as an indexed sequence of models $(X _ {(k)}, \Lambda _ {(k)}, \Psi _ {(k)}) _ {k \gt r}$ with fixed factor count $r \ge 1$, $\Lambda _ {(k)} \in ℝ^{k \times r}$, and symmetric $\Psi _ {(k)} = 𝔼[u _ {(k)}u _ {(k)}^{\prime}] \ge 0$: Condition 1 ($\sup _ {k \gt r}\lambda _ {\max}(\Psi _ {(k)}) \le B \lt \infty$) accommodates weak cross-sectional error correlation (for instance $\sup _ {k}\max _ {1 \le j \le k}\sum _ {\ell=1}^{k}\vert\Psi _ {(k),j\ell}\vert \le B$ suffices by Gershgorin's disc theorem, Horn and Johnson (2012, Theorem 6.1.1); Chamberlain and Rothschild (1983)), while Condition 2 ($\lim _ {k \to \infty}\lambda _ {\min}(\Lambda _ {(k)}^{\prime}\Lambda _ {(k)}) = +\infty$, with $\lambda _ {\min}(\Lambda _ {(k)}^{\prime}\Lambda _ {(k)}) \asymp k$ under pervasive strong factors $k^{-1}\Lambda _ {(k)}^{\prime}\Lambda _ {(k)} \to \boldsymbol{\Sigma} _ {\Lambda} \gt 0$) forces $\mathop{\mathrm{rank}}\nolimits(\Lambda _ {(k)}) = r$ for all sufficiently large $k$ and, by Weyl's inequality (Horn and Johnson (2012, Corollary 4.3.15)), separates the $r$ spiked eigenvalues $\lambda _ {r}(\Sigma _ {(k)}) \ge \lambda _ {\min}(\Lambda _ {(k)}^{\prime}\Lambda _ {(k)}) \to \infty$ of $\Sigma _ {(k)} = \Lambda _ {(k)}\Lambda _ {(k)}^{\prime} + \Psi _ {(k)}$ from the bounded bulk $\lambda _ {r+1}(\Sigma _ {(k)}) \le \lambda _ {\max}(\Psi _ {(k)}) \le B$.

**Note.** Here lambda_min(A) and lambda_max(A) denote the smallest and largest eigenvalues of a positive semi-definite matrix A. Section 11.14 Approximate Factor Models. Source passage: Ch_11/Ch_11.md, lines 990-993; manuscript p. 326.

**Note (references).** (1) Chamberlain, Gary and Michael Rothschild (1983): “Arbitrage, factor structure, and mean-variance analysis on large asset markets,” *Econometrica*, 51, 1281-1304. · [DOI 10.2307/1912275](https://doi.org/10.2307/1912275) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch11/RRRPrincipalComponentsAndWishart.lean#L3601-L3614)
