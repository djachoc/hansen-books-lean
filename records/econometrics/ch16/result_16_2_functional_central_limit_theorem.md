[Econometrics: records](../README.md) / [`ch16`](README.md)

### Result (16.2 Functional Central Limit Theorem)

**Depends on:** Definition (16.2 partial sum process), Definition (16.2 uniform metric), hansen_2022_probabilitystatistics :: Definition 18.6, hansen_2022_probabilitystatistics :: Definition 18.7, hansen_2022_probabilitystatistics :: Theorem 18.3

**Regime.** Sequence of random functions $S _ n(r)$ on $r \in [0, 1]$ equipped with the uniform metric.

**Delivers.** Sufficient conditions (convergence of finite-dimensional distributions and asymptotic equicontinuity) for functional weak convergence $S _ n(r) \xrightarrow{d} S(r)$ over $r \in [0, 1]$.

**Statement.**
The **Functional Central Limit Theorem** (Theorem 18.9 of *Probability and Statistics for Economists*) states that $S _ {n}(r) \xrightarrow[d]{ } S(r)$ as a function over $r \in[0,1]$ if two conditions hold:

1. The limit distributions of $S _ {n}(r)$ coincide with those of $S(r)$.
2. $S _ {n}(r)$ is asymptotically equicontinuous.

The first condition means that for any fixed $r _ {1}, \ldots, r _ {m},\left(S _ {n}\left(r _ {1}\right), \ldots, S _ {n}\left(r _ {m}\right)\right) \xrightarrow[d]{ }\left(S\left(r _ {1}\right), \ldots, S\left(r _ {m}\right)\right)$. The second condition is technical but essentially requires that $S _ {n}(r)$ is approximately continuous with respect to the uniform metric in large samples.

**Proof.** Not proved in source. The book cites Theorem 18.9 of Probability and Statistics for Economists.

**Note (printed slip).** The citation prints 'Theorem 18.9 of Probability and Statistics for Economists'; in that companion volume the Functional Central Limit Theorem is Theorem 18.3 (as cited in the proof of Theorem 16.1), whereas Theorem 18.9 is the Kolmogorov-Smirnov limit corollary.

**Note (addendum).** Mathematical completion (omitted proof of FCLT criterion): Let $S _ {n}$ be a sequence of maps from $(\Omega, ℱ, ℙ)$ into $\ell^{\infty}([0, 1]; ℝ^{m})$ under the uniform metric $\rho$, and let $S$ be a tight Borel-measurable process taking values in $C([0, 1]; ℝ^{m})$ almost surely (note that condition 1 requires joint convergence $(S _ {n}(r _ {1}), \dots, S _ {n}(r _ {k})) \xrightarrow{d} (S(r _ {1}), \dots, S(r _ {k}))$ for every finite $k \ge 1$ and $r _ {1}, \dots, r _ {k} \in [0, 1]$, where $k$ need not equal the state dimension $m$). By `hansen_2022_probabilitystatistics :: Theorem 18.3` (van der Vaart and Wellner (1996, Theorem 1.5.4 and Theorem 1.5.7)), total boundedness of $([0, 1], \vert\cdot\vert)$ plus stochastic asymptotic equicontinuity—for every ${\eta, \epsilon \gt 0}$ there exists ${\delta \gt 0}$ such that $\limsup _ {n \to \infty} ℙ^{\ast}(\sup _ {\vert r _ {1} - r _ {2}\vert \le \delta}\Vert S _ {n}(r _ {1}) - S _ {n}(r _ {2})\Vert \gt \eta) \le \epsilon$ (`hansen_2022_probabilitystatistics :: Definition 18.7`)—makes the laws of $S _ {n}$ asymptotically tight in $\ell^{\infty}([0, 1]; ℝ^{m})$ via finite $\delta$-net approximation $S _ {n}^{(\delta)}(r) := S _ {n}(\lfloor r/\delta \rfloor \delta)$. Every subsequence has a further subsequence converging weakly to a tight Borel limit concentrated on $C([0, 1]; ℝ^{m})$, and since finite-dimensional projections separate laws on $C([0, 1]; ℝ^{m})$ by a $\pi\text{-}\lambda$ argument, condition 1 uniquely pins down the limit law as that of $S$, yielding $S _ {n} \xrightarrow{d} S$ in $(\ell^{\infty}([0, 1]; ℝ^{m}), \rho)$. Finite-dimensional convergence alone is insufficient: deterministic spikes $S _ {n}(r) = \max(0, 1 - n\vert r - 1/(2n)\vert \cdot 2n)$ on $[1/(4n), 3/(4n)]$ satisfy $S _ {n}(r) \to 0$ pointwise for every $r \in [0, 1]$, yet $\sup _ {0 \le r \le 1}\vert S _ {n}(r)\vert = 1 \not\to 0$ because asymptotic equicontinuity fails.

**Note.** Section 16.2 Partial Sum Process and Functional Convergence. Source passage: Ch_16/Ch_16.md, lines 43-48; manuscript p. 550.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) van der Vaart, Aad W. and Jon A. Wellner (1996): *Weak Convergence and Empirical Processes*, Springer. · [DOI 10.1007/978-1-4757-2545-2](https://doi.org/10.1007/978-1-4757-2545-2)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch16/FunctionalConvergence.lean#L18-L90)
