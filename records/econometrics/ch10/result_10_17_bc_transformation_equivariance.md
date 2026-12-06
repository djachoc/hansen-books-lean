[Econometrics: records](../README.md) / [`ch10`](README.md)

### Result (10.17 BC transformation equivariance)

**Depends on:** Definition (10.17 bias-corrected percentile interval)

**Regime.** Monotone transformation in the quantile-equivariance argument.

**Delivers.** Transformation-respecting bias-corrected interval.

**Statement.**
An important property of the BC percentile interval is that it is transformation-respecting (like the percentile interval).

**Proof.**
To see this, observe that $p^{\ast}$ is invariant to transformations because it is a probability, and thus $z _ {0}^{\ast}$ and $x(\alpha)$ are invariant. Since the interval is constructed from the $x(\alpha / 2)$ and $x(1-\alpha / 2)$ quantiles, the quantile equivariance property shows that the interval is transformation-respecting.

**Note (addendum).** Mathematical completion (valid proof of `Result (10.17 BC transformation equivariance)`): Let $m : I \to ℝ$ be **strictly increasing and continuous** on an interval $I \subset ℝ$ containing $\lbrace\widehat{\theta}\rbrace \cup \lbrace\widehat{\theta} _ b^\ast\rbrace _ {b=1}^B$ (and assume $0 \lt p^\ast \lt 1$ so $z _ 0^\ast$ is finite). Because a strictly increasing function is order-embedding ($u \le v \iff m(u) \le m(v)$, even when ties $\widehat{\theta} _ b^\ast = \widehat{\theta}$ occur!), every indicator in (10.22) satisfies $\mathbb{1}\lbrace m(\widehat{\theta} _ b^\ast) \le m(\widehat{\theta})\rbrace = \mathbb{1}\lbrace\widehat{\theta} _ b^\ast \le \widehat{\theta}\rbrace$ identically, so $p _ {m(\theta)}^\ast = p _ \theta^\ast$, $z _ {0,m(\theta)}^\ast = \Phi^{-1}(p _ {m(\theta)}^\ast) = z _ {0,\theta}^\ast$, and $x _ {m(\theta)}(\alpha) = x _ \theta(\alpha)$ identically in finite samples; applying `Result (10.8 transformation-respecting percentile interval)` at quantile levels $x(\alpha/2)$ and $x(1 - \alpha/2)$ (with non-interpolated order-statistic or generalized-inverse quantiles) gives $C _ {m(\theta)}^{\mathrm{bc}} = [m(q _ {x(\alpha/2)}^\ast), m(q _ {x(1-\alpha/2)}^\ast)]$. Note that if $m$ is merely *non-decreasing* (with flat segments), ties $m(\widehat{\theta} _ b^\ast) = m(\widehat{\theta})$ can arise when $\widehat{\theta} _ b^\ast \gt \widehat{\theta}$, increasing $p^\ast$ and breaking exact invariance; if $m$ is strictly *decreasing*, one has $\mathbb{1}\lbrace m(\widehat{\theta} _ b^\ast) \lt m(\widehat{\theta})\rbrace = \mathbb{1}\lbrace\widehat{\theta} _ b^\ast \gt \widehat{\theta}\rbrace$, reversing the bias sign $z _ 0 \mapsto -z _ 0$ (up to tie atoms at $\widehat{\theta}$) and swapping the endpoints.

**Note.** The argument is in the running text on working-copy line 928. Section 10.17 Bias-Corrected Percentile Interval. Source passage: Ch_10/Ch_10.md, lines 927-927; proof lines 928-928; manuscript p. 281.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/CoverageAndRefinements.lean#L598-L625)
