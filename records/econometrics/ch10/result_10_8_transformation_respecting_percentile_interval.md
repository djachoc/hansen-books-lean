[Econometrics: records](../README.md) / [`ch10`](README.md)

### Result (10.8 transformation-respecting percentile interval)

**Depends on:** Definition (10.8 percentile interval)

**Regime.** Monotone parameter transformation and empirical quantiles.

**Delivers.** Equivariance of the percentile interval under transformation.

**Statement.**
The percentile interval has the useful property that it is **transformation-respecting**. Take a monotone parameter transformation $m(\theta)$. The percentile interval for $m(\theta)$ is simply the percentile interval for $\theta$ mapped by $m(\theta)$. That is, if $\left[q _ {\alpha / 2}^{\ast}, q _ {1-\alpha / 2}^{\ast}\right]$ is the percentile interval for $\theta$, then $\left[m\left(q _ {\alpha / 2}^{\ast}\right), m\left(q _ {1-\alpha / 2}^{\ast}\right)\right]$ is the percentile interval for $m(\theta)$.

**Proof.**
This property follows directly from the equivariance property of sample quantiles. Many confidence-interval methods, such as the delta-method asymptotic interval and the normal-approximation interval $C^{\mathrm{nb}}$, do not share this property.

**Note (addendum).** Mathematical completion (valid proof of `Result (10.8 transformation-respecting percentile interval)`): Two hypotheses suffice for $C _ \phi^{\mathrm{pc}} = [m(q _ {\alpha/2}^\ast), m(q _ {1-\alpha/2}^\ast)]$: (i) $m : I \to ℝ$ is non-decreasing on an interval $I \subset ℝ$ containing the support of $\widehat{\theta}^\ast$, and also left-continuous on $I$ when the exact quantile $G _ n^{\ast-1}(p)$ is used (a strictly increasing continuous $m$ is the usual case) (if $m$ is strictly *decreasing*, e.g. $m(\theta) = -\theta$ or $m(\theta) = \theta^{-1}$ on $(0, \infty)$, the endpoints reverse to $[m(q _ {1-\alpha/2}^\ast), m(q _ {\alpha/2}^\ast)]$, whereas if $m$ is merely non-decreasing or left-discontinuous, $\inf\lbrace y : ℙ^\ast(m(\widehat{\theta}^\ast) \le y) \ge p\rbrace = m(\inf\lbrace x : ℙ^\ast(\widehat{\theta}^\ast \le x) \ge p\rbrace)$ requires left-continuity of $m$, cf. van der Vaart (1998, Lemma 21.1)), and (ii) for $\text{finite-}B$ empirical quantiles, one must use an order-statistic quantile rule $q _ p^\ast = \widehat{\theta} _ {(\lceil Bp \rceil)}^\ast$ rather than linear interpolation between adjacent order statistics $\gamma \widehat{\theta} _ {(k)}^\ast + (1-\gamma)\widehat{\theta} _ {(k+1)}^\ast$ with $\gamma \in (0, 1)$, because nonlinear $m$ violates $m(\gamma u + (1-\gamma)v) = \gamma m(u) + (1-\gamma)m(v)$. Under (i) and the order-statistic rule $q _ p^\ast = \widehat{\theta} _ {(k _ p)}^\ast$ (or the exact left-continuous quantile $G _ n^{\ast-1}(p){}$), strict monotonicity of $m$ preserves order $\widehat{\theta} _ {(1)}^\ast \le \dots \le \widehat{\theta} _ {(B)}^\ast \implies m(\widehat{\theta} _ {(1)}^\ast) \le \dots \le m(\widehat{\theta} _ {(B)}^\ast)$, so the $k$-th order statistic of $\lbrace m(\widehat{\theta} _ b^\ast)\rbrace _ {b=1}^B$ equals $m(\widehat{\theta} _ {(k)}^\ast)$ identically (and for $G _ n^{\ast-1}(p)$, $\lbrace x \in I : G _ n^\ast(x) \ge p\rbrace = \lbrace x \in I : ℙ^\ast(m(\widehat{\theta}^\ast) \le m(x)) \ge p\rbrace$ plus continuity and strict monotonicity of $m$ yields $G _ {m(\widehat{\theta}^\ast)}^{-1}(p) = m(G _ n^{\ast-1}(p)){}$).

**Note.** The argument is in the running text on working-copy line 399. Section 10.8 Percentile Interval. Source passage: Ch_10/Ch_10.md, lines 398-398; proof lines 399-399; manuscript p. 267.

**Note (references).** (1) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/JackknifeAndBootstrapCore.lean#L6816-L6947). Also: [`result_10_8_transformation_respecting_percentile_interval_monotoneOn`](../../../lean/Hansen_METRICS/Ch10/JackknifeAndBootstrapCore.lean#L6949-L6956), [`result_10_8_transformation_respecting_percentile_interval_on`](../../../lean/Hansen_METRICS/Ch10/JackknifeAndBootstrapCore.lean#L6958-L7047)
