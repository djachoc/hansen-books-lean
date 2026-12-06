[Econometrics: records](../README.md) / [`ch10`](README.md)

### Result (10.18 accelerated interval equivariance)

**Depends on:** Definition (10.18 accelerated bias-corrected percentile interval), Result (10.8 transformation-respecting percentile interval)

**Regime.** Monotone transformation of the parameter under the stated quantile construction.

**Delivers.** Transformed accelerated percentile endpoints.

**Statement.**
The $\mathrm{BC} _ {a}$ interval, like the BC and percentile intervals, is transformation-respecting. Thus if $\left[q _ {x(\alpha / 2)}^{\ast}, q _ {x(1-\alpha / 2)}^{\ast}\right]$ is the $\mathrm{BC} _ {a}$ interval for $\theta$, then $\left[m\left(q _ {x(\alpha / 2)}^{\ast}\right), m\left(q _ {x(1-\alpha / 2)}^{\ast}\right)\right]$ is the $\mathrm{BC} _ {\alpha}$ interval for $\phi=m(\theta)$ when $m(\theta)$ is monotone.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of `Result (10.18 accelerated interval equivariance)`): A crucial Lean-4 distinction separates **known / analytical-influence $a$** from **finite-difference jackknife $\widehat{a}$**! (1) When $a$ is either known from the transformation model (10.28) (Efron (1987, Lemma 1)) or estimated via analytical nonparametric delta-method derivatives $\widehat{g} _ i = \nabla (m \circ g)(\bar{h})'(h _ i - \bar{h}) = m'(g(\bar{h})) \nabla g(\bar{h})'(h _ i - \bar{h})$ (Hall (1992, Section 3.10.4)), any strictly increasing $C^1$ transformation $\phi = m(\theta)$ with $m'(\widehat{\theta}) \gt 0$ leaves the model (10.28) invariant under $\widetilde{\psi} = \psi \circ m^{-1}$ with the *identical* constants $(z _ 0, a)$ because $\widetilde{\psi}(\widehat{\phi}) = \psi(\widehat{\theta})$, $\widetilde{\psi}(\phi) = \psi(\theta)$, and in the analytical skewness ratio $m'(\widehat{\theta})^3 \gt 0$ factors out of both numerator $\sum _ {i=1}^n \widehat{g} _ i^3$ and denominator $6(\sum _ {i=1}^n \widehat{g} _ i^2)^{3/2}$ and cancels identically; since $p^\ast$ and $z _ 0^\ast$ are also invariant (`Result (10.17 BC transformation equivariance)`), $x(\alpha/2)$ and $x(1 - \alpha/2)$ are **identically invariant in finite samples** and quantile equivariance yields $C _ {m(\theta)}^{\mathrm{bca}} = [m(q _ {x(\alpha/2)}^\ast), m(q _ {x(1-\alpha/2)}^\ast)]$. (2) By contrast, if $\widehat{a}$ is computed from **finite-sample jackknife leave-one-out differences** $\bar{\theta} - \widehat{\theta} _ {(-i)}$, exact finite-sample invariance of $\widehat{a}$ holds for all positive affine maps $m(\theta) = c _ 0 + c _ 1\theta$ ($c _ 1 \gt 0$), whereas for nonlinear strictly increasing $m$ (e.g. $m(\theta) = e^\theta$ on $n = 3$ with $\widehat{\theta} _ {(-i)} = (0, 1, 2)$, where $\widehat{a} _ \theta = 0$ while $\widehat{a} _ {e^\theta} \neq 0$) it holds **asymptotically up to $O _ p(n^{-3/2})$**: Taylor expansion $m(\widehat{\theta} _ {(-i)}) - \overline{m(\widehat{\theta})} = m'(\widehat{\theta})(\widehat{\theta} _ {(-i)} - \bar{\theta}) + O _ p(n^{-2})$ yields $\widehat{a} _ {m(\theta)} = \widehat{a} _ \theta + O _ p(n^{-3/2})$, so $x _ {m(\theta)}(\beta) - x _ \theta(\beta) = O _ p(n^{-3/2})$ and the endpoints agree to third order $O _ p(n^{-2})$.

**Note.** Section 10.18 $\mathrm{BC} _ {a}$ Percentile Interval. Source passage: Ch_10/Ch_10.md, lines 973-973; manuscript p. 282.

**Note (references).** (1) Efron, Bradley (1987): “Better bootstrap confidence intervals (with discussion)”, *Journal of the American Statistical Association*, 82, 171-200. · [Main article DOI 10.1080/01621459.1987.10478410](https://doi.org/10.1080/01621459.1987.10478410) (2) Hall, Peter (1992): *The Bootstrap and Edgeworth Expansion*, Springer-Verlag. · [DOI 10.1007/978-1-4612-4384-7](https://doi.org/10.1007/978-1-4612-4384-7)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/CoverageAndRefinements.lean#L661-L702)
