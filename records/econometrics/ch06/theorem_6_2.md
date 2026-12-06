[Econometrics: records](../README.md) / [`ch06`](README.md)

### Theorem 6.2

**Depends on:** Definition 6.1, Theorem 6.1

**Regime.** i.i.d. random vectors with finite expected norm after transformation by h.

**Delivers.** Convergence in probability of the sample mean of h(Y) to its expectation.

**Statement.**
**Theorem 6.2** If $Y _ {i} \in ℝ^{k}$ are i.i.d., $h(y): ℝ^{k} \rightarrow ℝ^{q}$, and $𝔼\Vert h(Y)\Vert\lt\infty$, then $\widehat{\mu}=$ $\frac{1}{n} \sum _ {i=1}^{n} h\left(Y _ {i}\right) \xrightarrow[p]{ } \mu=𝔼[h(Y)]$ as $n \rightarrow \infty$.

**Proof.**
The WLLN shows that the sample mean $\bar{Y}$ converges in probability to the true population expectation $\mu$. The result applies to any transformation of a random vector with a finite mean.

**Note (addendum).** Mathematical completion: Implicitly requires $h : ℝ^{k} \to ℝ^{q}$ ($k, q \ge 1$) to be $(ℬ(ℝ^{k}), ℬ(ℝ^{q}))$-measurable (Borel measurable): without measurability of $h$, $h(Y _ {i})$ need not be a random vector even when $\Vert h(y)\Vert$ is bounded (for $Y _ {i} \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{Uniform}[0, 1]$ and a Vitali non-Lebesgue-measurable set $V \subset [0, 1]$, $h(y) = \mathbb{1} _ {V}(y)$ satisfies $\vert h(y)\vert \le 1$, yet $h(Y _ {1})$ is not measurable and $𝔼[h(Y)]$ is undefined). Under Borel measurability of $h$, preimages satisfy $\lbrace h(Y _ {i}) \in B _ {i}\rbrace = \lbrace Y _ {i} \in h^{-1}(B _ {i})\rbrace$ for $B _ {i} \in ℬ(ℝ^{q})$, so $Z _ {i} := h(Y _ {i})$ ($i \ge 1$) are i.i.d. $ℝ^{q}$-valued random vectors with generic copy $Z = h(Y)$ satisfying $𝔼\Vert Z\Vert = 𝔼\Vert h(Y)\Vert \lt \infty$, and `Theorem 6.1` applied to $(Z _ {i}) _ {i \ge 1}$ yields $\widehat{\mu} = n^{-1}\sum _ {i=1}^{n} Z _ {i} \xrightarrow{p} 𝔼[Z] = 𝔼[h(Y)] = \mu$.

**Note.** The paragraph between the two boxed statements applies the weak law (Theorem 6.1) to a transformed random vector. In that paragraph Ȳ is the sample mean of Theorem 6.1 and μ is its limit E[Y]; in the statement μ is E[h(Y)]. Section 6.3 Weak Law of Large Numbers. Source passage: Ch_06/Ch_06.md, lines 35-35; proof lines 33-33; manuscript p. 157.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch06/AsymptoticReview.lean#L98-L110)
