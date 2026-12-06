[Econometrics: records](../README.md) / [`ch07`](README.md)

### Assumption 7.4

**Depends on:** Assumption 7.3, Definition (7.3 asymptotic covariance matrix and sandwich form)

**Statement.**
**Assumption 7.4** $𝑽 _ {\theta}=𝑹^{\prime} 𝑽 _ {\beta} 𝑹\gt0$.

**Note (addendum).** Mathematical completion: In Section 7.12 ($q = 1$), `Assumption 7.4` requires strict scalar positivity $V _ {\theta} \gt 0$, while in Section 7.16 ($1 \le q \le k$) it requires symmetric positive definiteness $𝑽 _ {\theta} = 𝑹'𝑸 _ {XX}^{-1}\Omega 𝑸 _ {XX}^{-1}𝑹 \in 𝒮 _ {++}^{q}$. Under `Assumptions 7.2` and `7.3` ($\mathop{\mathrm{rank}}\nolimits(𝑹) = q$), since $u'𝑽 _ {\theta}u = (𝑸 _ {XX}^{-1}𝑹u)'\Omega(𝑸 _ {XX}^{-1}𝑹u)$ for $u \in ℝ^{q}$, `Assumption 7.4` holds if and only if $\mathop{\mathrm{col}}\nolimits(𝑸 _ {XX}^{-1}𝑹) \cap \ker(\Omega) = \lbrace0\rbrace$. To see explicitly that `Assumption 7.4` is strictly weaker than ${\Omega \gt 0}$ when $q \lt k$, let $X = (D, 1 - D)'$ with $D \sim \mathrm{Bernoulli}(1/2)$ ($𝑸 _ {XX} = \frac{1}{2}𝑰 _ {2} \gt 0$) and $e = D\xi$ with independent $\xi \sim \mathrm{N}(0, 1)$: then $\Omega = \mathop{\mathrm{diag}}\nolimits(1/2, 0)$ is singular, yet for $\theta = \beta _ {1}$ ($𝑹 = (1, 0)'$), $V _ {\theta} = 2 \gt 0$ satisfies `Assumption 7.4`.

**Note.** Requires positive transformed variance, or positive definiteness in the multivariate usage of Section 7.16. Section 7.12 t-statistic. Source passage: Ch_07/Ch_07.md, lines 904-904; manuscript p. 179.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch07/DeltaWaldAndLeverage.lean#L143-L148)
