[Probability and Statistics: records](../README.md) / [`ch03`](README.md)

### Result (3.21 Pareto moments)

**Depends on:** Definition (3.21 Pareto distribution)

**Regime.** One Pareto variable with ${\beta\gt0}$. The mean requires ${\alpha\gt1}$ and the variance requires ${\alpha\gt2}$.

**Delivers.** Mean and variance.

**Statement.**

$$
    \begin{aligned}
    𝔼[X] & =\frac{\alpha \beta}{\alpha-1} \quad \text { if } \alpha\gt1 \cr
    \mathop{\mathrm{var}}\nolimits[X] & =\frac{\alpha \beta^{2}}{(\alpha-1)^{2}(\alpha-2)} \quad \text { if } \alpha\gt2 .
    \end{aligned}
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Pareto moments and moment threshold): Let ${\alpha \gt 0}$, ${\beta \gt 0}$, and $p \in ℝ$. Since $X \ge \beta \gt 0$ almost surely, $𝔼[X^{p}] = \alpha\beta^{\alpha}\int _ {\beta}^{\infty} x^{p-\alpha-1}\thinspace dx$ converges if and only if $p - \alpha - 1 \lt -1$, i.e., $p \lt \alpha$, in which case $𝔼[X^{p}] = \alpha\beta^{\alpha}\left[\frac{x^{p-\alpha}}{p-\alpha}\right] _ {\beta}^{\infty} = \frac{\alpha\beta^{p}}{\alpha - p} \lt \infty$; for $p \ge \alpha$, $x^{p-\alpha-1} \ge \beta^{p-\alpha}x^{-1}$ on $[\beta, \infty)$ gives $𝔼[X^{p}] = +\infty$ (so $𝔼[X] = +\infty$ for ${0 \lt \alpha \le 1}$ and $\mathop{\mathrm{var}}\nolimits[X] = +\infty$ for ${1 \lt \alpha \le 2}$). Taking $p = 1$ (${\alpha \gt 1}$) yields $𝔼[X] = \frac{\alpha\beta}{\alpha-1}$, and taking $p = 2$ (${\alpha \gt 2}$) yields $𝔼[X^{2}] = \frac{\alpha\beta^{2}}{\alpha-2}$, so $\mathop{\mathrm{var}}\nolimits[X] = \frac{\alpha\beta^{2}}{\alpha-2} - \frac{\alpha^{2}\beta^{2}}{(\alpha-1)^{2}} = \frac{\alpha\beta^{2}}{(\alpha-1)^{2}(\alpha-2)}$. For every $t \gt 0$, choosing an integer $k \ge \alpha$ gives $e^{tx} \ge \frac{(tx)^{k}}{k!}$ on $[\beta, \infty)$, so $M _ {X}(t) = +\infty$ for all $t \gt 0$ (while $M _ {X}(t) \le e^{\beta t} \lt \infty$ for $t \le 0$).

**Note.** Section 3.21 Pareto Distribution. Source passage: Ch_03/Ch_03.md, lines 526-531; manuscript p. 65.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch03/GammaFNoncentralTailLaws.lean#L746-L757). Also: [`result_3_21_pareto_moments_not_integrable_pow`](../../../lean/Hansen_PSE/Ch03/GammaFNoncentralTailLaws.lean#L759-L783), [`result_3_21_pareto_moments_not_integrable`](../../../lean/Hansen_PSE/Ch03/GammaFNoncentralTailLaws.lean#L785-L792), [`result_3_21_pareto_moments_not_memLp_two`](../../../lean/Hansen_PSE/Ch03/GammaFNoncentralTailLaws.lean#L794-L801)
