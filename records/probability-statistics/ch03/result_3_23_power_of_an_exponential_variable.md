[Probability and Statistics: records](../README.md) / [`ch03`](README.md)

### Result (3.23 power of an exponential variable)

**Depends on:** Definition (3.23 Weibull distribution), Definition (3.9 exponential distribution)

**Regime.** One exponential variable with scale $\lambda$ and the positive Weibull shape $\alpha$.

**Delivers.** Weibull distribution of the power transformation.

**Statement.**
If $Y \sim \mathop{\mathrm{exponential}}\nolimits(\lambda)$ then $X=Y^{1 / \alpha} \sim \mathop{\mathrm{Weibull}}\nolimits\left(\alpha, \lambda^{1 / \alpha}\right)$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of $Y^{1/\alpha} \sim \mathop{\mathrm{Weibull}}\nolimits(\alpha, \lambda^{1/\alpha}){}$): Assume ${\lambda \gt 0}$ and ${\alpha \gt 0}$. Since $Y \sim \mathop{\mathrm{exponential}}\nolimits(\lambda)$ (`Definition (3.9 exponential distribution)`) satisfies $Y \ge 0$ almost surely and $y \mapsto y^{1/\alpha}$ is strictly increasing on $[0, \infty)$ with inverse $x^{\alpha}$, we have $ℙ[X \le x] = 0$ for $x \lt 0$ and, for $x \ge 0$, $ℙ[X \le x] = ℙ[Y^{1/\alpha} \le x] = ℙ[Y \le x^{\alpha}] = 1 - \exp(-x^{\alpha}/\lambda) = 1 - \exp(-(x/\lambda^{1/\alpha})^{\alpha})$, matching the $\mathop{\mathrm{Weibull}}\nolimits(\alpha, \lambda^{1/\alpha})$ CDF in `Definition (3.23 Weibull distribution)` (conversely, if $W \sim \mathop{\mathrm{Weibull}}\nolimits(\alpha, \lambda)$, then $W^{\alpha} \sim \mathop{\mathrm{exponential}}\nolimits(\lambda^{\alpha}){}$).

**Note.** Section 3.23 Weibull Distribution. Source passage: Ch_03/Ch_03.md, lines 596-596; manuscript p. 67.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch03/GammaFNoncentralTailLaws.lean#L1082-L1152)
