[Probability and Statistics: records](../README.md) / [`ch03`](README.md)

### Result (3.17 gamma moments)

**Depends on:** Definition (3.17 gamma distribution)

**Regime.** One gamma variable with ${\alpha\gt0}$ and ${\beta\gt0}$ in the density of Section 3.17.

**Delivers.** Mean and variance.

**Statement.**

$$
    \begin{aligned}
    𝔼[X] & =\frac{\alpha}{\beta} \cr
    \mathop{\mathrm{var}}\nolimits[X] & =\frac{\alpha}{\beta^{2}} .
    \end{aligned}
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of gamma moments, MGF, and convolution): For ${\alpha \gt 0}$, ${\beta \gt 0}$, and real $p \in ℝ$, part 3 of Theorem A.28 shows that $𝔼[X^{p}] = \frac{\beta^{\alpha}}{\Gamma(\alpha)}\int _ {0}^{\infty} x^{(\alpha+p)-1}\exp(-\beta x)\thinspace dx$ is finite if and only if $p \gt -\alpha$, where $𝔼[X^{p}] = \frac{\Gamma(\alpha+p)}{\beta^{p}\Gamma(\alpha)}$ (and $+\infty$ for $p \le -\alpha$; at $p = -1$ with ${\alpha \gt 1}$, the inverse-gamma mean is $𝔼[1/X] = \frac{\beta}{\alpha - 1}$). Using $\Gamma(y+1) = y\Gamma(y)$ (part 2 of Theorem A.28) at $p = 1$ and $p = 2$ gives $𝔼[X] = \frac{\alpha}{\beta}$ and $𝔼[X^{2}] = \frac{\alpha(\alpha+1)}{\beta^{2}}$, so $\mathop{\mathrm{var}}\nolimits[X] = \frac{\alpha(\alpha+1) - \alpha^{2}}{\beta^{2}} = \frac{\alpha}{\beta^{2}}$ (with skewness $\frac{2}{\sqrt{\alpha}}$ and excess kurtosis $\frac{6}{\alpha}$; under the shape-scale convention $\beta _ {\mathrm{scale}} = 1/\beta$ of `Example (12.2 gamma likelihood derivatives)`, these read $\alpha\beta _ {\mathrm{scale}}$ and $\alpha\beta _ {\mathrm{scale}}^{2}$). In the rate parameterization, Definition 2.21 gives $M _ {X}(t) = \frac{\beta^{\alpha}}{\Gamma(\alpha)}\int _ {0}^{\infty} x^{\alpha-1}\exp(-(\beta - t)x)\thinspace dx$, which converges if and only if $t \lt \beta$, where $M _ {X}(t) = (1 - t/\beta)^{-\alpha}$, and equals $+\infty$ for $t \ge \beta$; consequently, independent $X _ {1} \sim \mathop{\mathrm{gamma}}\nolimits(\alpha _ {1}, \beta)$ and $X _ {2} \sim \mathop{\mathrm{gamma}}\nolimits(\alpha _ {2}, \beta)$ satisfy $X _ {1} + X _ {2} \sim \mathop{\mathrm{gamma}}\nolimits(\alpha _ {1} + \alpha _ {2}, \beta)$.

**Note.** Section 3.17 Gamma Distribution. Source passage: Ch_03/Ch_03.md, lines 421-426; manuscript p. 63.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch03/GammaFNoncentralTailLaws.lean#L172-L182). Also: [`result_3_17_gamma_moments_hasLaw`](../../../lean/Hansen_PSE/Ch03/GammaFNoncentralTailLaws.lean#L184-L192)
