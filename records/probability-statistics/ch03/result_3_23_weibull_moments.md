[Probability and Statistics: records](../README.md) / [`ch03`](README.md)

### Result (3.23 Weibull moments)

**Depends on:** Definition (3.23 Weibull distribution), Definition A.20

**Regime.** One Weibull variable with shape ${\alpha\gt0}$ and scale ${\lambda\gt0}$.

**Delivers.** Mean and variance.

**Statement.**

$$
    \begin{aligned}
    𝔼[X] & =\lambda \Gamma(1+1 / \alpha) \cr
    \mathop{\mathrm{var}}\nolimits[X] & =\lambda^{2}\left(\Gamma(1+2 / \alpha)-(\Gamma(1+1 / \alpha))^{2}\right)
    \end{aligned}
$$

where $\Gamma(\alpha)$ is the gamma function (Definition A.20).

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Weibull moments and MGF domain): For ${\alpha \gt 0}$, ${\lambda \gt 0}$, and real $p \in ℝ$, substituting $u = (x/\lambda)^{\alpha}$ ($x = \lambda u^{1/\alpha}$, $f(x \mid \alpha, \lambda)\thinspace dx = e^{-u}\thinspace du$) on $(0, \infty)$ and applying Definition A.20 shows that $𝔼[X^{p}] = \lambda^{p}\int _ {0}^{\infty} u^{p/\alpha}e^{-u}\thinspace du$ is finite if and only if $p \gt -\alpha$ ($+\infty$ for $p \le -\alpha$), where $𝔼[X^{p}] = \lambda^{p}\Gamma(1 + p/\alpha)$ (cf. Resnick (1987, Proposition 2.1)). Setting $p = 1$ and $p = 2$ gives $𝔼[X] = \lambda\Gamma(1 + 1/\alpha)$ and $𝔼[X^{2}] = \lambda^{2}\Gamma(1 + 2/\alpha)$, so $\mathop{\mathrm{var}}\nolimits[X] = \lambda^{2}(\Gamma(1 + 2/\alpha) - (\Gamma(1 + 1/\alpha))^{2})$. Its MGF domain depends sharply on $\alpha$: when ${\alpha \gt 1}$, $(x/\lambda)^{\alpha} - tx \to +\infty$ as $x \to +\infty$ for every $t \in ℝ$, so $M _ {X}(t) = \sum _ {k=0}^{\infty} \frac{(\lambda t)^{k}}{k!}\Gamma(1 + k/\alpha) \lt \infty$ for all $t \in ℝ$; when $\alpha = 1$, $X \sim \mathop{\mathrm{exponential}}\nolimits(\lambda)$ has $M _ {X}(t) = (1 - \lambda t)^{-1}$ for $t \lt 1/\lambda$ and $+\infty$ for $t \ge 1/\lambda$; when ${0 \lt \alpha \lt 1}$, $tx - (x/\lambda)^{\alpha} \to +\infty$ for every $t \gt 0$, so $M _ {X}(t) = +\infty$ for all $t \gt 0$ (and $M _ {X}(t) \le 1 \lt \infty$ for $t \le 0$).

**Note.** Section 3.23 Weibull Distribution. Source passage: Ch_03/Ch_03.md, lines 579-586; manuscript p. 67.

**Note (references).** (1) Resnick, Sidney I. (1987): *Extreme Values, Regular Variation, and Point Processes*, Springer. · [DOI 10.1007/978-0-387-75953-1](https://doi.org/10.1007/978-0-387-75953-1)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch03/GammaFNoncentralTailLaws.lean#L979-L1020)
