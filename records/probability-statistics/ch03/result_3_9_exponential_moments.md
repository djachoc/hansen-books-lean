[Probability and Statistics: records](../README.md) / [`ch03`](README.md)

### Result (3.9 exponential moments)

**Depends on:** Definition (3.9 exponential distribution)

**Regime.** One exponential variable with scale ${\lambda\gt0}$.

**Delivers.** Mean and variance.

**Statement.**

$$
    \begin{aligned}
    𝔼[X] & =\lambda \cr
    \mathop{\mathrm{var}}\nolimits[X] & =\lambda^{2} .
    \end{aligned}
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of exponential moments and MGF): For ${\lambda \gt 0}$ and real $p \in ℝ$, substituting $u = x/\lambda$ ($dx = \lambda\thinspace du$) and applying Definition A.20 shows that $𝔼[X^{p}] = \lambda^{p}\int _ {0}^{\infty} u^{p}e^{-u}\thinspace du$ converges if and only if $p \gt -1$, where $𝔼[X^{p}] = \lambda^{p}\Gamma(p+1)$ (and $𝔼[X^{p}] = +\infty$ for $p \le -1$); for integers $k \ge 0$, part 1 of Theorem A.28 gives $𝔼[X^{k}] = k!\thinspace\lambda^{k}$ (matching the integrated-tail identity $𝔼[X^{k}] = \int _ {0}^{\infty} kx^{k-1}e^{-x/\lambda}\thinspace dx$ of Bass (2024, Proposition 21.4)). Setting $k = 1$ and $k = 2$ yields $𝔼[X] = \lambda$ and $𝔼[X^{2}] = 2\lambda^{2}$, whence $\mathop{\mathrm{var}}\nolimits[X] = 2\lambda^{2} - \lambda^{2} = \lambda^{2}$ (skewness ${2}$, excess kurtosis ${6}$). By Definition 2.21, $M _ {X}(t) = \int _ {0}^{\infty} \lambda^{-1}\exp(-x(\lambda^{-1} - t))\thinspace dx$ converges if and only if $t \lt 1/\lambda$, where $M _ {X}(t) = (1 - \lambda t)^{-1}$, and equals $+\infty$ for $t \ge 1/\lambda$ (since $\exp(-x(\lambda^{-1} - t)) \ge 1$ on $[0, \infty)$ when $t \ge 1/\lambda$).

**Note.** Section 3.9 Exponential Distribution. Source passage: Ch_03/Ch_03.md, lines 205-210; manuscript p. 59.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch03/ContinuousBasic.lean#L69-L91)
