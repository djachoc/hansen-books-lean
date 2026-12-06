[Probability and Statistics: records](../README.md) / [`ch03`](README.md)

### Result (3.19 non-central chi-square moments)

**Depends on:** Definition (3.19 non-central chi-square distribution)

**Regime.** One non-central chi-square variable with parameters $r$ and $\lambda$.

**Delivers.** Mean and variance.

**Statement.**

$$
    \begin{aligned}
    𝔼[X] & =r+\lambda \cr
    \mathop{\mathrm{var}}\nolimits[X] & =2(r+2 \lambda) .
    \end{aligned}
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of non-central chi-square moments, MGF, and convolution): Assume $r \gt 0$ and ${\lambda \ge 0}$, and let $N \sim \mathop{\mathrm{Poisson}}\nolimits(\lambda/2)$, so `Result (3.6 Poisson moments)` gives $𝔼[N] = \mathop{\mathrm{var}}\nolimits[N] = \lambda/2$ and $𝔼[N^{2}] = \lambda/2 + \lambda^{2}/4$. Because all summands in (3.4) are nonnegative on $(0, \infty)$, Tonelli's Theorem for series of nonnegative functions (Bass (2024, Proposition 7.6); equivalently `Theorem A.25` applied to the increasing partial sums) and `Result (3.16 chi-square moments)` give $𝔼[X] = \sum _ {i=0}^{\infty} ℙ[N=i]\int _ {0}^{\infty} xf _ {r+2i}(x)\thinspace dx = 𝔼[r + 2N] = r + \lambda$, and $𝔼[X^{2}]$ ${} = \sum _ {i=0}^{\infty} ℙ[N=i]\int _ {0}^{\infty} x^{2}f _ {r+2i}(x)\thinspace dx$ ${} = 𝔼[2(r + 2N) + (r + 2N)^{2}]$ ${} = 2(r + \lambda) + r^{2} + 4r(\lambda/2) + 4(\lambda/2 + \lambda^{2}/4)$ ${} = (r + \lambda)^{2} + 2(r + 2\lambda)$, whence $\mathop{\mathrm{var}}\nolimits[X] = 2(r + 2\lambda)$ (also immediate from Theorem 4.14: $\mathop{\mathrm{var}}\nolimits[X] = 𝔼[2(r + 2N)] + \mathop{\mathrm{var}}\nolimits[r + 2N] = 2(r + \lambda) + 4(\lambda/2) = 2(r + 2\lambda){}$). Similarly, by Tonelli's Theorem and Theorem 3.2, $M _ {X}(t)$ is finite if and only if $t \lt 1/2$, where $M _ {X}(t) = \sum _ {i=0}^{\infty} \frac{e^{-\lambda/2}(\lambda/2)^{i}}{i!}(1 - 2t)^{-(r+2i)/2} = (1 - 2t)^{-r/2}\exp\left(\frac{\lambda t}{1 - 2t}\right)$ (giving cumulants $\kappa _ {k} = 2^{k-1}(k-1)!(r + k\lambda)$, while $M _ {X}(t) = +\infty$ for $t \ge 1/2$); hence independent $\chi _ {r _ {1}}^{2}(\lambda _ {1})$ and $\chi _ {r _ {2}}^{2}(\lambda _ {2})$ variables sum to $\chi _ {r _ {1}+r _ {2}}^{2}(\lambda _ {1}+\lambda _ {2})$.

**Note.** Section 3.19 Non-Central Chi-Square. Source passage: Ch_03/Ch_03.md, lines 473-478; manuscript p. 65.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch03/GammaFNoncentralTailLaws.lean#L407-L534). Also: [`result_3_19_non_central_chi_square_moments_real`](../../../lean/Hansen_PSE/Ch03/GammaFNoncentralTailLaws.lean#L536-L542)
