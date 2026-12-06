[Probability and Statistics: records](../README.md) / [`ch03`](README.md)

### Result (3.16 exponential special case of chi-square)

**Depends on:** Definition (3.16 chi-square distribution), Definition (3.9 exponential distribution)

**Regime.** Two degrees of freedom.

**Delivers.** Identification with the exponential distribution of scale two.

**Statement.**
The chi-square specializes to the exponential with $\lambda=2$ when $r=2$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of $r = 2$ special case): Evaluating (3.2) at $r = 2$ and applying $\Gamma(1) = 1$ (part 4 of Theorem A.28) gives $f(x \mid 2) = \frac{1}{2^{1}\Gamma(1)}x^{0}\exp(-x/2) = \frac{1}{2}\exp(-x/2)$ for $x \gt 0$ (and ${1}/2$ at $x = 0$ under $0^{0} = 1$), which is identical to the $\mathop{\mathrm{exponential}}\nolimits(\lambda)$ density of `Definition (3.9 exponential distribution)` with scale $\lambda = 2$ (geometrically, for independent $Z _ {1}, Z _ {2} \sim \mathrm{N}(0, 1)$, the squared polar radius $R^{2} = Z _ {1}^{2} + Z _ {2}^{2} \sim \chi _ {2}^{2} = \mathop{\mathrm{exponential}}\nolimits(2)$, cf. Theorem A.27).

**Note.** Section 3.16 Chi-Square Distribution. Source passage: Ch_03/Ch_03.md, lines 389-389; manuscript p. 63.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch03/StudentTLogisticChiSq.lean#L61-L68)
