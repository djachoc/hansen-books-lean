[Probability and Statistics: records](../README.md) / [`ch03`](README.md)

### Result (3.19 central chi-square special case)

**Depends on:** Definition (3.19 non-central chi-square distribution), Definition (3.16 chi-square distribution)

**Regime.** Non-centrality parameter $\lambda=0$.

**Delivers.** Reduction to the central chi-square law.

**Statement.**
The non-central chi-square includes the chi-square as a special case when $\lambda=0$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of $\lambda = 0$ special case): Under the standard power-series convention $0^{0} = 1$ and $0^{i} = 0$ for all $i \ge 1$, setting $\lambda = 0$ in (3.4) annihilates every summand with $i \ge 1$ (matching $\mathop{\mathrm{Poisson}}\nolimits(0) = \delta _ {0}$ in `Definition (3.6 Poisson distribution)`) and leaves the single $i = 0$ term $\frac{e^{0}}{0!}0^{0}f _ {r}(x) = f _ {r}(x)$ for $x \gt 0$, recovering the central $\chi _ {r}^{2}$ density (3.2) of `Definition (3.16 chi-square distribution)`.

**Note.** Section 3.19 Non-Central Chi-Square. Source passage: Ch_03/Ch_03.md, lines 471-471; manuscript p. 65.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch03/GammaFNoncentralTailLaws.lean#L393-L405)
