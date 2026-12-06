[Probability and Statistics: records](../README.md) / [`ch03`](README.md)

### Result (3.9 negative log of a uniform variable)

**Depends on:** Definition (3.8 uniform distribution), Definition (3.9 exponential distribution)

**Regime.** One $U[0,1]$ variable.

**Delivers.** Unit-scale exponential distribution.

**Statement.**
If $U \sim U[0,1]$ then $X=-\log U \sim \mathop{\mathrm{exponential}}\nolimits(1)$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of $-\log U \sim \mathop{\mathrm{exponential}}\nolimits(1){}$): Because $U \sim U[0, 1]$ (`Definition (3.8 uniform distribution)`) satisfies $ℙ[U = 0] = 0$, we have $U \in (0, 1]$ almost surely, so $X = -\log U \in [0, \infty)$ is well-defined almost surely. For $x \lt 0$, $e^{-x} \gt 1$ implies $ℙ[X \le x] = ℙ[U \ge e^{-x}] = 0$; for $x \ge 0$, $e^{-x} \in (0, 1]$ and strict decrease of $-\log$ on $(0, 1]$ give $ℙ[X \le x] = ℙ[U \ge e^{-x}] = 1 - e^{-x}$ (since $ℙ[U = e^{-x}] = 0$). Differentiating $F _ {X}(x) = (1 - e^{-x})\mathbb{1}\lbrace x \ge 0\rbrace$ on $(0, \infty)$ yields $f _ {X}(x) = e^{-x}$, the $\mathop{\mathrm{exponential}}\nolimits(1)$ density of `Definition (3.9 exponential distribution)` (more generally, $-\lambda\log U = F _ {\lambda}^{-1}(1 - U) \sim \mathop{\mathrm{exponential}}\nolimits(\lambda)$ for ${\lambda \gt 0}$, cf. Bass (2024, Proposition 21.2)).

**Note.** Section 3.9 Exponential Distribution. Source passage: Ch_03/Ch_03.md, lines 212-212; manuscript p. 59.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch03/ContinuousBasic.lean#L93-L150)
